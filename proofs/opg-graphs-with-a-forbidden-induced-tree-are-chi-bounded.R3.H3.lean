import OMAReductions.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R3
import Mathlib
/-
Copyright 2026 Jedrzej Hodor,Freddie Illingworth,Piotr Micek and Raphael Steiner.
Modifications Copyright 2026 Lauri Lehtinen (bundled for Left to Solve on Lean v4.33.1,
adapted from https://github.com/PalomarArchive/RaphaelSteiner21--gyarfas-sumner--bb3c4fa8f0a9).
Licensed under the Apache License,Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing,software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND,either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
namespace GSProofLocal
section M1
namespace GS
open SimpleGraph
def Bound {W : Type} (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    G.cliqueNum <= k -> ¬ Nonempty (T ↪g G) -> G.Colorable c
theorem clique_iff {V : Type} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.cliqueNum <= k ↔ G.CliqueFree (k+1) := by
  constructor
  · intro h s hs
    have hle := IsClique.card_le_cliqueNum (tc := hs.isClique)
    rw [hs.card_eq] at hle
    exact Nat.not_succ_le_self k (hle.trans h)
  · intro h
    by_contra! hlt
    obtain ⟨s,hs⟩ := G.exists_isNClique_cliqueNum
    exact h.mono hlt s hs
abbrev Addr (d h : ℕ) := {l : List (Fin d) // l.length <= h}
def Full (d h : ℕ) : SimpleGraph (Addr d h) where
  Adj x y := (∃ a,x.val = a :: y.val) \/ (∃ a,y.val = a :: x.val)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := by
    constructor
    intro x hx
    rcases hx with ⟨a,e⟩ | ⟨a,e⟩ <;>
      have h := congrArg List.length e <;> simp at h
section Paths
variable {W : Type} {T : SimpleGraph W} {r x y : W}
theorem sameHead (p : T.Walk x r) (q : T.Walk y r) (e : p.support = q.support) :
    x = y := by
  cases p <;> cases q <;> simp at e <;> simp_all
theorem stepAdj (p : T.Walk x r) (q : T.Walk y r) (a : W)
    (e : p.support = a :: q.support) : T.Adj x y := by
  cases p with
  | nil => simp at e
  | cons h t =>
    have he := sameHead t q (List.cons.inj e).2
    exact he ▸ h
theorem adjStep (ht : T.IsTree) (p : T.Walk x r) (q : T.Walk y r)
    (hp : p.IsPath) (hq : q.IsPath) (h : T.Adj x y) :
    p.support = x :: q.support \/ q.support = y :: p.support := by
  by_cases hy : y ∈ p.support
  · left
    have he := ht.isAcyclic.eq_snd_of_adj_start hp h hy
    cases p with
    | nil => exact (h.ne (by simpa using he.symm)).elim
    | @cons _ z _ hx t =>
      have hz : y = z := by simpa using he
      subst z
      have et := (ht.existsUnique_path _ _).unique
        ((Walk.cons_isPath_iff _ _).mp hp).1 hq
      rw [Walk.support_cons,et]
  · right
    have eq := (ht.existsUnique_path _ _).unique hq (hp.cons (h := h.symm) hy)
    rw [eq,Walk.support_cons]
theorem universal [Fintype W] (ht : T.IsTree) {d : ℕ} (f : W ↪ Fin d) :
    T ⊴ Full d (Fintype.card W) := by
  classical
  obtain ⟨r⟩ := ht.connected.nonempty
  choose p hp using fun x => ht.connected.exists_isPath x r
  let g : W -> Addr d (Fintype.card W) := fun x =>
    ⟨(p x).support.map f,by
      rw [List.length_map]
      exact (hp x).support_nodup.length_le_card⟩
  refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · intro x y e
    exact sameHead _ _ (List.map_injective_iff.mpr f.injective (congrArg Subtype.val e) :
      (p x).support = (p y).support)
  · intro x y
    change ((∃ a,(p x).support.map f = a :: (p y).support.map f) ∨
      (∃ a,(p y).support.map f = a :: (p x).support.map f)) ↔ T.Adj x y
    have reflect : ∀ x y a,(p x).support.map f = a :: (p y).support.map f →
        T.Adj x y := by
      intro u v a e
      obtain ⟨b,l,el⟩ := List.exists_cons_of_ne_nil (p u).support_ne_nil
      rw [el,List.map_cons] at e
      have et := List.map_injective_iff.mpr f.injective (List.cons.inj e).2
      exact stepAdj _ _ b (by rw [el,et] : (p u).support = b :: (p v).support)
    constructor
    · rintro (⟨a,e⟩ | ⟨a,e⟩)
      · exact reflect x y a e
      · exact (reflect y x a e).symm
    · intro h
      rcases adjStep ht _ _ (hp x) (hp y) h with e | e
      · exact Or.inl ⟨f x,by rw [e,List.map_cons]⟩
      · exact Or.inr ⟨f y,by rw [e,List.map_cons]⟩
end Paths
theorem heights (V C : ℕ -> Prop) (v0 : V 0) (v1 : V 1) (c0 : C 0)
    (c1 : V 1 -> C 0 -> C 1)
    (vertex : ∀ h,C (h+1) -> V (h+2))
    (cover : ∀ h,V (h+2) -> V h -> C (h+1) -> C h -> C (h+2)) :
    ∀ h,V h /\ C h := by
  suffices ∀ h,(V h /\ C h) /\ (V (h+1) /\ C (h+1)) from fun h => (this h).1
  intro h
  induction h with
  | zero => exact ⟨⟨v0,c0⟩,v1,c1 v1 c0⟩
  | succ h ih =>
    have v := vertex h ih.2.2
    exact ⟨ih.2,v,cover h v ih.1.1 ih.2.2 ih.1.2⟩
theorem eraseCommon {I : Type*} {X A : I -> Type}
    (L : ∀ i,X i -> Finset (A i)) (μ : ∀ i,Set (X i) -> ℕ)
    (zero : ∀ i, μ i ∅ = 0) (r : ℕ) (width : ∀ i x,(L i x).card <= r)
    (large : ∀ n, ∃ i,n < μ i Set.univ) :
    ∃ b : ℕ, ∀ n : ℕ, ∃ (i : I) (U : Set (X i)) (D : Finset (A i)),
      n < μ i U /\ (∀ x ∈ U,D⊆L i x) ∧
      ∀ a ∉ D, μ i {x | x ∈ U /\ a ∈ L i x} <= b := by
  classical
  let P := fun j : ℕ => ∀ n : ℕ, ∃ (i : I) (U : Set (X i)) (D : Finset (A i)),
    n < μ i U /\ (∀ x ∈ U,D⊆L i x) /\ D.card = j
  have p0 : P 0 := by
    intro n
    obtain ⟨i,hi⟩ := large n
    exact ⟨i,Set.univ,∅,hi,fun _ _ => Finset.empty_subset _,rfl⟩
  have bounded : ∀ j,P j -> j <= r := by
    intro j hj
    obtain ⟨i,U,D,hu,hd,rfl⟩ := hj 0
    have hu' : U.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro e; rw [e,zero] at hu; exact Nat.lt_irrefl _ hu)
    obtain ⟨x,hx⟩ := hu'
    exact (Finset.card_le_card (hd x hx)).trans (width i x)
  obtain ⟨j,pj,pnext⟩ : ∃ j,P j /\ ¬ P (j+1) := by
    by_contra! h
    have all : ∀ j,P j := fun j => Nat.rec p0 h j
    exact Nat.not_succ_le_self r (bounded _ (all (r+1)))
  by_contra! bad
  apply pnext
  intro b
  obtain ⟨n,hn⟩ := bad b
  obtain ⟨i,U,D,hu,hd,hj⟩ := pj n
  obtain ⟨a,ha,hm⟩ := hn i U D hu hd
  refine ⟨i,{x | x ∈ U /\ a ∈ L i x},insert a D,hm,?_,by rw [Finset.card_insert_of_notMem ha,hj]⟩
  exact fun x hx => Finset.insert_subset hx.2 (hd x hx.1)
section Selection
variable {I : Type} [Preorder I]
def LargeClosed (size : I -> ℕ) (S : Set I) : Prop :=
  (∀ n, ∃ x ∈ S,n < size x) /\ ∀ ⦃x y⦄,x ∈ S -> y <= x -> y ∈ S
def Unavoidable (size : I -> ℕ) (S : Set I) (out : I -> ℕ -> ℕ) (b : ℕ) : Prop :=
  ∀ m, ∃ n, ∀ x ∈ S,n < size x -> m < out x b
theorem selection (size : I -> ℕ) (out : I -> ℕ -> ℕ)
    (restrict : ∀ {x y},x <= y -> ∀ b,out x b <= out y b)
    (large : ∀ n, ∃ x,n < size x)
    (supply : ∀ S,LargeClosed size S -> ∃ b, ∀ m, ∃ x ∈ S,m < out x b) :
    ∃ S,LargeClosed size S /\ ∃ b,Unavoidable size S out b := by
  classical
  by_contra! bad
  let Family := {S : Set I // LargeClosed size S}
  have step (b : ℕ) (S : Family) :
      ∃ R : Family,R.val⊆S.val /\ ∃ m, ∀ x ∈ R.val,out x b <= m := by
    have h := bad S.val S.property b
    unfold Unavoidable at h
    push Not at h
    obtain ⟨m,hm⟩ := h
    let R := {x | x ∈ S.val /\ out x b <= m}
    have hr : LargeClosed size R := by
      constructor
      · intro n
        obtain ⟨x,hx,hn,ho⟩ := hm n
        exact ⟨x,⟨hx,ho⟩,hn⟩
      · intro x y hx hy
        exact ⟨S.property.2 hx.1 hy,(restrict hy b).trans hx.2⟩
    exact ⟨⟨R,hr⟩,fun _ hx => hx.1,m,fun _ hx => hx.2⟩
  let first : Family := ⟨Set.univ,fun n => by
    obtain ⟨x,hx⟩ := large n
    exact ⟨x,Set.mem_univ _,hx⟩,fun _ _ _ _ => Set.mem_univ _⟩
  let S : ℕ -> Family := Nat.rec first (fun b s => (step b s).choose)
  have down (n : ℕ) : (S (n+1)).val⊆(S n).val := (step n (S n)).choose_spec.1
  have nested : Antitone (fun n => (S n).val) := antitone_nat_of_succ_le down
  choose x hx hsize using fun n => (S n).property.1 n
  let D := {y | ∃ n,y <= x n}
  have hd : LargeClosed size D := by
    refine ⟨fun n => ⟨x n,⟨n,le_rfl⟩,hsize n⟩,?_⟩
    rintro y z ⟨n,hn⟩ hzy
    exact ⟨n,hzy.trans hn⟩
  obtain ⟨b,hb⟩ := supply D hd
  obtain ⟨m,hm⟩ : ∃ m, ∀ y ∈ (S (b+1)).val,out y b <= m := (step b (S b)).choose_spec.2
  let M := (Finset.range (b+1)).sup (fun n => out (x n) b)
  obtain ⟨y,⟨n,hn⟩,hy⟩ := hb (max m M)
  apply hy.not_ge
  apply (restrict hn b).trans
  by_cases he : n < b+1
  · exact le_max_of_le_right (Finset.le_sup (f := fun j => out (x j) b)
      (Finset.mem_range.mpr he))
  · exact le_max_of_le_left (hm _ (nested (le_of_not_gt he) (hx n)))
end Selection
section Size
variable {V : Type} (G : SimpleGraph V)
def Paint (S : Set V) (n : ℕ) : Prop :=
  ∃ f : V -> ℕ,(∀ x ∈ S,f x < n) /\ ∀ x ∈ S, ∀ y ∈ S,G.Adj x y -> f x ≠ f y
theorem paint_iff (S : Set V) (n : ℕ) :
    Paint G S n ↔ (G.induce S).Colorable n := by
  classical
  constructor
  · rintro ⟨f,h,p⟩
    exact ⟨Coloring.mk (fun x => ⟨f x,h x x.property⟩) fun {x y} e eq =>
      p x x.property y y.property e (congrArg Fin.val eq)⟩
  · rintro ⟨c⟩
    refine ⟨fun x => if h : x ∈ S then (c ⟨x,h⟩).val else 0,?_,?_⟩
    · intro x hx; simp [hx]
    · intro x hx y hy e
      simp only [dif_pos hx,dif_pos hy]
      exact fun eq => c.valid (show (G.induce S).Adj ⟨x,hx⟩ ⟨y,hy⟩ from e) (Fin.ext eq)
theorem paintUnion {S U : Set V} {n m : ℕ} (p : Paint G S n) (q : Paint G U m) :
    Paint G (S∪U) (n+m) := by
  classical
  obtain ⟨f,hf,pf⟩ := p
  obtain ⟨g,hg,pg⟩ := q
  refine ⟨fun x => if x ∈ S then f x else n + g x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split
    · exact lt_of_lt_of_le (hf _ ‹_›) (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left (hg x (hx.resolve_left ‹_›)) n
  · intro x hx y hy e
    dsimp only
    split <;> split
    · exact pf x ‹_› y ‹_› e
    · exact ne_of_lt (lt_of_lt_of_le (hf x ‹_›) (Nat.le_add_right _ _))
    · exact ne_of_gt (lt_of_lt_of_le (hf y ‹_›) (Nat.le_add_right _ _))
    · exact fun he => pg x (hx.resolve_left ‹_›) y (hy.resolve_left ‹_›) e (Nat.add_left_cancel he)
variable [Finite V]
theorem paintExists (S : Set V) : ∃ n,Paint G S n := by
  classical
  let := Fintype.ofFinite S
  exact ⟨_,(paint_iff G S _).mpr (colorable_of_fintype _)⟩
noncomputable def χ (S : Set V) : ℕ := by
  classical
  exact Nat.find (paintExists G S)
theorem chi_le (S : Set V) (n : ℕ) : χ G S <= n ↔ Paint G S n := by
  classical
  constructor
  · intro h
    obtain ⟨f,hf,pf⟩ := Nat.find_spec (paintExists G S)
    exact ⟨f,fun x hx => lt_of_lt_of_le (hf x hx) h,pf⟩
  · exact Nat.find_min' (paintExists G S)
theorem chi_zero : χ G ∅ = 0 :=
  Nat.eq_zero_of_le_zero ((chi_le G _ _).mpr ⟨fun _ => 0,by simp,by simp⟩)
theorem chi_mono {S U : Set V} (h : S⊆U) : χ G S <= χ G U := by
  obtain ⟨f,hf,pf⟩ := (chi_le G U _).mp le_rfl
  exact (chi_le G _ _).mpr ⟨f,fun x hx => hf x (h hx),fun x hx y hy => pf x (h hx) y (h hy)⟩
theorem chi_union (S U : Set V) : χ G (S∪U) <= χ G S + χ G U :=
  (chi_le G _ _).mpr (paintUnion G ((chi_le G S _).mp le_rfl) ((chi_le G U _).mp le_rfl))
theorem chi_cover {A : Type} (D : Finset A) (S : A -> Set V) (b : ℕ)
    (h : ∀ a ∈ D, χ G (S a) <= b) :
    χ G {x | ∃ a ∈ D,x ∈ S a} <= D.card * b := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [chi_zero]
  | @insert a D ha ih =>
    rw [Finset.card_insert_of_notMem ha,Nat.succ_mul]
    refine le_trans (chi_mono G (U := {x | ∃ i ∈ D,x ∈ S i}∪S a) ?_)
      ((chi_union G _ _).trans (Nat.add_le_add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
        (h a (Finset.mem_insert_self _ _))))
    rintro x ⟨i,hi,hx⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Or.inr hx
    · exact Or.inl ⟨i,hi,hx⟩
end Size
section Star
variable {V A : Type} (G : SimpleGraph V) (L : V -> Finset A)
def Star (x : V) (d : ℕ) : Prop :=
  ∃ y : Fin d -> V,Function.Injective y ∧
    (∀ i,G.Adj x (y i) /\ Disjoint (L x) (L (y i))) ∧
    ∀ i j,i ≠ j -> ¬ G.Adj (y i) (y j) /\ Disjoint (L (y i)) (L (y j))
theorem greedy (x : V) (U : Set V) (adj : ∀ y ∈ U,G.Adj x y)
    (indep : ∀ y ∈ U, ∀ z ∈ U, ¬ G.Adj y z)
    (r : ℕ) (width : ∀ y,(L y).card <= r) (ne : ∀ y,(L y).Nonempty)
    (d : ℕ) (no : ¬ Star G L x d) :
    ∃ H : Finset A,H.card <= (d+1)*r /\ ∀ y ∈ U, ¬ Disjoint H (L y) := by
  classical
  have aux (n : ℕ) (D : Finset A) :
      (∃ H : Finset A,H.card <= D.card + n*r /\ ∀ y ∈ U, ¬ Disjoint H (L y)) ∨
      (∃ f : Fin n -> V,(∀ i,f i ∈ U /\ Disjoint D (L (f i))) ∧
        ∀ i j,i ≠ j -> Disjoint (L (f i)) (L (f j))) := by
    induction n generalizing D with
    | zero => exact Or.inr ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ n ih =>
      by_cases hit : ∀ y ∈ U, ¬ Disjoint D (L y)
      · exact Or.inl ⟨D,Nat.le_add_right _ _,hit⟩
      push Not at hit
      obtain ⟨y,hy,dy⟩ := hit
      rcases ih (D∪L y) with ⟨H,hH,hh⟩ | ⟨f,hf,pf⟩
      · left
        refine ⟨H,?_,hh⟩
        rw [Nat.succ_mul]
        have := Finset.card_union_le D (L y)
        have := width y
        omega
      · right
        simp only [Finset.disjoint_union_left] at hf
        refine ⟨Fin.cons y f,?_,?_⟩
        · intro i
          cases i using Fin.cases with
          | zero => exact ⟨hy,dy⟩
          | succ i => exact ⟨(hf i).1,(hf i).2.1⟩
        · intro i j hij
          cases i using Fin.cases <;> cases j using Fin.cases
          · exact (hij rfl).elim
          · exact (hf _).2.2
          · exact (hf _).2.2.symm
          · exact pf _ _ fun e => hij (congrArg Fin.succ e)
  rcases aux d (L x) with ⟨H,hH,hh⟩ | ⟨f,hf,pf⟩
  · exact ⟨H,by rw [Nat.succ_mul]; have := width x; omega,hh⟩
  · exfalso
    refine no ⟨f,?_,fun i => ⟨adj _ (hf i).1,(hf i).2⟩,
      fun i j ij => ⟨indep _ (hf i).1 _ (hf j).1,pf i j ij⟩⟩
    intro i j e
    by_contra h
    obtain ⟨a,ha⟩ := ne (f i)
    exact Finset.disjoint_left.mp (pf i j h) ha (e ▸ ha)
theorem hitting (r b d : ℕ) (width : ∀ y,(L y).card <= r)
    (ne : ∀ y,(L y).Nonempty) (localBound : ∀ x,Paint G {y | G.Adj x y} b)
    (no : ∀ x, ¬ Star G L x d) :
    ∃ H : V -> Finset A,(∀ x,(H x).card <= b*((d+1)*r)) ∧
      ∀ x y,G.Adj x y -> ¬ Disjoint (H x) (L y) := by
  classical
  suffices ∀ x, ∃ H : Finset A,H.card <= b*((d+1)*r) ∧
      ∀ y,G.Adj x y -> ¬ Disjoint H (L y) by
    choose H hs hh using this
    exact ⟨H,hs,hh⟩
  intro x
  obtain ⟨c,hc,pc⟩ := localBound x
  let U := fun i : ℕ => {y | G.Adj x y /\ c y = i}
  have h (i : ℕ) := greedy G L x (U i) (fun _ hy => hy.1)
    (fun y hy z hz e => pc y hy.1 z hz.1 e (hy.2.trans hz.2.symm)) r width ne d (no x)
  choose B hb hit using h
  refine ⟨(Finset.range b).biUnion B, ?_, ?_⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => hb i)).trans
      (by simp))
  · intro y hy e
    exact hit (c y) y ⟨hy,rfl⟩ (Disjoint.mono_left
      (Finset.subset_biUnion_of_mem B (Finset.mem_range.mpr (hc y hy))) e)
end Star
def ListBound {W : Type} (T : SimpleGraph W) : Prop :=
  ∀ r b : ℕ, ∃ c : ℕ, ∀ {V A : Type} [Finite V] (G : SimpleGraph V) (L : V -> Finset A),
    ¬ T ⊴ G -> (∀ x,(L x).card <= r) →
    (∀ a, χ G {x | a ∈ L x} <= b) →
    (∀ x y,G.Adj x y -> ¬ Disjoint (L x) (L y)) -> G.Colorable c
theorem restrictLists {W V A : Type} [Finite V] {T : SimpleGraph W}
    (lb : ListBound T) (G : SimpleGraph V) (free : ¬ T ⊴ G)
    (r b : ℕ) (U : Set V) (L : V -> Finset A)
    (width : ∀ x,(L x).card <= r)
    (traces : ∀ a, χ G {x | x ∈ U /\ a ∈ L x} <= b)
    (hit : ∀ x ∈ U, ∀ y ∈ U,G.Adj x y -> ¬ Disjoint (L x) (L y)) :
    χ G U <= (lb r b).choose := by
  classical
  rw [chi_le,paint_iff]
  apply (lb r b).choose_spec (G.induce U) (fun x => L x.val)
  · intro he
    exact free (he.trans ⟨⟨Function.Embedding.subtype _,Iff.rfl⟩⟩)
  · exact fun x => width x
  · intro a
    obtain ⟨f,hf,pf⟩ := (chi_le G _ _).mp (traces a)
    exact (chi_le _ _ _).mpr ⟨fun x => f x,fun x hx => hf x ⟨x.property,hx⟩,
      fun x hx y hy => pf x ⟨x.property,hx⟩ y ⟨y.property,hy⟩⟩
  · exact fun x y => hit x x.property y y.property
theorem afterErasure {W V A : Type} [Finite V] {T : SimpleGraph W}
    (lb : ListBound T) (G : SimpleGraph V) (free : ¬ T ⊴ G)
    (r b s t : ℕ) (L H : V -> Finset A)
    (width : ∀ x,(L x).card <= r) (short : ∀ x,(H x).card <= s)
    (traces : ∀ a, χ G {x | a ∈ L x} <= b)
    (hits : ∀ x y,G.Adj x y -> ¬ Disjoint (H x) (L y))
    (U : Set V) (D : Finset A) (common : ∀ x ∈ U,D⊆H x)
    (remTraces : ∀ a ∉ D, χ G {x | x ∈ U /\ a ∈ H x} <= t) :
    χ G U <= (lb (s+r) (t+b)).choose + s*b := by
  classical
  by_cases empty : U = ∅
  · simp [empty,chi_zero]
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr empty
  let B := {y | ∃ a ∈ D,a ∈ L y}
  have small : χ G B <= s*b := (chi_cover G D (fun a => {y | a ∈ L y}) b
    (fun a _ => traces a)).trans (Nat.mul_le_mul_right _ ((Finset.card_le_card
      (common x hx)).trans (short x)))
  refine (chi_mono G (show U⊆(U \ B)∪B from fun y hy =>
    or_iff_not_imp_right.mpr fun h => ⟨hy,h⟩)).trans ((chi_union G _ _).trans
      (Nat.add_le_add ?_ small))
  apply restrictLists lb G free (s+r) (t+b) (U \ B) (fun y => (H y \ D)∪L y)
  · intro y
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_le_card Finset.sdiff_subset).trans (short y)) (width y))
  · intro a
    let P := {y | y ∈ U /\ a ∈ H y \ D}
    have hp : χ G P <= t := by
      by_cases ha : a ∈ D
      · have ep : P = ∅ := by ext; simp [P,ha]
        simp [ep,chi_zero]
      · exact (chi_mono G (S := P) (U := {y | y ∈ U /\ a ∈ H y}) fun y hy => ⟨hy.1,(Finset.mem_sdiff.mp hy.2).1⟩).trans (remTraces a ha)
    refine (chi_mono G (U := P∪{y | a ∈ L y}) ?_).trans
      ((chi_union G _ _).trans (Nat.add_le_add hp (traces a)))
    rintro y ⟨hy,he⟩
    exact (Finset.mem_union.mp he).imp_left fun hm => ⟨hy.1,hm⟩
  · intro y _ z hz e
    obtain ⟨a,ha,hz'⟩ := Finset.not_disjoint_iff.mp (hits y z e)
    exact Finset.not_disjoint_iff.mpr ⟨a,Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨ha,fun h => hz.2 ⟨a,h,hz'⟩⟩),Finset.mem_union_right _ hz'⟩
theorem starFromLists {W : Type} {I : Type*} {T : SimpleGraph W} (lb : ListBound T)
    {V A : I -> Type} [∀ i,Finite (V i)] (G : ∀ i,SimpleGraph (V i))
    (L : ∀ i,V i -> Finset (A i)) (r b q d : ℕ)
    (free : ∀ i, ¬ T ⊴ G i)
    (width : ∀ i x,(L i x).card <= r) (ne : ∀ i x,(L i x).Nonempty)
    (traces : ∀ i a, χ (G i) {x | a ∈ L i x} <= b)
    (localBound : ∀ i x,Paint (G i) {y | (G i).Adj x y} q)
    (large : ∀ n, ∃ i,n < χ (G i) Set.univ) :
    ∃ i x,Star (G i) (L i) x d := by
  classical
  by_contra! no
  choose H short hits using fun i =>
    hitting (G i) (L i) r q d (width i) (ne i) (localBound i) (no i)
  let s := q*((d+1)*r)
  obtain ⟨t,ht⟩ := eraseCommon H (fun i => χ (G i)) (fun i => chi_zero _) s short large
  obtain ⟨i,U,D,hu,hd,hr⟩ := ht ((lb (s+r) (t+b)).choose + s*b)
  exact hu.not_ge (afterErasure lb (G i) (free i) r b s t (L i) (H i)
    (width i) (short i) (traces i) (hits i) U D hd hr)
structure Graph where
  V : Type
  fin : Finite V
  G : SimpleGraph V
instance (g : Graph) : Finite g.V := g.fin
def Graph.sub (g : Graph) (S : Set g.V) : Graph := ⟨S,inferInstance,g.G.induce S⟩
def Many (F : Graph -> Prop) := ∀ n, ∃ g,F g /\ n < χ g.G Set.univ
structure Normal {W : Type} (T : SimpleGraph W) (k : ℕ) (F : Graph -> Prop)
    (β : ℕ -> ℕ) : Prop where
  many : Many F
  hereditary : ∀ g,F g -> ∀ S,F (g.sub S)
  free : ∀ g,F g -> ¬ T ⊴ g.G
  clique : ∀ g,F g -> g.G.cliqueNum <= k
  sparse : ∀ g,F g -> ∀ (S : Set g.V) (t : ℕ),
    χ g.G {x | x ∉ S /\ 1 <= (S∩g.G.neighborSet x).ncard ∧
      (S∩g.G.neighborSet x).ncard <= t} <= β t
theorem localFromM {W : Type} {T : SimpleGraph W} {k F β} (a : Normal T k F β)
    (g : Graph) (hg : F g) (x : g.V) : Paint g.G {y | g.G.Adj x y} (β 1) := by
  apply (chi_le _ _ _).mp
  refine le_trans (chi_mono _ ?_) (a.sparse g hg {x} 1)
  intro y hy
  have h : g.G.Adj x y := hy
  have e : ({x} : Set g.V)∩g.G.neighborSet y = {x} :=
    Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr h.symm)
  exact ⟨h.ne.symm,by simp [e],by simp [e]⟩
def Private {V A : Type} (G : SimpleGraph V) (L : V -> Finset A) (d h : ℕ) : Prop :=
  ∃ f : Full d h ↪g G, ∀ x : Addr d h,x.val.length = h →
    ∀ y,x ≠ y -> Disjoint (L (f x)) (L (f y))
def Vertex (F : Graph -> Prop) (h : ℕ) : Prop :=
  ∀ d : ℕ,2 <= d -> ∀ r b : ℕ, ∃ n : ℕ, ∀ g,F g -> n < χ g.G Set.univ →
    ∀ {A : Type} (L : g.V -> Finset A),(∀ x,(L x).card <= r) →
      (∀ a, χ g.G {x | a ∈ L x} <= b) -> Private g.G L d h
theorem addressZero {d : ℕ} (x : Addr d 0) : x.val = [] :=
  List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero x.property)
theorem point {V : Type} (G : SimpleGraph V) (v : V) (d : ℕ) :
    ∃ f : Full d 0 ↪g G, ∀ x,f x = v := by
  have all (x y : Addr d 0) : x = y :=
    Subtype.ext ((addressZero x).trans (addressZero y).symm)
  refine ⟨⟨⟨fun _ => v,fun {x y} _ => all x y⟩,?_⟩,fun _ => rfl⟩
  intro x y
  rw [all x y]
  exact iff_of_false (G.loopless.irrefl _) ((Full d 0).loopless.irrefl _)
theorem vertexZero (F : Graph -> Prop) : Vertex F 0 := by
  intro d _ r b
  refine ⟨0,?_⟩
  intro g _ h A L _ _
  have hv : Nonempty g.V := by
    by_contra! he
    have e : (Set.univ : Set g.V) = ∅ := Set.eq_empty_of_forall_notMem (fun x => isEmptyElim x)
    simp [e,chi_zero] at h
  obtain ⟨v⟩ := hv
  obtain ⟨f,_⟩ := point g.G v d
  exact ⟨f,fun x _ y he => (he (Subtype.ext ((addressZero x).trans (addressZero y).symm))).elim⟩
def root (d : ℕ) : Addr d 1 := ⟨[],by simp⟩
def tip {d : ℕ} (i : Fin d) : Addr d 1 := ⟨[i],by simp⟩
theorem heightOneCases {d : ℕ} (x : Addr d 1) : x = root d \/ ∃ i,x = tip i := by
  rcases x with ⟨_ | ⟨i,_ | ⟨j,l⟩⟩,h⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩
  · simp at h
theorem starPrivate {V A : Type} {G : SimpleGraph V} {L : V -> Finset A}
    {d : ℕ} {x : V} (h : Star G L x d) : Private G L d 1 := by
  obtain ⟨y,inj,cen,pair⟩ := h
  let f : Addr d 1 -> V := fun a => a.val.head?.elim x y
  have yn (i j : Fin d) : ¬ G.Adj (y i) (y j) := by
    by_cases e : i = j
    · subst j; simp
    · exact (pair i j e).1
  have fi : Function.Injective f := by
    intro a b e
    rcases heightOneCases a with rfl | ⟨i,rfl⟩ <;> rcases heightOneCases b with rfl | ⟨j,rfl⟩
    · rfl
    · exact ((cen j).1.ne e).elim
    · exact ((cen i).1.ne e.symm).elim
    · exact congrArg tip (inj e)
  have fa : ∀ {a b},G.Adj (f a) (f b) ↔ (Full d 1).Adj a b := by
    intro a b
    rcases heightOneCases a with rfl | ⟨i,rfl⟩ <;> rcases heightOneCases b with rfl | ⟨j,rfl⟩
    · simp
    · exact iff_of_true (cen j).1 (Or.inr ⟨j,rfl⟩)
    · exact iff_of_true (cen i).1.symm (Or.inl ⟨i,rfl⟩)
    · exact iff_of_false (yn i j) (by simp [Full,tip])
  refine ⟨⟨⟨f,fi⟩,fa⟩,?_⟩
  intro a ha b ne
  change Disjoint (L (f a)) (L (f b))
  rcases heightOneCases a with rfl | ⟨i,rfl⟩
  · simp [root] at ha
  rcases heightOneCases b with rfl | ⟨j,rfl⟩
  · exact (cen i).2.symm
  · exact (pair i j (fun e => ne (congrArg tip e))).2
section Names
variable {V A : Type} [Finite V] (G : SimpleGraph V) (L : V -> Finset A)
noncomputable def named (x : V) : Finset (A ⊕ V) := by
  classical
  exact insert (.inr x) ((L x).map (Function.Embedding.inl))
omit [Finite V] in
theorem namedWidth {r : ℕ} (w : ∀ x,(L x).card <= r) (x : V) :
    (named L x).card <= r+1 := by
  classical
  unfold named
  exact (Finset.card_insert_le _ _).trans (by simpa using w x)
theorem nameTrace (x : V) : χ G {y | y = x} <= 1 := by
  refine (chi_le _ _ _).mpr ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
  intro y hy z hz e
  exact (e.ne ((show y = x from hy).trans (show z = x from hz).symm)).elim
omit [Finite V] in
theorem inlValue (a : A) : (Function.Embedding.inl : A ↪ A ⊕ V) a = Sum.inl a := rfl
omit [Finite V] in
theorem inrValue (v : V) : (Function.Embedding.inr : V ↪ A ⊕ V) v = Sum.inr v := rfl
theorem namedTrace {b : ℕ} (h : ∀ a, χ G {x | a ∈ L x} <= b) (a : A ⊕ V) :
    χ G {x | a ∈ named L x} <= b+1 := by
  classical
  cases a with
  | inl a =>
    simpa [named,inlValue] using (h a).trans (Nat.le_succ b)
  | inr v =>
    simpa [named,inlValue,eq_comm] using
      (nameTrace G v).trans (Nat.le_add_left 1 b)
omit [Finite V] in
theorem forgetNames {d h : ℕ} (p : Private G (named L) d h) : Private G L d h := by
  classical
  obtain ⟨f,hf⟩ := p
  refine ⟨f,fun x hx y ne => Finset.disjoint_left.mpr ?_⟩
  intro a ha hb
  have hm : Sum.inl a ∈ named L (f x) := by simp [named,ha]
  exact Finset.disjoint_left.mp (hf x hx y ne) hm (by simp [named,hb])
end Names
theorem vertexOne {W : Type} {T : SimpleGraph W} {k F β} (a : Normal T k F β)
    (lb : ListBound T) : Vertex F 1 := by
  classical
  intro d _ r b
  by_contra! h
  choose g hg hn A L hw ht hp using h
  obtain ⟨i,x,p⟩ := starFromLists lb (fun i => (g i).G) (fun i => named (L i))
    (r+1) (b+1) (β 1) d (fun i => a.free _ (hg i)) (fun i => namedWidth _ (hw i))
    (fun i x => ⟨Sum.inr x,by simp [named]⟩)
    (fun i => namedTrace _ _ (ht i)) (fun i => localFromM a _ (hg i))
    (fun n => ⟨n,hn n⟩)
  exact hp i (forgetNames _ _ (starPrivate p))
structure Blocks (g : Graph) (r : ℕ) where
  X : Set g.V
  B : Type
  fin : Finite B
  pos : B × Fin r ↪ g.V
  outside : ∀ p,pos p ∉ X
  independent : ∀ i a b, ¬ g.G.Adj (pos (a,i)) (pos (b,i))
  ρ : Set B -> ℕ
  mono : Monotone ρ
  subadd : ∀ U W, ρ (U∪W) <= ρ U + ρ W
  card : ∀ U, ρ U <= U.ncard
namespace Blocks
variable {g : Graph} {r : ℕ} (p : Blocks g r)
def support (x : g.V) : Set p.B := {b | ∃ i,g.G.Adj x (p.pos (b,i))}
def rows (U : Set p.B) : Set g.V := {x | x ∈ p.X /\ ∃ b ∈ U,b ∈ p.support x}
def rowsAt (U : Set p.B) (i : Fin r) : Set g.V :=
  {x | x ∈ p.X /\ ∃ b ∈ U,g.G.Adj x (p.pos (b,i))}
def Regular (σ : ℕ) (w : ℕ -> ℕ) : Prop :=
  (∀ x ∈ p.X, χ g.G (p.rows (p.support x)) <= σ) ∧
  (∀ U i, χ g.G (p.rows U \ p.rowsAt U i) <= σ) ∧
  ∀ t U,t < p.ρ U -> ∃ D⊆U,Set.ncard D <= w t /\ t < p.ρ D
def kept (S : Set g.V) (x : g.V) : Set p.B :=
  {b | b ∈ p.support x /\ ∀ y ∈ S,y ≠ x -> b ∉ p.support y}
def Result (d h K : ℕ) : Prop :=
  ∃ (i : Fin r) (f : Full d h ↪g g.G),
    (∀ u,f u ∈ p.X \/ ∃ b,f u = p.pos (b,i)) ∧
    ∀ u : Addr d h,u.val.length = h →
      f u ∈ p.X /\ K < p.ρ (p.kept (Set.range f∩p.X) (f u))
end Blocks
def Cover (F : Graph -> Prop) (h : ℕ) : Prop :=
  ∀ d : ℕ,2 <= d -> ∀ r : ℕ,0 < r -> ∀ (σ K : ℕ) (w : ℕ -> ℕ),
    ∃ n : ℕ, ∀ g,F g -> ∀ p : Blocks g r,p.Regular σ w →
      n < χ g.G p.X -> (∀ x ∈ p.X,n < p.ρ (p.support x)) -> p.Result d h K
theorem coverZero (F : Graph -> Prop) : Cover F 0 := by
  intro d _ r hr σ K w
  refine ⟨K,?_⟩
  intro g _ p _ hx hρ
  have hne : p.X.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro e; rw [e,chi_zero] at hx; omega)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨f,hf⟩ := point g.G x d
  refine ⟨⟨0,hr⟩,f,fun u => Or.inl (by rw [hf]; exact hx),?_⟩
  intro u _
  rw [hf]
  refine ⟨hx,lt_of_lt_of_le (hρ x hx) (p.mono ?_)⟩
  intro b hb
  refine ⟨hb,?_⟩
  rintro y ⟨⟨z,rfl⟩,_⟩ ne
  exact (ne (hf z)).elim
theorem chi_univ {V : Type} [Finite V] (G : SimpleGraph V) (n : ℕ) :
    χ G Set.univ <= n ↔ G.Colorable n := by
  rw [chi_le]
  constructor
  · rintro ⟨f,hf,pf⟩
    exact ⟨Coloring.mk (fun x => ⟨f x,hf x trivial⟩) fun {x y} e he =>
      pf x trivial y trivial e (congrArg Fin.val he)⟩
  · rintro ⟨c⟩
    exact ⟨fun x => (c x).val,fun x _ => (c x).isLt,fun x _ y _ e he => c.valid e (Fin.ext he)⟩
theorem finish {W : Type} [Finite W] {T : SimpleGraph W} (ht : T.IsTree)
    {k F β} (a : Normal T k F β) (all : ∀ h,Vertex F h) : False := by
  classical
  let := Fintype.ofFinite W
  let d := Fintype.card W + 2
  let f : W ↪ Fin d := (Fintype.equivFin W).toEmbedding.trans
    (Fin.castLEEmb (by unfold d; omega))
  obtain ⟨n,hn⟩ := all (Fintype.card W) d (by unfold d; omega) 1 1
  obtain ⟨g,hg,he⟩ := a.many n
  obtain ⟨e,_⟩ := hn g hg he (fun x => {x} : g.V -> Finset g.V) (by simp)
    (fun x => by simpa [eq_comm] using nameTrace g.G x)
  exact a.free g hg ((universal ht f).trans ⟨e⟩)
structure Steps (F : Graph -> Prop) : Prop where
  vertex : ∀ h,Cover F (h+1) -> Vertex F (h+2)
  first : Vertex F 1 -> Cover F 0 -> Cover F 1
  cover : ∀ h,Vertex F (h+2) -> Vertex F h -> Cover F (h+1) -> Cover F h -> Cover F (h+2)
theorem chi_sub (g : Graph) (S : Set g.V) :
    χ (g.sub S).G Set.univ = χ g.G S := by
  apply Nat.le_antisymm
  · apply (chi_univ _ _).mpr
    exact (paint_iff _ _ _).mp ((chi_le _ _ _).mp le_rfl)
  · apply (chi_le _ _ _).mpr
    exact (paint_iff _ _ _).mpr ((chi_univ _ _).mp le_rfl)
theorem chi_trace_sub (g : Graph) (S U : Set g.V) :
    χ (g.sub S).G {x : S | x.val ∈ U} <= χ g.G (S∩U) := by
  obtain ⟨f,hf,pf⟩ := (chi_le g.G (S∩U) _).mp le_rfl
  exact (chi_le _ _ _).mpr ⟨fun x : S => f x,fun (x : S) hx => hf x ⟨x.property,hx⟩,
    fun (x : S) hx (y : S) hy => pf x ⟨x.property,hx⟩ y ⟨y.property,hy⟩⟩
theorem crossTree {I : Type*} {A : I -> Type} {F : Graph -> Prop} {d h : ℕ}
    (her : ∀ g,F g -> ∀ S,F (g.sub S)) (v : Vertex F h) (hd : 2 <= d)
    (g : I -> Graph) (hg : ∀ i,F (g i)) (U : ∀ i,Set (g i).V)
    (L R : ∀ i,(g i).V -> Finset (A i)) (r t e : ℕ)
    (wl : ∀ i x,(L i x).card <= r) (wr : ∀ i x,(R i x).card <= t)
    (tr : ∀ i a, χ (g i).G {x | x ∈ U i /\ a ∈ R i x} <= e)
    (large : ∀ n, ∃ i,n < χ (g i).G (U i)) :
    ∃ i, ∃ f : Full d h ↪g (g i).G,(∀ u,f u ∈ U i) ∧
      ∀ u : Addr d h,u.val.length = h -> ∀ z,u ≠ z -> Disjoint (L i (f u)) (R i (f z)) := by
  classical
  obtain ⟨b,hb⟩ := eraseCommon L (fun i S => χ (g i).G (S∩U i))
    (fun i => by simp [chi_zero]) r wl (by simpa using large)
  obtain ⟨n,hn⟩ := v d hd (r+t) (b+e)
  obtain ⟨i,Y,D,hy,com,rem⟩ := hb (n+r*e)
  have ny : Y.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    rintro rfl; simp [chi_zero] at hy)
  obtain ⟨x,hx⟩ := ny
  let B := {y | ∃ a ∈ D,y ∈ U i /\ a ∈ R i y}
  have small : χ (g i).G B <= r*e := (chi_cover _ D
    (fun a => {y | y ∈ U i /\ a ∈ R i y}) e (fun a _ => tr i a)).trans
      (Nat.mul_le_mul_right _ ((Finset.card_le_card (com x hx)).trans (wl i x)))
  let S := (Y∩U i) \ B
  have big : n < χ (g i).G S := by
    have sub : Y∩U i⊆S∪B := fun y hy => or_iff_not_imp_right.mpr fun h => ⟨hy,h⟩
    have := (chi_mono _ sub).trans (chi_union (g i).G S B)
    omega
  let J := fun y => (L i y \ D)∪R i y
  have wj (y : S) : (J y).card <= r+t :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_le_card Finset.sdiff_subset).trans (wl i y)) (wr i y))
  have tj (a : A i) : χ ((g i).sub S).G {y : S | a ∈ J y} <= b+e := by
    apply (chi_trace_sub (g i) S {y | a ∈ J y}).trans
    let P := {y | y ∈ Y /\ a ∈ L i y \ D}∩U i
    have hp : χ (g i).G P <= b := by
      by_cases ha : a ∈ D
      · simp [P,ha,chi_zero]
      · apply le_trans _ (rem a ha)
        exact chi_mono _ fun y h => ⟨⟨h.1.1,(Finset.mem_sdiff.mp h.1.2).1⟩,h.2⟩
    refine le_trans (chi_mono _ (U := P∪{y | y ∈ U i /\ a ∈ R i y}) ?_)
      ((chi_union _ _ _).trans (Nat.add_le_add hp (tr i a)))
    rintro y ⟨hs,hj⟩
    exact (Finset.mem_union.mp hj).imp (fun ha => ⟨⟨hs.1.1,ha⟩,hs.1.2⟩) (fun ha => ⟨hs.1.2,ha⟩)
  obtain ⟨f,hf⟩ := hn _ (her _ (hg i) S) (by rw [chi_sub]; exact big)
    (fun y : S => J y) wj tj
  let inc : ((g i).sub S).G ↪g (g i).G := ⟨Function.Embedding.subtype _,Iff.rfl⟩
  refine ⟨i,inc.comp f,fun u => (f u).property.1.2,?_⟩
  intro u hu z ne
  apply Finset.disjoint_left.mpr
  intro a ha hz
  have nad : a ∉ D := fun ad => (f z).property.2 ⟨a,ad,(f z).property.1.2,hz⟩
  exact Finset.disjoint_left.mp (hf u hu z ne)
    (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,nad⟩)) (Finset.mem_union_right _ hz)
instance addrFinite (d h : ℕ) : Finite (Addr d h) := (List.finite_length_le (Fin d) h).to_subtype
namespace Blocks
variable {g : Graph} {r : ℕ} (p : Blocks g r)
theorem rhoCover {A : Type} (D : Finset A) (S : A -> Set p.B) (b : ℕ)
    (h : ∀ a ∈ D,p.ρ (S a) <= b) :
    p.ρ {x | ∃ a ∈ D,x ∈ S a} <= D.card * b := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    have := p.card ∅
    simpa using this
  | @insert a D ha ih =>
    rw [Finset.card_insert_of_notMem ha,Nat.succ_mul]
    refine le_trans (p.mono (show _⊆{x | ∃ i ∈ D,x ∈ S i}∪S a from ?_))
      ((p.subadd _ _).trans (Nat.add_le_add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
        (h a (Finset.mem_insert_self _ _))))
    rintro x ⟨i,hi,hx⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Or.inr hx
    · exact Or.inl ⟨i,hi,hx⟩
def small (W : Set p.B) (U : Set g.V) (e : ℕ) : Prop :=
  χ g.G {x | x ∈ U /\ e < p.ρ (W∩p.support x)} <= e
theorem small_mono {W W' : Set p.B} {U U' : Set g.V} {e e' : ℕ}
    (hs : p.small W U e) (hw : W'⊆W) (hu : U'⊆U) (he : e <= e') :
    p.small W' U' e' := by
  unfold small at *
  exact le_trans (chi_mono g.G (S := {x | x ∈ U' /\ e' < p.ρ (W'∩p.support x)}) (U := {x | x ∈ U /\ e < p.ρ (W∩p.support x)}) fun x hx =>
    ⟨hu hx.1,lt_of_le_of_lt he (lt_of_lt_of_le hx.2 (p.mono (Set.inter_subset_inter hw (Set.Subset.refl _))))⟩)
    (hs.trans he)
theorem small_add {W W' : Set p.B} {U : Set g.V} {a b : ℕ}
    (h : p.small W U a) (h' : p.small W' U b) : p.small (W∪W') U (a+b) := by
  let S := {x | x ∈ U /\ a < p.ρ (W∩p.support x)}
  let S' := {x | x ∈ U /\ b < p.ρ (W'∩p.support x)}
  unfold small
  refine (chi_mono _ (U := S∪S') ?_).trans ((chi_union _ _ _).trans (Nat.add_le_add h h'))
  rintro x ⟨hx,hx'⟩
  rw [Set.union_inter_distrib_right] at hx'
  by_cases ht : a < p.ρ (W∩p.support x)
  · exact Or.inl ⟨hx,ht⟩
  · exact Or.inr ⟨hx,by have := p.subadd (W∩p.support x) (W'∩p.support x); omega⟩
theorem small_add_rows {W : Set p.B} {U U' : Set g.V} {a b : ℕ}
    (h : p.small W U a) (h' : p.small W U' b) : p.small W (U∪U') (a+b) := by
  let S := {x | x ∈ U /\ a < p.ρ (W∩p.support x)}
  let S' := {x | x ∈ U' /\ b < p.ρ (W∩p.support x)}
  unfold small
  refine (chi_mono _ (U := S∪S') ?_).trans ((chi_union _ _ _).trans (Nat.add_le_add h h'))
  rintro x ⟨hx|hx,he⟩
  · exact Or.inl ⟨hx,by omega⟩
  · exact Or.inr ⟨hx,by omega⟩
theorem privacy {d h K c : ℕ} (hr : 0 < r) (f : Full d h ↪g g.G)
    (rowsOnly : ∀ u,f u ∈ p.X) (D : g.V -> Set p.B)
    (sub : ∀ u,D (f u)⊆p.support (f u))
    (big : ∀ u,K + Nat.card (Addr d h)*c < p.ρ (D (f u)))
    (bound : ∀ u : Addr d h,u.val.length = h -> ∀ z,u ≠ z →
      p.ρ (D (f u)∩p.support (f z)) <= c) : p.Result d h K := by
  classical
  let := Fintype.ofFinite (Addr d h)
  refine ⟨⟨0,hr⟩,f,fun u => Or.inl (rowsOnly u),?_⟩
  intro u hu
  refine ⟨rowsOnly u,?_⟩
  let S := Set.range f∩p.X
  let J := Finset.univ.erase u
  let A := fun z => D (f u)∩p.support (f z)
  let E := {b | ∃ z ∈ J,b ∈ A z}
  have he : p.ρ E <= Nat.card (Addr d h)*c := by
    apply (p.rhoCover J A c (fun z hz => bound u hu z (Finset.ne_of_mem_erase hz).symm)).trans
    rw [Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_right c (Finset.card_le_univ J)
  have inc : D (f u)⊆p.kept S (f u)∪E := by
    intro b hb
    apply or_iff_not_imp_right.mpr
    intro hn
    refine ⟨sub u hb,?_⟩
    rintro y ⟨⟨z,rfl⟩,_⟩ ne hy
    exact hn ⟨z,Finset.mem_erase.mpr ⟨fun e => ne (congrArg f e),Finset.mem_univ _⟩,hb,hy⟩
  exact lt_of_not_ge fun hn =>
    (big u).not_ge ((p.mono inc).trans ((p.subadd _ _).trans (Nat.add_le_add hn he)))
end Blocks
structure Description (F : Graph -> Prop) (r s t e E : ℕ) where
  g : Graph
  member : F g
  p : Blocks g r
  U : Set g.V
  sub : U⊆p.X
  W : Set p.B
  A : Type
  I : p.B -> Finset A
  R : g.V -> Finset A
  wi : ∀ b,(I b).card <= s
  wr : ∀ x,(R x).card <= t
  traces : ∀ a,p.small {b | b ∈ W /\ a ∈ I b} U e ∨
    χ g.G {x | x ∈ U /\ a ∈ R x} <= e
  error : ∀ y ∈ U,p.ρ {b | b ∈ W∩p.support y /\ Disjoint (I b) (R y)} <= E
namespace Description
variable {F : Graph -> Prop} {r s t e E : ℕ} (j : Description F r s t e E)
def trace (a : j.A) := {b | b ∈ j.W /\ a ∈ j.I b}
def retain (x : j.g.V) (a : j.A) :=
  j.p.small (j.trace a) j.U e -> e < j.p.ρ (j.trace a∩j.p.support x)
noncomputable def right (x : j.g.V) : Finset j.A := by
  classical
  exact (j.R x).filter (j.retain x)
noncomputable def left (D : j.g.V -> Finset j.p.B) (x : j.g.V) : Finset j.A := by
  classical
  exact ((D x).biUnion j.I).filter (j.retain x)
theorem rightWidth (x : j.g.V) : (j.right x).card <= t := by
  classical
  exact (Finset.card_filter_le _ _).trans (j.wr x)
theorem leftWidth (D : j.g.V -> Finset j.p.B) {m : ℕ} (w : ∀ x,(D x).card <= m)
    (x : j.g.V) : (j.left D x).card <= m*s := by
  classical
  exact (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_card_nsmul _ _ _ (fun b _ => j.wi b)).trans
      (by simpa using Nat.mul_le_mul_right s (w x))))
theorem rightTrace {Y : Set j.g.V} (hy : Y⊆j.U) (a : j.A) :
    χ j.g.G {x | x ∈ Y /\ a ∈ j.right x} <= e := by
  classical
  rcases j.traces a with h | h
  · unfold Blocks.small at h
    apply le_trans _ h
    apply chi_mono
    rintro x ⟨hx,ha⟩
    exact ⟨hy hx,(Finset.mem_filter.mp ha).2 h⟩
  · apply le_trans _ h
    apply chi_mono
    rintro x ⟨hx,ha⟩
    exact ⟨hy hx,(Finset.mem_filter.mp ha).1⟩
theorem overlap (D : j.g.V -> Finset j.p.B) {x y : j.g.V} (hy : y ∈ j.U)
    (sub : ↑(D x)⊆j.W∩j.p.support x)
    (dis : Disjoint (j.left D x) (j.right y)) :
    j.p.ρ ((D x : Set j.p.B)∩j.p.support y) <= E + t*e := by
  classical
  let B := {b | b ∈ j.W∩j.p.support y /\ Disjoint (j.I b) (j.R y)}
  let A := fun a => {b | b ∈ D x /\ b ∈ j.p.support y /\ a ∈ j.I b}
  have low : ∀ a ∈ j.R y,j.p.ρ (A a) <= e := by
    intro a ha
    by_contra! h
    have ht (z : j.g.V) (hz : A a⊆j.trace a∩j.p.support z) : j.retain z a :=
      fun _ => lt_of_lt_of_le h (j.p.mono hz)
    have tx : j.retain x a := ht x fun b hb =>
      ⟨⟨(sub hb.1).1,hb.2.2⟩,(sub hb.1).2⟩
    have ty : j.retain y a := ht y fun b hb =>
      ⟨⟨(sub hb.1).1,hb.2.2⟩,hb.2.1⟩
    have ne : (A a).Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro he
      have hc := j.p.card (A a)
      rw [he,Set.ncard_empty] at hc
      rw [he] at h
      omega)
    obtain ⟨b,hb⟩ := ne
    have al : a ∈ j.left D x := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨b,hb.1,hb.2.2⟩,tx⟩
    exact Finset.disjoint_left.mp dis al (Finset.mem_filter.mpr ⟨ha,ty⟩)
  let C := {b | ∃ a ∈ j.R y,b ∈ A a}
  have inc : (D x : Set j.p.B)∩j.p.support y⊆B∪C := by
    rintro b ⟨hb,hby⟩
    by_cases h : Disjoint (j.I b) (j.R y)
    · exact Or.inl ⟨⟨(sub hb).1,hby⟩,h⟩
    obtain ⟨a,hb',ha⟩ := Finset.not_disjoint_iff.mp h
    exact Or.inr ⟨a,ha,hb,hby,hb'⟩
  exact (j.p.mono inc).trans ((j.p.subadd B C).trans (Nat.add_le_add (j.error y hy)
    ((j.p.rhoCover _ _ _ low).trans (Nat.mul_le_mul_right _ (j.wr y)))))
end Description
theorem lemma8 {F : Graph -> Prop} {d h : ℕ}
    (her : ∀ g,F g -> ∀ S,F (g.sub S)) (v : Vertex F h) (hd : 2 <= d)
    (r s t e E σ K : ℕ) (hr : 0 < r) (w : ℕ -> ℕ) :
    ∃ n, ∀ j : Description F r s t e E,j.p.Regular σ w →
      ¬ j.p.Result d h K -> j.p.small j.W j.U n := by
  classical
  let m := K + Nat.card (Addr d h) * (E + t*e)
  by_contra! bad
  choose j reg fail big using fun n => bad (n+m)
  let Y := fun n => {x | x ∈ (j n).U /\ n+m < (j n).p.ρ ((j n).W∩(j n).p.support x)}
  have large (n : ℕ) : n < χ (j n).g.G (Y n) :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_not_ge (big n))
  have sub (n : ℕ) : Y n⊆(j n).U := fun _ h => h.1
  have wit (n : ℕ) (x : (j n).g.V) :
      ∃ D : Finset (j n).p.B,D.card <= w m ∧
        (x ∈ Y n -> ↑D⊆(j n).W∩(j n).p.support x /\ m < (j n).p.ρ D) := by
    by_cases hx : x ∈ Y n
    · let : Finite (j n).p.B := (j n).p.fin
      obtain ⟨S,hS,hs,hm⟩ := (reg n).2.2 m _ (lt_of_le_of_lt (Nat.le_add_left m n) hx.2)
      have fin := Set.toFinite S
      refine ⟨fin.toFinset,?_,fun _ => ?_⟩
      · simpa [Set.ncard_eq_toFinset_card S fin] using hs
      · rw [Set.Finite.coe_toFinset]
        exact ⟨hS,hm⟩
    exact ⟨∅,by simp,fun hy => (hx hy).elim⟩
  choose D dw dh using wit
  obtain ⟨n,f,fy,fd⟩ := crossTree her v hd (fun n => (j n).g) (fun n => (j n).member) Y
    (fun n => (j n).left (D n)) (fun n => (j n).right) (w m*s) t e
    (fun n => (j n).leftWidth _ (dw n)) (fun n => (j n).rightWidth)
    (fun n => (j n).rightTrace (sub n)) (fun n => ⟨n,large n⟩)
  apply fail n
  exact (j n).p.privacy (c := E+t*e) hr f (fun u => (j n).sub (sub n (fy u)))
    (fun x => ↑(D n x)) (fun u _ hb => ((dh n _ (fy u)).1 hb).2)
    (fun u => (dh n _ (fy u)).2)
    (fun u hu z ne => (j n).overlap (D n) (sub n (fy z)) (dh n _ (fy u)).1 (fd u hu z ne))
namespace Blocks
variable {g : Graph} {r : ℕ} (p : Blocks g r)
theorem small_exists (W : Set p.B) (U : Set g.V) : ∃ n,p.small W U n :=
  ⟨χ g.G U,chi_mono _ fun _ h => h.1⟩
noncomputable def κ (W : Set p.B) (U : Set g.V) : ℕ := by
  classical
  exact Nat.find (p.small_exists W U)
theorem kappa_le (W : Set p.B) (U : Set g.V) (n : ℕ) :
    p.κ W U <= n ↔ p.small W U n := by
  classical
  exact ⟨fun h => p.small_mono (Nat.find_spec (p.small_exists W U))
    (Set.Subset.refl _) (Set.Subset.refl _) h,Nat.find_min' (p.small_exists W U)⟩
theorem kappa_mono {W W' : Set p.B} {U U' : Set g.V} (hw : W⊆W') (hu : U⊆U') :
    p.κ W U <= p.κ W' U' :=
  (p.kappa_le _ _ _).mpr (p.small_mono ((p.kappa_le W' U' _).mp le_rfl) hw hu le_rfl)
theorem kappa_subadd (W W' : Set p.B) (U : Set g.V) :
    p.κ (W∪W') U <= p.κ W U + p.κ W' U :=
  (p.kappa_le _ _ _).mpr (p.small_add ((p.kappa_le W U _).mp le_rfl)
    ((p.kappa_le W' U _).mp le_rfl))
theorem kappa_subadd_rows (W : Set p.B) (U U' : Set g.V) :
    p.κ W (U∪U') <= p.κ W U + p.κ W U' :=
  (p.kappa_le _ _ _).mpr (p.small_add_rows ((p.kappa_le W U _).mp le_rfl)
    ((p.kappa_le W U' _).mp le_rfl))
theorem kappa_rows (W : Set p.B) (U : Set g.V) :
    p.κ W U <= χ g.G {x | x ∈ U /\ ∃ b ∈ W,b ∈ p.support x} := by
  apply (p.kappa_le _ _ _).mpr
  apply chi_mono
  rintro x ⟨hx,hx'⟩
  refine ⟨hx,?_⟩
  have hs : (W∩p.support x).Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro h
    have hc := p.card (W∩p.support x)
    rw [h,Set.ncard_empty] at hc
    rw [h] at hx'
    omega)
  obtain ⟨b,hb,hb'⟩ := hs
  exact ⟨b,hb,hb'⟩
theorem kappa_large (W : Set p.B) (U : Set g.V) (n : ℕ) :
    n < p.κ W U ↔ ∃ Y⊆U,n < χ g.G Y /\ ∀ y ∈ Y,n < p.ρ (W∩p.support y) := by
  rw [← not_le,p.kappa_le]
  unfold small
  constructor
  · intro h
    exact ⟨{x | x ∈ U /\ n < p.ρ (W∩p.support x)},fun _ hx => hx.1,lt_of_not_ge h,fun _ hx => hx.2⟩
  · rintro ⟨Y,hy,hn,hρ⟩ h
    exact hn.not_ge ((chi_mono _ (S := Y) (U := {x | x ∈ U /\ n < p.ρ (W∩p.support x)})
      fun x hx => ⟨hy hx,hρ x hx⟩).trans h)
end Blocks
theorem avoidance {F : Graph -> Prop} {d h : ℕ}
    (her : ∀ g,F g -> ∀ S,F (g.sub S)) (v : Vertex F h) (hd : 2 <= d)
    (r s t e E σ K : ℕ) (hr : 0 < r) (w : ℕ -> ℕ) :
    ∃ n, ∀ g,F g -> ∀ p : Blocks g r,p.Regular σ w -> ¬ p.Result d h K →
    ∀ (W : Set p.B) (U : Set g.V),U⊆p.X →
    (∀ x ∈ U,n < p.ρ (W∩p.support x)) →
    ∀ {A : Type} (J : p.B -> Finset A),(∀ b,(J b).card <= s) →
    (∀ a,p.κ {b | b ∈ W /\ a ∈ J b} U <= e) →
    χ g.G {x | x ∈ U /\ ∃ D : Finset A,D.card <= t ∧
      p.ρ {b | b ∈ W∩p.support x /\ Disjoint (J b) D} <= E} <= n := by
  classical
  obtain ⟨n,hn⟩ := lemma8 her v hd r s t e E σ K hr w
  refine ⟨n,?_⟩
  intro g hg p reg fail W U sub big A J width trace
  let Y := {x | x ∈ U /\ ∃ D : Finset A,D.card <= t ∧
    p.ρ {b | b ∈ W∩p.support x /\ Disjoint (J b) D} <= E}
  have select (x : g.V) : ∃ D : Finset A,D.card <= t /\ (x ∈ Y →
      p.ρ {b | b ∈ W∩p.support x /\ Disjoint (J b) D} <= E) := by
    by_cases hx : x ∈ Y
    · obtain ⟨D,hd,he⟩ := hx.2
      exact ⟨D,hd,fun _ => he⟩
    · exact ⟨∅,by simp,fun h => (hx h).elim⟩
  choose R wr err using select
  let j : Description F r s t e E :=
    ⟨g,hg,p,Y,fun _ hx => sub hx.1,W,A,J,R,width,wr,
      fun a => Or.inl ((p.kappa_le _ _ _).mp
        ((p.kappa_mono (Set.Subset.refl _) (show Y⊆U from fun _ hx => hx.1)).trans
          (trace a))),err⟩
  have le := (p.kappa_le W Y n).mpr (hn j reg fail)
  exact le_of_not_gt fun h => le.not_gt ((p.kappa_large W Y n).mpr
    ⟨Y,Set.Subset.refl _,h,fun x hx => big x hx.1⟩)
theorem ramsey {V : Type} (G : SimpleGraph V) (S : Finset V) (k h : ℕ)
    (size : (k+h).choose k <= S.card) :
    (∃ A⊆S,G.IsNClique (k+1) A) ∨
    (∃ A⊆S,A.card = h+1 /\ G.IsIndepSet A) := by
  classical
  induction k generalizing h S with
  | zero =>
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by simpa using size : 0 < S.card)
    exact Or.inl ⟨{x},Finset.singleton_subset_iff.mpr hx,by simp⟩
  | succ k ih =>
    induction h generalizing S with
    | zero =>
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (by simpa using size : 0 < S.card)
      exact Or.inr ⟨{x},Finset.singleton_subset_iff.mpr hx,by simp,by simp⟩
    | succ h jh =>
      have pos : 0 < S.card := lt_of_lt_of_le (Nat.choose_pos (by omega)) size
      obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
      let U := (S.erase x).filter (G.Adj x)
      let D := (S.erase x).filter (fun y => ¬ G.Adj x y)
      have split : U.card + D.card = S.card - 1 :=
        (Finset.card_filter_add_card_filter_not (G.Adj x)).trans (Finset.card_erase_of_mem hx)
      have up : U⊆S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have down : D⊆S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      by_cases q : (k+(h+1)).choose k <= U.card
      · rcases ih U (h+1) q with ⟨A,ha,hc⟩ | ⟨A,ha,hs,hc⟩
        · exact Or.inl ⟨insert x A,Finset.insert_subset hx (ha.trans up),
            hc.insert fun y hy => (Finset.mem_filter.mp (ha hy)).2⟩
        · exact Or.inr ⟨A,ha.trans up,hs,hc⟩
      · rw [show k+1+(h+1) = k+(h+1)+1 by omega,Nat.choose_succ_succ] at size
        have q' : (k+1+h).choose (k+1) <= D.card := by
          rw [show k+1+h = k+(h+1) by omega]
          change (k+(h+1)).choose k.succ <= D.card
          omega
        rcases jh D q' with ⟨A,ha,hc⟩ | ⟨A,ha,hs,hc⟩
        · exact Or.inl ⟨A,ha.trans down,hc⟩
        · have hn : x ∉ A := fun he =>
            (Finset.ne_of_mem_erase (Finset.mem_filter.mp (ha he)).1) rfl
          refine Or.inr ⟨insert x A,Finset.insert_subset hx (ha.trans down),
            by rw [Finset.card_insert_of_notMem hn,hs],?_⟩
          rw [Finset.coe_insert,SimpleGraph.isIndepSet_iff]
          let : Std.Symm (fun x y => ¬ G.Adj x y) := ⟨fun _ _ h e => h e.symm⟩
          exact (G.isIndepSet_iff.mp hc).insert_of_symm fun y hy _ => (Finset.mem_filter.mp (ha hy)).2
theorem countHits {A I : Type} (L : I -> Finset A) (S : Finset I) (D : Finset A)
    (dis : ∀ i ∈ S, ∀ j ∈ S,i ≠ j -> Disjoint (L i) (L j))
    (hit : ∀ i ∈ S, ¬ Disjoint (L i) D) : S.card <= D.card := by
  classical
  have h (i : S) : ∃ a : D,a.val ∈ L i := by
    obtain ⟨a,ha,hd⟩ := Finset.not_disjoint_iff.mp (hit i i.property)
    exact ⟨⟨a,hd⟩,ha⟩
  choose f hf using h
  apply Finset.card_le_card_of_injective (f := f)
  intro i j e
  by_contra ne
  have hne : i.val ≠ j.val := fun eq => ne (Subtype.ext eq)
  exact Finset.disjoint_left.mp (dis i i.property j j.property hne) (hf i) (by rw [e]; exact hf j)
theorem avoidUsed {A I : Type} (L : I -> Finset A) (S : Finset I) (D : Finset A)
    (dis : ∀ i ∈ S, ∀ j ∈ S,i ≠ j -> Disjoint (L i) (L j))
    (d : ℕ) (room : D.card + d <= S.card) :
    ∃ B⊆S,B.card = d /\ ∀ i ∈ B,Disjoint (L i) D := by
  classical
  let P := fun i => Disjoint (L i) D
  have h := countHits L (S.filter fun i => ¬ P i) D
    (fun i hi j hj => dis i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have split := S.card_filter_add_card_filter_not P
  obtain ⟨B,hb,he⟩ := Finset.exists_subset_card_eq (s := S.filter P)
    (show d <= (S.filter P).card by omega)
  exact ⟨B,hb.trans (Finset.filter_subset _ _),he,fun i hi => (Finset.mem_filter.mp (hb hi)).2⟩
def Sparse (g : Graph) (β : ℕ -> ℕ) : Prop :=
  ∀ (S : Set g.V) (t : ℕ),
    χ g.G {x | x ∉ S /\ 1 <= (S∩g.G.neighborSet x).ncard ∧
      (S∩g.G.neighborSet x).ncard <= t} <= β t
theorem pullChi {g j : Graph} (f : g.G ↪g j.G) {S : Set g.V} {U : Set j.V}
    (maps : ∀ x ∈ S,f x ∈ U) : χ g.G S <= χ j.G U := by
  obtain ⟨c,hc,pc⟩ := (chi_le j.G U _).mp le_rfl
  exact (chi_le _ _ _).mpr ⟨fun x => c (f x),fun x hx => hc _ (maps x hx),
    fun x hx y hy e => pc _ (maps x hx) _ (maps y hy) (f.map_rel_iff.mpr e)⟩
theorem pullSparse {g j : Graph} (f : g.G ↪g j.G) {β : ℕ -> ℕ}
    (a : Sparse j β) : Sparse g β := by
  intro S t
  refine le_trans (pullChi f ?_) (a (f '' S) t)
  intro x hx
  have e : f '' (S∩g.G.neighborSet x) = (f '' S)∩j.G.neighborSet (f x) := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,ha⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,f.map_rel_iff.mpr ha⟩
    · rintro ⟨⟨z,hz,rfl⟩,ha⟩
      exact ⟨z,⟨hz,f.map_rel_iff.mp ha⟩,rfl⟩
  have card := Set.ncard_image_of_injective (S∩g.G.neighborSet x) f.injective
  rw [e] at card
  refine ⟨?_,by rw [card]; exact hx.2.1,by rw [card]; exact hx.2.2⟩
  rintro ⟨y,hy,he⟩
  exact hx.1 (f.injective he ▸ hy)
theorem subContained (g : Graph) (S : Set g.V) : (g.sub S).G ⊴ g.G :=
  ⟨⟨Function.Embedding.subtype _,Iff.rfl⟩⟩
theorem pullClique {g j : Graph} {k : ℕ} (h : g.G ⊴ j.G)
    (b : j.G.cliqueNum <= k) : g.G.cliqueNum <= k :=
  (clique_iff _ _).mpr (((clique_iff _ _).mp b).comap h.isContained)
end GS
end M1
section M2
namespace GS
open SimpleGraph
theorem reversePools {B A : Type} [Nonempty B] {m : ℕ} (P : Fin m -> Finset B)
    (J : B -> Finset A)
    (H : Fin m -> (Fin m -> B) -> Finset A)
    (dis : ∀ i, ∀ b ∈ P i, ∀ c ∈ P i,b ≠ c -> Disjoint (J b) (J c))
    (room : ∀ i f,(∀ j,i < j -> f j ∈ P j) -> (H i f).card < (P i).card)
    (later : ∀ i f f',(∀ j,i < j -> f j = f' j) -> H i f = H i f') :
    ∃ f, ∀ i,f i ∈ P i /\ Disjoint (J (f i)) (H i f) := by
  classical
  let b := Classical.choice (inferInstance : Nonempty B)
  have aux (k : ℕ) : ∃ f : Fin m -> B,
      ∀ i,m <= i.val + k -> f i ∈ P i /\ Disjoint (J (f i)) (H i f) := by
    induction k with
    | zero => exact ⟨fun _ => b,fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨f,hf⟩ := ih
      by_cases hm : m <= k
      · exact ⟨f,fun i _ => hf i (by omega)⟩
      let i : Fin m := ⟨m-(k+1),by omega⟩
      have hi : i.val + k + 1 = m := by simp only [i]; omega
      have avail := room i f fun j hj => (hf j (by change i.val < j.val at hj; omega)).1
      obtain ⟨x,hx,dx⟩ : ∃ x ∈ P i,Disjoint (J x) (H i f) := by
        by_contra! bad
        exact avail.not_ge (countHits J _ _ (dis i) bad)
      let f' := Function.update f i x
      have same (j : Fin m) (hj : i <= j) : H j f' = H j f :=
        later j f' f fun z hz => Function.update_of_ne (ne_of_gt (lt_of_le_of_lt hj hz)) _ _
      refine ⟨f',fun j hj => ?_⟩
      have ij : i <= j := by change i.val <= j.val; omega
      rw [same j ij]
      rcases eq_or_lt_of_le ij with rfl | lt
      · simpa only [f',Function.update_self] using And.intro hx dx
      · rw [show f' j = f j from Function.update_of_ne (ne_of_gt lt) _ _]
        exact hf j (by change i.val < j.val at lt; omega)
  obtain ⟨f,hf⟩ := aux m
  exact ⟨f,fun i => hf i (by omega)⟩
structure Proxy {g : Graph} {r : ℕ} (p : Blocks g r) where
  ν : Set p.B -> ℕ
  mono : Monotone ν
  add : ∀ S T, ν (S∪T) <= ν S + ν T
  dom : ∀ S, ν S <= p.ρ S
variable {g : Graph} {r : ℕ} {p : Blocks g r} {n m K : ℕ}
theorem rhoProxy (p : Blocks g r) : Nonempty (Proxy p) :=
  ⟨⟨p.ρ,p.mono,p.subadd,fun _ => le_rfl⟩⟩
theorem privateMass (q : Proxy p) (Y : Fin n -> g.V) (i : Fin n)
    (D : Set p.B) (c : ℕ) (sub : D⊆p.support (Y i))
    (large : K + n*c < q.ν D)
    (overlap : ∀ j,i ≠ j -> q.ν (D∩p.support (Y j)) <= c) :
    K < p.ρ (p.kept (Set.range Y) (Y i)) /\ ∀ j,i ≠ j -> Y i ≠ Y j := by
  classical
  have distinct (j) (ne : i ≠ j) : Y i ≠ Y j := by
    intro eq
    have bound := overlap j ne
    rw [← eq,Set.inter_eq_self_of_subset_left sub] at bound
    have : c <= n*c := Nat.le_mul_of_pos_left c (by omega)
    omega
  refine ⟨?_,distinct⟩
  let bad (J : Finset (Fin n)) := {b | b ∈ D /\ ∃ j ∈ J,b ∈ p.support (Y j)}
  have loss (J : Finset (Fin n)) (hi : i ∉ J) : q.ν (bad J) <= J.card*c := by
    induction J using Finset.induction_on with
    | empty =>
      have he : bad ∅ = ∅ := by ext; simp [bad]
      rw [he]
      exact (q.dom _).trans ((p.card _).trans (by simp))
    | @insert j J hj ih =>
      have ne : i ≠ j := fun e => hi (Finset.mem_insert.mpr (Or.inl e))
      have sub' : bad (insert j J)⊆bad J∪(D∩p.support (Y j)) := by
        rintro b ⟨hb,l,hl,hy⟩
        rcases Finset.mem_insert.mp hl with rfl|hl
        · exact Or.inr ⟨hb,hy⟩
        · exact Or.inl ⟨hb,l,hl,hy⟩
      rw [Finset.card_insert_of_notMem hj,Nat.succ_mul]
      exact (q.mono sub').trans ((q.add _ _).trans (Nat.add_le_add
        (ih fun h => hi (Finset.mem_insert_of_mem h)) (overlap _ ne)))
  let J := Finset.univ.erase i
  have low : q.ν (bad J) <= n*c :=
    (loss J (Finset.notMem_erase _ _)).trans
      (Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ J))
  have inc : D⊆p.kept (Set.range Y) (Y i)∪bad J := by
    intro b hb
    refine or_iff_not_imp_right.mpr fun hn => ⟨sub hb,?_⟩
    rintro _ ⟨j,rfl⟩ ne hy
    exact hn ⟨hb,j,Finset.mem_erase.mpr ⟨fun e => ne (congrArg Y e),Finset.mem_univ _⟩,hy⟩
  exact lt_of_not_ge fun h => large.not_ge ((q.mono inc).trans
    ((q.add _ _).trans (Nat.add_le_add ((q.dom _).trans h) low)))
structure SecondRecord (p : Blocks g r) (Y : Fin n -> g.V) (i : Fin n) (K : ℕ) where
  A : Type
  J : p.B -> Finset A
  hits : Fin n -> Finset A
  avoid : Finset A
  active : Set p.B
  reserve : Set p.B
  penalty : ℕ
  u : ℕ
  l : ℕ
  rounds : ℕ
  earlier : i.val <= rounds
  avoidBound : avoid.card <= rounds*u
  hitsBound : ∀ j,j < i -> (hits j).card <= l
  support : active⊆p.support (Y i)
  inReserve : ∀ b ∈ active,Disjoint (J b) avoid -> b ∈ reserve
  record : ∀ j,j < i -> ∀ b ∈ active,b ∈ p.support (Y j) -> ¬ Disjoint (J b) (hits j)
  deletion : ∀ j,i < j -> p.ρ (reserve∩p.support (Y j)) <= penalty
  many : ∀ D : Finset A,D.card <= rounds*(u+l) →
    K + n*penalty < p.ρ {b | b ∈ active /\ Disjoint (J b) D}
theorem secondPrivate {Y : Fin n -> g.V} {i : Fin n}
    (a : SecondRecord p Y i K) :
    K < p.ρ (p.kept (Set.range Y) (Y i)) /\ ∀ j,i ≠ j -> Y i ≠ Y j := by
  classical
  let E := Finset.univ.filter (fun j => j < i)
  have count : E.card <= a.rounds := by
    apply le_trans _ a.earlier
    rw [← Finset.card_range i.val]
    apply Finset.card_le_card_of_injOn Fin.val
    · exact fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · exact fun _ _ _ _ e => Fin.ext e
  let D := a.avoid∪E.biUnion a.hits
  have bound : D.card <= a.rounds*(a.u+a.l) := by
    rw [Nat.mul_add]
    apply (Finset.card_union_le _ _).trans
    refine Nat.add_le_add a.avoidBound (Finset.card_biUnion_le.trans ?_)
    apply (Finset.sum_le_card_nsmul _ _ _ (fun j hj =>
      a.hitsBound j (Finset.mem_filter.mp hj).2)).trans
    exact Nat.mul_le_mul_right _ count
  let S := {b | b ∈ a.active /\ Disjoint (a.J b) D}
  let q : Proxy p := ⟨p.ρ,p.mono,p.subadd,fun _ => le_rfl⟩
  refine privateMass q Y i S a.penalty (fun _ h => a.support h.1) (a.many D bound) ?_
  intro j ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · apply le_trans _ (a.deletion j lt)
    exact p.mono (fun b h => ⟨a.inReserve b h.1.1
      (h.1.2.mono_right Finset.subset_union_left),h.2⟩)
  · have empty : S∩p.support (Y j) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro b ⟨⟨hb,hd⟩,hy⟩
      apply a.record j gt b hb hy
      exact hd.mono_right ((Finset.subset_biUnion_of_mem a.hits
        (show j ∈ E from Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt⟩)).trans
          Finset.subset_union_right)
    rw [empty]
    exact (p.card ∅).trans (by simp)
structure RoundData (p : Blocks g r) (n m K : ℕ) where
  block : p.B
  position : Fin r
  leaf : Fin n -> Prop
  owner : Fin n -> Fin m
  ordered : ∀ i j,i < j -> leaf j -> leaf i /\ owner i <= owner j
  top : Finset p.B
  pool : Fin m -> Finset p.B
  value : Fin n -> p.B -> g.V
  fixed : ∀ i, ¬ leaf i -> ∀ b b',value i b = value i b'
  rows : ∀ i b,b ∈ pool (owner i) -> value i b ∈ p.X
  touch : ∀ i,leaf i -> ∀ b ∈ pool (owner i),g.G.Adj (value i b) (p.pos (b,position))
  A : Type
  J : p.B -> Finset A
  tag : Fin n -> p.B -> Finset A
  exceptions : Fin n -> g.V -> Finset A
  nonempty : ∀ b,(J b).Nonempty
  spread : ∀ a, ∀ b ∈ pool a, ∀ c ∈ pool a,b ≠ c -> Disjoint (J b) (J c)
  tagSub : ∀ i,leaf i -> ∀ b ∈ pool (owner i),tag i b⊆J b
  record : ∀ i,leaf i -> ∀ b ∈ pool (owner i), ∀ c,(c ∈ top \/ ∃ a,c ∈ pool a) →
    c ∈ p.support (value i b) -> ¬ Disjoint (tag i b) (J c)
  v : ℕ
  u : ℕ
  width : ∀ b,(J b).card <= v
  narrow : ∀ i y,(exceptions i y).card <= u
  room : ∀ a,top.card*v + m*v + n*n*u < (pool a).card
namespace RoundData
variable (a : RoundData p n m K)
def chosen (f : Fin m -> p.B) (i : Fin n) := a.value i (f (a.owner i))
def Kinds : Prop :=
  (∃ (q : Proxy p) (c : ℕ),
    (∀ i,a.leaf i -> ∀ b ∈ a.pool (a.owner i),
      K + n*c < q.ν (p.support (a.value i b))) ∧
    (∀ i j,i < j -> a.leaf i -> ∀ b ∈ a.pool (a.owner i), ∀ b' ∈ a.pool (a.owner j),
      Disjoint (a.tag i b) (a.exceptions i (a.value j b')) →
      q.ν (p.support (a.value i b)∩p.support (a.value j b')) <= c) ∧
    (∀ i j,i < j -> a.leaf i -> a.leaf j -> a.owner i = a.owner j →
      ∀ b ∈ a.pool (a.owner i),Disjoint (a.tag i b) (a.exceptions i (a.value j b)))) ∨
  (∀ f,(∀ b,f b ∈ a.pool b) -> ∀ i,a.leaf i →
      Nonempty (SecondRecord p (a.chosen f) i K))
structure Good (f : Fin m -> p.B) : Prop where
  member : ∀ b,f b ∈ a.pool b
  separate : ∀ b c,b ≠ c -> Disjoint (a.J (f b)) (a.J (f c))
  top : ∀ b c,c ∈ a.top -> Disjoint (a.J (f b)) (a.J c)
  test : ∀ i j,i < j -> a.leaf i -> (a.leaf j -> a.owner i ≠ a.owner j) →
    Disjoint (a.tag i (f (a.owner i))) (a.exceptions i (a.chosen f j))
open scoped Classical in
noncomputable def blocked (b : Fin m) (f : Fin m -> p.B) : Finset a.A :=
  a.top.biUnion a.J ∪
    (Finset.univ.filter fun c => b < c).biUnion (fun c => a.J (f c)) ∪
    (Finset.univ.filter fun ij : Fin n × Fin n =>
      ¬ a.leaf ij.2 \/ b < a.owner ij.2).biUnion
        (fun ij => a.exceptions ij.1 (a.chosen f ij.2))
theorem sizeUnion {A I : Type} (D : Finset I) (L : I -> Finset A) [DecidableEq A]
    (b : ℕ) (width : ∀ x,(L x).card <= b) :
    (D.biUnion L).card <= D.card*b :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => width i)).trans
    (by simp))
theorem blockedSmall (b : Fin m) (f : Fin m -> p.B) :
    (a.blocked b f).card < (a.pool b).card := by
  classical
  unfold blocked
  apply lt_of_le_of_lt _ (a.room b)
  apply (Finset.card_union_le _ _).trans
  refine Nat.add_le_add ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (sizeUnion _ _ _ a.width) ?_)) ?_
  · apply (sizeUnion _ _ a.v (fun c => a.width (f c))).trans
    exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))
  · apply (sizeUnion _ _ a.u (fun ij => a.narrow _ _)).trans
    exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))
theorem suffix (b : Fin m) (f f' : Fin m -> p.B) (h : ∀ j,b < j -> f j = f' j) :
    a.blocked b f = a.blocked b f' := by
  classical
  unfold blocked
  congr 1
  · congr 1
    apply Finset.biUnion_congr rfl
    intro c hc
    rw [h c (Finset.mem_filter.mp hc).2]
  · apply Finset.biUnion_congr rfl
    intro ij hij
    unfold chosen
    rcases (Finset.mem_filter.mp hij).2 with hn | lt
    · rw [a.fixed ij.2 hn (f (a.owner ij.2)) (f' (a.owner ij.2))]
    · rw [h _ lt]
theorem select : ∃ f,a.Good f := by
  classical
  let : Nonempty p.B := ⟨a.block⟩
  obtain ⟨f,h⟩ := reversePools a.pool a.J a.blocked a.spread
    (fun b f _ => a.blockedSmall b f) a.suffix
  have dis (b c : Fin m) (lt : b < c) : Disjoint (a.J (f b)) (a.J (f c)) := by
    apply (h b).2.mono_right
    unfold blocked
    exact (Finset.subset_biUnion_of_mem (fun c => a.J (f c))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ c,lt⟩)).trans
        (Finset.subset_union_right.trans Finset.subset_union_left)
  refine ⟨f,fun b => (h b).1,?_,?_,?_⟩
  · intro b c ne
    exact (lt_or_gt_of_ne ne).elim (dis b c) (fun lt => (dis c b lt).symm)
  · intro b c hc
    apply (h b).2.mono_right
    unfold blocked
    exact (Finset.subset_biUnion_of_mem a.J hc).trans
      (Finset.subset_union_left.trans Finset.subset_union_left)
  · intro i j lt hi ne
    have keep : ¬ a.leaf j \/ a.owner i < a.owner j :=
      or_iff_not_imp_left.mpr fun nn => lt_of_le_of_ne (a.ordered i j lt (not_not.mp nn)).2
        (ne (not_not.mp nn))
    apply Disjoint.mono (a.tagSub i hi _ (h _).1) _ (h (a.owner i)).2
    unfold blocked
    apply Finset.Subset.trans _ Finset.subset_union_right
    exact Finset.subset_biUnion_of_mem (fun ij => a.exceptions ij.1 (a.chosen f ij.2))
      (show (i,j) ∈ (Finset.univ.filter fun ij : Fin n × Fin n =>
        ¬ a.leaf ij.2 \/ a.owner i < a.owner ij.2) from
       Finset.mem_filter.mpr ⟨Finset.mem_univ (i,j),keep⟩)
theorem protects (kind : a.Kinds) {f} (good : a.Good f) (i) (hi : a.leaf i) :
    K < p.ρ (p.kept (Set.range (a.chosen f)) (a.chosen f i)) ∧
      ∀ j,i ≠ j -> a.chosen f i ≠ a.chosen f j := by
  rcases kind with ⟨q,c,large,small,siblings⟩ | second
  · have bound (j l : Fin n) (lt : j < l) (hj : a.leaf j) :
        q.ν (p.support (a.chosen f j)∩p.support (a.chosen f l)) <= c := by
      apply small j l lt hj _ (good.member _) _ (good.member _)
      by_cases sib : a.leaf l /\ a.owner j = a.owner l
      · rw [← sib.2]
        exact siblings j l lt hj sib.1 sib.2 _ (good.member _)
      · exact good.test j l lt hj fun hl same => sib ⟨hl,same⟩
    apply privateMass q _ _ _ c (Set.Subset.refl _) (large i hi _ (good.member _))
    intro j ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact bound i j lt hi
    · rw [Set.inter_comm]
      exact bound j i gt (a.ordered j i gt hi).1
  · obtain ⟨b⟩ := second f good.member i hi
    exact secondPrivate b
theorem exclusive {f} (good : a.Good f) (i) (hi : a.leaf i) (b) :
    g.G.Adj (a.chosen f i) (p.pos (f b,a.position)) ↔ a.owner i = b := by
  constructor
  · intro h
    by_contra ne
    exact a.record i hi _ (good.member _) _ (Or.inr ⟨b,good.member b⟩)
      ⟨a.position,h⟩ ((good.separate _ _ ne).mono_left (a.tagSub i hi _ (good.member _)))
  · rintro rfl
    exact a.touch i hi _ (good.member _)
theorem missesTop {f} (good : a.Good f) (i) (hi : a.leaf i) (b) (hb : b ∈ a.top) :
    b ∉ p.support (a.chosen f i) := fun h =>
  a.record i hi _ (good.member _) b (Or.inl hb) h
    ((good.top _ b hb).mono_left (a.tagSub i hi _ (good.member _)))
theorem injective {f} (good : a.Good f) : Function.Injective f := by
  intro i j eq
  by_contra ne
  obtain ⟨x,hx⟩ := a.nonempty (f i)
  exact Finset.disjoint_left.mp (good.separate i j ne) hx (by rw [← eq]; exact hx)
theorem outsideTop {f} (good : a.Good f) (b) : f b ∉ a.top := by
  intro hb
  obtain ⟨x,hx⟩ := a.nonempty (f b)
  exact Finset.disjoint_left.mp (good.top _ _ hb) hx hx
abbrev Slot := Fin n ⊕ (↥a.top ⊕ Fin m)
def edgeBlock (i : Fin n) : (↥a.top ⊕ Fin m) -> Prop
  | .inl b => ¬ a.leaf i /\ g.G.Adj (a.value i a.block) (p.pos (b.val,a.position))
  | .inr b => (a.leaf i /\ a.owner i = b) \/ (¬ a.leaf i ∧
      ∀ z ∈ a.pool b,g.G.Adj (a.value i a.block) (p.pos (z,a.position)))
def edge : a.Slot -> a.Slot -> Prop
  | .inl i, .inl j => ¬ a.leaf i /\ ¬ a.leaf j /\ g.G.Adj (a.value i a.block) (a.value j a.block)
  | .inl i, .inr b => a.edgeBlock i b
  | .inr b, .inl i => a.edgeBlock i b
  | .inr _, .inr _ => False
def placed (f : Fin m -> p.B) : (↥a.top ⊕ Fin m) -> p.B
  | .inl b => b.val
  | .inr b => f b
def realize (f : Fin m -> p.B) : a.Slot -> g.V
  | .inl i => a.chosen f i
  | .inr b => p.pos (a.placed f b,a.position)
structure Template (d h : ℕ) where
  code : Addr d h ↪ a.Slot
  shape : ∀ x y,a.edge (code x) (code y) ↔ (Full d h).Adj x y
  leaves : ∀ x : Addr d h,x.val.length = h -> ∃ i,a.leaf i /\ code x = .inl i
  oldDistinct : ∀ i j, ¬ a.leaf i -> ¬ a.leaf j -> a.value i a.block = a.value j a.block -> i = j
  oldContacts : ∀ i, ¬ a.leaf i -> ∀ b z,z ∈ a.pool b →
    g.G.Adj (a.value i a.block) (p.pos (z,a.position)) →
    ∀ z' ∈ a.pool b,g.G.Adj (a.value i a.block) (p.pos (z',a.position))
theorem realizeInj {d h} (t : a.Template d h) (kind : a.Kinds) {f} (good : a.Good f) :
    Function.Injective (a.realize f) := by
  have pinj : Function.Injective (a.placed f) := by
    rintro (b|b) (c|c) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact (a.outsideTop good c ((show b.val = f c from e) ▸ b.property)).elim
    · exact (a.outsideTop good b ((show f b = c.val from e).symm ▸ c.property)).elim
    · exact congrArg Sum.inr (a.injective good e)
  have row (i) : a.chosen f i ∈ p.X := a.rows i _ (good.member _)
  rintro (i|b) (j|c) e
  · apply congrArg Sum.inl
    change a.chosen f i = a.chosen f j at e
    by_cases hi : a.leaf i
    · exact by_contra fun ne => (a.protects kind good i hi).2 j ne e
    by_cases hj : a.leaf j
    · exact by_contra fun ne => (a.protects kind good j hj).2 i (Ne.symm ne) e.symm
    apply t.oldDistinct i j hi hj
    exact (a.fixed i hi _ _).trans (e.trans (a.fixed j hj _ _))
  · have hr : a.realize f (.inr c) ∈ p.X := by rw [← e]; exact row i
    exact (p.outside _ hr).elim
  · have hr : a.realize f (.inr b) ∈ p.X := by rw [e]; exact row j
    exact (p.outside _ hr).elim
  · exact congrArg Sum.inr (pinj (congrArg Prod.fst (p.pos.injective e)))
theorem contacts {d h} (t : a.Template d h) {f} (good : a.Good f) (i b) :
    g.G.Adj (a.chosen f i) (p.pos (a.placed f b,a.position)) ↔ a.edgeBlock i b := by
  cases b with
  | inl b =>
    by_cases hi : a.leaf i
    · exact iff_of_false (fun e => a.missesTop good i hi b b.property ⟨a.position,e⟩)
        (fun h => h.1 hi)
    · simp only [edgeBlock,placed,chosen,hi,not_false_eq_true,true_and,
        a.fixed i hi (f (a.owner i)) a.block]
  | inr b =>
    by_cases hi : a.leaf i
    · simpa only [edgeBlock,placed,hi,true_and,not_true_eq_false,false_and,or_false]
        using a.exclusive good i hi b
    · simp only [edgeBlock,placed,chosen,hi,not_false_eq_true,true_and,false_and,false_or,
        a.fixed i hi (f (a.owner i)) a.block]
      exact ⟨t.oldContacts i hi _ _ (good.member _),fun hp => hp _ (good.member _)⟩
theorem build {d h} (t : a.Template d h) (kind : a.Kinds) {f} (good : a.Good f)
    (deletion : ∀ i j,Sum.inl i ∈ Set.range t.code -> Sum.inl j ∈ Set.range t.code →
      a.leaf i -> ¬ g.G.Adj (a.chosen f i) (a.chosen f j)) : p.Result d h K := by
  let z := a.realize f ∘ t.code
  have edgeOk (x y : a.Slot) (hx : x ∈ Set.range t.code) (hy : y ∈ Set.range t.code) :
      g.G.Adj (a.realize f x) (a.realize f y) ↔ a.edge x y := by
    cases x <;> cases y
    case inl.inl i j =>
      by_cases hi : a.leaf i
      · exact iff_of_false (deletion i j hx hy hi) (fun he => he.1 hi)
      by_cases hj : a.leaf j
      · exact iff_of_false (fun he => deletion j i hy hx hj he.symm) (fun he => he.2.1 hj)
      simp only [edge,realize,chosen,hi,hj,not_false_eq_true,true_and,
        a.fixed i hi (f (a.owner i)) a.block,a.fixed j hj (f (a.owner j)) a.block]
    case inl.inr i b => exact a.contacts t good i b
    case inr.inl b i => exact ⟨fun e => (a.contacts t good i b).mp e.symm,fun e => ((a.contacts t good i b).mpr e).symm⟩
    case inr.inr b c => exact iff_of_false (p.independent _ _ _) id
  let e : Full d h ↪g g.G := ⟨⟨z,(a.realizeInj t kind good).comp t.code.injective⟩,
    fun {x y} => (edgeOk _ _ ⟨x,rfl⟩ ⟨y,rfl⟩).trans (t.shape x y)⟩
  have inc : Set.range e∩p.X⊆Set.range (a.chosen f) := by
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    change a.realize f (t.code x) ∈ p.X at hx
    change a.realize f (t.code x) ∈ _
    cases hcode : t.code x with
    | inl i => exact ⟨i,rfl⟩
    | inr b =>
      rw [hcode] at hx
      exact (p.outside _ hx).elim
  refine ⟨a.position,e,?_,?_⟩
  · intro x
    change a.realize f (t.code x) ∈ p.X \/ ∃ b,a.realize f (t.code x) = _
    cases t.code x with
    | inl i => exact Or.inl (a.rows i _ (good.member _))
    | inr b => exact Or.inr ⟨a.placed f b,rfl⟩
  · intro x hx
    obtain ⟨i,hi,he⟩ := t.leaves x hx
    have eq : e x = a.chosen f i := congrArg (a.realize f) he
    rw [eq]
    exact ⟨a.rows i _ (good.member _),lt_of_lt_of_le (a.protects kind good i hi).1
      (p.mono fun _ hb => ⟨hb.1,fun y hy => hb.2 y (inc hy)⟩)⟩
def starShape {d : ℕ} (one : m = 1) (all : ∀ i,a.leaf i) (e : Fin d ↪ Fin n) :
    a.Template d 1 := by
  let b : Fin m := ⟨0,by omega⟩
  let code : Addr d 1 -> a.Slot := fun x =>
    x.val.head?.elim (.inr (.inr b)) (fun j => .inl (e j))
  have unique (i : Fin n) : a.owner i = b := Fin.ext (by omega)
  have inj : Function.Injective code := by
    intro x y h
    rcases heightOneCases x with rfl|⟨i,rfl⟩ <;> rcases heightOneCases y with rfl|⟨j,rfl⟩
    · rfl
    · simp [code,root,tip] at h
    · simp [code,root,tip] at h
    · exact congrArg tip (e.injective (Sum.inl.inj h))
  refine ⟨⟨code,inj⟩,?_,?_,fun i _ hn => (hn (all i)).elim,fun i hn => (hn (all i)).elim⟩
  · intro x y
    change a.edge (code x) (code y) ↔ _
    rcases heightOneCases x with rfl|⟨i,rfl⟩ <;> rcases heightOneCases y with rfl|⟨j,rfl⟩
    · exact iff_of_false id ((Full d 1).loopless.irrefl _)
    · exact iff_of_true (Or.inl ⟨all _,unique _⟩) (Or.inr ⟨j,rfl⟩)
    · exact iff_of_true (Or.inl ⟨all _,unique _⟩) (Or.inl ⟨i,rfl⟩)
    · exact iff_of_false (fun h => h.1 (all _)) (by simp [tip,Full])
  · intro x hx
    rcases heightOneCases x with rfl|⟨i,rfl⟩
    · simp [root] at hx
    · exact ⟨e i,all _,rfl⟩
theorem heightOne {d k : ℕ} (one : m = 1) (all : ∀ i,a.leaf i)
    (clique : g.G.cliqueNum <= k) (big : (k+d).choose k <= n)
    (kind : a.Kinds) : p.Result (d+1) 1 K := by
  classical
  obtain ⟨f,good⟩ := a.select
  have inj : Function.Injective (a.chosen f) := by
    intro i j e
    exact by_contra fun ne => (a.protects kind good i (all i)).2 j ne e
  let S := Finset.univ.image (a.chosen f)
  have size : S.card = n := by simp [S,Finset.card_image_of_injective _ inj]
  rcases ramsey g.G S k d (by rw [size]; exact big) with ⟨A,_,hc⟩|⟨A,hA,hc,ind⟩
  · exact False.elim <| ((clique_iff _ _).mp clique) A hc
  have pick (x : A) : ∃ j,a.chosen f j = x.val := by
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp (hA x.property)
    exact ⟨j,e⟩
  choose row hrow using pick
  have ri : Function.Injective row := fun x y e =>
    Subtype.ext ((hrow x).symm.trans ((congrArg (a.chosen f) e).trans (hrow y)))
  let u : A ≃ Fin (d+1) := Fintype.equivFinOfCardEq (by simpa using hc)
  let e := u.symm.toEmbedding.trans (⟨row,ri⟩ : A ↪ Fin n)
  let t := a.starShape one all e
  have used (i) (hi : Sum.inl i ∈ Set.range t.code) : a.chosen f i ∈ A := by
    obtain ⟨x,hx⟩ := hi
    rcases heightOneCases x with rfl|⟨j,rfl⟩
    · change Sum.inr _ = Sum.inl i at hx
      contradiction
    · have he : row (u.symm j) = i := Sum.inl.inj hx
      rw [← he,hrow]
      exact (u.symm j).property
  apply a.build t kind good
  intro i j hi hj _ adj
  exact (g.G.isIndepSet_iff.mp ind) (used i hi) (used j hj) adj.ne adj
theorem higher {d h : ℕ} (t : a.Template d (h+2)) (kind : a.Kinds)
    (deletion : ∀ i j,a.leaf i -> ∀ b ∈ a.pool (a.owner i), ∀ c ∈ a.pool (a.owner j),
      ¬ g.G.Adj (a.value i b) (a.value j c)) : p.Result d (h+2) K := by
  obtain ⟨f,good⟩ := a.select
  exact a.build t kind good fun i j _ _ hi => deletion i j hi _ (good.member _) _ (good.member _)
end RoundData
structure FailedC (F : Graph -> Prop) (d h r σ K : ℕ) (w : ℕ -> ℕ) where
  g : ℕ -> Graph
  member : ∀ i,F (g i)
  p : ∀ i,Blocks (g i) r
  reg : ∀ i,(p i).Regular σ w
  large : ∀ i,i < χ (g i).G (p i).X
  support : ∀ i, ∀ x ∈ (p i).X,i < (p i).ρ ((p i).support x)
  fails : ∀ i, ¬ (p i).Result d h K
namespace FailedC
variable {F : Graph -> Prop} {d h σ : ℕ} {w : ℕ -> ℕ}
    (s : FailedC F d h r σ K w)
def Escape : Prop :=
  ∀ a t e E : ℕ, ∃ n, ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V),U⊆(s.p i).X →
    (∀ x ∈ U,n < (s.p i).ρ (W∩(s.p i).support x)) →
    ∀ {A : Type} (J : (s.p i).B -> Finset A),(∀ b,(J b).card <= a) →
    (∀ z,(s.p i).κ {b | b ∈ W /\ z ∈ J b} U <= e) →
    χ (s.g i).G {x | x ∈ U /\ ∃ D : Finset A,D.card <= t ∧
      (s.p i).ρ {b | b ∈ W∩(s.p i).support x /\ Disjoint (J b) D} <= E} <= n
theorem escape (her : ∀ g,F g -> ∀ S,F (g.sub S))
    (v : Vertex F h) (hd : 2 <= d) (hr : 0 < r) : s.Escape := by
  intro a t e E
  obtain ⟨n,hn⟩ := avoidance her v hd r a t e E σ K hr w
  exact ⟨n,fun i => hn _ (s.member i) _ (s.reg i) (s.fails i)⟩
end FailedC
structure ExtractRounds (F : Graph -> Prop) (k : ℕ) : Prop where
  star : ∀ d : ℕ,2 <= d+1 -> ∀ r : ℕ,0 < r -> ∀ σ K w,
    ∀ s : FailedC F (d+1) 1 r σ K w,s.Escape -> Vertex F 1 -> Cover F 0 →
      ∃ i n,(k+d).choose k <= n ∧
        ∃ a : RoundData (s.p i) n 1 K,(∀ j,a.leaf j) /\ a.Kinds
  higher : ∀ h d : ℕ,2 <= d -> ∀ r : ℕ,0 < r -> ∀ σ K w,
    ∀ s : FailedC F d (h+2) r σ K w,s.Escape →
      Vertex F (h+2) -> Vertex F h -> Cover F (h+1) -> Cover F h →
      ∃ i n m, ∃ a : RoundData (s.p i) n m K,a.Kinds ∧
        Nonempty (a.Template d (h+2)) ∧
        ∀ j l,a.leaf j -> ∀ b ∈ a.pool (a.owner j), ∀ c ∈ a.pool (a.owner l),
          ¬ (s.g i).G.Adj (a.value j b) (a.value l c)
theorem coverSequence {F : Graph -> Prop} {h : ℕ}
    (her : ∀ g,F g -> ∀ S,F (g.sub S)) (v : Vertex F h)
    (stop : ∀ d : ℕ,2 <= d -> ∀ r : ℕ,0 < r -> ∀ σ K w,
      ∀ s : FailedC F d h r σ K w,s.Escape -> False) : Cover F h := by
  classical
  intro d hd r hr σ K w
  by_contra! bad
  choose g member p reg large support fails using bad
  let s : FailedC F d h r σ K w := ⟨g,member,p,reg,large,support,fails⟩
  exact stop d hd r hr σ K w s (s.escape her v hd hr)
theorem coverFirst {F : Graph -> Prop} {k : ℕ}
    (her : ∀ g,F g -> ∀ S,F (g.sub S))
    (clique : ∀ g,F g -> g.G.cliqueNum <= k)
    (ex : ExtractRounds F k) (v : Vertex F 1) (c : Cover F 0) : Cover F 1 := by
  apply coverSequence her v
  intro d hd r hr σ K w s esc
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨i,n,big,a,all,kind⟩ := ex.star d hd r hr σ K w s esc v c
    exact s.fails i (a.heightOne rfl all (clique _ (s.member i)) big kind)
theorem coverHigher {F : Graph -> Prop} {k : ℕ}
    (her : ∀ g,F g -> ∀ S,F (g.sub S)) (ex : ExtractRounds F k)
    (h : ℕ) (v : Vertex F (h+2)) (v' : Vertex F h)
    (c : Cover F (h+1)) (c' : Cover F h) : Cover F (h+2) := by
  apply coverSequence her v
  intro d hd r hr σ K w s esc
  obtain ⟨i,n,m,a,kind,⟨t⟩,del⟩ := ex.higher h d hd r hr σ K w s esc v v' c c'
  exact s.fails i (a.higher t kind del)
theorem stepsFromRounds {W : Type} {T : SimpleGraph W} {k F β}
    (a : Normal T k F β) (ex : ExtractRounds F k)
    (vertex : ∀ h,Cover F (h+1) -> Vertex F (h+2)) : Steps F :=
  ⟨vertex,coverFirst a.hereditary a.clique ex,coverHigher a.hereditary ex⟩
end GS
end M2
section M3
namespace GS
open SimpleGraph
section Match
variable {A B : Type} [Finite B] (J : B -> Finset A)
def Separated (D : Finset B) : Prop :=
  ∀ b ∈ D, ∀ c ∈ D,b ≠ c -> Disjoint (J b) (J c)
def Eligible (W : Set B) (D : Finset B) : Prop := ↑D⊆W /\ Separated J D
omit [Finite B] in
theorem eligible_subset {W : Set B} {C D : Finset B} (hc : C⊆D)
    (h : Eligible J W D) : Eligible J W C :=
  ⟨fun _ hx => h.1 (hc hx),fun b hb c hc' => h.2 b (hc hb) c (hc hc')⟩
theorem maxEligible (W : Set B) :
    ∃ D,Eligible J W D /\ ∀ C,Eligible J W C -> C.card <= D.card := by
  classical
  let := Fintype.ofFinite B
  let S := Finset.univ.filter (Eligible J W)
  have ne : S.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    simp [Eligible,Separated]
  obtain ⟨D,hd,h⟩ := S.exists_max_image Finset.card ne
  exact ⟨D,(Finset.mem_filter.mp hd).2,fun C hc =>
    h C (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)⟩
noncomputable def mat (W : Set B) : ℕ := (maxEligible J W).choose.card
theorem matWitness (W : Set B) : ∃ D,Eligible J W D /\ D.card = mat J W :=
  ⟨_,(maxEligible J W).choose_spec.1,rfl⟩
theorem matBound {W : Set B} {D : Finset B} (h : Eligible J W D) :
    D.card <= mat J W := (maxEligible J W).choose_spec.2 D h
theorem matMono : Monotone (mat J) := by
  intro U W h
  obtain ⟨D,hd,e⟩ := matWitness J U
  rw [← e]
  exact matBound J ⟨hd.1.trans h,hd.2⟩
theorem matSub (U W : Set B) : mat J (U∪W) <= mat J U + mat J W := by
  classical
  obtain ⟨D,hd,e⟩ := matWitness J (U∪W)
  rw [← e,← D.card_filter_add_card_filter_not (fun b => b ∈ U)]
  apply Nat.add_le_add <;> apply matBound <;> constructor
  · exact fun _ h => (Finset.mem_filter.mp h).2
  · exact (eligible_subset J (Finset.filter_subset _ _) hd).2
  · intro b hb
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hb
    exact (hd.1 hm).resolve_left hn
  · exact (eligible_subset J (Finset.filter_subset _ _) hd).2
theorem matCard (U : Set B) : mat J U <= U.ncard := by
  obtain ⟨D,hd,e⟩ := matWitness J U
  rw [← e,← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hd.1
theorem matShort (t : ℕ) (U : Set B) (h : t < mat J U) :
    ∃ D⊆U,Set.ncard D <= t+1 /\ t < mat J D := by
  obtain ⟨D,hd,e⟩ := matWitness J U
  obtain ⟨C,hc,eq⟩ := Finset.exists_subset_card_eq (s := D)
    (show t+1 <= D.card by omega)
  have he := eligible_subset J hc hd
  exact ⟨↑C,he.1,by simp [eq],lt_of_lt_of_le (show t < C.card by omega)
    (matBound J ⟨Set.Subset.refl _,he.2⟩)⟩
end Match
variable {g : Graph} {r d h σ : ℕ} {p : Blocks g r} {A : Type}
namespace Blocks
variable (p : Blocks g r)
def slice (i : Fin r) (x : g.V) : Set p.B := {b | g.G.Adj x (p.pos (b,i))}
noncomputable def atPosition (U : Set g.V) (sub : U⊆p.X) (i : Fin r)
    (W : Set p.B) (J : p.B -> Finset A) : Blocks g 1 := by
  classical
  letI := p.fin
  let emb : W × Fin 1 ↪ g.V := ⟨fun bi => p.pos (bi.1.val,i),by
    intro x y e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst (p.pos.injective e)))
      (Subsingleton.elim _ _)⟩
  exact ⟨U,W,inferInstance,emb,fun z e => p.outside _ (sub e),
    fun _ a b => p.independent i a.val b.val,
    mat (fun b : W => J b),matMono _,matSub _,matCard _⟩
theorem posRegular {w : ℕ -> ℕ} (reg : p.Regular σ w)
    (U : Set g.V) (sub : U⊆p.X) (i : Fin r) (W : Set p.B) (J : p.B -> Finset A) :
    (p.atPosition U sub i W J).Regular σ (fun t => t+1) := by
  have := p.fin
  constructor
  · intro x hx
    refine le_trans (chi_mono _ ?_) (reg.1 x (sub hx))
    rintro y ⟨hy,b,⟨_,hx'⟩,⟨_,hy'⟩⟩
    exact ⟨sub hy,b.val,⟨i,hx'⟩,i,hy'⟩
  constructor
  · intro S j
    let q := p.atPosition U sub i W J
    have e : q.rows S \ q.rowsAt S j = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro y ⟨⟨hy,b,hb,_,hadj⟩,no⟩
      exact no ⟨hy,b,hb,hadj⟩
    rw [e,chi_zero]
    exact Nat.zero_le _
  · exact matShort (fun b : W => J b)
end Blocks
structure TopPools (p : Blocks g r) (U : Set g.V) (W : Set p.B) (i : Fin r)
    (J : p.B -> Finset A) (d h M : ℕ) where
  tree : Full d h ↪g g.G
  top : Finset p.B
  inside : (top : Set p.B)⊆W
  small : top.card <= Nat.card (Addr d h)
  layout : ∀ u,tree u ∈ U \/ ∃ b ∈ top,tree u = p.pos (b,i)
  leaves : ∀ u : Addr d h,u.val.length = h -> tree u ∈ U
  choices : ∀ u : Addr d h,u.val.length = h -> ∃ D : Finset p.B,
    M < D.card /\ Separated J D /\ ∀ b ∈ D,b ∈ W /\ b ∉ top ∧
      ∀ y ∈ Set.range tree∩U,g.G.Adj y (p.pos (b,i)) ↔ y = tree u
namespace Blocks
variable (p : Blocks g r)
theorem sliceLarge (U : Set g.V) (sub : U⊆p.X) (W : Set p.B)
    (i : Fin r) (J : p.B -> Finset A) (x : g.V) [Finite p.B] :
    mat J (W∩p.slice i x) ≤
      (p.atPosition U sub i W J).ρ ((p.atPosition U sub i W J).support x) := by
  classical
  obtain ⟨D,hd,e⟩ := matWitness J (W∩p.slice i x)
  let toW : D ↪ W := ⟨fun b => ⟨b.val,(hd.1 b.property).1⟩,
    fun _ _ e => Subtype.ext (congrArg (fun b : W => b.val) e)⟩
  have count : (Finset.univ.map toW).card = mat J (W∩p.slice i x) := by simp [e]
  rw [← count]
  apply matBound
  constructor
  · intro z hz
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hz
    exact ⟨0,(hd.1 b.property).2⟩
  · intro b hb c hc ne
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨c,_,rfl⟩ := Finset.mem_map.mp hc
    exact hd.2 _ b.property _ c.property fun eq => ne (congrArg toW (Subtype.ext eq))
theorem liftPools (U : Set g.V) (sub : U⊆p.X) (W : Set p.B)
    (i : Fin r) (J : p.B -> Finset A) (M : ℕ)
    (res : (p.atPosition U sub i W J).Result d h (M + Nat.card (Addr d h))) :
    Nonempty (TopPools p U W i J d h M) := by
  classical
  let := p.fin
  let := Fintype.ofFinite (Addr d h)
  let := Fintype.ofFinite p.B
  obtain ⟨_,f,inside,private'⟩ := res
  let S := Finset.univ.filter (fun b : p.B => b ∈ W /\ p.pos (b,i) ∈ Set.range f)
  have topCard : S.card <= Nat.card (Addr d h) := by
    have eq : (Finset.univ.image f).card = Nat.card (Addr d h) := by
      rw [Finset.card_image_of_injective _ f.injective,Finset.card_univ,Nat.card_eq_fintype_card]
    rw [← eq]
    apply Finset.card_le_card_of_injOn (fun b => p.pos (b,i))
    · intro b hb
      obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hb).2.2
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩
    · exact fun _ _ _ _ e => congrArg Prod.fst (p.pos.injective e)
  refine ⟨⟨f,S,fun _ hb => (Finset.mem_filter.mp hb).2.1,topCard,?_,
    fun u hu => (private' u hu).1,?_⟩⟩
  · intro u
    rcases inside u with hu | ⟨b,hb⟩
    · exact Or.inl hu
    · exact Or.inr ⟨b.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.property,u,hb⟩,hb⟩
  · intro u hu
    let q := p.atPosition U sub i W J
    let T : Set W := q.kept (Set.range f∩U) (f u)
    have high : M + Nat.card (Addr d h) < mat (fun b : W => J b) T := (private' u hu).2
    obtain ⟨D,hd,ed⟩ := matWitness (fun b : W => J b) T
    let B := D.map (Function.Embedding.subtype _)
    have count : B.card = D.card := Finset.card_map _
    have dis : Separated J B := by
      intro b hb c hc ne
      obtain ⟨b,mb,rfl⟩ := Finset.mem_map.mp hb
      obtain ⟨c,mc,rfl⟩ := Finset.mem_map.mp hc
      exact hd.2 b mb c mc fun e => ne (congrArg Subtype.val e)
    refine ⟨B \ S,?_,?_,?_⟩
    · have := Finset.le_card_sdiff S B
      omega
    · exact fun b hb c hc => dis b (Finset.mem_sdiff.mp hb).1 c (Finset.mem_sdiff.mp hc).1
    · intro b hb
      obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨b,mb,rfl⟩ := Finset.mem_map.mp hb
      refine ⟨b.property,hn,?_⟩
      intro y hy
      have hkeep : b ∈ q.kept (Set.range f∩U) (f u) := hd.1 mb
      constructor
      · intro adj
        exact by_contra fun ne => hkeep.2 y hy ne ⟨0,adj⟩
      · rintro rfl
        obtain ⟨j,hj⟩ := hkeep.1
        exact hj
end Blocks
theorem topThreshold {F : Graph -> Prop} (hd : 2 <= d) (c : Cover F h) (σ M : ℕ) :
    ∃ n, ∀ g,F g -> ∀ (r : ℕ) (p : Blocks g r) [Finite p.B] (w : ℕ -> ℕ),
      p.Regular σ w -> ∀ U⊆p.X, ∀ (i : Fin r) (W : Set p.B) {A : Type} (J : p.B -> Finset A),
        n < χ g.G U -> (∀ x ∈ U,n < mat J (W∩p.slice i x)) →
        Nonempty (TopPools p U W i J d h M) := by
  obtain ⟨n,hn⟩ := c d hd 1 Nat.zero_lt_one σ (M + Nat.card (Addr d h)) (fun t => t+1)
  refine ⟨n,?_⟩
  intro g hg r p _ w reg U sub i W A J big quality
  apply p.liftPools U sub W i J M
  exact hn g hg _ (p.posRegular reg U sub i W J) big
    (fun x hx => lt_of_lt_of_le (quality x hx) (p.sliceLarge U sub W i J x))
theorem commonChoice {t q : ℕ} (hr : 0 < r) (ht : r*2*q <= t)
    (f : Fin t -> Fin r × Bool) :
    ∃ z : Fin r × Bool, ∃ D : Finset (Fin t),q <= D.card /\ ∀ j ∈ D,f j = z := by
  classical
  let L := fun z => Finset.univ.filter (fun i => f i = z)
  by_cases h : q = 0
  · exact ⟨(⟨0,hr⟩,false),∅,by simp [h],by simp⟩
  by_contra! bad
  have bound (z) : (L z).card <= q-1 := by
    by_contra! lt
    obtain ⟨i,hi,ne⟩ := bad z (L z) (by omega)
    exact ne (Finset.mem_filter.mp hi).2
  have exactCard : Finset.univ.biUnion L = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact iff_true_intro ⟨f i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have le := RoundData.sizeUnion Finset.univ L _ bound
  rw [exactCard,Finset.card_univ,Finset.card_univ,Fintype.card_fin,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool] at le
  exact (Nat.mul_lt_mul_of_pos_left (show q-1 < q by omega)
    (show 0 < r*2 by omega)).not_ge (ht.trans le)
theorem kappaPartition {I : Type} [Fintype I] (p : Blocks g r)
    (W : Set p.B) (U : Set g.V) (label : p.B -> I) (b : ℕ)
    (big : Fintype.card I*b < p.κ W U) :
    ∃ i : I,b < p.κ {z | z ∈ W /\ label z = i} U := by
  classical
  by_contra! low
  let S := fun D : Finset I => {z | z ∈ W /\ label z ∈ D}
  have bound (D : Finset I) : p.κ (S D) U <= D.card*b := by
    induction D using Finset.induction_on with
    | empty =>
      have e : S ∅ = ∅ := by ext; simp [S]
      rw [e]
      exact (p.kappa_rows _ _).trans (by simp [chi_zero])
    | @insert i D hi ih =>
      have inc : S (insert i D)⊆S D∪{z | z ∈ W /\ label z = i} := by
        rintro z ⟨hz,hl⟩
        rcases Finset.mem_insert.mp hl with e|mem
        · exact Or.inr ⟨hz,e⟩
        · exact Or.inl ⟨hz,mem⟩
      rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
      exact (p.kappa_mono inc (Set.Subset.refl _)).trans
        ((p.kappa_subadd _ _ _).trans (Nat.add_le_add ih (low i)))
  have e : S Finset.univ = W := by ext; simp [S]
  have h := bound Finset.univ
  rw [e,Finset.card_univ] at h
  exact big.not_ge h
abbrev ChoiceLabel (r t : ℕ) := (Fin r × Bool) × Finset (Fin t)
theorem commonLarge {t q : ℕ} (hr : 0 < r) (ht : r*2*q <= t)
    (p : Blocks g r) (W : Set p.B) (U : Set g.V)
    (f : p.B -> Fin t -> Fin r × Bool) (b : ℕ)
    (big : Fintype.card (ChoiceLabel r t)*b < p.κ W U) :
    ∃ W'⊆W,b < p.κ W' U ∧
      ∃ z : Fin r × Bool, ∃ D : Finset (Fin t),q <= D.card ∧
        ∀ x ∈ W', ∀ j ∈ D,f x j = z := by
  classical
  choose z D large same using fun x => commonChoice hr ht (f x)
  obtain ⟨i,h⟩ := kappaPartition p W U (fun x => (z x,D x)) b big
  let W' := {x | x ∈ W /\ (z x,D x) = i}
  have ne : W'.Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro e
    have h' : b < p.κ W' U := h
    rw [e] at h'
    exact h'.not_ge ((p.kappa_rows _ _).trans (by simp [chi_zero]))
  obtain ⟨x,hx⟩ := ne
  refine ⟨W',fun _ h => h.1,h,z x,D x,large x,?_⟩
  intro y hy j hj
  have eq : (z y,D y) = (z x,D x) := hy.2.trans hx.2.symm
  obtain ⟨hz,hd⟩ := Prod.mk.inj eq
  rw [← hz]
  exact same y j (hd.symm ▸ hj)
def Homogeneous {t : ℕ} (p : Blocks g r) (label : p.B -> Fin t -> Fin r × Bool)
    (W : Set p.B) (z : Fin r × Bool) (D : Finset (Fin t)) : Prop :=
  ∀ x ∈ W, ∀ j ∈ D,label x j = z
theorem matchingRows (p : Blocks g r) [Finite p.B]
    (J : p.B -> Finset A) (U : Set g.V) (W : Set p.B) (i : Fin r) (n b : ℕ)
    (big : n+b < p.κ W U)
    (good : p.κ W {x | x ∈ U /\ mat J (W∩p.slice i x) <= n} <= b) :
    ∃ Y⊆U,n < χ g.G Y /\ ∀ x ∈ Y,n < mat J (W∩p.slice i x) := by
  let Y := {x | x ∈ U /\ n < mat J (W∩p.slice i x)}
  let L := {x | x ∈ U /\ mat J (W∩p.slice i x) <= n}
  have sub : U⊆Y∪L := fun x hx =>
    (lt_or_ge n (mat J (W∩p.slice i x))).imp (fun ht => ⟨hx,ht⟩) (fun ht => ⟨hx,ht⟩)
  refine ⟨Y,fun x hx => hx.1, ?_,fun x hx => hx.2⟩
  have low : p.κ W Y <= χ g.G Y :=
    (p.kappa_rows _ _).trans (chi_mono _ fun _ h => h.1)
  exact lt_of_not_ge fun h => big.not_ge
    ((p.kappa_mono (Set.Subset.refl _) sub).trans
      ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add (low.trans h) good)))
theorem commonPools {F : Graph -> Prop} (hd : 2 <= d) (c : Cover F h) (σ M : ℕ) :
    ∃ n, ∀ g,F g -> ∀ (r : ℕ) (p : Blocks g r) [Finite p.B] (w : ℕ -> ℕ),
      p.Regular σ w -> ∀ U⊆p.X, ∀ (W : Set p.B) {A : Type} (J : p.B -> Finset A)
      (t q b : ℕ) (label : p.B -> Fin t -> Fin r × Bool),
      0 < r -> r*2*q <= t -> Fintype.card (ChoiceLabel r t)*(n+b) < p.κ W U →
      (∀ W'⊆W, ∀ (z : Fin r × Bool) (D : Finset (Fin t)),
        q <= D.card -> Homogeneous p label W' z D →
        p.κ W' {x | x ∈ U /\ mat J (W'∩p.slice z.1 x) <= n} <= b) →
      ∃ W'⊆W, ∃ Y⊆U, ∃ (z : Fin r × Bool) (D : Finset (Fin t)),
        q <= D.card /\ Homogeneous p label W' z D ∧
        Nonempty (TopPools p Y W' z.1 J d h M) := by
  obtain ⟨n,hn⟩ := topThreshold hd c σ M
  refine ⟨n,?_⟩
  intro g hg r p _ w reg U sub W A J t q b label hr ht big good
  obtain ⟨W',hw,large,z,D,hd',flat⟩ := commonLarge hr ht p W U label (n+b) big
  obtain ⟨Y,hy,by',quality⟩ := matchingRows p J U W' z.1 n b large (good W' hw z D hd' flat)
  exact ⟨W',hw,Y,hy,z,D,hd',flat,hn _ hg _ _ w reg Y (hy.trans sub) z.1 W' J by' quality⟩
theorem traceLoss (p : Blocks g r) [Finite p.B] (J : p.B -> Finset A)
    (W : Set p.B) (U : Set g.V) (s e : ℕ)
    (width : ∀ b,(J b).card <= s) (ne : ∀ b ∈ W,(J b).Nonempty)
    (trace : ∀ a,p.κ {b | b ∈ W /\ a ∈ J b} U <= e) :
    p.κ W U <= mat J W * s * e := by
  classical
  obtain ⟨D,hd,he⟩ := matWitness J W
  let S := D.biUnion J
  have hit (b) (hb : b ∈ W) : ¬ Disjoint (J b) S := by
    intro dis
    have nmem : b ∉ D := by
      intro mem
      obtain ⟨x,hx⟩ := ne b hb
      exact Finset.disjoint_left.mp dis hx (Finset.mem_biUnion.mpr ⟨b,mem,hx⟩)
    have valid : Eligible J W (insert b D) := by
      constructor
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact hb
        · exact hd.1 hx
      · intro i hi j hj ij
        rcases Finset.mem_insert.mp hi with rfl|mi <;>
          rcases Finset.mem_insert.mp hj with rfl|mj
        · exact (ij rfl).elim
        · exact dis.mono_right (Finset.subset_biUnion_of_mem J mj)
        · exact (dis.mono_right (Finset.subset_biUnion_of_mem J mi)).symm
        · exact hd.2 i mi j mj ij
    have bound := matBound J valid
    rw [Finset.card_insert_of_notMem nmem,he] at bound
    omega
  let V := fun T : Finset A => {b | b ∈ W /\ ¬ Disjoint (J b) T}
  have bound (T : Finset A) : p.κ (V T) U <= T.card*e := by
    induction T using Finset.induction_on with
    | empty =>
      have ev : V ∅ = ∅ := by ext; simp [V]
      rw [ev]
      exact (p.kappa_rows _ _).trans (by simp [chi_zero])
    | @insert x T hn ih =>
      have inc : V (insert x T)⊆V T∪{b | b ∈ W /\ x ∈ J b} := by
        rintro b ⟨hb,ht⟩
        obtain ⟨a,ha,ha'⟩ := Finset.not_disjoint_iff.mp ht
        rcases Finset.mem_insert.mp ha' with rfl|ha'
        · exact Or.inr ⟨hb,ha⟩
        · exact Or.inl ⟨hb,Finset.not_disjoint_iff.mpr ⟨a,ha,ha'⟩⟩
      rw [Finset.card_insert_of_notMem hn,Nat.succ_mul]
      exact (p.kappa_mono inc (Set.Subset.refl _)).trans
        ((p.kappa_subadd _ _ _).trans (Nat.add_le_add ih (trace x)))
  have inc : W⊆V S := fun b hb => ⟨hb,hit b hb⟩
  rw [← he]
  exact (p.kappa_mono inc (Set.Subset.refl _)).trans ((bound S).trans
    (Nat.mul_le_mul_right e (RoundData.sizeUnion D J s width)))
theorem commonStarPool {t q : ℕ} (hr : 0 < r) (ht : r*2*q <= t)
    (p : Blocks g r) [Finite p.B] (W : Set p.B) (U : Set g.V)
    (J : p.B -> Finset A) (label : p.B -> Fin t -> Fin r × Bool) (s e M : ℕ)
    (width : ∀ b,(J b).card <= s) (ne : ∀ b ∈ W,(J b).Nonempty)
    (trace : ∀ a,p.κ {b | b ∈ W /\ a ∈ J b} U <= e)
    (big : Fintype.card (ChoiceLabel r t)*(M*s*e) < p.κ W U) :
    ∃ P : Finset p.B, ↑P⊆W /\ M < P.card /\ Separated J P ∧
      ∃ z : Fin r × Bool, ∃ D : Finset (Fin t),q <= D.card /\ Homogeneous p label P z D := by
  obtain ⟨W',sub,high,z,D,hd,flat⟩ := commonLarge hr ht p W U label _ big
  have trace' (a) : p.κ {b | b ∈ W' /\ a ∈ J b} U <= e :=
    le_trans (p.kappa_mono (W' := {b | b ∈ W /\ a ∈ J b}) (fun b hb => ⟨sub hb.1,hb.2⟩) (Set.Subset.refl _)) (trace a)
  obtain ⟨P,hP,eq⟩ := matWitness J W'
  refine ⟨P,hP.1.trans sub,?_,hP.2,z,D,hd,fun b hb => flat b (hP.1 hb)⟩
  rw [eq]
  exact lt_of_not_ge fun h => high.not_ge
    ((traceLoss p J W' U s e width (fun b hb => ne b (sub hb)) trace').trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)))
structure StarSurvivors {F : Graph -> Prop} {σ K : ℕ} {w : ℕ -> ℕ}
    (s : FailedC F (d+1) 1 r σ K w) (k : ℕ) where
  j : ℕ
  t : ℕ
  rounds : r*2*(k+d).choose k <= t
  W : Set (s.p j).B
  U : Set (s.g j).V
  A : Type
  J : (s.p j).B -> Finset A
  label : (s.p j).B -> Fin t -> Fin r × Bool
  len : ℕ
  e : ℕ
  M : ℕ
  width : ∀ b,(J b).card <= len
  names : ∀ b ∈ W,(J b).Nonempty
  trace : ∀ a,(s.p j).κ {b | b ∈ W /\ a ∈ J b} U <= e
  large : Fintype.card (ChoiceLabel r t)*(M*len*e) < (s.p j).κ W U
  assemble : ∀ P : Finset (s.p j).B, ↑P⊆W -> M < P.card -> Separated J P →
    ∀ (z : Fin r × Bool) (D : Finset (Fin t)),(k+d).choose k <= D.card →
    Homogeneous (s.p j) label P z D →
      ∃ a : RoundData (s.p j) ((k+d).choose k) 1 K,
        a.position = z.1 /\ (∀ i,a.pool i = P) /\ (∀ i,a.leaf i) /\ a.Kinds
structure HighSurvivors {F : Graph -> Prop} {σ K : ℕ} {w : ℕ -> ℕ}
    (s : FailedC F d (h+2) r σ K w) (M n : ℕ) where
  j : ℕ
  t : ℕ
  rounds : r*2*d^(h+2) <= t
  W : Set (s.p j).B
  U : Set (s.g j).V
  sub : U⊆(s.p j).X
  A : Type
  J : (s.p j).B -> Finset A
  label : (s.p j).B -> Fin t -> Fin r × Bool
  b : ℕ
  large : Fintype.card (ChoiceLabel r t)*(n+b) < (s.p j).κ W U
  good : letI := (s.p j).fin
         ∀ W'⊆W, ∀ (z : Fin r × Bool) (D : Finset (Fin t)),d^(h+2) <= D.card →
           Homogeneous (s.p j) label W' z D →
           (s.p j).κ W' {x | x ∈ U /\ mat J (W'∩(s.p j).slice z.1 x) <= n} <= b
  assemble : ∀ W'⊆W, ∀ Y⊆U, ∀ (z : Fin r × Bool) (D : Finset (Fin t)),
    d^(h+2) <= D.card -> Homogeneous (s.p j) label W' z D →
    ∀ top : TopPools (s.p j) Y W' z.1 J d h M,
      ∃ u m, ∃ a : RoundData (s.p j) u m K,a.position = z.1 /\ a.top = top.top ∧
        a.Kinds /\ Nonempty (a.Template d (h+2)) ∧
        ∀ l l',a.leaf l -> ∀ b ∈ a.pool (a.owner l), ∀ c ∈ a.pool (a.owner l'),
          ¬ (s.g j).G.Adj (a.value l b) (a.value l' c)
structure RecordConstruction (F : Graph -> Prop) (k : ℕ) : Prop where
  low : ∀ d : ℕ,2 <= d+1 -> ∀ r : ℕ,0 < r -> ∀ σ K w,
    ∀ s : FailedC F (d+1) 1 r σ K w,s.Escape -> Vertex F 1 -> Cover F 0 →
      Nonempty (StarSurvivors s k)
  high : ∀ h d : ℕ,2 <= d -> ∀ r : ℕ,0 < r -> ∀ σ K w,
    ∀ s : FailedC F d (h+2) r σ K w,s.Escape →
      Vertex F (h+2) -> Vertex F h -> Cover F (h+1) -> Cover F h →
      ∃ M, ∀ n,Nonempty (HighSurvivors s M n)
theorem extractFromRecords {F : Graph -> Prop} {k : ℕ}
    (recData : RecordConstruction F k) : ExtractRounds F k := by
  constructor
  · intro d hd r hr σ K w s esc v c
    obtain ⟨a⟩ := recData.low d hd r hr σ K w s esc v c
    let := (s.p a.j).fin
    obtain ⟨P,hp,big,sep,z,D,hD,flat⟩ := commonStarPool hr a.rounds (s.p a.j) a.W a.U
      a.J a.label a.len a.e a.M a.width a.names a.trace a.large
    obtain ⟨R,_,_,leaf,kinds⟩ := a.assemble P hp big sep z D hD flat
    exact ⟨a.j,_,le_rfl,R,leaf,kinds⟩
  · intro h d hd r hr σ K w s esc v v' c c'
    obtain ⟨M,req⟩ := recData.high h d hd r hr σ K w s esc v v' c c'
    obtain ⟨n,ready⟩ := commonPools hd c' σ M
    obtain ⟨a⟩ := req n
    let := (s.p a.j).fin
    obtain ⟨W',hw,Y,hy,z,D,hD,flat,⟨top⟩⟩ := ready _ (s.member a.j) r _ w
      (s.reg a.j) a.U a.sub a.W a.J _ _ _ a.label hr a.rounds a.large a.good
    obtain ⟨u,m,R,_,_,kind,template,del⟩ := a.assemble W' hw Y hy z D hD flat top
    exact ⟨a.j,u,m,R,kind,template,del⟩
end GS
end M3
section M4
namespace GS
open SimpleGraph
open scoped Classical
noncomputable section
structure BipHost where
  g : Graph
  side : g.V -> Bool
  split : ∀ {x y},g.G.Adj x y -> side x ≠ side y
  mass : Bool -> Set g.V -> ℕ
  empty : ∀ d,mass d ∅ = 0
  mono : ∀ d,Monotone (mass d)
  subadd : ∀ d X Y,mass d (X∪Y) <= mass d X + mass d Y
abbrev BipHost.V (p : BipHost) := p.g.V
abbrev BipHost.Edges (p : BipHost) := Set (p.V × p.V)
def BipHost.all (p : BipHost) : p.Edges := {z | p.g.G.Adj z.1 z.2}
def BipHost.limited (p : BipHost) (a : ℕ) :=
  ∀ d x,p.mass d {y | p.side y = d /\ p.g.G.Adj x y} <= a
def BipHost.meets (p : BipHost) (F : p.Edges) (r : ℕ) :=
  ∃ (A : Type) (L : p.V -> Finset A),(∀ x,(L x).card <= r) ∧
    (∀ a, ∃ d,p.mass d {x | p.side x = d /\ a ∈ L x} <= r) ∧
    (∀ z ∈ F, ¬ Disjoint (L z.1) (L z.2))
def BipFamily {W : Type} (T : SimpleGraph W) (a : ℕ) (p : BipHost) :=
  (¬ T ⊴ p.g.G) /\ p.limited a
def BipartiteLists {W : Type} (T : SimpleGraph W) (a : ℕ) : Prop :=
  ∃ b, ∀ p,BipFamily T a p -> p.meets p.all b
end
end GS
end M4
section M5
namespace GS
namespace Positions
open SimpleGraph
open scoped Classical
noncomputable section
variable {g : Graph} {r d h k σ K : ℕ} {p : Blocks g r} {w : ℕ -> ℕ}
    {F : Graph -> Prop}
def good (p : Blocks g r) (L : Finset (Fin r)) (x : g.V) : Set p.B :=
  {b | ∃ i ∈ L,b ∈ p.slice i x}
def TwoLists (p : Blocks g r) (W : Set p.B) (U : Set g.V)
    (R : p.B -> g.V -> Prop) (t : ℕ) : Prop :=
  ∃ (A : Type) (I : p.B -> Finset A) (D : g.V -> Finset A),
    (∀ b,(I b).card <= t) /\ (∀ x,(D x).card <= t) ∧
    (∀ a,p.κ {b | b ∈ W /\ a ∈ I b} U <= t \/ χ g.G {x | x ∈ U /\ a ∈ D x} <= t) ∧
    ∀ b ∈ W, ∀ x ∈ U,R b x -> ¬ Disjoint (I b) (D x)
variable {W : Set p.B} {U : Set g.V} {R S : p.B -> g.V -> Prop} {t v : ℕ}
theorem restrictLists (a : TwoLists p W U R t) {W' : Set p.B} {U' : Set g.V}
    (sw : W'⊆W) (su : U'⊆U) : TwoLists p W' U' R t := by
  obtain ⟨A,I,D,wi,wd,tr,hit⟩ := a
  refine ⟨A,I,D,wi,wd,?_,fun b hb x hx => hit b (sw hb) x (su hx)⟩
  intro z
  rcases tr z with h|h
  · left
    exact le_trans (p.kappa_mono (show {b | b ∈ W' /\ z ∈ I b}⊆{b | b ∈ W /\ z ∈ I b}
      from fun b hb => ⟨sw hb.1,hb.2⟩) su) h
  · right
    exact le_trans (chi_mono _ (show {x | x ∈ U' /\ z ∈ D x}⊆{x | x ∈ U /\ z ∈ D x}
      from fun x hx => ⟨su hx.1,hx.2⟩)) h
theorem joint (a : TwoLists p W U R t) (b : TwoLists p W U S v) :
    TwoLists p W U (fun b x => R b x \/ S b x) (t+v) := by
  obtain ⟨A,I,D,wi,wd,tr,hit⟩ := a
  obtain ⟨B,J,E,wj,we,tr',hit'⟩ := b
  let plus : Finset A -> Finset B -> Finset (A ⊕ B) := fun (L : Finset A) (M : Finset B) =>
    L.map Function.Embedding.inl∪M.map Function.Embedding.inr
  refine ⟨A ⊕ B,fun b => plus (I b) (J b),fun x => plus (D x) (E x),?_,?_,?_,?_⟩
  · intro u
    exact (Finset.card_union_le _ _).trans (by simpa using Nat.add_le_add (wi u) (wj u))
  · intro x
    exact (Finset.card_union_le _ _).trans (by simpa using Nat.add_le_add (wd x) (we x))
  · rintro (z|z)
    · simpa [plus,GS.inlValue,GS.inrValue] using
        (tr z).imp (fun e => e.trans (Nat.le_add_right t v)) (fun e => e.trans (Nat.le_add_right t v))
    · simpa [plus,GS.inlValue,GS.inrValue] using
        (tr' z).imp (fun e => e.trans (Nat.le_add_left v t)) (fun e => e.trans (Nat.le_add_left v t))
  · rintro u hu x hx (hr|hs)
    · obtain ⟨z,hi,hd⟩ := Finset.not_disjoint_iff.mp (hit _ hu _ hx hr)
      exact Finset.not_disjoint_iff.mpr ⟨Sum.inl z,by simp [plus,hi],
        by simp [plus,hd]⟩
    · obtain ⟨z,hj,he⟩ := Finset.not_disjoint_iff.mp (hit' _ hu _ hx hs)
      exact Finset.not_disjoint_iff.mpr ⟨Sum.inr z,by simp [plus,hj],
        by simp [plus,he]⟩
theorem weaken (a : TwoLists p W U R t)
    (inc : ∀ b ∈ W, ∀ x ∈ U,S b x -> R b x) : TwoLists p W U S t := by
  obtain ⟨A,I,D,wi,wd,tr,hit⟩ := a
  exact ⟨A,I,D,wi,wd,tr,fun b hb x hx h => hit b hb x hx (inc b hb x hx h)⟩
theorem emptyRelation (p : Blocks g r) (W : Set p.B) (U : Set g.V) :
    TwoLists p W U (fun _ _ => False) 0 :=
  ⟨Empty,fun _ => ∅,fun _ => ∅,by simp,by simp,by simp,by simp⟩
def lost (p : Blocks g r) (L : Finset (Fin r)) (b : p.B) (x : g.V) :=
  b ∈ p.support x /\ b ∉ good p L x
theorem removePosition [Finite p.B] {A : Type} (L : Finset (Fin r)) (i : Fin r)
    (a : TwoLists p W U (lost p L) t) (J : p.B -> Finset A)
    (width : ∀ b,(J b).card <= v) (ne : ∀ b ∈ W,(J b).Nonempty)
    (trace : ∀ z,p.κ {b | b ∈ W /\ z ∈ J b} U <= v)
    (n : ℕ) (short : ∀ x ∈ U,mat J (W∩p.slice i x) <= n) :
    TwoLists p W U (lost p (L.erase i)) (t+(v+n*v)) := by
  have lists : TwoLists p W U (fun b x => b ∈ p.slice i x) (v+n*v) := by
    have aux (x : g.V) : ∃ D : Finset A,D.card <= n*v ∧
        (x ∈ U -> ∀ b ∈ W∩p.slice i x, ¬ Disjoint (J b) D) := by
      by_cases hx : x ∈ U
      · obtain ⟨D,hd,eq⟩ := matWitness J (W∩p.slice i x)
        refine ⟨D.biUnion J,(RoundData.sizeUnion D J _ width).trans
          (Nat.mul_le_mul_right _ (eq.le.trans (short x hx))),?_⟩
        intro _ b hb dis
        have nmem : b ∉ D := by
          intro mem
          obtain ⟨z,hz⟩ := ne b hb.1
          exact Finset.disjoint_left.mp dis hz (Finset.mem_biUnion.mpr ⟨b,mem,hz⟩)
        have valid : Eligible J (W∩p.slice i x) (insert b D) := by
          constructor
          · intro u hu
            rcases Finset.mem_insert.mp hu with rfl|hu
            · exact hb
            · exact hd.1 hu
          · intro s hs l hl sl
            rcases Finset.mem_insert.mp hs with rfl|ms <;>
              rcases Finset.mem_insert.mp hl with rfl|ml
            · exact (sl rfl).elim
            · exact dis.mono_right (Finset.subset_biUnion_of_mem J ml)
            · exact (dis.mono_right (Finset.subset_biUnion_of_mem J ms)).symm
            · exact hd.2 s ms l ml sl
        have bound := matBound J valid
        rw [Finset.card_insert_of_notMem nmem,eq] at bound
        omega
      · exact ⟨∅,by simp,fun h => (hx h).elim⟩
    choose D wd sd using aux
    exact ⟨A,J,D,fun b => (width b).trans (Nat.le_add_right _ _),
      fun x => (wd x).trans (Nat.le_add_left _ _),
      fun z => Or.inl ((trace z).trans (Nat.le_add_right _ _)),
      fun b hb x hx he => sd x hx b ⟨hb,he⟩⟩
  apply weaken (joint a lists)
  rintro b hb x hx ⟨hs,hg⟩
  apply or_iff_not_imp_right.mpr
  intro hn
  exact ⟨hs,fun h => by
    obtain ⟨j,hj,hadj⟩ := h
    by_cases he : j = i
    · subst j; exact hn hadj
    exact hg ⟨j,Finset.mem_erase.mpr ⟨he,hj⟩,hadj⟩⟩
variable (s : FailedC F d h r σ K w)
def BoundedDescriptions : Prop :=
  ∀ t E, ∃ n, ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V),U⊆(s.p i).X →
    ∀ R,TwoLists (s.p i) W U R t →
    (∀ x ∈ U,(s.p i).ρ {b | b ∈ W∩(s.p i).support x /\ ¬ R b x} <= E) →
    (s.p i).κ W U <= n
theorem boundedDescriptions (her : ∀ g,F g -> ∀ S,F (g.sub S))
    (ver : Vertex F h) (hd : 2 <= d) (hr : 0 < r) : BoundedDescriptions s := by
  intro t E
  obtain ⟨n,bd⟩ := lemma8 her ver hd r t t t E σ K hr w
  refine ⟨n,?_⟩
  rintro i W U sub R ⟨A,I,D,wi,wd,tr,hit⟩ err
  apply ((s.p i).kappa_le _ _ _).mpr
  have rem : ∀ x ∈ U,(s.p i).ρ
      {b | b ∈ W∩(s.p i).support x /\ Disjoint (I b) (D x)} <= E := by
    intro x hx
    refine le_trans ((s.p i).mono ?_) (err x hx)
    exact fun b hb => ⟨hb.1,fun e => hit b hb.1.1 x hx e hb.2⟩
  exact bd ⟨_,s.member i,s.p i,U,sub,W,A,I,D,wi,wd,
    fun z => (tr z).imp_left (((s.p i).kappa_le _ _ _).mp),rem⟩ (s.reg i) (s.fails i)
def Rich (L : Finset (Fin r)) (t : ℕ) :=
  ∀ n, ∃ i, ∃ W : Set (s.p i).B, ∃ U : Set (s.g i).V,U⊆(s.p i).X ∧
    TwoLists (s.p i) W U (lost (s.p i) L) t /\ n < (s.p i).κ W U
theorem richInitial : Rich s Finset.univ 0 := by
  intro i
  refine ⟨i,Set.univ,(s.p i).X,Set.Subset.refl _,weaken (emptyRelation _ _ _) ?_,?_⟩
  · rintro b _ x _ ⟨⟨j,hj⟩,hn⟩
    exact hn ⟨j,Finset.mem_univ j,hj⟩
  · apply ((s.p i).kappa_large _ _ _).mpr
    refine ⟨_,Set.Subset.refl _,s.large i,?_⟩
    intro x hx
    rw [Set.univ_inter]
    exact s.support i x hx
theorem richNonempty (bd : BoundedDescriptions s) {L : Finset (Fin r)}
    (rich : Rich s L t) : L.Nonempty := by
  obtain ⟨n,hn⟩ := bd t 0
  obtain ⟨i,W,U,sub,ls,big⟩ := rich n
  by_contra hem
  apply big.not_ge
  apply hn i W U sub _ ls
  intro x _
  refine ((s.p i).card _).trans ?_
  have no : {b | b ∈ W∩(s.p i).support x /\ ¬ lost (s.p i) L b x} = ∅ := by
    ext b
    exact iff_of_false (fun hb => hb.2 ⟨hb.1.2,fun ⟨j,hj,_⟩ => hem ⟨j,hj⟩⟩) id
  rw [no,Set.ncard_empty]
def GoodBounds (L : Finset (Fin r)) (t v n b : ℕ) : Prop :=
  ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V),U⊆(s.p i).X →
    TwoLists (s.p i) W U (lost (s.p i) L) t →
    ∀ j ∈ L, ∀ {A : Type} (J : (s.p i).B -> Finset A),(∀ u,(J u).card <= v) →
    (∀ u ∈ W,(J u).Nonempty) -> (∀ z,(s.p i).κ {u | u ∈ W /\ z ∈ J u} U <= v) →
    letI := (s.p i).fin
    (s.p i).κ W {x | x ∈ U /\ mat J (W∩(s.p i).slice j x) <= n} <= b
def GoodEscape (L : Finset (Fin r)) (t : ℕ) : Prop :=
  ∀ v E, ∃ n, ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V),U⊆(s.p i).X →
    TwoLists (s.p i) W U (lost (s.p i) L) t →
    (∀ x ∈ U,n < (s.p i).ρ (W∩(s.p i).support x)) →
    ∀ {A : Type} (J : (s.p i).B -> Finset A),(∀ b,(J b).card <= v) →
    (∀ z,(s.p i).κ {b | b ∈ W /\ z ∈ J b} U <= v) →
    χ (s.g i).G {x | x ∈ U /\ ∃ D : Finset A,D.card <= v ∧
      (s.p i).ρ {b | b ∈ W∩good (s.p i) L x /\ Disjoint (J b) D} <= E} <= n
theorem goodEscape (bd : BoundedDescriptions s) (L : Finset (Fin r)) (t : ℕ) :
    GoodEscape s L t := by
  intro v E
  obtain ⟨n,bound⟩ := bd (t+v) E
  refine ⟨n,?_⟩
  intro i W U sub ls big A J width tr
  let Y := {x | x ∈ U /\ ∃ D : Finset A,D.card <= v ∧
    (s.p i).ρ {b | b ∈ W∩good (s.p i) L x /\ Disjoint (J b) D} <= E}
  have sy : Y⊆U := fun _ hx => hx.1
  have aux (x : (s.g i).V) : ∃ D : Finset A,D.card <= v /\ (x ∈ Y →
      (s.p i).ρ {b | b ∈ W∩good (s.p i) L x /\ Disjoint (J b) D} <= E) := by
    by_cases hx : x ∈ Y
    · obtain ⟨D,hd,he⟩ := hx.2
      exact ⟨D,hd,fun _ => he⟩
    · exact ⟨∅,by simp,fun h => (hx h).elim⟩
  choose D wd err using aux
  have neu : TwoLists (s.p i) W U (fun b x => ¬ Disjoint (J b) (D x)) v :=
    ⟨A,J,D,width,wd,fun z => Or.inl (tr z),fun _ _ _ _ e => e⟩
  have joined := restrictLists (joint ls neu) (Set.Subset.refl _) sy
  have small : (s.p i).κ W Y <= n := by
    apply bound i W Y (sy.trans sub) _ joined
    intro x hx
    refine le_trans ((s.p i).mono ?_) (err x hx)
    intro b hb
    exact ⟨⟨hb.1.1,Classical.byContradiction fun no => hb.2 (.inl ⟨hb.1.2,no⟩)⟩,
      Classical.byContradiction fun no => hb.2 (.inr no)⟩
  exact le_of_not_gt fun gt => small.not_gt (((s.p i).kappa_large W Y n).mpr
    ⟨Y,Set.Subset.refl _,gt,fun x hx => big x hx.1⟩)
structure GoodSet (L : Finset (Fin r)) (t : ℕ) : Prop where
  ne : L.Nonempty
  rich : Rich s L t
  bound : ∀ v n, ∃ b,GoodBounds s L t v n b
  escape : GoodEscape s L t
theorem chooseGood (bd : BoundedDescriptions s) : ∃ L t,GoodSet s L t := by
  let Q := Finset.univ.filter (fun L : Finset (Fin r) => ∃ t,Rich s L t)
  have all : Finset.univ ∈ Q :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,0,richInitial s⟩
  obtain ⟨L,hl,mn⟩ := Q.exists_min_image Finset.card ⟨_,all⟩
  obtain ⟨t,rich⟩ := (Finset.mem_filter.mp hl).2
  refine ⟨L,t,richNonempty s bd rich,rich,?_,goodEscape s bd L t⟩
  intro v n
  let u := t+(v+n*v)
  have one (j : Fin r) : ∃ b,j ∈ L -> ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V),
      U⊆(s.p i).X -> TwoLists (s.p i) W U (lost (s.p i) (L.erase j)) u →
      (s.p i).κ W U <= b := by
    by_cases hj : j ∈ L
    · have nope : ¬ Rich s (L.erase j) u := by
        intro h
        exact (Finset.card_erase_lt_of_mem hj).not_ge
          (mn _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,h⟩))
      unfold Rich at nope
      push Not at nope
      obtain ⟨b,hb⟩ := nope
      exact ⟨b,fun _ => hb⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  choose b hb using one
  refine ⟨L.sup b,?_⟩
  intro i W U sub ls j hj A J width ne tr
  let := (s.p i).fin
  let Y := {x | x ∈ U /\ mat J (W∩(s.p i).slice j x) <= n}
  have sy : Y⊆U := fun _ hx => hx.1
  refine le_trans (hb j hj i W Y (sy.trans sub) ?_) (Finset.le_sup hj)
  exact removePosition L j (restrictLists ls (Set.Subset.refl _) sy) J width ne
    (fun z => ((s.p i).kappa_mono (Set.Subset.refl _) sy).trans (tr z)) n (fun _ hx => hx.2)
def pre {A : Type} {Y : Set g.V} (S : Set A) (f : A -> g.V) (D : Set Y) : Set A :=
  {a | a ∈ S /\ ∃ h : f a ∈ Y,(⟨f a,h⟩ : Y) ∈ D}
theorem preMono {A : Type} {Y : Set g.V} {S : Set A} {f : A -> g.V} {D E : Set Y}
    (sub : D⊆E) : pre (g := g) S f D⊆pre S f E :=
  fun _ ha => ⟨ha.1,ha.2.imp fun _ h => sub h⟩
theorem preUnion {A : Type} {Y : Set g.V} (S : Set A) (f : A -> g.V) (D E : Set Y) :
    pre (g := g) S f (D∪E) = pre S f D∪pre S f E := by
  ext x
  simp only [pre,Set.mem_ofPred_eq,Set.mem_union,exists_or,and_or_left]
variable {V : Type} {T : SimpleGraph V} {β : ℕ -> ℕ}
set_option maxHeartbeats 700000 in
theorem oneSlot (norm : Normal T k F β) (hg : F g)
    {a c : ℕ} (bound : ∀ q,BipFamily T (max a σ) q -> q.meets q.all c)
    (sub : U⊆p.X) (reg : p.Regular σ w) (i : Fin r)
    (f : g.V -> g.V) (inside : ∀ x ∈ U,f x ∈ p.X)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ g.G.Adj (f x) (f y))
    (limited : ∀ b ∈ W, χ g.G {x | x ∈ U /\ g.G.Adj (f x) (p.pos (b,i))} <= a) :
    TwoLists p W U (fun b x => g.G.Adj (f x) (p.pos (b,i))) c := by
  let z := fun b => p.pos (b,i)
  let Y := f '' U∪z '' W
  let side := fun y : Y => decide (y.val ∈ p.X)
  have sideF (x : g.V) (hx : x ∈ U) (h : f x ∈ Y) : side ⟨f x,h⟩ = true :=
    decide_eq_true (inside x hx)
  have sideZ (b : p.B) (h : z b ∈ Y) : side ⟨z b,h⟩ = false :=
    decide_eq_false (p.outside _)
  have split : ∀ {x y : Y},(g.sub Y).G.Adj x y -> side x ≠ side y := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ e
    change g.G.Adj x y at e
    obtain ⟨u,hu,rfl⟩|⟨b,hb,rfl⟩ := hx
    · obtain ⟨v,hv,rfl⟩|⟨b,hb,rfl⟩ := hy
      · exact (ind u hu v hv e).elim
      · rw [sideF u hu (.inl ⟨u,hu,rfl⟩),sideZ b (.inr ⟨b,hb,rfl⟩)]
        decide
    · obtain ⟨v,hv,rfl⟩|⟨c,hc,rfl⟩ := hy
      · rw [sideZ b (.inr ⟨b,hb,rfl⟩),sideF v hv (.inl ⟨v,hv,rfl⟩)]
        decide
      · exact (p.independent i b c e).elim
  let mass := fun (d : Bool) (D : Set Y) =>
    if d then χ g.G (pre (g := g) U f D) else p.κ (pre (g := g) W z D) U
  let q : BipHost :=
    ⟨g.sub Y,side,split,mass,by
      intro d
      change mass d (∅ : Set Y) = 0
      cases d
      · apply Nat.eq_zero_of_le_zero
        exact (p.kappa_rows _ _).trans (by simp [pre,chi_zero])
      · simp [mass,pre,chi_zero],
    by
      intro d D E sub'
      cases d
      · exact p.kappa_mono (preMono (g := g) sub') (Set.Subset.refl _)
      · exact chi_mono _ (preMono (g := g) sub'),
    by
      intro d D E
      change mass d ((D : Set Y)∪E) <= _
      cases d
      · change p.κ (pre (g := g) W z (D∪E)) U <= _
        rw [preUnion (g := g) W z D E]
        exact p.kappa_subadd _ _ _
      · change χ g.G (pre (g := g) U f (D∪E)) <= _
        rw [preUnion (g := g) U f D E]
        exact chi_union _ _ _⟩
  have lim : q.limited (max a σ) := by
    intro d x
    cases d
    · change p.κ (pre (g := g) W z {y : Y | side y = false /\ g.G.Adj x.val y.val}) U <= _
      refine le_trans (p.kappa_rows _ _) ?_
      rcases x with ⟨x,hx⟩
      change g.V at x
      change x ∈ Y at hx
      obtain ⟨u,hu,rfl⟩|⟨b,hb,rfl⟩ := hx
      · refine (chi_mono _ ?_).trans ((reg.1 _ (inside _ hu)).trans (le_max_right a σ))
        rintro y ⟨hy,c,⟨_,_,_,e⟩,hc⟩
        exact ⟨sub hy,c,⟨i,e⟩,hc⟩
      · refine le_trans (chi_mono _ (U := ∅) ?_) (by simp [chi_zero])
        rintro y ⟨hy,c,⟨_,_,_,e⟩,hc⟩
        exact (p.independent i b c e).elim
    · change χ g.G (pre (g := g) U f {y : Y | side y = true /\ g.G.Adj x.val y.val}) <= _
      rcases x with ⟨x,hx⟩
      change g.V at x
      change x ∈ Y at hx
      obtain ⟨u,hu,rfl⟩|⟨b,hb,rfl⟩ := hx
      · refine le_trans (chi_mono _ (U := ∅) ?_) (by simp [chi_zero])
        rintro y ⟨hy,_,_,e⟩
        exact (ind _ hu _ hy e).elim
      · refine (chi_mono _ ?_).trans ((limited b hb).trans (le_max_left a σ))
        rintro y ⟨hy,_,_,e⟩
        exact ⟨hy,e.symm⟩
  obtain ⟨A,L,wl,tr,hit⟩ := bound q ⟨norm.free _ (norm.hereditary _ hg Y),lim⟩
  have zy (b : p.B) (hb : b ∈ W) : z b ∈ Y := Or.inr ⟨b,hb,rfl⟩
  have fy (x : g.V) (hx : x ∈ U) : f x ∈ Y := Or.inl ⟨x,hx,rfl⟩
  let I := fun b => if h : b ∈ W then L ⟨z b,zy b h⟩ else ∅
  let D := fun x => if h : x ∈ U then L ⟨f x,fy x h⟩ else ∅
  refine ⟨A,I,D,?_,?_,?_,?_⟩
  · intro b
    dsimp only [I]
    split
    · exact wl _
    · simp
  · intro x
    dsimp only [D]
    split
    · exact wl _
    · simp
  · intro a
    obtain ⟨d,hd⟩ := tr a
    cases d
    · left
      refine le_trans (p.kappa_mono ?_ (Set.Subset.refl _)) hd
      rintro b ⟨hb,ha⟩
      simp only [I,dif_pos hb] at ha
      exact ⟨hb,zy b hb,sideZ _ _,ha⟩
    · right
      refine le_trans (chi_mono _ ?_) hd
      rintro x ⟨hx,ha⟩
      simp only [D,dif_pos hx] at ha
      exact ⟨hx,fy x hx,sideF x hx _,ha⟩
  · intro b hb x hx e
    simp only [I,D,dif_pos hb,dif_pos hx]
    exact hit (⟨z b,zy b hb⟩,⟨f x,fy x hx⟩) e.symm
theorem manyLists {A : Type} (D : Finset A) (R : A -> p.B -> g.V -> Prop)
    (ls : ∀ a ∈ D,TwoLists p W U (R a) t) :
    TwoLists p W U (fun b x => ∃ a ∈ D,R a b x) (D.card*t) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,zero_mul]
    exact weaken (emptyRelation _ _ _) (by simp)
  | @insert u D hu ih =>
    rw [Finset.card_insert_of_notMem hu,Nat.succ_mul]
    apply weaken (joint (ih fun a ha => ls _ (Finset.mem_insert_of_mem ha))
      (ls _ (Finset.mem_insert_self _ _)))
    rintro b _ x _ ⟨a,ha,e⟩
    rcases Finset.mem_insert.mp ha with rfl|h
    · exact Or.inr e
    · exact Or.inl ⟨a,h,e⟩
def BoundedSlots (L : Finset (Fin r)) (t : ℕ) : Prop :=
  ∀ m a E : ℕ, ∃ n, ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V),
    U⊆(s.p i).X -> TwoLists (s.p i) W U (lost (s.p i) L) t →
    ∀ f : Fin m -> (s.g i).V -> (s.g i).V,
      (∀ j, ∀ x ∈ U,f j x ∈ (s.p i).X) →
      (∀ j, ∀ x ∈ U, ∀ y ∈ U, ¬ (s.g i).G.Adj (f j x) (f j y)) →
      (∀ j l, ∀ b ∈ W, χ (s.g i).G
        {x | x ∈ U /\ (s.g i).G.Adj (f j x) ((s.p i).pos (b,l))} <= a) →
      (∀ x ∈ U,(s.p i).ρ {b | b ∈ W∩good (s.p i) L x ∧
        ∀ j,b ∉ (s.p i).support (f j x)} <= E) →
      (s.p i).κ W U <= n
theorem boundedSlots (norm : Normal T k F β) (lists : ∀ a,BipartiteLists T a)
    (bd : BoundedDescriptions s) (L : Finset (Fin r)) (t : ℕ) : BoundedSlots s L t := by
  intro m a E
  obtain ⟨c,ap⟩ := lists (max a σ)
  let D : Finset (Fin m × Fin r) := Finset.univ
  obtain ⟨n,hn⟩ := bd (t+D.card*c) E
  refine ⟨n,?_⟩
  intro i W U sub ls f fs ind lim rem
  let R := fun (z : Fin m × Fin r) b x =>
    (s.g i).G.Adj (f z.1 x) ((s.p i).pos (b,z.2))
  have sets : ∀ z ∈ D,TwoLists (s.p i) W U (R z) c := fun z _ =>
    oneSlot norm (s.member i) ap sub (s.reg i) z.2 (f z.1) (fs z.1) (ind z.1) (lim z.1 z.2)
  apply hn i W U sub _ (joint ls (manyLists D R sets))
  intro x hx
  refine le_trans ((s.p i).mono ?_) (rem x hx)
  intro b hb
  refine ⟨⟨hb.1.1,Classical.byContradiction fun hg =>
    hb.2 (Or.inl ⟨hb.1.2,hg⟩)⟩,?_⟩
  rintro j ⟨l,e⟩
  exact hb.2 (Or.inr ⟨(j,l),Finset.mem_univ _,e⟩)
structure PendingHigh (q : FailedC F d (h+2) r σ K w)
    (L : Finset (Fin r)) (t M n v b : ℕ) where
  j : ℕ
  m : ℕ
  rounds : r*2*d^(h+2) <= m
  W : Set (q.p j).B
  U : Set (q.g j).V
  sub : U⊆(q.p j).X
  stage : TwoLists (q.p j) W U (lost (q.p j) L) t
  A : Type
  J : (q.p j).B -> Finset A
  label : (q.p j).B -> Fin m -> Fin r × Bool
  uses : ∀ u ∈ W, ∀ l,(label u l).1 ∈ L
  width : ∀ u,(J u).card <= v
  names : ∀ u ∈ W,(J u).Nonempty
  traces : ∀ a,(q.p j).κ {u | u ∈ W /\ a ∈ J u} U <= v
  large : Fintype.card (ChoiceLabel r m)*(n+b) < (q.p j).κ W U
  assemble : ∀ W'⊆W, ∀ Y⊆U, ∀ (z : Fin r × Bool) (D : Finset (Fin m)),
    d^(h+2) <= D.card -> Homogeneous (q.p j) label W' z D →
    ∀ top : TopPools (q.p j) Y W' z.1 J d h M,
      ∃ u m, ∃ a : RoundData (q.p j) u m K,a.position = z.1 /\ a.top = top.top ∧
        a.Kinds /\ Nonempty (a.Template d (h+2)) ∧
        ∀ l l',a.leaf l -> ∀ b ∈ a.pool (a.owner l), ∀ c ∈ a.pool (a.owner l'),
          ¬ (q.g j).G.Adj (a.value l b) (a.value l' c)
theorem prepareHigh {q : FailedC F d (h+2) r σ K w} {L : Finset (Fin r)}
    {M n b : ℕ} (hd : 2 <= d) (bound : GoodBounds q L t v n b)
    (a : PendingHigh q L t M n v b) : Nonempty (HighSurvivors q M n) := by
  refine ⟨⟨a.j,a.m,a.rounds,a.W,a.U,a.sub,a.A,a.J,a.label,b,a.large,?_,a.assemble⟩⟩
  intro W' sub z D card same
  rcases W'.eq_empty_or_nonempty with rfl|⟨u,hu⟩
  · exact ((q.p a.j).kappa_rows _ _).trans (by simp [chi_zero])
  obtain ⟨l,hl⟩ := Finset.card_pos.mp (lt_of_lt_of_le (pow_pos (by omega : 0 < d) _) card)
  have ok := a.uses u (sub hu) l
  rw [same _ hu _ hl] at ok
  refine bound a.j W' a.U a.sub (restrictLists a.stage sub (Set.Subset.refl _)) z.1 ok
    a.J a.width (fun u hu => a.names _ (sub hu)) ?_
  intro x
  exact le_trans ((q.p a.j).kappa_mono
    (show {u | u ∈ W' /\ x ∈ a.J u}⊆{u | u ∈ a.W /\ x ∈ a.J u}
      from fun u hu => ⟨sub hu.1,hu.2⟩) (Set.Subset.refl _)) (a.traces x)
structure BeforeSelection (F : Graph -> Prop) (k : ℕ) : Prop where
  low : ∀ d : ℕ,2 <= d+1 -> ∀ r : ℕ,0 < r -> ∀ σ K w,
    ∀ s : FailedC F (d+1) 1 r σ K w,s.Escape -> Vertex F 1 -> Cover F 0 →
      Rich s Finset.univ 0 -> GoodEscape s Finset.univ 0 -> BoundedSlots s Finset.univ 0 →
      Nonempty (StarSurvivors s k)
  high : ∀ h d : ℕ,2 <= d -> ∀ r : ℕ,0 < r -> ∀ σ K w,
    ∀ s : FailedC F d (h+2) r σ K w,s.Escape →
      Vertex F (h+2) -> Vertex F h -> Cover F (h+1) -> Cover F h →
      ∀ L t,GoodSet s L t -> BoundedSlots s L t →
        ∃ M, ∀ n, ∃ v, ∀ b,Nonempty (PendingHigh s L t M n v b)
theorem recordsFromSelection (norm : Normal T k F β) (lists : ∀ a,BipartiteLists T a)
    (pending : BeforeSelection F k) : RecordConstruction F k := by
  constructor
  · intro d hd r hr σ K w s esc v c
    have bd := boundedDescriptions s norm.hereditary v hd hr
    exact pending.low d hd r hr σ K w s esc v c (richInitial s) (goodEscape s bd _ _)
      (boundedSlots s norm lists bd _ _)
  · intro h d hd r hr σ K w s esc ver ver' c c'
    have bd := boundedDescriptions s norm.hereditary ver hd hr
    obtain ⟨L,t,good⟩ := chooseGood s bd
    obtain ⟨M,req⟩ := pending.high h d hd r hr σ K w s esc ver ver' c c' L t good
      (boundedSlots s norm lists bd _ _)
    refine ⟨M,?_⟩
    intro n
    obtain ⟨v,req'⟩ := req n
    obtain ⟨b,hb⟩ := good.bound v n
    exact (req' b).elim (prepareHigh hd hb)
end
end Positions
end GS
end M5
section M6
namespace GS
open SimpleGraph
abbrev EndPt (d h : ℕ) := {x : Addr d h // x.val.length = h}
namespace Layer
variable {d h : ℕ} {V A : Type} {G : SimpleGraph V}
def up (x : Addr d h) : Addr d (h+1) := ⟨x.val,Nat.le_succ_of_le x.property⟩
def child (z : EndPt d h × Fin d) : Addr d (h+1) :=
  ⟨z.2 :: z.1.val.val,by simp [z.1.property]⟩
theorem child_depth (z : EndPt d h × Fin d) : (child z).val.length = h+1 := by
  simp [child,z.1.property]
theorem child_inj : Function.Injective (@child d h) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  exact Prod.ext (Subtype.ext (Subtype.ext (List.cons.inj (congrArg Subtype.val he)).2))
    (List.cons.inj (congrArg Subtype.val he)).1
theorem exact_depth (u : EndPt d (h+1)) : ∃ z,u.val = child z := by
  rcases u with ⟨⟨_ | ⟨a,l⟩,h⟩,hu⟩
  · simp at hu
  have e : l.length = _ := Nat.succ.inj hu
  exact ⟨(⟨⟨l,e.le⟩,e⟩,a),rfl⟩
theorem split (x : Addr d (h+1)) : (∃ y : Addr d h,x = up y) \/ ∃ z,x = child z := by
  by_cases h' : x.val.length <= h
  · exact Or.inl ⟨⟨x.val,h'⟩,rfl⟩
  exact Or.inr (exact_depth ⟨x,Nat.le_antisymm x.property (Nat.lt_of_not_ge h')⟩)
theorem adj_up_child (x : Addr d h) (z : EndPt d h × Fin d) :
    (Full d (h+1)).Adj (up x) (child z) ↔ x = z.1.val := by
  constructor
  · rintro (⟨i,e⟩|⟨i,e⟩)
    · have h' := congrArg List.length e
      rw [List.length_cons,child_depth] at h'
      have := x.property
      change x.val.length = _ at h'
      omega
    · exact Subtype.ext (List.cons.inj e).2.symm
  · rintro rfl
    exact Or.inr ⟨z.2,rfl⟩
theorem child_indep (z w : EndPt d h × Fin d) :
    ¬ (Full d (h+1)).Adj (child z) (child w) := by
  rintro (⟨i,e⟩|⟨i,e⟩) <;> have el := congrArg List.length e <;>
    simp [child_depth] at el
theorem graft (f : Full d h ↪g G) (s : EndPt d h × Fin d -> V)
    (inj : Function.Injective s)
    (diff : ∀ x z,f x ≠ s z)
    (attach : ∀ x z,G.Adj (f x) (s z) ↔ x = z.1.val)
    (indep : ∀ z w, ¬ G.Adj (s z) (s w)) :
    ∃ f' : Full d (h+1) ↪g G,(∀ x,f' (up x) = f x) /\ ∀ z,f' (child z) = s z := by
  classical
  let j := fun x : Addr d (h+1) =>
    if hx : x.val.length <= h then f ⟨x.val,hx⟩ else
      s (exact_depth (d := d) (h := h) ⟨x,Nat.le_antisymm x.property (Nat.lt_of_not_ge hx)⟩).choose
  have old (x : Addr d h) : j (up x) = f x := by simp [j,up,x.property]
  have new (z : EndPt d h × Fin d) : j (child z) = s z := by
    unfold j
    rw [dif_neg (by rw [child_depth]; omega)]
    apply congrArg s
    apply child_inj
    exact (exact_depth ⟨child z,child_depth z⟩).choose_spec.symm
  refine ⟨⟨⟨j,?_⟩,?_⟩,old,new⟩
  · intro a b he
    rcases split a with ⟨x,rfl⟩|⟨z,rfl⟩ <;>
      rcases split b with ⟨y,rfl⟩|⟨w,rfl⟩ <;> simp only [old,new] at he
    · exact congrArg up (f.injective he)
    · exact (diff _ _ he).elim
    · exact (diff _ _ he.symm).elim
    · exact congrArg child (inj he)
  · intro a b
    change G.Adj (j a) (j b) ↔ _
    rcases split a with ⟨x,rfl⟩|⟨z,rfl⟩ <;>
      rcases split b with ⟨y,rfl⟩|⟨w,rfl⟩ <;> simp only [old,new]
    · exact f.map_rel_iff
    · exact (attach x w).trans (adj_up_child _ _).symm
    · rw [G.adj_comm,(Full d (h+1)).adj_comm]
      exact (attach y z).trans (adj_up_child _ _).symm
    · exact iff_of_false (indep _ _) (child_indep _ _)
end Layer
end GS
end M6
section M6End
namespace GS
open SimpleGraph
namespace Layer
variable {d h : ℕ} {V A : Type} {G : SimpleGraph V}
theorem splitShade (P : Fin (2*d) -> Prop) :
    ∃ b : Prop, ∃ e : Fin d ↪ Fin (2*d), ∀ i,P (e i) ↔ b := by
  classical
  have hl : d <= (Finset.univ.filter P).card ∨
      d <= (Finset.univ.filter (fun i => ¬ P i)).card := by
    have ht := Finset.univ.card_filter_add_card_filter_not P
    rw [Finset.card_univ,Fintype.card_fin] at ht
    omega
  rcases hl with hl|hl
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin d) <= Fintype.card (Finset.univ.filter P) by simpa only [Fintype.card_fin,Fintype.card_coe] using hl)
    exact ⟨True,f.trans (Function.Embedding.subtype _),
      fun i => iff_true_intro (Finset.mem_filter.mp (f i).property).2⟩
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin d) <= Fintype.card (Finset.univ.filter fun i => ¬ P i) by simpa only [Fintype.card_fin,Fintype.card_coe] using hl)
    exact ⟨False,f.trans (Function.Embedding.subtype _),
      fun i => iff_false_intro (Finset.mem_filter.mp (f i).property).2⟩
theorem thin (P : EndPt (2*d) h -> Prop) :
    ∃ (f : Full d h ↪g Full (2*d) h) (b : Prop), ∀ z : EndPt d h,
      ∃ hz : (f z.val).val.length = h,P ⟨f z.val,hz⟩ ↔ b := by
  classical
  induction h with
  | zero =>
    let x : Addr (2*d) 0 := ⟨[],by simp⟩
    obtain ⟨f,hf⟩ := point (Full (2*d) 0) x d
    refine ⟨f,P ⟨x,rfl⟩,?_⟩
    intro z
    rw [hf]
    exact ⟨rfl,Iff.rfl⟩
  | succ h ih =>
    choose shade e he using fun x : EndPt (2*d) h =>
      splitShade (d := d) fun i => P ⟨child (x,i),child_depth _⟩
    obtain ⟨f,b,hf⟩ := ih shade
    choose depth agree using hf
    let f' : Full d h ↪g Full (2*d) (h+1) :=
      ⟨⟨fun x => up (f x),fun {x y} a => f.injective (Subtype.ext (congrArg (fun w : Addr (2*d) (h+1) => w.val) a))⟩,f.map_rel_iff⟩
    let t := fun z : EndPt d h => (⟨f z.val,depth z⟩ : EndPt (2*d) h)
    let a := fun z : EndPt d h × Fin d => (t z.1,e (t z.1) z.2)
    have inj : Function.Injective a := by
      rintro ⟨x,i⟩ ⟨y,j⟩ eq
      have hxy : x = y := Subtype.ext (f.injective (congrArg Subtype.val (congrArg Prod.fst eq)))
      subst y
      exact Prod.ext rfl ((e (t x)).injective (congrArg Prod.snd eq))
    have diff (x : Addr d h) (z : EndPt d h × Fin d) : f' x ≠ child (a z) := by
      intro hx
      have he := congrArg (fun v : Addr (2*d) (h+1) => v.val.length) hx
      change (f x).val.length = (child _).val.length at he
      rw [child_depth] at he
      have := (f x).property
      omega
    have att (x : Addr d h) (z : EndPt d h × Fin d) :
        (Full (2*d) (h+1)).Adj (f' x) (child (a z)) ↔ x = z.1.val :=
      (adj_up_child (f x) (a z)).trans f.injective.eq_iff
    obtain ⟨g,_,hg⟩ := graft f' (fun z => child (a z)) (child_inj.comp inj)
      diff att (fun _ _ => child_indep _ _)
    refine ⟨g,b,?_⟩
    intro x
    obtain ⟨z,hz⟩ := exact_depth x
    rw [hz,hg]
    exact ⟨child_depth _,(he (t z.1) z.2).trans (agree z.1)⟩
theorem dropRoot {L : V -> Finset A} (x : Fin d) (p : Private G L d (h+1)) :
    Private G L d h := by
  obtain ⟨f,hf⟩ := p
  let a : Addr d h -> Addr d (h+1) := fun z => ⟨z.val ++ [x],by simp [z.property]⟩
  have inj : Function.Injective a := fun _ _ e =>
    Subtype.ext (List.append_cancel_right (congrArg Subtype.val e))
  have rel : ∀ z w,(Full d (h+1)).Adj (a z) (a w) ↔ (Full d h).Adj z w := by
    intro z w
    change ((∃ i,z.val ++ [x] = (i :: w.val) ++ [x]) ∨
      (∃ i,w.val ++ [x] = (i :: z.val) ++ [x])) ↔ _
    simp only [List.append_cancel_right_eq]
    exact Iff.rfl
  let j : Full d h ↪g Full d (h+1) := ⟨⟨a,inj⟩,rel _ _⟩
  exact ⟨f.comp j,fun z hz w ne => hf (a z) (by simp [a,hz]) (a w) (inj.ne ne)⟩
theorem chooseAll {I : Type} [Finite I] (L : V -> Finset A)
    (pool : I -> Finset V) (D : Finset A) (r : ℕ) (width : ∀ x,(L x).card <= r)
    (dis : ∀ i, ∀ x ∈ pool i, ∀ y ∈ pool i,x ≠ y -> Disjoint (L x) (L y))
    (many : ∀ i,D.card + Nat.card I * r < (pool i).card) :
    ∃ f : I -> V,(∀ i,f i ∈ pool i /\ Disjoint (L (f i)) D) ∧
      ∀ i j,i ≠ j -> Disjoint (L (f i)) (L (f j)) := by
  classical
  let := Fintype.ofFinite I
  by_cases h : Nonempty I
  · obtain ⟨i₀⟩ := h
    have aux (S : Finset I) :
        ∃ f : I -> V,(∀ i ∈ S,f i ∈ pool i /\ Disjoint (L (f i)) D) ∧
          ∀ i ∈ S, ∀ j ∈ S,i ≠ j -> Disjoint (L (f i)) (L (f j)) := by
      induction S using Finset.induction_on with
      | empty =>
        obtain ⟨a,_⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (many i₀))
        exact ⟨fun _ => a,by simp,by simp⟩
      | @insert i S hi ih =>
        obtain ⟨f,hf,pf⟩ := ih
        let E := S.biUnion (fun j => L (f j))
        have small : E.card <= Nat.card I * r := by
          apply Finset.card_biUnion_le.trans
          apply (Finset.sum_le_card_nsmul _ _ _ (fun j _ => width (f j))).trans
          simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right r (Finset.card_le_univ S)
        have room : (D∪E).card + 1 <= (pool i).card :=
          lt_of_le_of_lt ((Finset.card_union_le _ _).trans (Nat.add_le_add_left small _)) (many i)
        obtain ⟨B,hB,hb,hD⟩ := avoidUsed L (pool i) (D∪E) (dis i) 1 room
        obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
        obtain ⟨vd,ve⟩ := Finset.disjoint_union_right.mp (hD v hv)
        have vf (j : I) (hj : j ∈ S) : Disjoint (L v) (L (f j)) :=
          ve.mono_right (Finset.subset_biUnion_of_mem (fun j => L (f j)) hj)
        refine ⟨Function.update f i v,?_,?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl|h
          · rw [Function.update_self]; exact ⟨hB hv,vd⟩
          · rw [Function.update_of_ne (show j ≠ i from fun eq => hi (eq ▸ h))]; exact hf _ h
        · intro j hj k hk ne
          rcases Finset.mem_insert.mp hj with rfl|hjs
          · rw [Function.update_self,Function.update_of_ne ne.symm]
            exact vf k ((Finset.mem_insert.mp hk).resolve_left ne.symm)
          have jn : j ≠ i := fun e => hi (e ▸ hjs)
          rw [Function.update_of_ne jn]
          rcases Finset.mem_insert.mp hk with rfl|hk
          · rw [Function.update_self]; exact (vf j hjs).symm
          · rw [Function.update_of_ne (show k ≠ i from fun e => hi (e ▸ hk))]
            exact pf j hjs k hk ne
    obtain ⟨f,hf,pf⟩ := aux Finset.univ
    exact ⟨f,fun i => hf i (Finset.mem_univ _),fun i j => pf i (Finset.mem_univ _) j (Finset.mem_univ _)⟩
  · exact ⟨fun i => (h ⟨i⟩).elim,fun i => (h ⟨i⟩).elim,fun i => (h ⟨i⟩).elim⟩
noncomputable def Room (d h r : ℕ) := Nat.card (Addr d h) * r + Nat.card (EndPt d h × Fin d) * r
structure Frame (f : Full d h ↪g G) (S : EndPt d h -> Set V) : Prop where
  outside : ∀ i, ∀ y ∈ S i, ∀ x,f x ≠ y
  contact : ∀ i, ∀ y ∈ S i, ∀ x,G.Adj (f x) y -> x = i.val
  apart : ∀ i j,i ≠ j -> ∀ x ∈ S i, ∀ y ∈ S j,x ≠ y /\ ¬ G.Adj x y
def Green (G : SimpleGraph V) (L : V -> Finset A) (m : ℕ) (x : V) (S : Set V) :=
  ∃ B : Finset V,m <= B.card /\ (∀ y ∈ B,y ∈ S /\ G.Adj x y) ∧
    ∀ y ∈ B, ∀ z ∈ B,y ≠ z -> ¬ G.Adj y z /\ Disjoint (L y) (L z)
theorem frameGraft (f : Full d h ↪g G) {S : EndPt d h -> Set V} (frame : Frame f S)
    (y : EndPt d h -> Fin d -> V)
    (hits : ∀ i j,y i j ∈ S i /\ G.Adj (f i.val) (y i j))
    (pair : ∀ i j k,j ≠ k -> y i j ≠ y i k /\ ¬ G.Adj (y i j) (y i k)) :
    ∃ f' : Full d (h+1) ↪g G,(∀ x,f' (up x) = f x) /\ ∀ z,f' (child z) = y z.1 z.2 := by
  have diff (z w : EndPt d h × Fin d) (hne : z ≠ w) :
      y z.1 z.2 ≠ y w.1 w.2 /\ ¬ G.Adj (y z.1 z.2) (y w.1 w.2) := by
    rcases z with ⟨i,j⟩
    rcases w with ⟨u,v⟩
    by_cases e : i = u
    · subst u; exact pair i j v (fun he => hne (Prod.ext rfl he))
    exact frame.apart i u e _ (hits i j).1 _ (hits u v).1
  apply graft f (fun z => y z.1 z.2)
  · exact fun z w e => by_contra fun hn => (diff z w hn).1 e
  · exact fun x z => frame.outside z.1 _ (hits _ _).1 x
  · exact fun x z => ⟨frame.contact _ _ (hits z.1 z.2).1 x,fun e => e.symm ▸ (hits z.1 z.2).2⟩
  · intro z w
    by_cases he : z = w
    · subst w; exact G.loopless.irrefl _
    exact (diff z w he).2
theorem completeGreen {S : EndPt d h -> Set V} {L : V -> Finset A} {r m : ℕ}
    (f : Full d h ↪g G) (frame : Frame f S)
    (width : ∀ x,(L x).card <= r) (ne : ∀ x,(L x).Nonempty)
    (room : Room d h r < m) (green : ∀ i,Green G L m (f i.val) (S i)) :
    Private G L d (h+1) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  choose B many hits pair using green
  let D := Finset.univ.biUnion fun x => L (f x)
  have small : D.card <= Nat.card (Addr d h) * r := by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun j _ => width (f j))).trans
    simp [Nat.card_eq_fintype_card]
  obtain ⟨g,hg,pg⟩ := chooseAll (I := EndPt d h × Fin d) L (fun z => B z.1) D r width
    (fun z x hx y hy he => (pair z.1 x hx y hy he).2)
    (fun z => lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_right small _) room) (many z.1))
  have sep (i : EndPt d h) (j k : Fin d) (e : j ≠ k) : g (i,j) ≠ g (i,k) := by
    intro he
    obtain ⟨a,ha⟩ := ne (g (i,j))
    exact Finset.disjoint_left.mp (pg (i,j) (i,k) (fun h => e (congrArg Prod.snd h))) ha (he ▸ ha)
  obtain ⟨f',old,new⟩ := frameGraft f frame (fun i j => g (i,j))
    (fun i j => hits i _ (hg (i,j)).1)
    (fun i j k e => ⟨sep i j k e,(pair i _ (hg (i,j)).1 _ (hg (i,k)).1 (sep i j k e)).1⟩)
  refine ⟨f',?_⟩
  intro x hx y hne
  obtain ⟨z,hz⟩ := exact_depth (d := d) (h := h) ⟨x,hx⟩
  change x = child z at hz
  subst x
  rw [new]
  rcases split y with ⟨w,rfl⟩|⟨w,rfl⟩
  · rw [old]
    exact (hg z).2.mono_right (Finset.subset_biUnion_of_mem (fun j => L (f j)) (Finset.mem_univ w))
  · rw [new]; exact pg z w (fun e => hne (congrArg child e))
def Orange (G : SimpleGraph V) (L : V -> Finset A) (m d : ℕ) (x : V) (S : Set V) :=
  ∃ (y : Fin d -> V) (T : Fin d -> Set V),(∀ j,y j ∈ S /\ G.Adj x (y j)) ∧
    (∀ i j,i ≠ j -> y i ≠ y j /\ ¬ G.Adj (y i) (y j)) ∧
    (∀ i,Green G L m (y i) (T i)) ∧
    (∀ i, ∀ z ∈ T i,z ∈ S /\ ¬ G.Adj x z ∧
      (∀ j,y j ≠ z /\ (G.Adj (y j) z -> j = i))) ∧
    (∀ i j,i ≠ j -> ∀ a ∈ T i, ∀ b ∈ T j,a ≠ b /\ ¬ G.Adj a b)
theorem completeOrange {S : EndPt d h -> Set V} {L : V -> Finset A} {r m : ℕ}
    (f : Full d h ↪g G) (frame : Frame f S)
    (width : ∀ x,(L x).card <= r) (ne : ∀ x,(L x).Nonempty)
    (room : Room d (h+1) r < m) (orange : ∀ i,Orange G L m d (f i.val) (S i)) :
    Private G L d (h+2) := by
  classical
  choose y T hits pair green newInfo apart using orange
  obtain ⟨f',old,new⟩ := frameGraft f frame y hits pair
  choose a ha using (@exact_depth d h)
  have ai : Function.Injective a := fun u v e =>
    Subtype.ext ((ha u).trans ((congrArg child e).trans (ha v).symm))
  let S' := fun i : EndPt d (h+1) => T (a i).1 (a i).2
  have relation (i : EndPt d (h+1)) (w : EndPt d h × Fin d) (z : V) (hz : z ∈ S' i) :
      f' (child w) ≠ z /\ (G.Adj (f' (child w)) z -> child w = i.val) := by
    rw [new,ha i]
    have hz' := newInfo (a i).1 (a i).2 z hz
    by_cases e : w.1 = (a i).1
    · rw [e]
      exact ⟨(hz'.2.2 w.2).1,fun h => congrArg child (Prod.ext e ((hz'.2.2 w.2).2 h))⟩
    · have hp := frame.apart _ _ e _ (hits w.1 w.2).1 z hz'.1
      exact ⟨hp.1,fun h => (hp.2 h).elim⟩
  have frame' : Frame f' S' := by
    constructor
    · intro i z hz x
      rcases split x with ⟨u,rfl⟩|⟨w,rfl⟩
      · rw [old]
        exact frame.outside _ _ (newInfo _ _ z hz).1 u
      exact (relation i w z hz).1
    · intro i z hz x
      rcases split x with ⟨u,rfl⟩|⟨w,rfl⟩
      · rw [old]
        intro e
        have hz' := newInfo (a i).1 (a i).2 z hz
        exact (hz'.2.1 ((frame.contact _ _ hz'.1 _ e) ▸ e)).elim
      exact (relation i w z hz).2
    · intro i j hne x hx z hz
      by_cases he : (a i).1 = (a j).1
      · change x ∈ T (a i).1 (a i).2 at hx
        rw [he] at hx
        exact apart _ _ _ (fun e => hne (ai (Prod.ext he e))) _ hx _ hz
      · exact frame.apart _ _ he _ (newInfo _ _ x hx).1 _ (newInfo _ _ z hz).1
  refine completeGreen f' frame' width ne room ?_
  intro i
  rw [ha i,new]
  exact green _ _
theorem complete {S : EndPt (2*d) h -> Set V} {L : V -> Finset A} {r m : ℕ}
    (f : Full (2*d) h ↪g G) (frame : Frame f S)
    (hd : 2 <= d) (width : ∀ x,(L x).card <= r) (ne : ∀ x,(L x).Nonempty)
    (room : max (Room d h r) (Room d (h+1) r) < m)
    (eitherSide : ∀ i,Green G L m (f i.val) (S i) \/ Orange G L m d (f i.val) (S i)) :
    Private G L d (h+1) := by
  classical
  obtain ⟨e,b,he⟩ := thin (fun i => Green G L m (f i.val) (S i))
  choose dep color using he
  let t := fun i : EndPt d h => (⟨e i.val,dep i⟩ : EndPt (2*d) h)
  have ti : Function.Injective t := fun _ _ eq =>
    Subtype.ext (e.injective (congrArg Subtype.val eq))
  have frame' : Frame (f.comp e) (S ∘ t) :=
    ⟨fun i y hy x => frame.outside _ y hy (e x),
     fun i y hy x had => e.injective (frame.contact (t i) y hy (e x) had),
     fun i j he => frame.apart (t i) (t j) (ti.ne he)⟩
  by_cases hb : b
  · exact completeGreen _ frame' width ne (lt_of_le_of_lt (le_max_left _ _) room)
      (fun i => (color i).mpr hb)
  · exact dropRoot ⟨0,by omega⟩ (completeOrange _ frame' width ne
      (lt_of_le_of_lt (le_max_right _ _) room)
      (fun i => (eitherSide (t i)).resolve_left (fun g => hb ((color i).mp g))))
structure Bricks {g : Graph} {r : ℕ} (p : Blocks g r) (L : g.V -> Finset A)
    (m : ℕ) (S : p.B -> Set g.V) : Prop where
  position : ∀ b i,p.pos (b,i) ∈ S b
  outside : ∀ b, ∀ x ∈ p.X,x ∉ S b
  marked : ∀ x ∈ p.X, ∀ b, ∀ y ∈ S b,g.G.Adj x y -> b ∈ p.support x
  apart : ∀ b c,b ≠ c -> ∀ x ∈ S b, ∀ y ∈ S c,x ≠ y /\ ¬ g.G.Adj x y
  opposite : ∀ b, ∀ y ∈ S b, ∃ B : Finset g.V,2*m <= B.card ∧
    (∀ z ∈ B,z ∈ S b /\ g.G.Adj y z) ∧
    ∀ z ∈ B, ∀ w ∈ B,z ≠ w -> ¬ g.G.Adj z w /\ Disjoint (L z) (L w)
theorem brickColor {g : Graph} {r m : ℕ} {p : Blocks g r} {L : g.V -> Finset A}
    {S : p.B -> Set g.V} (br : Bricks p L m S) (x : g.V) (b : Fin d ↪ p.B)
    (touch : ∀ i,b i ∈ p.support x) :
    Green g.G L m x (⋃ i,S (b i)) \/ Orange g.G L m d x (⋃ i,S (b i)) := by
  classical
  choose k hk using touch
  let y := fun i => p.pos (b i,k i)
  have ys (i) : y i ∈ S (b i) := br.position _ _
  choose B size side pair using fun i => br.opposite (b i) (y i) (ys i)
  let C := fun i => (B i).filter (g.G.Adj x)
  let D := fun i => (B i).filter (fun v => ¬ g.G.Adj x v)
  by_cases green : ∃ i,m <= (C i).card
  · obtain ⟨i,hi⟩ := green
    refine Or.inl ⟨C i,hi,?_,?_⟩
    · intro z hz
      obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hz
      exact ⟨Set.mem_iUnion.mpr ⟨i,(side i z hb).1⟩,ha⟩
    · exact fun z hz w hw => pair i z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1
  · push Not at green
    have count (i) : m <= (D i).card := by
      have add : (C i).card + (D i).card = (B i).card :=
        (B i).card_filter_add_card_filter_not (g.G.Adj x)
      have := size i
      have := green i
      omega
    have inside (i) (v) (hv : v ∈ D i) : v ∈ S (b i) :=
      (side i v (Finset.mem_filter.mp hv).1).1
    right
    refine ⟨y,fun i => ↑(D i),fun i => ⟨Set.mem_iUnion.mpr ⟨i,ys i⟩,hk i⟩,
      fun i j he => br.apart _ _ (b.injective.ne he) _ (ys i) _ (ys j),?_,?_,?_⟩
    · intro i
      exact ⟨D i,count i,fun v hv => ⟨hv,(side i v (Finset.mem_filter.mp hv).1).2⟩,
        fun z hz w hw => pair i z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1⟩
    · intro i v hv
      refine ⟨Set.mem_iUnion.mpr ⟨i,inside i v hv⟩,(Finset.mem_filter.mp hv).2,?_⟩
      intro j
      by_cases e : j = i
      · subst j; exact ⟨(side i v (Finset.mem_filter.mp hv).1).2.ne,fun _ => rfl⟩
      have hsep := br.apart _ _ (b.injective.ne e) _ (ys j) _ (inside i v hv)
      exact ⟨hsep.1,fun h => (hsep.2 h).elim⟩
    · exact fun i j he v hv w hw => br.apart _ _ (b.injective.ne he)
        v (inside i v hv) w (inside j w hw)
theorem fromBlocks {g : Graph} {r m t : ℕ} {p : Blocks g r} {L : g.V -> Finset A}
    {S : p.B -> Set g.V} (br : Bricks p L m S)
    (hd : 2 <= d) (width : ∀ x,(L x).card <= t) (ne : ∀ x,(L x).Nonempty)
    (room : max (Room d h t) (Room d (h+1) t) < m)
    (result : p.Result (2*d) h (Nat.card (Addr (2*d) h) + d)) :
    Private g.G L d (h+1) := by
  classical
  let := p.fin
  obtain ⟨k,f,verts,ends⟩ := result
  let used := {b | p.pos (b,k) ∈ Set.range f}
  have bound : used.ncard <= Nat.card (Addr (2*d) h) := by
    let v := fun b => p.pos (b,k)
    have vi : Function.Injective v := fun _ _ e => congrArg Prod.fst (p.pos.injective e)
    rw [← Set.ncard_image_of_injective used vi]
    exact (Set.ncard_le_ncard (show v '' used⊆Set.range f from by
      rintro _ ⟨b,hb,rfl⟩; exact hb)).trans (by
        rw [← Set.image_univ]; exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp))
  let avail := fun i : EndPt (2*d) h =>
    p.kept (Set.range f∩p.X) (f i.val) \ used
  have enough (i : EndPt (2*d) h) : d <= (avail i).ncard := by
    let K := p.kept (Set.range f∩p.X) (f i.val)
    have big : Nat.card (Addr (2*d) h) + d < K.ncard :=
      lt_of_lt_of_le (ends _ i.property).2 (p.card _)
    have cover : K⊆avail i∪used := fun b hb => or_iff_not_imp_right.mpr fun hn => ⟨hb,hn⟩
    have small := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
    omega
  have pick (i : EndPt (2*d) h) : ∃ v : Fin d ↪ p.B, ∀ j,v j ∈ avail i := by
    let := Fintype.ofFinite (avail i)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin d) <= Fintype.card (avail i) by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
        exact enough i)
    exact ⟨e.trans (Function.Embedding.subtype _),fun j => (e j).property⟩
  choose b hb using pick
  let T := fun i => ⋃ j,S (b i j)
  have unused (i j c) (u) (e : f u = p.pos (c,k)) : c ≠ b i j := by
    rintro rfl
    exact (hb i j).2 ⟨u,e⟩
  have frame : Frame f T := by
    constructor
    · intro i y hy u e
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
      rcases verts u with hu|⟨c,hc⟩
      · exact br.outside _ _ hu (e.symm ▸ hj)
      · exact (br.apart _ _ (unused i j c u hc) _ (br.position c k) y hj).1 (hc.symm.trans e)
    · intro i y hy u e
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
      rcases verts u with hu|⟨c,hc⟩
      · exact by_contra fun ne => (hb i j).1.2 (f u) ⟨⟨u,rfl⟩,hu⟩ (f.injective.ne ne)
          (br.marked _ hu _ y hj e)
      · rw [hc] at e
        exact ((br.apart _ _ (unused i j c u hc) _ (br.position c k) y hj).2 e).elim
    · intro i j ne x hx y hy
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
      obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hy
      refine br.apart _ _ ?_ _ ha _ hc
      intro e
      apply (hb i a).1.2 (f j.val) ⟨⟨j.val,rfl⟩,(ends _ j.property).1⟩
        (f.injective.ne (fun hj => ne (Subtype.ext hj.symm)))
      exact e.symm ▸ (hb j c).1.1
  exact complete f frame hd width ne room
    (fun i => brickColor br _ (b i) (fun j => (hb i j).1.1))
theorem discardFew {W : Type} {F k β} {T : SimpleGraph W} (a : Normal T k F β)
    {g : Graph} (hg : F g) {r : ℕ} (p : Blocks g r)
    (touch : ∀ x ∈ p.X,(p.support x).Nonempty) (n : ℕ) :
    χ g.G {x | x ∈ p.X /\ (p.support x).ncard <= n} <= β (n*r) := by
  classical
  let := p.fin
  let U := Set.range p.pos
  refine le_trans (chi_mono _ ?_) (a.sparse g hg U (n*r))
  rintro x ⟨hx,hs⟩
  refine ⟨?_,?_,?_⟩
  · rintro ⟨v,rfl⟩; exact p.outside v hx
  · obtain ⟨b,i,hi⟩ := touch _ hx
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨p.pos (b,i),⟨(b,i),rfl⟩,hi⟩
  · have inc : U∩g.G.neighborSet x⊆p.pos '' (p.support x ×ˢ Set.univ) := by
      rintro _ ⟨⟨⟨b,i⟩,rfl⟩,ha⟩
      exact ⟨(b,i),⟨⟨i,ha⟩,trivial⟩,rfl⟩
    apply (Set.ncard_le_ncard inc).trans
    apply (Set.ncard_image_le (Set.toFinite _)).trans
    simpa [Set.ncard_prod] using Nat.mul_le_mul_right r hs
theorem regularExtension {W : Type} {F k β} {T : SimpleGraph W} (a : Normal T k F β)
    {r σ t m : ℕ} (hd : 2 <= d) (hr : 0 < r)
    (room : max (Room d h t) (Room d (h+1) t) < m) (cov : Cover F h) :
    ∃ N : ℕ, ∀ g,F g -> ∀ {A : Type} (L : g.V -> Finset A),(∀ x,(L x).card <= t) →
    (∀ x,(L x).Nonempty) -> ∀ p : Blocks g r,p.Regular σ (fun n => n+1) →
    (∀ U,p.ρ U = U.ncard) -> (∀ x ∈ p.X,(p.support x).Nonempty) →
    N < χ g.G p.X -> ∀ S,Bricks p L m S -> Private g.G L d (h+1) := by
  classical
  obtain ⟨n,hn⟩ := cov (2*d) (by omega) r hr σ (Nat.card (Addr (2*d) h)+d) (fun n => n+1)
  refine ⟨n + β (n*r),?_⟩
  intro g hg A L width ne p reg cnt touch many S br
  let Y := {x | x ∈ p.X /\ n < (p.support x).ncard}
  let Z := {x | x ∈ p.X /\ (p.support x).ncard <= n}
  have large : n < χ g.G Y := by
    have inc : p.X⊆Y∪Z := fun x hx => (lt_or_ge n (p.support x).ncard).imp
      (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
    have small : χ g.G Z <= β (n*r) := discardFew a hg p touch n
    have := (chi_mono g.G inc).trans (chi_union g.G Y Z)
    omega
  let q : Blocks g r := {p with X := Y,outside := fun v h => p.outside v h.1}
  have qr : q.Regular σ (fun n => n+1) := by
    refine ⟨?_,?_,reg.2.2⟩
    · intro x hx
      apply le_trans _ (reg.1 x hx.1)
      exact chi_mono g.G fun y hy => ⟨hy.1.1,hy.2⟩
    · intro D i
      apply le_trans _ (reg.2.1 D i)
      exact chi_mono g.G fun y hy =>
        ⟨⟨hy.1.1.1,hy.1.2⟩,fun h => hy.2 ⟨hy.1.1,h.2⟩⟩
  have qb : Bricks q L m S :=
    ⟨br.position,fun b _ hx => br.outside b _ hx.1,fun x hx => br.marked x hx.1,
      br.apart,br.opposite⟩
  exact fromBlocks qb hd width ne room (hn g hg q qr large fun x hx => by
    change n < p.ρ (p.support x); rw [cnt]; exact hx.2)
def BlockSelection (F : Graph -> Prop) (h : ℕ) : Prop :=
  ∀ (d : ℕ),2 <= d -> ∀ t b m : ℕ, ∀ (g : ℕ -> Graph) (A : ℕ -> Type)
    (L : ∀ n,(g n).V -> Finset (A n)),(∀ n,F (g n)) →
    (∀ n,n < χ (g n).G Set.univ) -> (∀ n x,(L n x).card <= t) →
    (∀ n x,(L n x).Nonempty) -> (∀ n a, χ (g n).G {x | a ∈ L n x} <= b) →
    (∀ n, ¬ Private (g n).G (L n) d (h+1)) →
    ∃ r σ : ℕ,0 < r /\ ∀ N : ℕ, ∃ n, ∃ p : Blocks (g n) r,
      p.Regular σ (fun k => k+1) /\ (∀ U,p.ρ U = U.ncard) ∧
      (∀ x ∈ p.X,(p.support x).Nonempty) /\ N < χ (g n).G p.X ∧
      ∃ S,Bricks p (L n) m S
theorem vertexStep {W : Type} {F k β} {T : SimpleGraph W} (a : Normal T k F β)
    (sel : BlockSelection F h) (cov : Cover F h) : Vertex F (h+1) := by
  classical
  intro d hd t b
  by_contra! fail
  choose g hg large A L w tr no using fail
  let m := max (Room d h (t+1)) (Room d (h+1) (t+1)) + 1
  let J := fun n => named (L n)
  have width (n) := namedWidth (L n) (w n)
  have ne (n x) : (J n x).Nonempty := ⟨Sum.inr x,by simp [J,named]⟩
  have no' (n) : ¬ Private (g n).G (J n) d (h+1) := fun p => no n (forgetNames _ _ p)
  obtain ⟨r,σ,hr,big⟩ := sel d hd (t+1) (b+1) m g _ J hg large width ne
    (fun n => namedTrace _ _ (tr n)) no'
  obtain ⟨N,hN⟩ := regularExtension (m:=m) (t:=t+1) (σ:=σ) a hd hr (Nat.lt_succ_self _) cov
  obtain ⟨n,p,reg,cnt,touch,many,S,br⟩ := big N
  exact no' n (hN _ (hg n) _ (width n) (ne n) p reg cnt touch many S br)
end Layer
end GS
end M6End
section M8
namespace GS
open SimpleGraph
namespace Sampling
variable {W V : Type} {T : SimpleGraph W} {G : SimpleGraph V}
def Near (G : SimpleGraph V) (x y : V) : Prop := x = y \/ G.Adj x y
theorem near_indep {C : Finset V} (hc : G.IsIndepSet C) {x y : V}
    (hx : x ∈ C) (hy : y ∈ C) (h : Near G x y) : x = y := by
  rcases h with h | h
  · exact h
  · exact ((G.isIndepSet_iff.mp hc) hx hy h.ne h).elim
def Realizes (G : SimpleGraph V) (A C : Finset V) : Prop :=
  ∀ D : Finset V,D⊆C -> ∃ x ∈ A, ∀ y ∈ C,Near G x y ↔ y ∈ D
theorem embed_of_realizes [Fintype W] (ht : T.IsTree) {A C : Finset V}
    (ha : G.IsIndepSet A) (hc : G.IsIndepSet C) (real : Realizes G A C)
    (card : C.card = Fintype.card W + (Fintype.card W + 1)) : T ⊴ G := by
  classical
  let lab : (W ⊕ (W ⊕ Unit)) ≃ C := Fintype.equivOfCardEq (by simp [card])
  let f := fun i => (lab i).val
  have inj : Function.Injective f := fun i j he => lab.injective (Subtype.ext he)
  let p := fun w : W => f (.inl w)
  let q := fun w : W => f (.inr (.inl w))
  let z := f (.inr (.inr ()))
  have pm (w) : p w ∈ C := (lab _).property
  have qm (w) : q w ∈ C := (lab _).property
  have zm : z ∈ C := (lab _).property
  have pi : Function.Injective p := fun _ _ he => Sum.inl.inj (inj he)
  have qi : Function.Injective q := fun _ _ he => Sum.inl.inj (Sum.inr.inj (inj he))
  have pq (u v) : p u ≠ q v := fun e => by cases inj e
  have pz (u) : p u ≠ z := fun e => by cases inj e
  have qz (u) : q u ≠ z := fun e => by cases Sum.inr.inj (inj e)
  let D := fun w => C.filter fun y => y = z \/ y = q w \/ ∃ u,y = p u /\ T.Adj w u
  choose r rm rh using fun w => real (D w) (Finset.filter_subset _ _)
  have rz (w) : Near G (r w) z := (rh w _ zm).mpr (Finset.mem_filter.mpr ⟨zm,Or.inl rfl⟩)
  have rq (w) : Near G (r w) (q w) :=
    (rh w _ (qm _)).mpr (Finset.mem_filter.mpr ⟨qm _,Or.inr (Or.inl rfl)⟩)
  have out (w) : r w ∉ C := fun hr => qz w ((near_indep hc hr (qm _) (rq w)).symm.trans
    (near_indep hc hr zm (rz w)))
  have ri : Function.Injective r := by
    intro u v h
    have e := rq u
    rw [h] at e
    rcases (Finset.mem_filter.mp ((rh v _ (qm _)).mp e)).2 with e|e|⟨j,e,_⟩
    · exact (qz u e).elim
    · exact qi e
    · exact (pq j u e.symm).elim
  have cross (u v) : r u ≠ p v := fun e => out u (e.symm ▸ pm v)
  have adj (u v) : G.Adj (r u) (p v) ↔ T.Adj u v := by
    constructor
    · intro h
      rcases (Finset.mem_filter.mp ((rh u _ (pm v)).mp (Or.inr h))).2 with e|e|⟨j,e,hj⟩
      · exact (pz _ e).elim
      · exact (pq _ _ e).elim
      · exact (pi e).symm ▸ hj
    · intro h
      exact ((rh u _ (pm v)).mpr (Finset.mem_filter.mpr
        ⟨pm v,Or.inr (Or.inr ⟨v,rfl,h⟩)⟩)).resolve_left (cross _ _)
  let c := ht.coloringTwo
  let g := fun w => if c w = 0 then p w else r w
  have gi : Function.Injective g := by
    intro u v eq
    unfold g at eq
    split at eq <;> split at eq
    · exact pi eq
    · exact (cross _ _ eq.symm).elim
    · exact (cross _ _ eq).elim
    · exact ri eq
  refine ⟨⟨⟨g,gi⟩,?_⟩⟩
  intro u v
  change G.Adj (g u) (g v) ↔ T.Adj u v
  unfold g
  split <;> split
  · exact iff_of_false (fun h => (G.isIndepSet_iff.mp hc) (pm _) (pm _) h.ne h)
      (fun h => c.valid h (by omega))
  · rw [G.adj_comm,adj,T.adj_comm]
  · exact adj _ _
  · exact iff_of_false (fun h => (G.isIndepSet_iff.mp ha) (rm _) (rm _) h.ne h)
      (fun h => c.valid h (by omega))
noncomputable def mass (C : Finset V) (π : V -> ℕ) (S : Set V) : ℕ := by
  classical
  exact ∑ x ∈ C.filter (· ∈ S), π x
def region (G : SimpleGraph V) (P Q : Finset V) : Set V :=
  {x | (∀ v ∈ P,Near G v x) /\ (∀ v ∈ Q, ¬ Near G v x)}
def Sampler (G : SimpleGraph V) (C : Finset V) (w : Set V -> ℕ) (N n l : ℕ) : Prop :=
  ∃ π : V -> ℕ,0 < mass C π Set.univ ∧
    (∀ (P Q : Finset V),P.card + Q.card <= N+1 →
      mass C π Set.univ <= n * mass C π (region G P Q) →
      w C < (2*l)*w ((C : Set V)∩region G P Q)) ∧
    ∃ D : Finset V,D.card <= l /\ ∀ v : V,
      mass C π Set.univ <= n * mass C π {x | Near G v x} -> ∃ x ∈ D,Near G v x
noncomputable def trace (G : SimpleGraph V) (X : Finset V) (v : V) : Finset V := by
  classical
  exact X.filter (Near G v)
def sauer (m D : ℕ) := ∑ i ∈ Finset.range D,m.choose i
def dimBound (k N : ℕ) := (k+(N+N)).choose k
def growth (k N m : ℕ) := (k+sauer m (dimBound k N)).choose k
theorem independentTraces [Fintype W] [Finite V] [DecidableEq V] (ht : T.IsTree)
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum <= k)
    (X A : Finset V) (ha : G.IsIndepSet A) :
    (A.image (trace G X)).card <= sauer X.card (dimBound k (Fintype.card W)) := by
  classical
  let B := A.image (trace G X)
  let D := dimBound k (Fintype.card W)
  have small (S : Finset V) (hs : B.Shatters S) : S.card < D := by
    by_contra! h
    rcases ramsey G S k (Fintype.card W + Fintype.card W) h with ⟨K,_,hK⟩ | ⟨C,sub,card,hc⟩
    · exact (clique_iff G k).mp hk K hK
    have hc' := Finset.Shatters.mono_right sub hs
    apply free
    refine embed_of_realizes ht ha hc ?_ (by omega)
    intro Z hz
    obtain ⟨U,hu,he⟩ := hc' hz
    obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨U,hu,hsub⟩ := hc'.exists_superset
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hu
    refine ⟨a,ha',?_⟩
    intro y hy
    have hx : y ∈ X := (Finset.filter_subset _ X) (hsub hy)
    rw [← he,Finset.mem_inter,trace,Finset.mem_filter]
    simp [hx,hy]
  have occ : B.shatterer⊆(Finset.range D).biUnion (fun i => X.powersetCard i) := by
    intro S hs
    have sh := Finset.mem_shatterer.mp hs
    obtain ⟨U,hu,hsub⟩ := sh.exists_superset
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_biUnion.mpr ⟨S.card,Finset.mem_range.mpr (small S sh),
      Finset.mem_powersetCard.mpr ⟨hsub.trans (Finset.filter_subset _ _),rfl⟩⟩
  exact B.card_le_card_shatterer.trans ((Finset.card_le_card occ).trans
    (Finset.card_biUnion_le.trans (by simp [sauer,D])))
theorem reps {α β : Type} [DecidableEq β] (X : Finset α) (f : α -> β) :
    ∃ S⊆X,S.card = (X.image f).card /\ Set.InjOn f S := by
  classical
  let R := X.image f
  have pr (b : R) : ∃ a ∈ X,f a = b := Finset.mem_image.mp b.property
  choose g hg pe using pr
  have inj : Function.Injective g := fun i j e =>
    Subtype.ext ((pe i).symm.trans ((congrArg f e).trans (pe j)))
  refine ⟨Finset.univ.image g,?_,?_,?_⟩
  · intro x hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
    exact hg b
  · rw [Finset.card_image_of_injective _ inj]
    simp [R]
  · intro x hx y hy eq
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hy
    rw [pe,pe] at eq
    exact congrArg g (Subtype.ext eq)
theorem traceBound [Fintype W] [Finite V] [DecidableEq V] (ht : T.IsTree)
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum <= k) (X A : Finset V) :
    (A.image (trace G X)).card < growth k (Fintype.card W) X.card := by
  classical
  obtain ⟨S,_,card,inj⟩ := reps A (trace G X)
  by_contra! ge
  rw [← card] at ge
  rcases ramsey G S k (sauer X.card (dimBound k (Fintype.card W))) ge with
    ⟨K,_,hK⟩ | ⟨Y,sub,cy,hy⟩
  · exact (clique_iff G k).mp hk K hK
  · have le := independentTraces ht free hk X Y hy
    rw [Finset.card_image_iff.mpr (inj.mono (Finset.coe_subset.mpr sub))] at le
    omega
section Weights
variable {A : Type}
theorem mass_expand (C : Finset V) (f : V -> ℕ) (S : Set V) [DecidablePred (· ∈ S)] :
    mass C f S = ∑ x ∈ C,if x ∈ S then f x else 0 := by
  classical
  unfold mass
  convert Finset.sum_filter (s:=C) (fun x => x ∈ S) f using 1
  congr 2
theorem total (C : Finset V) (f : V -> ℕ) :
    mass C f Set.univ = ∑ x ∈ C,f x := by
  classical
  simp [mass]
theorem lowerPow (a t : ℕ) : (a+t) * a^t <= a * (a+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,pow_succ,← Nat.mul_assoc a]
    refine le_trans ?_ (Nat.mul_le_mul_right (a+1) ih)
    rw [← Nat.mul_assoc,mul_right_comm _ (a^t) a,mul_right_comm _ (a^t) (a+1)]
    apply Nat.mul_le_mul_right
    rw [← Nat.add_assoc,Nat.add_mul,one_mul,Nat.mul_add,mul_one]
    omega
theorem contraction {n : ℕ} (hn : 0 < n) (j : ℕ) :
    2^j * (2*n-1)^(2*n*j) <= (2*n)^(2*n*j) := by
  have h := lowerPow (2*n-1) (2*n)
  rw [Nat.sub_add_cancel (by omega : 1 <= 2*n)] at h
  have b : 2 * (2*n-1)^(2*n) <= (2*n)^(2*n) := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < 2*n - 1)
    rw [← Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) h
  rw [pow_mul _ (2*n) j,pow_mul _ (2*n) j,← mul_pow]
  exact Nat.pow_le_pow_left b j
theorem game (C : Finset V) (hc : C.Nonempty) (F : Finset A) (R : A -> Set V)
    {n : ℕ} (hn : 0 < n)
    (hit : ∀ π : V -> ℕ,0 < mass C π Set.univ →
      ∃ a ∈ F,mass C π Set.univ <= n * mass C π (R a)) :
    ∃ f : A -> ℕ,0 < mass F f Set.univ ∧
      ∀ x ∈ C,mass F f Set.univ <= (4*n)*mass F f {a | x ∈ R a} := by
  classical
  let H := fun (f : A -> ℕ) x => mass F f {a | x ∈ R a}
  let W := fun t (f : A -> ℕ) x => 2^(t-H f x)
  have rounds (t : ℕ) : ∃ f : A -> ℕ,mass F f Set.univ = t ∧
      n^t * mass C (W t f) Set.univ <= (2*n-1)^t * C.card := by
    induction t with
    | zero =>
      refine ⟨fun _ => 0,by simp [mass],?_⟩
      simp [W,total]
    | succ t ih =>
      obtain ⟨f,hs,hw⟩ := ih
      have hp : 0 < mass C (W t f) Set.univ := by
        rw [total]
        exact Finset.sum_pos (fun x _ => Nat.pow_pos (by decide)) hc
      obtain ⟨a,ha,hh⟩ := hit _ hp
      let g := fun i => f i + (if i = a then 1 else 0)
      have update (S : Set A) : mass F g S = mass F f S + if a ∈ S then 1 else 0 := by
        simp [mass,g,Finset.sum_add_distrib,ha]
      refine ⟨g,by rw [update,hs]; simp,?_⟩
      have eq : mass C (W (t+1) g) Set.univ + mass C (W t f) (R a) =
          2 * mass C (W t f) Set.univ := by
        rw [total,total,mass_expand,← Finset.sum_add_distrib,Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro x hx
        have hle : H f x <= t := by
          rw [← hs,total]
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have h' : H g x = H f x + if x ∈ R a then 1 else 0 := update _
        unfold W
        rw [h']
        by_cases ha' : x ∈ R a
        · simp [ha',two_mul]
        · simp [ha',show t+1-H f x = (t-H f x)+1 by omega,pow_succ,mul_comm]
      have le : n * mass C (W (t+1) g) Set.univ <= (2*n-1) * mass C (W t f) Set.univ := by
        have e := congrArg (n * ·) eq
        rw [Nat.mul_add, ← Nat.mul_assoc,n.mul_comm 2] at e
        rw [Nat.sub_mul,one_mul]
        omega
      rw [pow_succ,pow_succ,Nat.mul_assoc,mul_right_comm (_^_) _ _]
      exact le_trans (Nat.mul_le_mul_left _ le) (by
        rw [mul_left_comm,mul_comm (2*n-1)]
        exact Nat.mul_le_mul_right _ hw)
  let j := 2*C.card
  let t := 2*n*j
  obtain ⟨f,hs,hw⟩ := rounds t
  have pc := Finset.card_pos.mpr hc
  refine ⟨f,by rw [hs]; unfold t j; exact Nat.mul_pos (by omega) (by omega),?_⟩
  intro x hx
  rw [hs]
  change t <= 4*n * H f x
  suffices C.card <= H f x by
    rw [show t = 4*n*C.card by unfold t j; ac_rfl]
    exact Nat.mul_le_mul_left _ this
  by_contra! lt
  have ws : W t f x <= mass C (W t f) Set.univ := by
    rw [total]
    exact Finset.single_le_sum (f := W t f) (fun y _ => Nat.zero_le _) hx
  have le : 2^j * W t f x <= 2^t * C.card := by
    apply le_of_mul_le_mul_left _ (Nat.pow_pos hn : 0 < n^t)
    rw [mul_left_comm,← Nat.mul_assoc (n^t),← mul_pow,n.mul_comm 2]
    refine le_trans (Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left _ ws).trans hw)) ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (contraction hn j)
  have pl : C.card < 2^C.card := Nat.lt_two_pow_self
  have bad := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left pl (by exact Nat.pow_pos (by decide) : 0 < 2^t))
    (show 2^t * 2^C.card <= 2^j * W t f x by
      unfold W
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold j; omega))
  exact bad.not_ge le
end Weights
def NetBound (k N m l : ℕ) : Prop :=
  ∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] (A : Finset X) (B : Finset Y)
    (r : Y -> X -> Prop) [∀ y,DecidablePred (r y)],
    (∀ S⊆A,(B.image (fun y => S.filter (r y))).card < growth k N ((N+1)*S.card)) →
    ∀ f : X -> ℕ,0 < mass A f Set.univ →
    ∃ D⊆A,D.card <= l /\ ∀ y ∈ B,mass A f Set.univ <= m * mass A f {x | r y x} →
      ∃ x ∈ D,r y x
def EpsilonNet : Prop := ∀ k N m : ℕ,0 < m -> ∃ l : ℕ,0 < l /\ NetBound k N m l
theorem growth_mono (k N : ℕ) : Monotone (growth k N) := by
  intro a b h
  exact Nat.choose_le_choose k (Nat.add_le_add_left (Finset.sum_le_sum
    fun i _ => Nat.choose_le_choose i h) k)
abbrev Tests (V : Type) := Finset V × Finset V
def dual (G : SimpleGraph V) (x : V) (i : Tests V) := x ∈ region G i.1 i.2
theorem dualTrace [Fintype W] [Finite V] [DecidableEq V] (ht : T.IsTree)
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum <= k)
    (C : Finset V) (S : Finset (Tests V))
    (size : ∀ i ∈ S,i.1.card + i.2.card <= Fintype.card W+1)
    [∀ x,DecidablePred (dual G x)] :
    (C.image (fun y => S.filter (dual G y))).card <
      growth k (Fintype.card W) ((Fintype.card W+1)*S.card) := by
  classical
  let X := S.biUnion fun i => i.1∪i.2
  have small : X.card <= (Fintype.card W + 1) * S.card := by
    apply Finset.card_biUnion_le.trans
    rw [mul_comm]
    simpa using Finset.sum_le_card_nsmul S (fun i => (i.1∪i.2).card)
      (Fintype.card W+1) (fun i hi => (Finset.card_union_le _ _).trans (size i hi))
  obtain ⟨A,sub,hc,inj⟩ := reps C fun y => S.filter (dual G y)
  have hi : Set.InjOn (trace G X) A := by
    intro x hx y hy eq
    apply inj hx hy
    ext i
    rw [Finset.mem_filter,Finset.mem_filter]
    refine and_congr_right fun h => ?_
    have test (v) (hv : v ∈ i.1 \/ v ∈ i.2) : Near G v x ↔ Near G v y := by
      have vin : v ∈ X := Finset.mem_biUnion.mpr ⟨i,h,Finset.mem_union.mpr hv⟩
      have iff : v ∈ trace G X x ↔ v ∈ trace G X y := by rw [eq]
      simp only [trace,Finset.mem_filter,vin,true_and] at iff
      simpa only [Near,eq_comm,G.adj_comm] using iff
    unfold dual region
    simp only [Set.mem_ofPred_eq]
    exact and_congr (forall_congr' fun v => forall_congr' fun hv => test v (Or.inl hv))
      (forall_congr' fun v => forall_congr' fun hv => not_congr (test v (Or.inr hv)))
  rw [← hc,← Finset.card_image_iff.mpr hi]
  exact lt_of_lt_of_le (traceBound ht free hk X A) (growth_mono _ _ small)
theorem primalTrace [Fintype W] [Finite V] [DecidableEq V] (ht : T.IsTree)
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum <= k)
    (A X : Finset V) [∀ v,DecidablePred (Near G v)] :
    (A.image (fun v => X.filter (Near G v))).card <
      growth k (Fintype.card W) ((Fintype.card W+1)*X.card) := by
  have eq : (fun v => X.filter (Near G v)) = trace G X := by
    funext v
    unfold trace
    congr
  rw [eq]
  exact lt_of_lt_of_le (traceBound ht free hk X A)
    (growth_mono _ _ (by rw [Nat.succ_mul]; exact Nat.le_add_left _ _))
theorem cover_cost {I : Type} (C : Finset V) (D : Finset I) (R : I -> Set V)
    (w : Set V -> ℕ) (zero : w ∅ = 0) (mono : Monotone w)
    (sub : ∀ S T,w (S∪T) <= w S + w T)
    (cover : ∀ x ∈ C, ∃ i ∈ D,x ∈ R i) :
    w C <= ∑ i ∈ D,w ((C : Set V)∩R i) := by
  classical
  let U := fun (S : Finset I) => {x | x ∈ C /\ ∃ i ∈ S,x ∈ R i}
  have le (S : Finset I) : w (U S) <= ∑ i ∈ S,w ((C : Set V)∩R i) := by
    induction S using Finset.induction_on with
    | empty => simp [U,zero]
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      refine (mono (show U (insert i S)⊆((C : Set V)∩R i)∪U S from ?_)).trans
        ((sub _ _).trans (Nat.add_le_add_left ih _))
      rintro x ⟨hx,j,hj,h⟩
      rcases Finset.mem_insert.mp hj with rfl|h'
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,j,h',h⟩
  exact (mono (show (C : Set V)⊆U D from fun x h => ⟨h,cover x h⟩)).trans (le D)
theorem lemma19 [Fintype W] (ht : T.IsTree) (k n : ℕ) (hn : 0 < n)
    (net : EpsilonNet) :
    ∃ l : ℕ,0 < l /\ ∀ {V : Type} [Finite V] (G : SimpleGraph V), ¬ T ⊴ G →
      G.cliqueNum <= k -> ∀ (C : Finset V) (w : Set V -> ℕ),
      w ∅ = 0 -> Monotone w -> (∀ S U,w (S∪U) <= w S + w U) →
      0 < w C -> Sampler G C w (Fintype.card W) n l := by
  classical
  obtain ⟨l,hl,hit⟩ := net k (Fintype.card W) (4*n) (by omega)
  refine ⟨l,hl,?_⟩
  intro V _ G free hk C w zero mono sub pos
  let := Fintype.ofFinite V
  let small := fun i : Tests V =>
    i.1.card + i.2.card <= Fintype.card W + 1 ∧
      2*l*w ((C : Set V)∩region G i.1 i.2) <= w C
  let F := Finset.univ.filter small
  let R := fun i : Tests V => region G i.1 i.2
  have witness : ∃ π : V -> ℕ,0 < mass C π Set.univ ∧
      ∀ i ∈ F,n * mass C π (R i) < mass C π Set.univ := by
    by_contra! fail
    have nonempty : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rintro rfl
      simp [zero] at pos)
    obtain ⟨f,hf,hfreq⟩ := game C nonempty F R hn fail
    obtain ⟨D,hD,hd,hmeet⟩ := hit F C (dual G)
      (fun S hS => dualTrace ht free hk C S
        (fun i hi => (Finset.mem_filter.mp (hS hi)).2.1)) f hf
    have cost := cover_cost C D R w zero mono sub (fun x hx => hmeet x hx (hfreq x hx))
    have upper : 2*l*w C <= l*w C := by
      apply (Nat.mul_le_mul_left (2*l) cost).trans
      rw [Finset.mul_sum]
      have le : ∀ i ∈ D,2*l*w ((C : Set V)∩R i) <= w C :=
        fun i hi => (Finset.mem_filter.mp (hD hi)).2.2
      apply (Finset.sum_le_card_nsmul _ _ _ le).trans
      simpa using Nat.mul_le_mul_right (w C) hd
    rw [Nat.mul_assoc] at upper
    have := Nat.mul_pos hl pos
    omega
  obtain ⟨π,hπ,hs⟩ := witness
  refine ⟨π,hπ,?_,?_⟩
  · intro P Q hsize hm
    by_contra! le
    exact hm.not_gt (hs (P,Q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsize,le⟩))
  · obtain ⟨D,_,hd,hmeet⟩ := hit C Finset.univ (Near G)
      (fun X _ => primalTrace ht free hk _ X) π hπ
    exact ⟨D,hd,fun v hv => hmeet v (Finset.mem_univ _) (hv.trans
      (Nat.mul_le_mul_right _ (by omega : n <= 4*n)))⟩
end Sampling
end GS
end M8
section M9
namespace GS
namespace Shadow
open SimpleGraph Sampling
variable {W V : Type} {T : SimpleGraph W} {G : SimpleGraph V}
inductive Plan (T : SimpleGraph W) : W -> Set W -> Prop
| point (x : W) : Plan T x {x}
| join {x y : W} {S U : Set W} (left : Plan T x S) (right : Plan T y U)
    (dis : Disjoint S U)
    (cross : ∀ u ∈ S, ∀ v ∈ U,T.Adj u v ↔ u = x /\ v = y) :
    Plan T x (S∪U)
theorem root_mem {x : W} {S : Set W} (t : Plan T x S) : x ∈ S := by
  induction t with
  | point => exact rfl
  | join _ _ _ _ a _ => exact Or.inl a
theorem cut {x y : W} (ht : T.IsAcyclic) (h : T.Adj x y) :
    ∃ A : Set W,x ∈ A /\ y ∉ A /\ ∀ u ∈ A, ∀ v ∉ A,T.Adj u v ↔ u = x /\ v = y := by
  let H := T.deleteEdges {s(x,y)}
  let A := {z | H.Reachable x z}
  have ax : x ∈ A := Reachable.rfl
  have ay : y ∉ A := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht h)
  refine ⟨A,ax,ay,?_⟩
  intro u hu v hv
  constructor
  · intro e
    have eq : s(u,v) = s(x,y) := by
      by_contra ne
      exact hv ((show H.Reachable x u from hu).trans
        (show H.Adj u v from deleteEdges_adj.mpr ⟨e,ne⟩).reachable)
    rcases Sym2.eq_iff.mp eq with a | a
    · exact a
    · exact (ay (a.1 ▸ hu)).elim
  · rintro ⟨rfl,rfl⟩
    exact h
theorem component [Finite W] (ht : T.IsAcyclic) (S : Set W) (x : W) (hx : x ∈ S) :
    ∃ A⊆S,Plan T x A /\ ∀ u ∈ A, ∀ v ∈ S,T.Adj u v -> v ∈ A := by
  classical
  by_cases a : ∃ y ∈ S,T.Adj x y
  · obtain ⟨y,hy,h⟩ := a
    obtain ⟨C,cx,cy,cc⟩ := cut ht h
    have sa : (S∩C).ncard < S.ncard := Set.ncard_lt_ncard
      ⟨Set.inter_subset_left,fun e => cy (e hy).2⟩
    have sb : (S \ C).ncard < S.ncard := Set.ncard_lt_ncard
      ⟨Set.sdiff_subset,fun e => (e hx).2 cx⟩
    obtain ⟨A,ha,pa,ea⟩ := component ht (S∩C) x ⟨hx,cx⟩
    obtain ⟨B,hb,pb,eb⟩ := component ht (S \ C) y ⟨hy,cy⟩
    refine ⟨A∪B,Set.union_subset (ha.trans Set.inter_subset_left)
      (hb.trans Set.sdiff_subset),Plan.join pa pb
      (Set.disjoint_left.mpr fun u ua ub => (hb ub).2 (ha ua).2)
      (fun u hu v hv => cc u (ha hu).2 v (hb hv).2),?_⟩
    rintro u (hu|hu) v hv e
    · by_cases cv : v ∈ C
      · exact Or.inl (ea u hu v ⟨hv,cv⟩ e)
      · exact Or.inr (((cc u (ha hu).2 v cv).mp e).2.symm ▸ root_mem pb)
    · by_cases cv : v ∈ C
      · exact Or.inl (((cc v cv u (hb hu).2).mp e.symm).1.symm ▸ root_mem pa)
      · exact Or.inr (eb u hu v ⟨hv,cv⟩ e)
  · refine ⟨{x},Set.singleton_subset_iff.mpr hx, .point x, ?_⟩
    rintro u (rfl : u = x) v hv e
    exact (a ⟨v,hv,e⟩).elim
termination_by S.ncard
theorem plan_all [Finite W] (ht : T.IsTree) (x : W) : Plan T x Set.univ := by
  obtain ⟨A,_,p,cl⟩ := component ht.isAcyclic Set.univ x trivial
  have aux {u v : W} (w : T.Walk u v) (hu : u ∈ A) : v ∈ A := by
    induction w with
    | nil => exact hu
    | cons h _ ih => exact ih (cl _ hu _ trivial h)
  have eq : A = Set.univ := Set.eq_univ_of_forall fun y =>
    (ht.connected x y).elim fun w => aux w (root_mem p)
  exact eq ▸ p
structure CopyOn (T : SimpleGraph W) (G : SimpleGraph V) (S : Set W) (f : W -> V) : Prop where
  inj : Set.InjOn f S
  adj : ∀ u ∈ S, ∀ v ∈ S,G.Adj (f u) (f v) ↔ T.Adj u v
def Far (G : SimpleGraph V) (E : Set V) (x : V) := ∀ y ∈ E, ¬ Near G y x
theorem glue {S U : Set W} {x y : W} {f g : W -> V}
    (ha : CopyOn T G S f) (hb : CopyOn T G U g)
    (dis : Disjoint S U) (cross : ∀ u ∈ S, ∀ v ∈ U,T.Adj u v ↔ u = x /\ v = y)
    (edge : G.Adj (f x) (g y))
    (miss : ∀ u ∈ S, ∀ v ∈ U,u ≠ x \/ v ≠ y -> ¬ Near G (f u) (g v)) :
    ∃ j,CopyOn T G (S∪U) j /\ Set.EqOn j f S /\ Set.EqOn j g U := by
  classical
  let j := fun u => if u ∈ S then f u else g u
  have a : Set.EqOn j f S := fun _ hu => if_pos hu
  have b : Set.EqOn j g U := fun _ hu => if_neg (Set.disjoint_right.mp dis hu)
  have c (u) (hu : u ∈ S) (v) (hv : v ∈ U) :
      j u ≠ j v /\ (G.Adj (j u) (j v) ↔ T.Adj u v) := by
    rw [a hu,b hv,cross u hu v hv]
    by_cases h : u = x /\ v = y
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨edge.ne,iff_of_true edge ⟨rfl,rfl⟩⟩
    have m := miss u hu v hv (by tauto)
    exact ⟨fun e => m (Or.inl e),iff_of_false (fun e => m (Or.inr e)) h⟩
  refine ⟨j,⟨?_,?_⟩,a,b⟩
  · rintro u (hu|hu) v (hv|hv) e
    · rw [a hu,a hv] at e; exact ha.inj hu hv e
    · exact ((c u hu v hv).1 e).elim
    · exact ((c v hv u hu).1 e.symm).elim
    · rw [b hu,b hv] at e; exact hb.inj hu hv e
  · rintro u (hu|hu) v (hv|hv)
    · rw [a hu,a hv]; exact ha.adj u hu v hv
    · exact (c u hu v hv).2
    · rw [G.adj_comm,T.adj_comm]; exact (c v hv u hu).2
    · rw [b hu,b hv]; exact hb.adj u hu v hv
theorem singletonCopy (T : SimpleGraph W) (G : SimpleGraph V) (x : W) (p : V) :
    CopyOn T G {x} (fun _ => p) := by
  constructor
  · exact fun _ h _ h' _ => (show _ = x from h).trans (show _ = x from h').symm
  · rintro _ (rfl : _ = x) _ (rfl : _ = _); simp
theorem assemble [Finite W] [Finite V] {y : W} {U : Set W} (t : Plan T y U)
    (q : V) (good : V -> Prop) (E : Set V) (N : ℕ) (room : E.ncard + U.ncard <= N)
    (put : ∀ z B,Plan T z B -> B.ncard < U.ncard →
      ∀ D : Set V,D.ncard <= N -> (∀ v ∈ D,good v) →
      ∃ g,CopyOn T G B g /\ G.Adj q (g z) ∧
        (∀ v ∈ B,good (g v) /\ Far G D (g v)) ∧
        ∀ v ∈ B,v ≠ z -> ¬ Near G q (g v))
    (ge : ∀ v ∈ E,good v) :
    ∃ f,CopyOn T G U f /\ f y = q /\ ∀ v ∈ U,v ≠ y -> good (f v) /\ Far G E (f v) := by
  classical
  induction t with
  | point y => exact ⟨_,singletonCopy T G y q,rfl,fun _ h ne => (ne h).elim⟩
  | @join y z A B ta tb dis cross ih _ =>
    have ca := Set.ncard_lt_ncard (show A ⊂ A∪B from
      ⟨Set.subset_union_left,fun he => Set.disjoint_left.mp dis
        (he (Or.inr (root_mem tb))) (root_mem tb)⟩)
    have cb := Set.ncard_lt_ncard (show B ⊂ A∪B from
      ⟨Set.subset_union_right,fun he => Set.disjoint_left.mp dis
        (root_mem ta) (he (Or.inl (root_mem ta)))⟩)
    obtain ⟨f,hf,eq,hg⟩ := ih (by omega) (fun z B t h => put z B t (h.trans ca))
    let D := E∪f '' (A \ {y})
    have dn : D.ncard <= N := by
      have hd : (f '' (A \ {y})).ncard <= A.ncard :=
        (Set.ncard_image_le (s := A \ {y}) (f := f)).trans (Set.ncard_le_ncard Set.sdiff_subset)
      exact (Set.ncard_union_le _ _).trans (by omega)
    have gd : ∀ v ∈ D,good v := by
      rintro v (h|⟨u,hu,rfl⟩)
      · exact ge v h
      · exact (hg u hu.1 hu.2).1
    obtain ⟨g,hg',edge,safe,away⟩ := put z B tb cb D dn gd
    have miss : ∀ u ∈ A, ∀ v ∈ B,u ≠ y \/ v ≠ z -> ¬ Near G (f u) (g v) := by
      intro u hu v hv h
      by_cases he : u = y
      · rw [he,eq]; exact away v hv (h.resolve_left (not_not.mpr he))
      exact (safe v hv).2 _ (Or.inr ⟨u,⟨hu,he⟩,rfl⟩)
    obtain ⟨j,hj,ja,jb⟩ := glue hf hg' dis cross (by rw [eq]; exact edge) miss
    refine ⟨j,hj,(ja (root_mem ta)).trans eq,?_⟩
    rintro v (hv|hv) ne
    · rw [ja hv]; exact hg v hv ne
    · rw [jb hv]; exact ⟨(safe v hv).1,fun a ha => (safe v hv).2 a (Or.inl ha)⟩
structure Pair (G : SimpleGraph V) where
  C : Set V
  D : Set V
  mu : Set V -> Set V -> ℕ
  empty : ∀ Z,mu ∅ Z = 0
  empty' : ∀ Q,mu Q ∅ = 0
  mono : ∀ {Q Q' Z Z'},Q⊆Q' -> Z⊆Z' -> mu Q Z <= mu Q' Z'
  sub : ∀ Q A B,mu Q (A∪B) <= mu Q A + mu Q B
  sub' : ∀ A B Z,mu (A∪B) Z <= mu A Z + mu B Z
  sep : Disjoint C D
  indep : G.IsIndepSet C
def Pair.trim (p : Pair G) (Q Z : Set V) (hq : Q⊆p.C) (hz : Z⊆p.D) : Pair G :=
  { p with
    C := Q
    D := Z
    sep := p.sep.mono hq hz
    indep := G.isIndepSet_iff.mpr ((G.isIndepSet_iff.mp p.indep).mono hq) }
def Pair.total (p : Pair G) := p.mu p.C p.D
def Pair.atRow (p : Pair G) (x : V) := p.C∩G.neighborSet x
def Pair.value (p : Pair G) (x : V) := p.mu (p.atRow x) p.D
structure World (G : SimpleGraph V) (a : ℕ) where
  ok : Pair G -> Prop
  trim : ∀ p,ok p -> ∀ Q Z hq hz,ok (p.trim Q Z hq hz)
  point : ∀ p,ok p -> ∀ x ∈ p.C,p.mu {x} p.D <= a
  cost : ∀ p,ok p -> ∀ F : Set V,p.mu p.C {y | y ∈ p.D /\ ¬ Far G F y} <= F.ncard * a
structure System (T : SimpleGraph W) (a : ℕ) where
  I : Type
  g : I -> Graph
  free : ∀ i, ¬ T ⊴ (g i).G
  w : ∀ i,World (g i).G a
  large : ∀ m, ∃ i p,(w i).ok p /\ m < p.total
  second : ∀ b m : ℕ, ∃ n : ℕ, ∀ i p,(w i).ok p -> n < p.total →
    ∀ F : Set (g i).V,F.ncard <= b →
      ∃ q,(w i).ok q /\ m < q.total /\ q.D⊆p.D ∧
        (∀ y ∈ q.C,y ∉ p.C /\ Far (g i).G F y) ∧
        (∀ Z⊆q.D,q.mu q.C Z <= p.mu p.C Z)
variable {a : ℕ}
def Conclusion (L : System T a) : Prop :=
  ∃ b, ∀ m, ∃ i p,(L.w i).ok p /\ m < p.total /\ ∀ x ∈ p.D,p.value x <= b
theorem light (L : System T a) (bad : ¬ Conclusion L) (b : ℕ) :
    ∃ m, ∀ i p,(L.w i).ok p →
      p.mu p.C {x | x ∈ p.D /\ p.value x <= b} <= m := by
  classical
  unfold Conclusion at bad
  push Not at bad
  obtain ⟨m,hm⟩ := bad b
  refine ⟨m,?_⟩
  intro i p hp
  let Z := {x | x ∈ p.D /\ p.value x <= b}
  have hz : Z⊆p.D := fun _ h => h.1
  by_contra! h
  obtain ⟨x,hx,e⟩ := hm i _ ((L.w i).trim p hp p.C Z (Set.Subset.refl _) hz) h
  exact e.not_ge ((p.mono (Set.Subset.refl _) hz).trans hx.2)
theorem doubleRows (L : System T a) (bad : ¬ Conclusion L) (b m : ℕ) :
    ∃ n, ∀ i p,(L.w i).ok p -> n < p.total -> ∀ F : Set (L.g i).V,F.ncard <= b →
      ∃ x P Q,(L.w i).ok P /\ (L.w i).ok Q /\ m < P.total /\ m < Q.total ∧
        Far (L.g i).G F x /\ P.C⊆p.C ∧
        (∀ u ∈ P.C,(L.g i).G.Adj x u) ∧
        (∀ v ∈ Q.C,(L.g i).G.Adj x v /\ v ∉ p.C /\ Far (L.g i).G F v) := by
  classical
  obtain ⟨t,ht⟩ := light L bad m
  obtain ⟨n,hn⟩ := L.second b (t+t+b*a)
  refine ⟨n,?_⟩
  intro i p hp size F hf
  obtain ⟨q,hq,large,sub,sep,dom⟩ := hn i p hp size F hf
  have ex : ∃ x ∈ q.D,Far (L.g i).G F x /\ m < p.value x /\ m < q.value x := by
    let A := {x | x ∈ q.D /\ p.value x <= m}
    let B := {x | x ∈ q.D /\ q.value x <= m}
    let R := {x | x ∈ q.D /\ ¬ Far (L.g i).G F x}
    have ca : q.mu q.C A <= t := (dom A fun _ h => h.1).trans
      ((p.mono (Set.Subset.refl _) (show A⊆{x | x ∈ p.D /\ p.value x <= m} from
        fun _ h => ⟨sub h.1,h.2⟩)).trans (ht i p hp))
    have cb : q.mu q.C B <= t := ht i q hq
    have cr : q.mu q.C R <= b*a := ((L.w i).cost q hq F).trans (Nat.mul_le_mul_right _ hf)
    by_contra! no
    have cover : q.D⊆(A∪B)∪R := by
      intro x hx
      by_cases h : Far (L.g i).G F x
      · by_cases h' : m < p.value x
        · exact Or.inl (Or.inr ⟨hx,no x hx h h'⟩)
        · exact Or.inl (Or.inl ⟨hx,le_of_not_gt h'⟩)
      · exact Or.inr ⟨hx,h⟩
    exact large.not_ge ((q.mono (Set.Subset.refl _) cover).trans ((q.sub _ _ _).trans
      (Nat.add_le_add ((q.sub _ _ _).trans (Nat.add_le_add ca cb)) cr)))
  obtain ⟨x,_,xf,xp,xq⟩ := ex
  exact ⟨x,_,_,(L.w i).trim p hp (p.atRow x) p.D Set.inter_subset_left (Set.Subset.refl _),
    (L.w i).trim q hq (q.atRow x) q.D Set.inter_subset_left (Set.Subset.refl _),
    xp,xq,xf,Set.inter_subset_left,fun _ h => h.2,fun v h => ⟨h.2,sep v h.1⟩⟩
def Samples [Finite W] (L : System T a) (l : ℕ) : Prop :=
  ∀ i p,(L.w i).ok p -> 0 < p.total →
    ∀ C : Finset (L.g i).V, ↑C = p.C →
    Sampler (L.g i).G C (fun S => p.mu S p.D) (Nat.card W) (4*(Nat.card W+1)) l
theorem near_symm {x y : V} (h : Near G x y) : Near G y x := h.imp Eq.symm Adj.symm
theorem mass_sub (C : Finset V) (π : V -> ℕ) {S U : Set V} (sub : S⊆U) :
    mass C π S <= mass C π U := by
  classical
  apply Finset.sum_le_sum_of_subset
  intro x hx
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,sub (Finset.mem_filter.mp hx).2⟩
theorem mass_union (C : Finset V) (π : V -> ℕ) (S U : Set V) :
    mass C π (S∪U) <= mass C π S + mass C π U := by
  classical
  unfold mass
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  split_ifs <;> simp_all
theorem mass_avoid [Finite V] (G : SimpleGraph V) (C : Finset V) (π : V -> ℕ)
    (n : ℕ) (E : Set V)
    (thin : ∀ x ∈ E,n * mass C π {v | Near G x v} < mass C π Set.univ) :
    n * mass C π {v | ¬ Far G E v} <= E.ncard * mass C π Set.univ := by
  classical
  have hfin := Set.toFinite E
  induction E,hfin using Set.Finite.induction_on with
  | empty => simp [Far,mass]
  | @insert x E hx _ ih =>
    rw [Set.ncard_insert_of_notMem hx,Nat.succ_mul]
    have su : {v | ¬ Far G (insert x E) v}⊆{v | ¬ Far G E v}∪{v | Near G x v} := by
      intro v h
      exact or_iff_not_imp_right.mpr fun hn he => h (by
        rintro y (rfl | hy)
        · exact hn
        · exact he y hy)
    refine (Nat.mul_le_mul_left _ ((mass_sub _ _ su).trans (mass_union _ _ _ _))).trans ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add (ih fun y hy => thin y (Or.inr hy)) (thin x (Or.inl rfl)).le
theorem robust [Finite W] (L : System T a) {l : ℕ} (sam : Samples L l)
    (i : L.I) (p : Pair (L.g i).G) (hp : (L.w i).ok p)
    (m : ℕ) (big : (2*l)*(m+a) < p.total) :
    ∃ D : Set (L.g i).V,D.ncard <= l ∧
      ∃ good : (L.g i).V -> Prop,(∀ v ∈ p.C,good v) ∧
        (∀ v,Far (L.g i).G D v -> good v) ∧
        ∀ u, ∃ side : Prop, ∀ E : Set (L.g i).V,E.ncard <= Nat.card W →
          (∀ v ∈ E,good v) -> ∃ A⊆p.C,m < p.mu A p.D ∧
            ∀ v ∈ A,Far (L.g i).G E v /\ (Near (L.g i).G u v ↔ side) := by
  classical
  let G := (L.g i).G
  let C := (Set.toFinite p.C).toFinset
  have ec : (C : Set (L.g i).V) = p.C := Set.Finite.coe_toFinset _
  obtain ⟨π,pos,high,D,hd,cover⟩ := sam i p hp (Nat.zero_lt_of_lt big) C ec
  rw [ec] at high
  let N := Nat.card W
  let n := 4*(N+1)
  let M := mass C π Set.univ
  let good := fun v => n * mass C π {x | Near G v x} < M
  refine ⟨D,by simpa using hd,good,?_,?_,?_⟩
  · intro v hv
    by_contra hn
    have hh := high {v} ∅ (by simp)
    have eq : region G {v} ∅ = {x | Near G v x} := by ext; simp [region]
    rw [eq] at hh
    have sub : p.C∩{x | Near G v x}⊆{v} := by
      rintro y ⟨hy,h⟩
      exact (near_indep (G := G) (C := C) (by rw [ec];exact p.indep)
        (by exact_mod_cast (show v ∈ (C : Set _) by rw [ec]; exact hv))
        (by exact_mod_cast (show y ∈ (C : Set _) by rw [ec]; exact hy)) h).symm
    have le := (p.mono sub (Set.Subset.refl p.D)).trans ((L.w i).point p hp v hv)
    exact big.not_ge ((hh (le_of_not_gt hn)).le.trans
      (Nat.mul_le_mul_left _ (le.trans (Nat.le_add_left _ _))))
  · intro v hv
    by_contra hn
    obtain ⟨x,hx,h⟩ := cover v (le_of_not_gt hn)
    exact hv x hx (near_symm h)
  · intro u
    have part : ∃ s : Prop,M <= 2 * mass C π {v | Near G u v ↔ s} := by
      have sub : (Set.univ : Set (L.g i).V) ⊆
          {v | Near G u v ↔ True}∪{v | Near G u v ↔ False} := by
        intro v _; simp; tauto
      have le : M <= _ := (mass_sub C π sub).trans (mass_union _ _ _ _)
      by_cases h : M <= 2 * mass C π {v | Near G u v ↔ True}
      · exact ⟨True,h⟩
      exact ⟨False,by omega⟩
    obtain ⟨s,hs⟩ := part
    refine ⟨s,?_⟩
    intro E he hg
    let R := {v | Far G E v /\ (Near G u v ↔ s)}
    have heavy : M <= n * mass C π R := by
      have sub : {v | Near G u v ↔ s}⊆R∪{v | ¬ Far G E v} :=
        fun v hv => or_iff_not_imp_right.mpr fun h => ⟨not_not.mp h,hv⟩
      have le := Nat.mul_le_mul_left n ((mass_sub C π sub).trans (mass_union _ _ _ _))
      rw [Nat.mul_add] at le
      have err : n * mass C π {v | ¬ Far G E v} <= N*M :=
        (mass_avoid G C π n E hg).trans (Nat.mul_le_mul_right _ he)
      have mul := Nat.mul_le_mul_left n hs
      rw [← Nat.mul_assoc n 2,Nat.mul_comm n 2,Nat.mul_assoc 2 n] at mul
      have eq : n*M = 4*(N*M+M) := by unfold n; rw [Nat.mul_assoc 4,Nat.succ_mul N]
      omega
    have rep : ∃ P Q : Finset (L.g i).V,P.card + Q.card <= N+1 /\ region G P Q = R := by
      let A := (Set.toFinite E).toFinset
      have ca : A.card <= N := by simpa [A,Set.ncard_eq_toFinset_card E (Set.toFinite E)] using he
      by_cases h : s
      · exact ⟨{u},A,by simp; omega,by ext; simp [region,R,Far,A,h,and_comm]⟩
      refine ⟨∅,insert u A,by simp; exact (Finset.card_insert_le _ _).trans (by omega),?_⟩
      ext; simp [region,R,Far,A,h,and_comm]
    obtain ⟨P,Q,hcard,eq⟩ := rep
    have bound := high P Q hcard
    rw [eq] at bound
    refine ⟨p.C∩R,Set.inter_subset_left,?_,fun _ h => h.2⟩
    exact lt_of_not_ge fun h => big.not_ge ((bound heavy).le.trans
      (Nat.mul_le_mul_left _ (h.trans (Nat.le_add_right _ _))))
def Force (L : System T a) (n b m : ℕ) : Prop :=
  ∀ x S,Plan T x S -> S.ncard <= n -> ∀ i p,(L.w i).ok p -> m < p.total →
    ∀ F : Set (L.g i).V,F.ncard <= b -> ∃ f,CopyOn T (L.g i).G S f /\ f x ∈ p.C ∧
      ∀ v ∈ S,v ≠ x -> Far (L.g i).G F (f v)
theorem force [Finite W] (L : System T a) (bad : ¬ Conclusion L)
    {l : ℕ} (sam : Samples L l) (n b : ℕ) : ∃ m,Force L n b m := by
  classical
  induction n generalizing b with
  | zero =>
    refine ⟨0,?_⟩
    intro x S tree size
    exact (((Set.ncard_pos (Set.toFinite _)).mpr ⟨x,root_mem tree⟩).not_ge size).elim
  | succ n ih =>
    let N := Nat.card W
    obtain ⟨m,hm⟩ := ih (b+l+1+N+1)
    obtain ⟨t,ht⟩ := doubleRows L bad b (max m (2*l*(m+a)))
    refine ⟨t,?_⟩
    intro x S tree size i p hp total F hf
    cases tree with
    | point x =>
      have ne : p.C.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
        intro he
        unfold Pair.total at total
        rw [he,p.empty] at total
        omega)
      obtain ⟨u,hu⟩ := ne
      exact ⟨_,singletonCopy T _ x u,hu,fun v hv h => (h hv).elim⟩
    | @join x y A B ta tb dis cross =>
      have sz := Set.ncard_union_eq dis
      have na : 0 < A.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,root_mem ta⟩
      have nb : 0 < B.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y,root_mem tb⟩
      have bound : (A∪B).ncard <= N := Set.ncard_le_card _
      obtain ⟨q,P,Q,okP,okQ,sp,sq,qf,sub,ap,aq⟩ := ht i p hp total F hf
      obtain ⟨D,hd,good,gq,gd,split⟩ := robust L sam i Q okQ m
        (lt_of_le_of_lt (le_max_right _ _) sq)
      let G := (L.g i).G
      let U := insert q (F∪D)
      have cu : U.ncard <= b+l+1 := (Set.ncard_insert_le _ _).trans
        (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans (Nat.add_le_add hf hd)) _)
      obtain ⟨f,cf,fx,away⟩ := hm x A ta (by omega) i P okP
        (lt_of_le_of_lt (le_max_left _ _) sp) U (by omega)
      let E := f '' (A \ {x})
      have ce : E.ncard <= A.ncard := (Set.ncard_image_le (s := A \ {x}) (f := f)).trans
        (Set.ncard_le_ncard Set.sdiff_subset)
      have farE : ∀ v ∈ E,Far G U v := by
        rintro v ⟨u,hu,rfl⟩
        exact away u hu.1 hu.2
      have safeE : ∀ v ∈ E,good v :=
        fun v hv => gd v fun w hw => farE v hv w (Or.inr (Or.inr hw))
      obtain ⟨side,rich⟩ := split (f x)
      have pick (z : W) (R : Set W) (tr : Plan T z R) (cr : R.ncard <= n)
          (J : Set (L.g i).V) (cj : J.ncard <= N) (gj : ∀ v ∈ J,good v) :
          ∃ g,CopyOn T G R g /\ G.Adj q (g z) /\ (G.Adj (f x) (g z) ↔ side) ∧
            f x ≠ g z ∧
            (∀ v ∈ R,good (g v) /\ Far G F (g v) /\ Far G J (g v)) ∧
            ∀ v ∈ R,v ≠ z -> ¬ Near G q (g v) /\ ¬ Near G (f x) (g v) := by
        obtain ⟨H,hs,hbig,hr⟩ := rich J cj gj
        let Z := insert (f x) (U∪J)
        have cz : Z.ncard <= b+l+1+N+1 := (Set.ncard_insert_le _ _).trans
          (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans (Nat.add_le_add cu cj)) _)
        obtain ⟨g,cg,hz,hg⟩ := hm z R tr cr i _
          ((L.w i).trim Q okQ H Q.D hs (Set.Subset.refl _)) hbig Z cz
        have mz := aq _ (hs hz)
        have ne : f x ≠ g z := fun e => mz.2.1 (e ▸ sub fx)
        have test := (hr _ hz).2
        refine ⟨g,cg,mz.1,⟨fun e => test.mp (Or.inr e),
          fun h => (test.mpr h).resolve_left ne⟩,ne,?_,?_⟩
        · intro v hv
          by_cases e : v = z
          · subst v; exact ⟨gq _ (hs hz),mz.2.2,(hr _ hz).1⟩
          have saf := hg v hv e
          exact ⟨gd _ (fun u hu => saf u (Or.inr (Or.inl (Or.inr (Or.inr hu))))),
            fun u hu => saf u (Or.inr (Or.inl (Or.inr (Or.inl hu)))),
            fun u hu => saf u (Or.inr (Or.inr hu))⟩
        · intro v hv ne'
          exact ⟨hg v hv ne' q (Or.inr (Or.inl (Or.inl rfl))),
            hg v hv ne' (f x) (Or.inl rfl)⟩
      have graft : ∃ g,CopyOn T G B g /\ G.Adj (f x) (g y) ∧
          (∀ v ∈ B,Far G F (g v) /\ Far G E (g v)) ∧
          ∀ v ∈ B,v ≠ y -> ¬ Near G (f x) (g v) := by
        by_cases hs : side
        · obtain ⟨g,cg,_,test,_,hg,extra⟩ := pick y B tb (by omega) E (by omega) safeE
          exact ⟨g,cg,test.mpr hs,fun v hv => (hg v hv).2,fun v hv ne => (extra v hv ne).2⟩
        · let ok := fun v => good v /\ Far G F v /\ ¬ Near G (f x) v
          have make : ∀ z R,Plan T z R -> R.ncard < B.ncard →
              ∀ J : Set (L.g i).V,J.ncard <= N -> (∀ v ∈ J,ok v \/ v ∈ E) →
              ∃ g,CopyOn T G R g /\ G.Adj q (g z) ∧
              (∀ v ∈ R,(ok (g v) \/ g v ∈ E) /\ Far G J (g v)) ∧
              ∀ v ∈ R,v ≠ z -> ¬ Near G q (g v) := by
            intro z R tr cr J cj gj
            obtain ⟨g,cg,e,test,ne,hg,extra⟩ := pick z R tr (by omega) J cj
              (fun v hv => (gj v hv).elim And.left (safeE v))
            refine ⟨g,cg,e,?_,fun v hv nv => (extra v hv nv).1⟩
            intro v hv
            obtain ⟨gv,fv,jv⟩ := hg v hv
            refine ⟨Or.inl ⟨gv,fv,?_⟩,jv⟩
            by_cases eq : v = z
            · subst v; exact fun e => hs (test.mp (e.resolve_left ne))
            exact (extra v hv eq).2
          obtain ⟨g,cg,gy,hg⟩ := assemble tb q (fun v => ok v \/ v ∈ E) E N
            (by omega) make (fun _ h => Or.inr h)
          have clean (v) (hv : v ∈ B) (nv : v ≠ y) : ok (g v) :=
            (hg v hv nv).1.resolve_right fun he => (hg v hv nv).2 _ he (Or.inl rfl)
          refine ⟨g,cg,by rw [gy]; exact (ap _ fx).symm,?_,fun v hv nv => (clean v hv nv).2.2⟩
          intro v hv
          by_cases eq : v = y
          · rw [eq,gy]
            exact ⟨qf,fun u hu h => farE u hu q (Or.inl rfl) (near_symm h)⟩
          exact ⟨(clean v hv eq).2.1,(hg v hv eq).2⟩
      obtain ⟨g,cg,edge,safe,extra⟩ := graft
      have miss : ∀ u ∈ A, ∀ v ∈ B,u ≠ x \/ v ≠ y -> ¬ Near G (f u) (g v) := by
        intro u hu v hv h
        by_cases e : u = x
        · rw [e]; exact extra v hv (h.resolve_left (not_not.mpr e))
        exact (safe v hv).2 _ ⟨u,⟨hu,e⟩,rfl⟩
      obtain ⟨j,cj,ja,jb⟩ := glue cf cg dis cross edge miss
      refine ⟨j,cj,by rw [ja (root_mem ta)]; exact sub fx,?_⟩
      rintro v (hv|hv) ne
      · rw [ja hv]; exact fun w hw => away v hv ne w (Or.inr (Or.inl hw))
      · rw [jb hv]; exact (safe v hv).1
theorem lemma6 [Finite W] (ht : T.IsTree) (L : System T a) (k : ℕ)
    (clique : ∀ i,(L.g i).G.cliqueNum <= k) (net : EpsilonNet) : Conclusion L := by
  classical
  let := Fintype.ofFinite W
  obtain ⟨l,_,hs⟩ := lemma19 ht k (4*(Nat.card W+1)) (by omega) net
  have sam : Samples L l := by
    intro i p hp pos C eq
    have result := hs (L.g i).G (L.free i) (clique i) C (fun S => p.mu S p.D)
      (p.empty _) (fun _ _ h => p.mono h (Set.Subset.refl _)) (fun _ _ => p.sub' _ _ _)
      (by rw [eq]; exact pos)
    rw [Nat.card_eq_fintype_card] at result ⊢
    exact result
  by_contra bad
  obtain ⟨m,hm⟩ := force L bad sam (Nat.card W) 0
  obtain ⟨i,p,hp,large⟩ := L.large m
  obtain ⟨x⟩ := ht.connected.nonempty
  obtain ⟨f,hf,_,_⟩ := hm x _ (plan_all ht x) (Set.ncard_le_card _) i p hp large ∅ (by simp)
  exact L.free i ⟨⟨⟨f,fun _ _ e => hf.inj trivial trivial e⟩,fun {u v} => hf.adj u trivial v trivial⟩⟩
end Shadow
end GS
end M9
section M10
namespace GS
namespace Layer
open SimpleGraph Shadow Sampling
variable {W A : Type} {T : SimpleGraph W} {F : Graph -> Prop} {k : ℕ} {β : ℕ -> ℕ}
  {g : Graph} {r m : ℕ}
def hit (G : SimpleGraph A) (C D : Set A) := {x | x ∈ D /\ ∃ y ∈ C,G.Adj x y}
def col (p : Blocks g r) (i : Fin r) := {y | ∃ b,y = p.pos (b,i)}
def shadow (G : SimpleGraph A) (C X : Set A) (x : A) := hit G (C∩G.neighborSet x) X
structure Ready (L : g.V -> Finset A) (m : ℕ) (U : Set g.V)
    (J : Finset (Fin r)) (b : ℕ) (p : Blocks g r) : Prop where
  bricks : ∃ S,Bricks p L m S /\ ∀ i,S i⊆U
  rows : p.X⊆U
  cnt : ∀ D,p.ρ D = D.ncard
  touch : ∀ x ∈ p.X,(p.support x).Nonempty
  low : ∀ i ∈ J, ∀ x ∈ p.X, χ g.G (shadow g.G (col p i) p.X x) <= b
theorem extendReady {L : g.V -> Finset A} {U U' : Set g.V}
    {J : Finset (Fin r)} {b b' : ℕ} {p : Blocks g r}
    (hp : Ready L m U J b p) (hu : U⊆U') (hb : b <= b') :
    Ready L m U' J b' p := by
  obtain ⟨S,br,inc⟩ := hp.bricks
  exact ⟨⟨S,br,fun i => (inc i).trans hu⟩,hp.rows.trans hu,hp.cnt,hp.touch,
    fun i hi x hx => (hp.low i hi x hx).trans hb⟩
theorem restrictReady {L : g.V -> Finset A} {U : Set g.V} {p : Blocks g r}
    {J : Finset (Fin r)} {b : ℕ} (hp : Ready L m U J b p)
    (D : Set p.B) (Y : Set g.V) (sub : Y⊆p.X)
    {s : ℕ} (f : Fin s ↪ Fin r)
    (preserve : ∀ x ∈ Y, ∀ j ∈ D∩p.support x, ∃ i,g.G.Adj x (p.pos (j,f i)))
    (touch : ∀ x ∈ Y, ∃ j ∈ D,j ∈ p.support x) :
    ∃ q : Blocks g s,q.X = Y /\ Ready L m U ∅ 0 q ∧
      ∀ i,col q i = {y | ∃ j ∈ D,y = p.pos (j,f i)} := by
  classical
  let := p.fin
  obtain ⟨S,br,inc⟩ := hp.bricks
  let pos : D × Fin s ↪ g.V :=
    ⟨fun z => p.pos (z.1.val,f z.2),fun _ _ e =>
      Prod.ext (Subtype.ext (congrArg Prod.fst (p.pos.injective e)))
        (f.injective (congrArg Prod.snd (p.pos.injective e)))⟩
  let q : Blocks g s :=
    ⟨Y,D,inferInstance,pos,fun _ he => p.outside _ (sub he),
      fun i x y => p.independent (f i) x y,Set.ncard,
      fun _ _ h => Set.ncard_le_ncard h,Set.ncard_union_le,fun _ => le_rfl⟩
  have bq : Bricks q L m (fun j => S j.val) :=
    ⟨fun j i => br.position _ _,fun j x hx => br.outside _ _ (sub hx),
      fun x hx j y hy e => preserve x hx _ ⟨j.property,br.marked x (sub hx) _ y hy e⟩,
      fun j l ne => br.apart j.val l.val (fun e => ne (Subtype.ext e)),fun j => br.opposite _⟩
  refine ⟨q,rfl,⟨⟨_,bq,fun j => inc j.val⟩,sub.trans hp.rows,fun _ => rfl,?_,by simp⟩,?_⟩
  · intro x hx
    obtain ⟨j,hj,hxj⟩ := touch x hx
    exact ⟨(⟨j,hj⟩ : D),preserve x hx _ ⟨hj,hxj⟩⟩
  · intro i
    ext y
    constructor
    · rintro ⟨j,rfl⟩; exact ⟨j.val,j.property,rfl⟩
    · rintro ⟨j,hj,rfl⟩; exact ⟨(⟨j,hj⟩ : D),rfl⟩
theorem smallPositions {L : g.V -> Finset A} {U : Set g.V} {p : Blocks g r}
    {J : Finset (Fin r)} {b : ℕ} (hp : Ready L m U J b p)
    (i : Fin r) (D : Set p.B) :
    ∃ q : Blocks g (r-1),q.X = p.rows D \ p.rowsAt D i /\ Ready L m U ∅ 0 q := by
  classical
  let H := Finset.univ.erase i
  let e := Fintype.equivFinOfCardEq (α := H) (n:=r-1) (by simp [H])
  let f := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let Y := p.rows D \ p.rowsAt D i
  have keep (x) (hx : x ∈ Y) (j) (hj : j ∈ D∩p.support x) :
      ∃ v,g.G.Adj x (p.pos (j,f v)) := by
    obtain ⟨v,hv⟩ := hj.2
    have hv' : v ∈ H := Finset.mem_erase.mpr ⟨fun he => hx.2 ⟨hx.1.1,j,hj.1,he ▸ hv⟩,
      Finset.mem_univ _⟩
    refine ⟨e ⟨v,hv'⟩,?_⟩
    change g.G.Adj x (p.pos (j,(e.symm (e ⟨v,hv'⟩)).val))
    rwa [e.symm_apply_apply]
  obtain ⟨q,eq,ok,_⟩ := restrictReady hp D Y (fun _ h => h.1.1) f keep (fun _ h => h.1.2)
  exact ⟨q,eq,ok⟩
structure Zone (g : ℕ -> Graph) where
  i : ℕ
  U : Set (g i).V
namespace Zone
variable {g : ℕ -> Graph}
instance : Preorder (Zone g) where
  le x y := ∃ e : x.i = y.i, ∀ v ∈ x.U,e ▸ v ∈ y.U
  le_refl x := ⟨rfl,fun _ h => h⟩
  le_trans := by
    rintro ⟨i,U⟩ ⟨j,Y⟩ ⟨k,Z⟩ ⟨e,h⟩ ⟨e',h'⟩
    dsimp at e e'
    subst j k
    exact ⟨rfl,fun v hv => h' _ (h _ hv)⟩
noncomputable def size (x : Zone g) := χ (g x.i).G x.U
theorem smaller (x : Zone g) (D : Set (g x.i).V) (hd : D⊆x.U) :
    (⟨x.i,D⟩ : Zone g) <= x := ⟨rfl,fun _ h => hd h⟩
variable {A : ℕ -> Type} (L : ∀ i,(g i).V -> Finset (A i)) (m : ℕ)
noncomputable def out (J : Finset (Fin r)) (x : Zone g) (b : ℕ) :=
  sSup {n : ℕ | ∃ p : Blocks (g x.i) r,Ready (L x.i) m x.U J b p ∧
    n = χ (g x.i).G p.X}
theorem exceeds {J : Finset (Fin r)} {x : Zone g} {n b : ℕ} :
    n < out L m J x b ↔ ∃ p : Blocks (g x.i) r,Ready (L x.i) m x.U J b p ∧
      n < χ (g x.i).G p.X := by
  unfold out
  constructor
  · intro h; by_contra! bad
    apply h.not_ge; apply csSup_le'; rintro _ ⟨p,hp,rfl⟩; exact bad p hp
  · rintro ⟨p,hp,h⟩
    apply lt_of_lt_of_le h
    refine le_csSup (s := {n : ℕ | ∃ p : Blocks (g x.i) r,Ready (L x.i) m x.U J b p /\ n = χ (g x.i).G p.X}) ?_ ⟨p,hp,rfl⟩
    refine ⟨x.size,?_⟩
    rintro _ ⟨q,hq,rfl⟩; exact chi_mono _ hq.rows
theorem out_mono (J : Finset (Fin r)) {x y : Zone g} (h : x <= y) (b : ℕ) :
    out L m J x b <= out L m J y b := by
  rcases x with ⟨i,U⟩
  rcases y with ⟨j,Y⟩
  rcases h with ⟨e,he⟩
  change i = j at e
  subst j
  by_contra! bad
  obtain ⟨p,hp,gt⟩ := (exceeds L m).mp bad
  exact (lt_irrefl _ ((exceeds L m (x:=⟨i,Y⟩) (J:=J) (b:=b)).mpr ⟨p,extendReady hp (U' := Y) (fun _ h => he _ h) le_rfl,gt⟩))
def Attain (r : ℕ) : Prop :=
  ∃ S : Set (Zone g),LargeClosed size S /\ Unavoidable size S (out L m (∅ : Finset (Fin r))) 0
theorem minimum {u : ℕ} (hu : Attain L m u) :
    ∃ r a : ℕ,0 < r /\ ∃ S : Set (Zone g),LargeClosed size S ∧
      Unavoidable size S (out L m (∅ : Finset (Fin r))) 0 ∧
      ∀ x ∈ S,out L m (∅ : Finset (Fin (r-1))) x 0 <= a := by
  classical
  have ex : ∃ r,Attain L m r := ⟨u,hu⟩
  let r := Nat.find ex
  obtain ⟨S,hs,un⟩ := (Nat.find_spec ex : Attain L m r)
  have hr : 0 < r := by
    obtain ⟨n,h⟩ := un 0
    obtain ⟨x,hx,hn⟩ := hs.1 n
    obtain ⟨p,hp,big⟩ := (exceeds L m).mp (h x hx hn)
    have hn : p.X.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro e; rw [e,chi_zero] at big; exact Nat.lt_irrefl _ big)
    obtain ⟨y,hy⟩ := hn
    obtain ⟨b,i,_⟩ := hp.touch y hy
    exact lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have bad : ¬Unavoidable size S (out L m (∅ : Finset (Fin (r-1)))) 0 :=
    fun h => (Nat.find_min ex (show r-1 < r by omega)) ⟨S,hs,h⟩
  unfold Unavoidable at bad
  push Not at bad
  obtain ⟨a,ha⟩ := bad
  let R := {x ∈ S | out L m (∅ : Finset (Fin (r-1))) x 0 <= a}
  refine ⟨r,a,hr,R,⟨?_,?_⟩,?_,fun _ h => h.2⟩
  · intro n
    obtain ⟨x,hx,hg,hb⟩ := ha n
    exact ⟨x,⟨hx,hb⟩,hg⟩
  · intro x y hx he
    exact ⟨hs.2 hx.1 he,(out_mono L m _ he 0).trans hx.2⟩
  · intro m'
    obtain ⟨n,hn⟩ := un m'
    exact ⟨n,fun x hx => hn x hx.1⟩
theorem defect {S : Set (Zone g)} {a : ℕ}
    (less : ∀ x ∈ S,out L m (∅ : Finset (Fin (r-1))) x 0 <= a)
    {x : Zone g} (hx : x ∈ S) {p : Blocks (g x.i) r}
    {J : Finset (Fin r)} {b : ℕ} (hp : Ready (L x.i) m x.U J b p)
    (D : Set p.B) (i : Fin r) :
    χ (g x.i).G (p.rows D \ p.rowsAt D i) <= a := by
  obtain ⟨q,eq,ok⟩ := smallPositions hp i D
  rw [← eq]
  exact le_of_not_gt fun h => (less x hx).not_gt ((exceeds L m).mpr ⟨q,ok,h⟩)
end Zone
theorem costFar (a : Normal T k F β) (hg : F g) (E : Set g.V) :
    χ g.G {y | ¬ Far g.G E y} <= E.ncard * (β 1 + 1) := by
  classical
  let N := fun x => {y | g.G.Adj x y}∪{y | y = x}
  have ne (x) : χ g.G (N x) <= β 1 + 1 :=
    (chi_union _ _ _).trans (Nat.add_le_add ((chi_le _ _ _).mpr (localFromM a _ hg x))
      (nameTrace _ _))
  let := Fintype.ofFinite E
  have inc : {y | ¬ Far g.G E y}⊆{y | ∃ x ∈ E.toFinset,y ∈ N x} := by
    intro y hy
    by_contra hn
    apply hy
    intro x hx h
    exact hn ⟨x,Set.mem_toFinset.mpr hx,Or.symm (h.imp Eq.symm id)⟩
  exact (chi_mono _ inc).trans ((chi_cover _ _ N _ (fun x _ => ne x)).trans (by simp))
noncomputable def canon (p : Blocks g r) (i : Fin r) : Pair g.G where
  C := col p i
  D := p.X
  mu Q Z := χ g.G (hit g.G Q Z)
  empty Z := by simp [hit,chi_zero]
  empty' Q := by simp [hit,chi_zero]
  mono hq hz := by
    apply chi_mono
    rintro x ⟨hx,y,hy,e⟩
    exact ⟨hz hx,y,hq hy,e⟩
  sub Q A B := by
    refine le_trans (chi_mono _ (U := hit g.G Q A∪hit g.G Q B) ?_) (chi_union _ _ _)
    rintro x ⟨hx,h⟩
    exact hx.imp (fun h' => ⟨h',h⟩) (fun h' => ⟨h',h⟩)
  sub' A B Z := by
    refine le_trans (chi_mono _ (U := hit g.G A Z∪hit g.G B Z) ?_) (chi_union _ _ _)
    rintro x ⟨hx,y,hy,e⟩
    exact hy.imp (fun h => ⟨hx,y,h,e⟩) (fun h => ⟨hx,y,h,e⟩)
  sep := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨b,rfl⟩ h
    exact p.outside _ h
  indep := by
    apply g.G.isIndepSet_iff.mpr
    rintro _ ⟨b,rfl⟩ _ ⟨c,rfl⟩ _
    exact p.independent _ _ _
def ambient (a : Normal T k F β) (hg : F g) (L : g.V -> Finset A)
    (m : ℕ) (U : Set g.V) (J : Finset (Fin r)) (b : ℕ) (i : Fin r) : World g.G (β 1 + 1) where
  ok q := ∃ p,Ready L m U J b p /\ q.C⊆col p i /\ q.D⊆p.X ∧
    ∀ Q Z,q.mu Q Z = χ g.G (hit g.G Q Z)
  trim := by
    rintro q ⟨p,hp,hc,hd,hm⟩ Q Z hq hz
    exact ⟨p,hp,hq.trans hc,hz.trans hd,hm⟩
  point := by
    rintro q ⟨p,hp,hc,hd,hm⟩ x _
    rw [hm]
    apply le_trans _ (Nat.le_succ _)
    apply le_trans _ ((chi_le _ _ _).mpr (localFromM a _ hg x))
    apply chi_mono
    rintro _ ⟨_,_,(rfl : _ = x),e⟩
    exact e.symm
  cost := by
    rintro q ⟨p,hp,hc,hd,hm⟩ E
    rw [hm]
    refine le_trans (chi_mono _ ?_) (costFar a hg E)
    exact fun _ h => h.1.2
theorem improveReady {L : g.V -> Finset A} {U : Set g.V} {p : Blocks g r}
    {J : Finset (Fin r)} {b b' : ℕ} (hp : Ready L m U J b p)
    (q : Pair g.G) (i : Fin r) (hc : q.C⊆col p i) (hd : q.D⊆p.X)
    (hm : ∀ Q Z,q.mu Q Z = χ g.G (hit g.G Q Z))
    (low : ∀ x ∈ q.D,q.value x <= b') :
    ∃ z : Blocks g r,Ready L m U (insert i J) (max b' b) z /\ q.total = χ g.G z.X := by
  classical
  let D := {j | p.pos (j,i) ∈ q.C}
  let Y := hit g.G q.C q.D
  have sub : Y⊆p.X := fun _ h => hd h.1
  have touch : ∀ x ∈ Y, ∃ j ∈ D,j ∈ p.support x := by
    rintro x ⟨_,y,hy,e⟩
    obtain ⟨j,rfl⟩ := hc hy
    exact ⟨j,hy,i,e⟩
  obtain ⟨z,ex,hz,ec⟩ := restrictReady hp D Y sub (Function.Embedding.refl (Fin r))
    (fun _ _ _ h => h.2) touch
  have sub' : z.X⊆q.D := by rw [ex]; exact fun _ h => h.1
  refine ⟨z,⟨hz.bricks,hz.rows,hz.cnt,hz.touch,?_⟩,?_⟩
  · intro j hj x hx
    rw [ec]
    rcases Finset.mem_insert.mp hj with rfl | h
    · have hlow := low x (sub' hx)
      unfold Pair.value at hlow
      rw [hm] at hlow
      apply le_trans _ (le_max_of_le_left hlow)
      apply chi_mono
      rintro _ ⟨hy,_,⟨⟨k,hk,rfl⟩,he⟩,ha⟩
      exact ⟨sub' hy,_,⟨hk,he⟩,ha⟩
    · apply le_trans _ (le_max_of_le_right (hp.low j h x (hd (sub' hx))))
      apply chi_mono
      rintro _ ⟨hy,_,⟨⟨k,_,rfl⟩,he⟩,ha⟩
      exact ⟨hd (sub' hy),_,⟨⟨k,rfl⟩,he⟩,ha⟩
  · unfold Pair.total; rw [hm,ex]
namespace Zone
variable {g : ℕ -> Graph} {A : ℕ -> Type} (L : ∀ i,(g i).V -> Finset (A i)) (m : ℕ)
variable (a : Normal T k F β) (hg : ∀ i,F (g i))
    (lemma6 : ∀ a (S : Shadow.System T a),(∀ i,(S.g i).G.cliqueNum <= k) -> Shadow.Conclusion S)
theorem total {x : Zone g} {p : Blocks (g x.i) r} {J : Finset (Fin r)} {b c : ℕ}
    (hp : Ready (L x.i) m x.U J b p) (i : Fin r)
    (hd : χ (g x.i).G (p.rows Set.univ \ p.rowsAt Set.univ i) <= c) :
    χ (g x.i).G p.X <= (canon p i).total + c := by
  refine le_trans (chi_mono _ (U := hit (g x.i).G (col p i) p.X ∪
    (p.rows Set.univ \ p.rowsAt Set.univ i)) ?_)
    ((chi_union _ _ _).trans (Nat.add_le_add le_rfl hd))
  intro y hy
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨j,hj⟩ := hp.touch _ hy
  refine ⟨⟨hy,j,trivial,hj⟩,?_⟩
  rintro ⟨_,l,_,e⟩
  exact hn ⟨hy,_,⟨l,rfl⟩,e⟩
include a hg lemma6 in
theorem supply {S : Set (Zone g)} (hs : LargeClosed size S)
    {J : Finset (Fin r)} {b c : ℕ} (un : Unavoidable size S (out L m J) b)
    (less : ∀ x ∈ S,out L m (∅ : Finset (Fin (r-1))) x 0 <= c)
    (i : Fin r) :
    ∃ w : ℕ, ∀ n, ∃ x ∈ S,n < out L m (insert i J) x w := by
  classical
  let w := fun x : S => ambient a (hg x.val.i) (L x.val.i) m x.val.U J b i
  have large : ∀ l, ∃ x : S, ∃ q,(w x).ok q /\ l < q.total := by
    intro l
    obtain ⟨n,hn⟩ := un (l+c)
    obtain ⟨x,hx,gt⟩ := hs.1 n
    obtain ⟨p,hp,big⟩ := (exceeds L m).mp (hn x hx gt)
    have := total L m hp i (defect L m less hx hp Set.univ i)
    refine ⟨⟨x,hx⟩,canon p i,⟨p,hp,Set.Subset.refl _,Set.Subset.refl _,fun _ _ => rfl⟩,?_⟩
    omega
  have ex : ∃ R : Shadow.System T (β 1+1),R.I = S ∧
      ((∀ i,(R.g i).G.cliqueNum <= k) /\ (Shadow.Conclusion R →
        ∃ w : ℕ, ∀ n, ∃ x ∈ S,n < out L m (insert i J) x w)) := by
    refine ⟨⟨S,fun x => g x.val.i,fun _ => a.free _ (hg _),w,large,?_⟩,rfl,
      (fun x => a.clique _ (hg x.val.i)),?_⟩
    · intro t l
      obtain ⟨n,hn⟩ := un (l+c)
      refine ⟨n+t*(β 1+1),?_⟩
      rintro x q ⟨p,hp,hc,hd,hm⟩ big E he
      let G := (g x.val.i).G
      let Y := {y | y ∈ hit G q.C q.D /\ Far G E y}
      have hY : Y⊆x.val.U := fun y hy => hp.rows (hd hy.1.1)
      have ylarge : n < χ G Y := by
        have inc : hit G q.C q.D⊆Y∪{y | ¬ Far G E y} :=
          fun y hy => (em (Far G E y)).imp_left (fun h => ⟨hy,h⟩)
        have cc := (costFar a (hg x.val.i) E).trans (Nat.mul_le_mul_right (β 1+1) he)
        have calc' : q.total <= χ G Y + t*(β 1+1) := by
          unfold Pair.total; rw [hm]
          exact (chi_mono _ inc).trans ((chi_union _ _ _).trans (Nat.add_le_add le_rfl cc))
        exact Nat.lt_of_add_lt_add_right (big.trans_le calc')
      let z : Zone g := ⟨x.val.i,Y⟩
      have hz : z ∈ S := hs.2 x.property (smaller _ _ hY)
      obtain ⟨q',hq,gt⟩ := (exceeds L m).mp (hn z hz ylarge)
      have hh := total L m hq i (defect L m less hz hq Set.univ i)
      refine ⟨canon q' i,⟨q',extendReady hq hY le_rfl,Set.Subset.refl _,Set.Subset.refl _,
        fun _ _ => rfl⟩,?_,(fun _ h => (hq.rows h).1.1),?_,?_⟩
      · exact Nat.lt_of_add_lt_add_right (gt.trans_le hh)
      · rintro y ⟨j,rfl⟩
        obtain ⟨B,br,inside⟩ := hq.bricks
        have mem : q'.pos (j,i) ∈ Y := inside j (br.position _ _)
        exact ⟨fun h => Set.disjoint_left.mp q.sep h mem.1.1,mem.2⟩
      · intro Z hz'
        rw [hm]
        apply chi_mono
        exact fun y hy => ⟨hy.1,(hq.rows (hz' hy.1)).1.2⟩
    · rintro ⟨v,hv⟩
      refine ⟨max v b,?_⟩
      intro l
      obtain ⟨x,q,⟨p,hp,hc,hd,hm⟩,gt,low⟩ := hv l
      obtain ⟨z,hz,eq⟩ := improveReady hp q i hc hd hm low
      exact ⟨x.val,x.property,(exceeds L m).mpr ⟨z,hz,gt.trans_eq eq⟩⟩
  obtain ⟨R,_,hr,final⟩ := ex
  exact final (lemma6 _ R hr)
include a hg lemma6 in
theorem impose (J : Finset (Fin r)) {S : Set (Zone g)} (hs : LargeClosed size S)
    {c : ℕ} (un : Unavoidable size S (out L m (∅ : Finset (Fin r))) 0)
    (less : ∀ x ∈ S,out L m (∅ : Finset (Fin (r-1))) x 0 <= c) :
    ∃ R⊆S,LargeClosed size R /\ ∃ b,Unavoidable size R (out L m J) b := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨S,Set.Subset.refl _,hs,0,un⟩
  | @insert i J _ ih =>
    obtain ⟨R,sub,hr,b,hb⟩ := ih
    let sz := fun x : R => size x.val
    have lift (D : Set R) (hd : LargeClosed sz D) :
        LargeClosed size (Subtype.val '' D) := by
      constructor
      · intro n
        obtain ⟨x,hx,h⟩ := hd.1 n
        exact ⟨x.val,⟨x,hx,rfl⟩,h⟩
      · rintro _ y ⟨x,hx,rfl⟩ hy
        exact ⟨⟨y,hr.2 x.property hy⟩,hd.2 hx hy,rfl⟩
    let out' := fun x : R => out L m (insert i J) x.val
    have give (D : Set R) (hd : LargeClosed sz D) :
        ∃ w, ∀ n, ∃ x ∈ D,n < out' x w := by
      have sub' : Subtype.val '' D⊆R := Set.image_subset_iff.mpr fun x _ => x.property
      have hu : Unavoidable size (Subtype.val '' D) (out L m J) b := by
        intro l
        obtain ⟨n,hn⟩ := hb l
        exact ⟨n,fun x hx => hn x (sub' hx)⟩
      obtain ⟨w,hw⟩ := supply L m a hg lemma6 (lift D hd) hu
        (fun x hx => less x (sub (sub' hx))) i
      refine ⟨w,?_⟩
      intro n
      obtain ⟨_,⟨x,hx,rfl⟩,gt⟩ := hw n
      exact ⟨x,hx,gt⟩
    obtain ⟨D,hd,w,hw⟩ := selection sz out' (fun {x y} h => out_mono L m (insert i J) (x:=x.val) (y:=y.val) h)
      (fun n => by obtain ⟨x,hx,gt⟩ := hr.1 n; exact ⟨⟨x,hx⟩,gt⟩) give
    refine ⟨Subtype.val '' D,Set.image_subset_iff.mpr (fun x _ => sub x.property),
      lift _ hd,w,?_⟩
    intro l
    obtain ⟨n,hn⟩ := hw l
    refine ⟨n,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hn x hx
theorem regular {S : Set (Zone g)} {a : ℕ}
    (less : ∀ x ∈ S,out L m (∅ : Finset (Fin (r-1))) x 0 <= a)
    {x : Zone g} (hx : x ∈ S) {p : Blocks (g x.i) r}
    {b : ℕ} (hp : Ready (L x.i) m x.U Finset.univ b p) :
    p.Regular (r*(a+b)+a) (fun t => t+1) := by
  classical
  let := p.fin
  refine ⟨?_,fun D i => (defect L m less hx hp D i).trans (Nat.le_add_left _ _),?_⟩
  · intro y hy
    let D := fun i => {j | (g x.i).G.Adj y (p.pos (j,i))}
    have cost (i) : χ (g x.i).G (p.rows (D i)) <= a+b := by
      have inc : p.rows (D i)⊆(p.rows (D i) \ p.rowsAt (D i) i) ∪
          shadow (g x.i).G (col p i) p.X y := by
        intro z hz
        apply or_iff_not_imp_left.mpr
        intro hn
        obtain ⟨_,j,hj,he⟩ : z ∈ p.rowsAt (D i) i :=
          by_contra fun h => hn ⟨hz,h⟩
        exact ⟨hz.1,_,⟨⟨j,rfl⟩,hj⟩,he⟩
      exact (chi_mono _ inc).trans ((chi_union _ _ _).trans
        (Nat.add_le_add (defect L m less hx hp _ i) (hp.low i (Finset.mem_univ _) y hy)))
    have inc : p.rows (p.support y)⊆{z | ∃ i ∈ Finset.univ,z ∈ p.rows (D i)} := by
      rintro z ⟨hz,j,⟨i,hi⟩,hj⟩
      exact ⟨i,Finset.mem_univ _,hz,j,hi,hj⟩
    apply (chi_mono _ inc).trans
    apply (chi_cover _ _ _ (a+b) (fun i _ => cost i)).trans
    simp
  · intro t U ht
    rw [hp.cnt] at ht
    obtain ⟨D,hd,eq⟩ := Set.exists_subset_card_eq (s:=U) (show t+1 <= U.ncard from ht)
    exact ⟨D,hd,eq.le,by rw [hp.cnt,eq]; omega⟩
end Zone
def Packing (F : Graph -> Prop) (h : ℕ) : Prop :=
  ∀ (d : ℕ),2 <= d -> ∀ t b m : ℕ, ∀ (g : ℕ -> Graph) (A : ℕ -> Type)
    (L : ∀ n,(g n).V -> Finset (A n)),(∀ n,F (g n)) →
    (∀ n,n < χ (g n).G Set.univ) -> (∀ n x,(L n x).card <= t) →
    (∀ n x,(L n x).Nonempty) -> (∀ n a, χ (g n).G {x | a ∈ L n x} <= b) →
    (∀ n, ¬ Private (g n).G (L n) d (h+1)) →
    ∃ u : ℕ,Zone.Attain L m u
theorem fromPacking {h : ℕ} (a : Normal T k F β)
    (lemma6 : ∀ a (S : Shadow.System T a),(∀ i,(S.g i).G.cliqueNum <= k) -> Shadow.Conclusion S)
    (pack : Packing F h) : BlockSelection F h := by
  classical
  intro d hd t b m g A L hg big width ne tr bad
  obtain ⟨u,hu⟩ := pack d hd t b m g A L hg big width ne tr bad
  obtain ⟨r,c,hr,S,hs,un,less⟩ := Zone.minimum L m hu
  obtain ⟨R,sub,hl,w,hu⟩ := Zone.impose L m a hg lemma6 Finset.univ hs un less
  refine ⟨r,r*(c+w)+c,hr,?_⟩
  intro N
  obtain ⟨n,hn⟩ := hu N
  obtain ⟨x,hx,gt⟩ := hl.1 n
  obtain ⟨p,hp,large⟩ := (Zone.exceeds L m).mp (hn x hx gt)
  obtain ⟨D,br,_⟩ := hp.bricks
  exact ⟨x.i,p,Zone.regular L m less (sub hx) hp,hp.cnt,hp.touch,large,D,br⟩
def Single (g : Graph) (L : g.V -> Finset A) (m : ℕ) (v : Fin r -> g.V) : Prop :=
  Function.Injective v ∧
  ∀ y ∈ Set.range v, ∃ B : Finset g.V,2*m <= B.card ∧
    (∀ z ∈ B,z ∈ Set.range v /\ g.G.Adj y z) ∧
    ∀ z ∈ B, ∀ w ∈ B,z ≠ w -> ¬ g.G.Adj z w /\ Disjoint (L z) (L w)
theorem maximalPack {u n : ℕ} (hu : 0 < u) (L : g.V -> Finset A) (m : ℕ)
    (U : Set g.V) (claim : ∀ Y⊆U,n < χ g.G Y →
      ∃ v : Fin u -> g.V,Set.range v⊆Y /\ Single g L m v) :
    ∃ p : Blocks g u,Ready L m U ∅ 0 p /\ χ g.G U <= u + χ g.G p.X + n := by
  classical
  let apart := fun (v w : Fin u -> g.V) =>
    ∀ i j,v i ≠ w j /\ ¬ g.G.Adj (v i) (w j)
  let : Std.Symm apart := ⟨fun v w h i j => ⟨(h j i).1.symm,fun e => (h j i).2 e.symm⟩⟩
  let M := {H : Set (Fin u -> g.V) | H.Pairwise apart ∧
    ∀ v ∈ H,Set.range v⊆U /\ Single g L m v}
  obtain ⟨H,good,maximal⟩ := (Set.toFinite M).exists_maximal
    (show M.Nonempty from ⟨∅,by simp [M]⟩)
  let Z := {x | ∃ v ∈ H, ∃ i,v i = x}
  let X := {x | x ∈ U /\ x ∉ Z /\ ∃ y ∈ Z,g.G.Adj x y}
  let Y := {x | x ∈ U /\ x ∉ Z /\ ∀ y ∈ Z, ¬ g.G.Adj x y}
  have residual : χ g.G Y <= n := by
    by_contra! hc
    obtain ⟨v,inc,sv⟩ := claim Y (fun _ h => h.1) hc
    have ins : insert v H ∈ M := by
      refine ⟨Set.pairwise_insert_of_symm.mpr ⟨good.1,?_⟩,?_⟩
      · intro w hw _ i j
        have h := inc (Set.mem_range_self i)
        have z : w j ∈ Z := ⟨w,hw,j,rfl⟩
        exact ⟨fun e => h.2.1 (e.symm ▸ z),h.2.2 _ z⟩
      · rintro w (rfl|hw)
        · exact ⟨fun _ h => (inc h).1,sv⟩
        · exact good.2 _ hw
    have hv := maximal ins (show H⊆insert v H from Set.subset_insert _ _)
    exact (inc (Set.mem_range_self ⟨0,hu⟩)).2.1 ⟨v,hv (Set.mem_insert _ _),_,rfl⟩
  have cost : χ g.G Z <= u := by
    let P := fun i => {x | ∃ v ∈ H,v i = x}
    have one (i : Fin u) : χ g.G (P i) <= 1 := by
      refine (chi_le _ _ _).mpr ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
      rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ e
      exact ((good.1 hv hw (fun a => e.ne (congrFun a i)) i i).2 e).elim
    have inc : Z⊆{x | ∃ i ∈ Finset.univ,x ∈ P i} := by
      rintro _ ⟨v,hv,i,rfl⟩
      exact ⟨i,Finset.mem_univ _,v,hv,rfl⟩
    exact (chi_mono _ inc).trans ((chi_cover _ _ P 1 (fun i _ => one i)).trans (by simp))
  let pos : H × Fin u ↪ g.V := by
    refine ⟨fun z => z.1.val z.2,?_⟩
    rintro ⟨⟨v,hv⟩,i⟩ ⟨⟨w,hw⟩,j⟩ (e : v i = w j)
    have eq : v = w := by_contra fun ne => (good.1 hv hw ne i j).1 e
    subst w
    exact Prod.ext rfl ((good.2 v hv).2.1 e)
  let p : Blocks g u :=
    ⟨X,H,inferInstance,pos,fun z hx => hx.2.1 ⟨_,z.1.property,z.2,rfl⟩,
      fun i a b e => (good.1 a.property b.property
        (fun h => e.ne (congrFun h i)) i i).2 e,Set.ncard,
      fun _ _ h => Set.ncard_le_ncard h,Set.ncard_union_le,fun _ => le_rfl⟩
  have br : Bricks p L m (fun j => Set.range j.val) := by
    refine ⟨fun j i => ⟨i,rfl⟩,?_,?_,?_,fun j => (good.2 _ j.property).2.2⟩
    · rintro j _ hx ⟨i,rfl⟩
      exact hx.2.1 ⟨_,j.property,i,rfl⟩
    · rintro x hx j _ ⟨i,rfl⟩ e; exact ⟨i,e⟩
    · rintro j l ne _ ⟨i,rfl⟩ _ ⟨k,rfl⟩
      exact good.1 j.property l.property (fun e => ne (Subtype.ext e)) i k
  refine ⟨p,⟨⟨_,br,fun j => (good.2 _ j.property).1⟩,fun _ h => h.1,
    fun _ => rfl,?_,by simp⟩,?_⟩
  · rintro x ⟨_,_,_,⟨v,hv,i,rfl⟩,he⟩
    exact ⟨(⟨v,hv⟩ : H),i,he⟩
  · have inc : U⊆(Z∪X)∪Y := by
      intro x hx
      by_cases hz : x ∈ Z
      · exact Or.inl (Or.inl hz)
      by_cases hn : ∃ y ∈ Z,g.G.Adj x y
      · exact Or.inl (Or.inr ⟨hx,hz,hn⟩)
      exact Or.inr ⟨hx,hz,fun y hy e => hn ⟨y,hy,e⟩⟩
    exact (chi_mono _ inc).trans ((chi_union _ _ _).trans (Nat.add_le_add
      ((chi_union _ _ _).trans (Nat.add_le_add cost le_rfl)) residual))
def Claim7 (F : Graph -> Prop) (h : ℕ) : Prop :=
  ∀ (d : ℕ),2 <= d -> ∀ t b m : ℕ, ∃ u n : ℕ,0 < u ∧
    ∀ g,F g -> ∀ {A : Type} (L : g.V -> Finset A),(∀ x,(L x).card <= t) →
    (∀ x,(L x).Nonempty) -> (∀ a, χ g.G {x | a ∈ L x} <= b) →
    ¬ Private g.G L d (h+1) -> ∀ Y : Set g.V,n < χ g.G Y →
      ∃ v : Fin u -> g.V,Set.range v⊆Y /\ Single g L m v
theorem packingOfClaim7 {h : ℕ} (cl : Claim7 F h) : Packing F h := by
  intro d hd t b m g A L hg big width ne tr bad
  obtain ⟨u,n,hu,claim⟩ := cl d hd t b m
  refine ⟨u,Set.univ,⟨fun i => ⟨⟨i,Set.univ⟩,trivial,big i⟩,fun _ _ _ _ => trivial⟩,?_⟩
  intro l
  refine ⟨u+l+n,?_⟩
  intro x _ hx
  obtain ⟨p,hp,cost⟩ := maximalPack (n:=n) hu (L x.i) m x.U
    (fun Y _ => claim _ (hg _) _ (width _) (ne _) (tr _) (bad x.i) Y)
  refine (Zone.exceeds L m).mpr ⟨p,hp,?_⟩
  unfold Zone.size at hx
  omega
theorem fromClaim7 {h : ℕ} (a : Normal T k F β)
    (lemma6 : ∀ a (S : Shadow.System T a),(∀ i,(S.g i).G.cliqueNum <= k) -> Shadow.Conclusion S)
    (cl : Claim7 F h) : BlockSelection F h :=
  fromPacking a lemma6 (packingOfClaim7 cl)
end Layer
end GS
end M10
section M11
namespace GS
namespace Positions
open SimpleGraph Shadow Sampling
open scoped Classical
noncomputable section
variable {g : Graph} {r d h k σ K m t c E : ℕ} {p : Blocks g r} {w : ℕ -> ℕ}
    {F : Graph -> Prop} {Z : Type} {T : SimpleGraph Z} {β : ℕ -> ℕ}
variable (s : FailedC F d h r σ K w)
def Lemma10 (L : Finset (Fin r)) (t : ℕ) : Prop :=
  ∀ m c E : ℕ, ∀ P : ∀ i,Set (s.p i).B -> Set (s.g i).V -> Prop,
    (∀ i W U,P i W U -> ∀ D⊆W, ∀ V⊆U,P i D V) →
    (∀ n, ∃ i W U,P i W U /\ U⊆(s.p i).X ∧
      TwoLists (s.p i) W U (lost (s.p i) L) t /\ n < (s.p i).κ W U) →
    ∃ b, ∀ n, ∃ i W U,P i W U /\ U⊆(s.p i).X ∧
      TwoLists (s.p i) W U (lost (s.p i) L) t /\ n < (s.p i).κ W U ∧
      ∀ W'⊆W, ∀ U'⊆U, ∀ D⊆W', ∀ V⊆U', ∀ A : (s.g i).V -> Set (s.g i).V,
        (∀ x ∈ V,A x⊆U' /\ (A x).ncard <= m) →
        χ (s.g i).G {y | ∃ x ∈ V,y ∈ A x} <= c →
        (∀ x ∈ V,(s.p i).ρ {b | b ∈ D∩good (s.p i) L x ∧
          ∀ y ∈ A x,b ∉ (s.p i).support y} <= E) →
        (s.p i).κ D V <= b
namespace Rep
structure Offer (p : Blocks g r) (W : Set p.B) (U : Set g.V) (L : Finset (Fin r))
    (m E : ℕ) (J : Finset (Fin m × Fin r)) (a : ℕ) where
  D : Set p.B
  V : Set g.V
  f : Fin m -> g.V -> g.V
  sw : D⊆W
  su : V⊆U
  rows : ∀ j, ∀ x ∈ V,f j x ∈ U /\ f j x ∉ V
  share : ∀ j, ∀ x ∈ V, ∃ b ∈ p.support x,b ∈ p.support (f j x)
  ind : ∀ j, ∀ x ∈ V, ∀ y ∈ V, ¬ g.G.Adj (f j x) (f j y)
  err : ∀ x ∈ V,p.ρ {b | b ∈ D∩good p L x /\ ∀ j,b ∉ p.support (f j x)} <= E
  cost : ∀ z ∈ J, ∀ b ∈ D, χ g.G {x | x ∈ V /\ g.G.Adj (f z.1 x) (p.pos (b,z.2))} <= a
variable {W : Set p.B} {U : Set g.V} {L : Finset (Fin r)}
  {J : Finset (Fin m × Fin r)} {a : ℕ}
def Offer.extend (o : Offer p W U L m E J a) {W' : Set p.B} {U' : Set g.V}
    (dw : W⊆W') (du : U⊆U') : Offer p W' U' L m E J a :=
  {o with
    sw := o.sw.trans dw
    su := o.su.trans du
    rows := fun j x hx => ⟨du (o.rows j x hx).1,(o.rows j x hx).2⟩}
structure Input (s : FailedC F d h r σ K w) where
  i : ℕ
  W : Set (s.p i).B
  U : Set (s.g i).V
namespace Input
variable {s}
inductive Smaller : Input s -> Input s -> Prop
  | sub {i W U D V} (dw : D⊆W) (vu : V⊆U) :
    Smaller ⟨i,D,V⟩ ⟨i,W,U⟩
instance : Preorder (Input s) where
  le := Smaller
  le_refl x := .sub (Set.Subset.refl _) (Set.Subset.refl _)
  le_trans := by
    intro x y z h h'
    cases h with | sub a b =>
      cases h' with | sub c d => exact .sub (a.trans c) (b.trans d)
def size (x : Input s) := (s.p x.i).κ x.W x.U
def out (L : Finset (Fin r)) (E : ℕ) (J : Finset (Fin m × Fin r)) (x : Input s) (a : ℕ) :=
  sSup {n : ℕ | ∃ o : Offer (s.p x.i) x.W x.U L m E J a,n = (s.p x.i).κ o.D o.V}
theorem exceeds {x : Input s} {n : ℕ} : n < out L E J x a ↔
    ∃ o : Offer (s.p x.i) x.W x.U L m E J a,n < (s.p x.i).κ o.D o.V := by
  unfold out
  constructor
  · intro h; by_contra! bad
    apply h.not_ge; apply csSup_le'; rintro _ ⟨o,rfl⟩; exact bad o
  · rintro ⟨o,h⟩
    apply lt_of_lt_of_le h
    refine le_csSup (s := {n : ℕ | ∃ o : Offer (s.p x.i) x.W x.U L m E J a,
      n = (s.p x.i).κ o.D o.V}) ?_ ⟨o,rfl⟩
    refine ⟨x.size,?_⟩
    rintro _ ⟨q,rfl⟩
    exact (s.p _).kappa_mono q.sw q.su
theorem out_mono (L : Finset (Fin r)) (E : ℕ) (J : Finset (Fin m × Fin r))
    {x y : Input s} (h : x <= y) (a : ℕ) : out L E J x a <= out L E J y a := by
  rcases y with ⟨i,W,U⟩
  cases h with
  | sub dw du =>
    by_contra! bad
    obtain ⟨o,gt⟩ := exceeds.mp bad
    exact (lt_irrefl _ ((exceeds (x := ⟨i,W,U⟩) (s := s) (J:=J) (a:=a) (L:=L) (E:=E)).mpr ⟨o.extend dw du,gt⟩))
end Input
def host (p : Blocks g r) (i : Fin r) := p.X∪Set.range (fun b => p.pos (b,i))
def col (p : Blocks g r) (i : Fin r) (b : p.B) : host p i := ⟨p.pos (b,i),Or.inr ⟨b,rfl⟩⟩
def pulled (p : Blocks g r) (i : Fin r) (D : Set p.B) (Q : Set (host p i)) :=
  {b | b ∈ D /\ col p i b ∈ Q}
def chosen (p : Blocks g r) (i : Fin r) (V : Set g.V) (f : g.V -> g.V)
    (Q : Set (host p i)) := {x | x ∈ V /\ ∃ y ∈ Q,y.val = f x}
def Offer.row (o : Offer p W U L m E J a) (sub : U⊆p.X)
    (z : Fin m × Fin r) (x : o.V) : host p z.2 :=
  ⟨o.f z.1 x.val,Or.inl (sub (o.rows _ _ x.property).1)⟩
def Offer.toPair (o : Offer p W U L m E J a) (sub : U⊆p.X)
    (z : Fin m × Fin r) : Pair (g.sub (host p z.2)).G where
  C := Set.range (o.row sub z)
  D := col p z.2 '' o.D
  mu Q Z := p.κ (pulled p z.2 o.D Z) (chosen p z.2 o.V (o.f z.1) Q)
  empty Z := by
    refine Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans
      ((chi_mono _ (U := ∅) ?_).trans (chi_zero _).le))
    rintro x ⟨⟨_,y,hy,_⟩,_⟩
    exact False.elim hy
  empty' Q := by
    refine Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans
      ((chi_mono _ (U := ∅) ?_).trans (chi_zero _).le))
    rintro x ⟨_,b,⟨_,hb⟩,_⟩
    exact False.elim hb
  mono hq hz := by
    refine p.kappa_mono (fun _ h => ⟨h.1,hz h.2⟩) ?_
    rintro x ⟨hx,y,hy,e⟩
    exact ⟨hx,y,hq hy,e⟩
  sub Q A B := by
    refine le_trans (p.kappa_mono ?_ (Set.Subset.refl _)) (p.kappa_subadd _ _ _)
    exact fun b hb => hb.2.imp (fun h => ⟨hb.1,h⟩) (fun h => ⟨hb.1,h⟩)
  sub' A B Z := by
    refine le_trans (p.kappa_mono (Set.Subset.refl _) ?_) (p.kappa_subadd_rows _ _ _)
    rintro x ⟨hx,y,hy,e⟩
    exact hy.imp (fun h => ⟨hx,y,h,e⟩) (fun h => ⟨hx,y,h,e⟩)
  sep := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨b,_,eq⟩
    have mem := sub (o.rows z.1 x.val x.property).1
    exact p.outside _ ((congrArg Subtype.val eq).symm ▸
      (show (o.row sub z x).val ∈ p.X from mem))
  indep := by
    apply (g.sub (host p z.2)).G.isIndepSet_iff.mpr
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _
    exact o.ind _ _ x.property _ y.property
theorem Offer.mass (o : Offer p W U L m E J a) (sub : U⊆p.X) (z : Fin m × Fin r) :
    p.κ o.D o.V <= (o.toPair sub z).total :=
  p.kappa_mono (fun b hb => ⟨hb,b,hb,rfl⟩)
    (fun x hx => ⟨hx,o.row sub z ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,rfl⟩)
def visible (p : Blocks g r) (i : Fin r) (y : host p i) :=
  {x | x ∈ p.X /\ ∃ b ∈ p.support x,Near (g.sub (host p i)).G y (col p i b)}
theorem visible_cost (reg : p.Regular σ w) (i : Fin r) (y : host p i) :
    χ g.G (visible p i y) <= σ := by
  rcases y with ⟨y,h|⟨b,rfl⟩⟩
  · refine le_trans (chi_mono _ ?_) (reg.1 y h)
    rintro x ⟨hx,b,hb,hit⟩
    refine ⟨hx,b,⟨i,?_⟩,hb⟩
    rcases hit with e|e
    · exact (p.outside (b,i) ((show y = p.pos (b,i) from congrArg Subtype.val e) ▸ h)).elim
    exact e
  rcases (visible p i ⟨_,Or.inr ⟨b,rfl⟩⟩).eq_empty_or_nonempty with emp|⟨x,hx⟩
  · rw [emp,chi_zero]; exact Nat.zero_le _
  have block : ∀ z ∈ visible p i ⟨_,Or.inr ⟨b,rfl⟩⟩,b ∈ p.support z := by
    rintro z ⟨_,c,hc,e|e⟩
    · have eq : b = c := congrArg Prod.fst (p.pos.injective (congrArg Subtype.val e))
      exact eq.symm ▸ hc
    exact (p.independent _ _ _ e).elim
  refine le_trans (chi_mono _ ?_) (reg.1 x hx.1)
  exact fun z hz => ⟨hz.1,b,block x hx,block z hz⟩
def world (reg : p.Regular σ w) (sub : U⊆p.X) (W : Set p.B) (L : Finset (Fin r))
    (E : ℕ) (J : Finset (Fin m × Fin r)) (a : ℕ) (z : Fin m × Fin r) :
    World (g.sub (host p z.2)).G σ where
  ok q := ∃ o : Offer p W U L m E J a,
    q.C⊆(o.toPair sub z).C /\ q.D⊆(o.toPair sub z).D ∧
    ∀ Q Z,q.mu Q Z = (o.toPair sub z).mu Q Z
  trim := by
    rintro q ⟨o,hc,hd,hm⟩ Q Z hq hz
    exact ⟨o,hq.trans hc,hz.trans hd,hm⟩
  point := by
    rintro q ⟨o,hc,hd,hm⟩ y hy
    rw [hm]
    obtain ⟨v,rfl⟩ := hc hy
    refine le_trans (p.kappa_rows _ _ |>.trans (chi_mono _ ?_))
      (reg.1 _ (sub (o.rows z.1 v.val v.property).1))
    rintro x ⟨⟨hx,y,rfl,e⟩,_⟩
    obtain ⟨b,hb,hb'⟩ := o.share z.1 x hx
    exact ⟨sub (o.su hx),b,(show o.f z.1 x = o.f z.1 v.val from e.symm) ▸ hb',hb⟩
  cost := by
    rintro q ⟨o,hc,hd,hm⟩ D
    rw [hm]
    let := Fintype.ofFinite D
    refine le_trans ((p.kappa_rows _ _).trans (chi_mono _ ?_))
      ((chi_cover _ D.toFinset (visible p z.2) σ (fun y _ => visible_cost reg z.2 y)).trans
        (by simp))
    rintro x ⟨hx,b,hb,hxb⟩
    by_contra no
    apply hb.2.2
    intro y hy near
    exact no ⟨y,Set.mem_toFinset.mpr hy,sub (o.su hx.1),b,hxb,near⟩
theorem improve {z : Fin m × Fin r} {b n : ℕ} {sub : U⊆p.X}
    (q : Pair (g.sub (host p z.2)).G) (o : Offer p W U L m E J a)
    (hm : ∀ Q Z,q.mu Q Z = (o.toPair sub z).mu Q Z)
    (gt : max n b < q.total) (low : ∀ x ∈ q.D,q.value x <= b) :
    ∃ u : Offer p W U L m E (insert z J) (max b a),n < p.κ u.D u.V := by
  let D := pulled p z.2 o.D q.D
  let V := chosen p z.2 o.V (o.f z.1) q.C
  have size : max n b < p.κ D V := by
    unfold Pair.total at gt
    rw [hm] at gt; exact gt
  obtain ⟨Y,sy,big,heavy⟩ := (p.kappa_large _ _ _).mp size
  have inc : Y⊆o.V := fun _ h => (sy h).1
  refine ⟨⟨D,Y,o.f,fun _ h => o.sw h.1,inc.trans o.su,
    fun j x h => ⟨(o.rows j _ (inc h)).1,fun e => (o.rows j _ (inc h)).2 (inc e)⟩,
    fun j _ h => o.share j _ (inc h),
    fun j _ h _ h' => o.ind j _ (inc h) _ (inc h'),?_,?_⟩,?_⟩
  · intro x hx
    apply le_trans _ (o.err x (inc hx))
    exact p.mono (fun _ h => ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩)
  · intro j hj v hv
    rcases Finset.mem_insert.mp hj with rfl|hj
    · have val := low (col p j.2 v) hv.2
      unfold Pair.value at val
      rw [hm] at val
      have small : p.small D (chosen p j.2 o.V (o.f j.1) (q.atRow (col p j.2 v))) b :=
        (p.kappa_le _ _ _).mp val
      apply le_max_of_le_left
      refine le_trans (chi_mono _ ?_) small
      rintro x ⟨hx,e⟩
      obtain ⟨_,y,hy,eq⟩ := sy hx
      refine ⟨⟨inc hx,y,⟨hy,?_⟩,eq⟩,(le_max_right _ _).trans_lt (heavy x hx)⟩
      change g.G.Adj (p.pos (v,j.2)) y.val
      rw [eq]; exact e.symm
    refine le_max_of_le_right (le_trans (chi_mono _ ?_) (o.cost j hj v hv.1))
    exact fun _ h => ⟨inc h.1,h.2⟩
  · exact (p.kappa_large _ _ _).mpr ⟨Y,Set.Subset.refl _,(le_max_left _ _).trans_lt big,
      fun x hx => (le_max_left _ _).trans_lt (heavy x hx)⟩
open Input
variable {s}
variable (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.System T a),(∀ i,(R.g i).G.cliqueNum <= k) -> Shadow.Conclusion R)
include norm lemma6 in
theorem supply {S : Set (Input s)} (hs : LargeClosed size S)
    (ok : ∀ x ∈ S,x.U⊆(s.p x.i).X)
    (un : Unavoidable size S (out L E J) a) (z : Fin m × Fin r) :
    ∃ b, ∀ n, ∃ x ∈ S,n < out L E (insert z J) x b := by
  let X := fun x : S => host (s.p x.val.i) z.2
  let G := fun x : S => (s.g x.val.i).sub (X x)
  have mem (x : S) : F (G x) := norm.hereditary _ (s.member x.val.i) _
  let v := fun x : S => world (s.reg x.val.i) (ok x.val x.property) x.val.W L E J a z
  have large : ∀ n, ∃ x : S, ∃ q,(v x).ok q /\ n < q.total := by
    intro n
    obtain ⟨l,hl⟩ := un n
    obtain ⟨x,hx,gt⟩ := hs.1 l
    obtain ⟨o,ho⟩ := exceeds.mp (hl x hx gt)
    exact ⟨⟨x,hx⟩,o.toPair (ok x hx) z,⟨o,Set.Subset.refl _,Set.Subset.refl _,fun _ _ => rfl⟩,
      ho.trans_le (o.mass _ _)⟩
  have ex : ∃ R : Shadow.System T σ,((∀ i,(R.g i).G.cliqueNum <= k) ∧
      (Shadow.Conclusion R -> ∃ b, ∀ n, ∃ x ∈ S,n < out L E (insert z J) x b)) := by
    refine ⟨⟨S,G,fun x => norm.free _ (mem x),v,large,?_⟩,
      (fun x => norm.clique _ (mem x)),?_⟩
    · intro t l
      obtain ⟨n,hn⟩ := un l
      refine ⟨n+t*(β 1+1),?_⟩
      rintro x q ⟨o,hc,hd,hm⟩ big B hb
      let p := s.p x.val.i
      let D := pulled p z.2 o.D q.D
      let V := chosen p z.2 o.V (o.f z.1) q.C
      let Y := {y | y ∈ V /\ Far (s.g x.val.i).G (Subtype.val '' B) y}
      have sy : Y⊆x.val.U := fun _ hy => o.su hy.1.1
      have sd : D⊆x.val.W := fun _ h => o.sw h.1
      have ylarge : n < p.κ D Y := by
        let H := {y | ¬ Far (s.g x.val.i).G (Subtype.val '' B) y}
        have inc : V⊆Y∪H := fun y hy =>
          (em (Far _ (Subtype.val '' B) y)).imp_left (fun h => ⟨hy,h⟩)
        have cost : p.κ D H <= t*(β 1+1) := by
          refine le_trans ((p.kappa_rows _ _).trans (chi_mono _ (Set.sep_subset _ _))) ?_
          exact (Layer.costFar norm (s.member x.val.i) _).trans
            (Nat.mul_le_mul_right _ ((Set.ncard_image_le (s := B) (f := Subtype.val)).trans hb))
        have bound : q.total <= p.κ D Y + t*(β 1+1) := by
          unfold Pair.total
          rw [hm]
          exact (p.kappa_mono (Set.Subset.refl D) inc).trans
            ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add le_rfl cost))
        exact Nat.lt_of_add_lt_add_right (big.trans_le bound)
      let y : Input s := ⟨x.val.i,D,Y⟩
      have hy := hs.2 x.property (show y <= x.val from Input.Smaller.sub sd sy)
      obtain ⟨u,hu⟩ := exceeds.mp (hn y hy ylarge)
      let u' := u.extend sd sy
      refine ⟨u'.toPair (ok _ x.property) z,
        ⟨u',Set.Subset.refl _,Set.Subset.refl _,fun _ _ => rfl⟩,
        hu.trans_le (u'.mass _ _),?_,?_,?_⟩
      · rintro _ ⟨b,hb,rfl⟩
        exact (u.sw hb).2
      · rintro _ ⟨b,rfl⟩
        have hy' := (u.rows z.1 b.val b.property).1
        constructor
        · intro h
          obtain ⟨w,eq⟩ := hc h
          have same : o.f z.1 w.val = u.f z.1 b.val := congrArg Subtype.val eq
          exact (o.rows _ _ w.property).2 (same.symm ▸ hy'.1.1)
        · exact fun t ht e => hy'.2 _ ⟨t,ht,rfl⟩ (e.imp (congrArg Subtype.val) id)
      · intro Z hz
        rw [hm]
        refine p.kappa_mono (fun b h => ⟨(u.sw h.1).1,h.2⟩) ?_
        exact fun _ h => (u.su h.1).1
    · rintro ⟨b,low⟩
      refine ⟨max b a,?_⟩
      intro n
      obtain ⟨x,q,⟨o,_,_,hm⟩,gt,hq⟩ := low (max n b)
      exact ⟨x.val,x.property,exceeds.mpr (improve q o hm gt hq)⟩
  obtain ⟨R,hr,final⟩ := ex
  exact final (lemma6 _ R hr)
include norm lemma6 in
theorem impose (J : Finset (Fin m × Fin r)) {S : Set (Input s)} (hs : LargeClosed size S)
    (ok : ∀ x ∈ S,x.U⊆(s.p x.i).X)
    (un : Unavoidable size S (out L E (∅ : Finset (Fin m × Fin r))) 0) :
    ∃ R⊆S,LargeClosed size R /\ ∃ b,Unavoidable size R (out L E J) b := by
  induction J using Finset.induction_on with
  | empty => exact ⟨S,Set.Subset.refl _,hs,0,un⟩
  | @insert i J _ ih =>
    obtain ⟨R,sub,hr,b,hb⟩ := ih
    let sz := fun x : R => size x.val
    have lift (D : Set R) (hd : LargeClosed sz D) :
        LargeClosed size (Subtype.val '' D) := by
      constructor
      · intro n
        obtain ⟨x,hx,h⟩ := hd.1 n
        exact ⟨x.val,⟨x,hx,rfl⟩,h⟩
      · rintro _ y ⟨x,hx,rfl⟩ hy
        exact ⟨⟨y,hr.2 x.property hy⟩,hd.2 hx hy,rfl⟩
    let out' := fun x : R => out L E (insert i J) x.val
    have give (D : Set R) (hd : LargeClosed sz D) :
        ∃ w, ∀ n, ∃ x ∈ D,n < out' x w := by
      have sub' : Subtype.val '' D⊆R := Set.image_subset_iff.mpr fun x _ => x.property
      have hu : Unavoidable size (Subtype.val '' D) (out L E J) b := by
        intro l
        obtain ⟨n,hn⟩ := hb l
        exact ⟨n,fun x hx => hn x (sub' hx)⟩
      obtain ⟨w,hw⟩ := supply norm lemma6 (lift D hd) (fun x hx => ok x (sub (sub' hx))) hu i
      refine ⟨w,?_⟩
      intro n
      obtain ⟨_,⟨x,hx,rfl⟩,gt⟩ := hw n
      exact ⟨x,hx,gt⟩
    obtain ⟨D,hd,w,hw⟩ := selection sz out'
      (fun {x y} h => out_mono L E (insert i J) (x:=x.val) (y:=y.val) h)
      (fun n => by obtain ⟨x,hx,gt⟩ := hr.1 n; exact ⟨⟨x,hx⟩,gt⟩) give
    refine ⟨Subtype.val '' D,Set.image_subset_iff.mpr (fun x _ => sub x.property),
      lift _ hd,w,?_⟩
    intro l
    obtain ⟨n,hn⟩ := hw l
    refine ⟨n,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hn x hx
theorem impossible (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.System T a),(∀ i,(R.g i).G.cliqueNum <= k) -> Shadow.Conclusion R)
    {S : Set (Input s)} (hs : LargeClosed size S)
    (ok : ∀ x ∈ S,x.U⊆(s.p x.i).X)
    (ls : ∀ x ∈ S,TwoLists (s.p x.i) x.W x.U (lost (s.p x.i) L) t)
    (bd : BoundedSlots s L t)
    (un : Unavoidable size S (out L E (∅ : Finset (Fin m × Fin r))) 0) : False := by
  obtain ⟨R,sub,hr,b,hb⟩ := impose norm lemma6 Finset.univ hs ok un
  obtain ⟨n,hn⟩ := bd m b E
  obtain ⟨l,hl⟩ := hb n
  obtain ⟨x,hx,gt⟩ := hr.1 l
  obtain ⟨o,ho⟩ := exceeds.mp (hl x hx gt)
  exact ho.not_ge (hn x.i o.D o.V (o.su.trans (ok x (sub hx)))
    (restrictLists (ls x (sub hx)) o.sw o.su) o.f
    (fun j y h => ok x (sub hx) (o.rows j y h).1) o.ind
    (fun j l => o.cost (j,l) (Finset.mem_univ _)) o.err)
theorem rowsPartition {I : Type} [Fintype I] (p : Blocks g r)
    (W : Set p.B) (U : Set g.V) (label : g.V -> I) (b : ℕ)
    (big : Fintype.card I*b < p.κ W U) :
    ∃ i : I,b < p.κ W {z | z ∈ U /\ label z = i} := by
  by_contra! low
  let S := fun D : Finset I => {z | z ∈ U /\ label z ∈ D}
  have bound (D : Finset I) : p.κ W (S D) <= D.card*b := by
    induction D using Finset.induction_on with
    | empty =>
      have e : S ∅ = ∅ := by ext; simp [S]
      rw [e]
      exact (p.kappa_rows _ _).trans (by simp [chi_zero])
    | @insert i D hi ih =>
      have inc : S (insert i D)⊆S D∪{z | z ∈ U /\ label z = i} := by
        rintro z ⟨hz,hl⟩
        rcases Finset.mem_insert.mp hl with e|mem
        · exact Or.inr ⟨hz,e⟩
        · exact Or.inl ⟨hz,mem⟩
      rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
      exact (p.kappa_mono (Set.Subset.refl _) inc).trans
        ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add ih (low i)))
  have e : S Finset.univ = U := by ext; simp [S]
  have h := bound Finset.univ
  rw [e,Finset.card_univ] at h
  exact big.not_ge h
theorem enumerate (V : Set g.V) (R : g.V -> Set g.V)
    (bounds : ∀ x ∈ V,(R x).Nonempty /\ (R x).ncard <= m) :
    ∃ f : Fin m -> g.V -> g.V, ∀ x ∈ V,(∀ j,f j x ∈ R x) ∧
      ∀ y ∈ R x, ∃ j,f j x = y := by
  have one (x : g.V) : ∃ f : Fin m -> g.V,x ∈ V →
      (∀ j,f j ∈ R x) /\ ∀ y ∈ R x, ∃ j,f j = y := by
    by_cases hx : x ∈ V
    · let := Fintype.ofFinite (R x)
      let : Nonempty (R x) := (bounds x hx).1.to_subtype
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (show Fintype.card (R x) <= Fintype.card (Fin m) by simpa using (bounds x hx).2)
      refine ⟨fun j => (Function.invFun e j).val,fun _ => ⟨fun j => (Function.invFun e j).property,?_⟩⟩
      intro y hy
      exact ⟨e ⟨y,hy⟩,congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨y,hy⟩)⟩
    exact ⟨fun _ => x,fun h => (hx h).elim⟩
  choose f hf using one
  exact ⟨fun j x => f x j,hf⟩
def Output (p : Blocks g r) (W : Set p.B) (U : Set g.V) (L : Finset (Fin r))
    (m c E n : ℕ) : Prop :=
  ∃ D⊆W, ∃ V⊆U, ∃ A : g.V -> Set g.V,
    (∀ x ∈ V,A x⊆U /\ (A x).ncard <= m) ∧
    χ g.G {y | ∃ x ∈ V,y ∈ A x} <= c ∧
    (∀ x ∈ V,p.ρ {b | b ∈ D∩good p L x /\ ∀ y ∈ A x,b ∉ p.support y} <= E) ∧
    n < p.κ D V
theorem prep {l n : ℕ}
    (empty : ∀ D⊆W, ∀ V⊆U,(∀ x ∈ V,p.ρ (D∩good p L x) <= E) -> p.κ D V <= l)
    (large : Output p W U L m c E (Fintype.card (Fin m -> Fin (c+1))*n+(c+l))) :
    ∃ o : Offer p W U L m E ∅ 0,n < p.κ o.D o.V := by
  obtain ⟨D,sd,V,sv,A,card,color,err,big⟩ := large
  let H := {y | ∃ x ∈ V,y ∈ A x}
  let R := fun x => {y | y ∈ A x /\ ∃ b ∈ p.support x,b ∈ p.support y}
  let N := {x | x ∈ V /\ ¬ (R x).Nonempty}
  have small : p.κ D N <= l := by
    apply empty D sd N (fun _ h => sv h.1)
    intro x hx
    refine le_trans (p.mono ?_) (err x hx.1)
    intro b hb
    refine ⟨hb,?_⟩
    intro y hy by'
    obtain ⟨i,_,hi⟩ := hb.2
    exact hx.2 ⟨y,hy,b,⟨i,hi⟩,by'⟩
  let Y := {x | x ∈ V /\ x ∉ H /\ (R x).Nonempty}
  have inc : V⊆Y∪(H∪N) := by
    intro x hx
    by_cases h : x ∈ H
    · exact Or.inr (Or.inl h)
    by_cases a : (R x).Nonempty
    · exact Or.inl ⟨hx,h,a⟩
    exact Or.inr (Or.inr ⟨hx,a⟩)
  have cost : p.κ D (H∪N) <= c+l :=
    (p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add
      ((p.kappa_rows _ _).trans ((chi_mono _ (Set.sep_subset _ _)).trans color)) small)
  have gt := Nat.lt_of_add_lt_add_right (big.trans_le
    ((p.kappa_mono (Set.Subset.refl _) inc).trans ((p.kappa_subadd_rows _ _ _).trans
      (Nat.add_le_add le_rfl cost))))
  obtain ⟨f,hf⟩ := enumerate (g:=g) Y R (m:=m) (fun x hx =>
    ⟨hx.2.2,(Set.ncard_le_ncard (Set.sep_subset _ _)).trans (card x hx.1).2⟩)
  obtain ⟨clr,bound,proper⟩ := (chi_le _ _ _).mp color
  let label := fun x j => (⟨min (clr (f j x)) c,Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (c+1))
  obtain ⟨pat,hpat⟩ := rowsPartition p D Y label n gt
  let Z := {x | x ∈ Y /\ label x = pat}
  have inH (j) (x) (hx : x ∈ Z) : f j x ∈ H := ⟨x,hx.1.1,((hf x hx.1).1 j).1⟩
  have eq (j) (x) (hx : x ∈ Z) : clr (f j x) = (pat j).val := by
    rw [← hx.2]; exact (min_eq_left (bound _ (inH j x hx)).le).symm
  refine ⟨⟨D,Z,f,sd,fun _ h => sv h.1.1,
    fun j x h => ⟨(card x h.1.1).1 ((hf x h.1).1 j).1,fun e => e.1.2.1 (inH j x h)⟩,
    fun j x h => ((hf x h.1).1 j).2,
    fun j x hx y hy e => proper _ (inH j x hx) _ (inH j y hy) e
      ((eq j x hx).trans (eq j y hy).symm),?_,by simp⟩,hpat⟩
  intro x hx
  refine le_trans (p.mono ?_) (err x hx.1.1)
  intro b hb
  refine ⟨hb.1,?_⟩
  intro y hy mem
  obtain ⟨i,_,hi⟩ := hb.1.2
  obtain ⟨j,e⟩ := (hf _ hx.1).2 y ⟨hy,b,⟨i,hi⟩,mem⟩
  exact hb.2 j (e.symm ▸ mem)
end Rep
open Rep Rep.Input
theorem lemma10 (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.System T a),(∀ i,(R.g i).G.cliqueNum <= k) -> Shadow.Conclusion R)
    {L : Finset (Fin r)} {t : ℕ} (bd : BoundedSlots s L t) : Lemma10 s L t := by
  intro m c E P closed large
  let S := {x : Input s | P x.i x.W x.U /\ x.U⊆(s.p x.i).X ∧
    TwoLists (s.p x.i) x.W x.U (lost (s.p x.i) L) t}
  have hs : LargeClosed size S := by
    constructor
    · intro n
      obtain ⟨i,W,U,hp,sub,ls,gt⟩ := large n
      exact ⟨⟨i,W,U⟩,⟨hp,sub,ls⟩,gt⟩
    · intro x y hx hy
      cases hy with
      | sub dw vu =>
        exact ⟨closed _ _ _ hx.1 _ dw _ vu,vu.trans hx.2.1,restrictLists hx.2.2 dw vu⟩
  have bound : ∃ b, ∀ n, ∃ x ∈ S,n < size x ∧
      ¬ Output (s.p x.i) x.W x.U L m c E b := by
    by_contra! bad
    apply impossible (m:=m) (E:=E) norm lemma6 hs (fun _ h => h.2.1) (fun _ h => h.2.2) bd
    intro n
    obtain ⟨l,hl⟩ := bd 0 0 E
    obtain ⟨j,hj⟩ := bad (Fintype.card (Fin m -> Fin (c+1))*n+(c+l))
    refine ⟨j,?_⟩
    intro x hx big
    apply exceeds.mpr
    apply prep (l:=l) (c:=c) _ (hj x hx big)
    intro D sd V sv small
    let f : Fin 0 -> (s.g x.i).V -> (s.g x.i).V := Fin.elim0
    refine hl x.i D V (sv.trans hx.2.1) (restrictLists hx.2.2 sd sv) f
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) ?_
    intro y hy
    exact ((s.p x.i).mono (Set.sep_subset _ _)).trans (small y hy)
  obtain ⟨b,hb⟩ := bound
  refine ⟨b,?_⟩
  intro n
  obtain ⟨x,hx,big,no⟩ := hb n
  refine ⟨x.i,x.W,x.U,hx.1,hx.2.1,hx.2.2,big,?_⟩
  intro W' sw U' su D sd V sv A valid color err
  exact le_of_not_gt (fun gt => no ⟨D,sd.trans sw,V,sv.trans su,A,
    fun y hy => ⟨(valid y hy).1.trans su,(valid y hy).2⟩,color,err,gt⟩)
end
end Positions
end GS
end M11
section M12
namespace GS
namespace Records
open SimpleGraph Positions
open scoped Classical
noncomputable section
variable {g : Graph} {r d h σ K n b : ℕ} {p : Blocks g r}
  {W : Set p.B} {L : Finset (Fin r)} {U : Set g.V} {C : Finset g.V}
def seen (p : Blocks g r) (A : Finset g.V) :=
  {u | ∃ x ∈ A,u ∈ p.support x}
def touched (p : Blocks g r) (L : Finset (Fin r)) (C : Finset g.V) :=
  {u | ∃ z ∈ C,u ∈ good p L z}
def near (h : ℕ) (g : Graph) (C : Finset g.V) :=
  {x | 2 <= h /\ ∃ z ∈ C,g.G.Adj x z}
def apart (h : ℕ) (g : Graph) (C : Finset g.V) : Prop :=
  2 <= h -> ∀ z ∈ C, ∀ z' ∈ C, ¬ g.G.Adj z z'
structure Admissible (p : Blocks g r) (h n K : ℕ) (U : Set g.V)
    (C : Finset g.V) : Prop where
  sub : ↑C⊆U
  ind : apart h g C
  test : ∀ A : Finset g.V, ↑A⊆U -> A.card <= n →
    (C.filter fun z => p.ρ (p.support z \ seen p A) <= K).card <= n
def level (K n b j : ℕ) := K + (n-j)*b
def failsTest (p : Blocks g r) (L : Finset (Fin r)) (W : Set p.B)
    (n K b : ℕ) (A : Finset g.V) (z : g.V) :=
  p.ρ ((W∩good p L z) \ seen p A) <= level K n b A.card
structure Strong (p : Blocks g r) (L : Finset (Fin r)) (W : Set p.B)
    (h n K b : ℕ) (U : Set g.V) (C : Finset g.V) : Prop where
  sub : ↑C⊆U
  ind : apart h g C
  test : ∀ A : Finset g.V, ↑A⊆U -> A.card <= n →
    (C.filter (failsTest p L W n K b A)).card <= A.card
theorem Strong.admissible (a : Strong p L W h n K b U C) : Admissible p h n K U C := by
  refine ⟨a.sub,a.ind,?_⟩
  intro A sub size
  refine le_trans (Finset.card_le_card ?_) ((a.test A sub size).trans size)
  intro z hz
  obtain ⟨hc,low⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨hc,?_⟩
  apply le_trans _ (le_trans low (Nat.le_add_right _ _))
  apply p.mono
  rintro u ⟨⟨_,i,_,he⟩,ne⟩
  exact ⟨⟨i,he⟩,ne⟩
theorem maximal (p : Blocks g r) (L : Finset (Fin r)) (W : Set p.B)
    (h n K b : ℕ) (U : Set g.V) :
    ∃ C,Strong p L W h n K b U C ∧
      ∀ x ∉ C, ¬ Strong p L W h n K b U (insert x C) := by
  let := Fintype.ofFinite g.V
  let D := Finset.univ.filter (Strong p L W h n K b U)
  have empty : ∅ ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simp,by simp [apart],by simp⟩
  obtain ⟨C,hc,hi⟩ := D.exists_max_image Finset.card ⟨_,empty⟩
  refine ⟨C,(Finset.mem_filter.mp hc).2,?_⟩
  intro x hx hs
  have le := hi _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)
  rw [Finset.card_insert_of_notMem hx] at le
  omega
theorem blocked (a : Strong p L W h n K b U C)
    {x : g.V} (hx : x ∈ U) (free : x ∉ near h g C)
    (no : ¬ Strong p L W h n K b U (insert x C)) :
    ∃ A : Finset g.V, ↑A⊆U /\ A.card <= n ∧
      (C.filter (failsTest p L W n K b A)).card = A.card /\ failsTest p L W n K b A x := by
  by_contra absent
  apply no
  constructor
  · rw [Finset.coe_insert]
    exact Set.insert_subset hx a.sub
  · intro hh z hz y hy
    rcases Finset.mem_insert.mp hz with rfl|hc <;> rcases Finset.mem_insert.mp hy with rfl|hc'
    · exact fun e => e.ne rfl
    · exact fun e => free ⟨hh,y,hc',e⟩
    · exact fun e => free ⟨hh,z,hc,e.symm⟩
    · exact a.ind hh z hc y hc'
  intro A sub size
  have le := a.test A sub size
  rw [Finset.filter_insert]
  split
  next hits =>
    have ne := fun eq => absent ⟨A,sub,size,eq,hits⟩
    exact (Finset.card_insert_le _ _).trans (lt_of_le_of_ne le ne)
  · exact le
def heavy (p : Blocks g r) (L : Finset (Fin r)) (W : Set p.B) (b : ℕ)
    (U : Set g.V) (C : Finset g.V) : Set g.V :=
  {y | y ∈ U /\ b < p.ρ ((W∩touched p L C)∩p.support y)}
theorem onlyHeavy (a : Strong p L W h n K b U C)
    {A : Finset g.V} (sub : ↑A⊆U) (size : A.card <= n)
    (sat : (C.filter (failsTest p L W n K b A)).card = A.card) :
    ↑A⊆heavy p L W b U C := by
  intro y hy
  refine ⟨sub hy,?_⟩
  by_contra! low
  have small : (A.erase y).card < A.card := Finset.card_erase_lt_of_mem hy
  have le := a.test (A.erase y) (fun _ h => sub (Finset.mem_of_mem_erase h))
    (small.le.trans size)
  have add : level K n b (A.erase y).card = level K n b A.card + b := by
    have eq := Finset.card_erase_add_one hy
    unfold level
    rw [show n - (A.erase y).card = n - A.card + 1 by omega,Nat.succ_mul,Nat.add_assoc]
  refine small.not_ge (le_trans (le_trans sat.ge (Finset.card_le_card ?_)) le)
  intro z hz
  obtain ⟨hc,fz⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨hc,?_⟩
  unfold failsTest
  rw [add]
  refine (p.mono ?_).trans ((p.subadd _ _).trans (Nat.add_le_add fz low))
  rintro u ⟨⟨hw,hg⟩,no⟩
  apply or_iff_not_imp_right.mpr
  refine fun hn => ⟨⟨hw,hg⟩,?_⟩
  rintro ⟨x,hx,e⟩
  by_cases eq : x = y
  · subst x
    exact hn ⟨⟨hw,z,hc,hg⟩,e⟩
  exact no ⟨x,Finset.mem_erase.mpr ⟨eq,hx⟩,e⟩
def Clean (p : Blocks g r) (h n K : ℕ) (U : Set g.V) (a : ℕ) :=
  ∀ Y⊆U, ∀ C,Admissible p h n K Y C -> χ g.G (Y∩near h g C) <= a
theorem cleanOne (p : Blocks g r) (n K : ℕ) (U : Set g.V) : Clean p 1 n K U 0 := by
  intro Y _ C _
  simp [near,chi_zero]
def Scarce (p : Blocks g r) (L : Finset (Fin r)) (W : Set p.B)
    (h n K b : ℕ) (U : Set g.V) :=
  ∀ Y⊆U, ∀ C,Admissible p h n K Y C -> p.κ (W∩touched p L C) Y <= b
theorem representatives {a : ℕ} (clean : Clean p h n K U a)
    (poor : Scarce p L W h n K b U)
    (many : ∀ x ∈ U,b < p.ρ (W∩good p L x)) :
    ∃ V⊆U, χ g.G (U \ V) <= b+a ∧
    ∃ A : g.V -> Set g.V,(∀ x ∈ V,A x⊆U /\ (A x).ncard <= n) ∧
      χ g.G {y | ∃ x ∈ V,y ∈ A x} <= b ∧
      (∀ x ∈ V,p.ρ {u | u ∈ W∩good p L x /\ ∀ y ∈ A x,u ∉ p.support y} <= level K n b 0) := by
  obtain ⟨C,st,mx⟩ := maximal p L W h n K b U
  let H := heavy p L W b U C
  have small : χ g.G H <= b :=
    (p.kappa_le _ _ _).mp (poor U (Set.Subset.refl _) C st.admissible)
  have inc : ↑C⊆H := by
    intro x hx
    have hu := st.sub hx
    refine ⟨hu,(many x hu).trans_le (p.mono ?_)⟩
    rintro u ⟨hw,j,hj,e⟩
    exact ⟨⟨hw,x,hx,j,hj,e⟩,j,e⟩
  let V := U \ (H∪near h g C)
  have aux (x : g.V) : ∃ A : Finset g.V,x ∈ V →
      ↑A⊆H /\ A.card <= n /\ failsTest p L W n K b A x := by
    by_cases hx : x ∈ V
    · have no : x ∉ C := fun he => hx.2 (Or.inl (inc he))
      obtain ⟨A,sub,size,sat,f⟩ := blocked st hx.1 (fun he => hx.2 (Or.inr he)) (mx x no)
      exact ⟨A,fun _ => ⟨onlyHeavy st sub size sat,size,f⟩⟩
    · exact ⟨∅,fun h => (hx h).elim⟩
  choose A ha using aux
  refine ⟨V,Set.sdiff_subset,?_,fun x => ↑(A x),?_,?_,?_⟩
  · refine (chi_mono _ ?_).trans ((chi_union _ _ _).trans
      (Nat.add_le_add small (clean U (Set.Subset.refl _) C st.admissible)))
    rintro x ⟨hx,no⟩
    exact or_iff_not_imp_left.mpr fun hn => ⟨hx,Classical.byContradiction fun hn' =>
      no ⟨hx,fun h => h.elim hn hn'⟩⟩
  · intro x hx
    exact ⟨fun y hy => ((ha x hx).1 hy).1,by simpa using (ha x hx).2.1⟩
  · refine (chi_mono _ ?_).trans small
    rintro y ⟨x,hx,hy⟩
    exact (ha x hx).1 hy
  · intro x hx
    have he := (ha x hx).2.2
    unfold failsTest at he
    refine (p.mono ?_).trans (he.trans ?_)
    · rintro u ⟨hu,ne⟩
      exact ⟨hu,fun ⟨y,hy,e⟩ => ne y hy e⟩
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
variable {F : Graph -> Prop} {w : ℕ -> ℕ} {t : ℕ} {s : FailedC F d h r σ K w}
theorem claim13 (rep : Lemma10 s L t) (escape : GoodEscape s L t)
    (n K' b a : ℕ) :
    ∃ N, ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V),U⊆(s.p i).X →
      TwoLists (s.p i) W U (lost (s.p i) L) t →
      Clean (s.p i) h n K' U a -> N < (s.p i).κ W U →
      ∃ Y⊆U, ∃ C,Admissible (s.p i) h n K' Y C ∧
        b < (s.p i).κ (W∩touched (s.p i) L C) Y := by
  let P := fun i (W : Set (s.p i).B) U =>
    Clean (s.p i) h n K' U a /\ Scarce (s.p i) L W h n K' b U
  have closed : ∀ i W U,P i W U -> ∀ D⊆W, ∀ Y⊆U,P i D Y := by
    intro i W U hp D hD Y hY
    exact ⟨fun Z hZ => hp.1 Z (hZ.trans hY),fun Z hZ C adm =>
      ((s.p i).kappa_mono (Set.inter_subset_inter hD (Set.Subset.refl _)) (Set.Subset.refl _)).trans
        (hp.2 Z (hZ.trans hY) C adm)⟩
  by_contra! bad
  have large : ∀ n, ∃ i W U,P i W U /\ U⊆(s.p i).X ∧
      TwoLists (s.p i) W U (lost (s.p i) L) t /\ n < (s.p i).κ W U := by
    intro N
    obtain ⟨i,W,U,sub,ls,cl,big,hpoor⟩ := bad N
    exact ⟨i,W,U,⟨cl,hpoor⟩,sub,ls,big⟩
  obtain ⟨c,pick⟩ := rep n b (level K' n b 0) P closed large
  obtain ⟨e,esc⟩ := escape 0 b
  obtain ⟨i,W,U,hp,sub,ls,big,bound⟩ := pick (c+(b+a)+e)
  obtain ⟨Z,hZ,hχ,hρ⟩ := ((s.p i).kappa_large W U _).mp big
  let Y := {x | x ∈ Z /\ b < (s.p i).ρ (W∩good (s.p i) L x)}
  have sy : Y⊆U := fun _ hy => hZ hy.1
  have loss : χ (s.g i).G (Z \ Y) <= e := by
    have aux := esc i W Z (hZ.trans sub) (Positions.restrictLists ls (Set.Subset.refl _) hZ)
      (fun x hx => lt_of_le_of_lt (Nat.le_add_left _ _) (hρ x hx))
      (fun _ => (∅ : Finset Empty)) (by simp) (by simp)
    refine (chi_mono _ ?_).trans aux
    rintro x ⟨hx,no⟩
    refine ⟨hx,∅,by simp,?_⟩
    have le : (s.p i).ρ (W∩good (s.p i) L x) <= b := le_of_not_gt fun h => no ⟨hx,h⟩
    refine ((s.p i).mono ?_).trans le
    exact fun _ hb => hb.1
  have py := closed i W U hp W (Set.Subset.refl _) Y sy
  obtain ⟨V,hV,del,A,ha,small,err⟩ := representatives py.1 py.2 (fun x hx => hx.2)
  have lo := bound W (Set.Subset.refl _) Y sy W (Set.Subset.refl _) V hV A ha small err
  have gt : c < χ (s.g i).G V := by
    by_contra! lt
    refine hχ.not_ge ((chi_mono _ ?_).trans ((chi_union _ _ _).trans
      (Nat.add_le_add ((chi_union _ _ _).trans (Nat.add_le_add lt del)) loss)))
    intro x hx
    by_cases hy : x ∈ Y
    · exact Or.inl ((em (x ∈ V)).imp_right fun h => ⟨hy,h⟩)
    · exact Or.inr ⟨hx,hy⟩
  exact lo.not_gt (((s.p i).kappa_large _ _ _).mpr
    ⟨V,Set.Subset.refl _,gt,fun x hx =>
      lt_of_le_of_lt (by omega) (hρ _ (hV hx).1)⟩)
theorem sample {I : Type} [Fintype I] (P : I -> Type) [DecidableEq I] [∀ i,Fintype (P i)]
    (bad : ∀ i,(∀ j,P j) -> Finset (P i))
    (stable : ∀ i f v,bad i (Function.update f i v) = bad i f)
    (few : ∀ i f,(bad i f).card <= n)
    (big : ∀ i,Fintype.card I * n < Fintype.card (P i)) :
    ∃ f : ∀ j,P j, ∀ i,f i ∉ bad i f := by
  let X := ∀ j,P j
  have pt : ∀ i,Nonempty (P i) := fun i => Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (big i))
  let nx : Nonempty X := ⟨fun i => Classical.choice (pt i)⟩
  let D := fun i => Finset.univ.filter fun f : X => f i ∈ bad i f
  have count (i : I) : (D i).card * Fintype.card (P i) <= Fintype.card X * n := by
    let sw := fun y : X × P i => (Function.update y.1 i y.2,y.1 i)
    have inv : Function.Involutive sw := by
      intro y
      simp [sw,Function.update_idem]
    let B := fun f : X => ({f} : Finset X) ×ˢ bad i f
    rw [← Finset.card_univ,← Finset.card_product]
    refine (Finset.card_le_card_of_injOn (t := Finset.univ.biUnion B) sw ?_
      inv.injective.injOn).trans ?_
    · rintro ⟨f,v⟩ h
      obtain ⟨hf,_⟩ := Finset.mem_product.mp h
      refine Finset.mem_biUnion.mpr ⟨Function.update f i v,Finset.mem_univ _,?_⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
        by rw [stable]; exact (Finset.mem_filter.mp hf).2⟩
    · rw [← Finset.card_univ]
      exact Finset.card_biUnion_le_card_mul _ _ _ fun f _ => by simpa [B] using few i f
  by_contra! no
  have nonempty : (Finset.univ : Finset I).Nonempty := by
    obtain ⟨i,_⟩ := no (Classical.choice nx)
    exact ⟨i,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => (D i).card) nonempty
  have all : (Finset.univ : Finset X)⊆Finset.univ.biUnion D := by
    intro f _
    obtain ⟨j,hj⟩ := no f
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have le : Fintype.card X <= Fintype.card I * (D i).card := by
    simpa only [Finset.card_univ] using ((Finset.card_le_card all).trans
      (Finset.card_biUnion_le_card_mul _ _ _ hi))
  have pos : 0 < (D i).card :=
    Nat.pos_of_mul_pos_left ((Fintype.card_pos (α := X)).trans_le le)
  have lt := Nat.mul_lt_mul_of_pos_left (big i) pos
  have eq : (D i).card * (Fintype.card I * n) = Fintype.card I * (D i).card * n := by
    rw [← Nat.mul_assoc,Nat.mul_comm (D i).card]
  rw [eq] at lt
  exact lt.not_ge ((count i).trans (Nat.mul_le_mul_right _ le))
theorem Admissible.samplePrivate {m : ℕ} (a : Admissible p h n K U C)
    (P : Fin m -> Finset g.V) (inside : ∀ i,P i⊆C)
    (A : Finset g.V) (sub : ↑A⊆U) (size : A.card + m <= n)
    (big : ∀ i,m*n < (P i).card) :
    ∃ f : Fin m -> g.V,(∀ i,f i ∈ P i) /\ Function.Injective f ∧
      ∀ i,K < p.ρ (p.support (f i) \ seen p (A∪(Finset.univ.erase i).image f)) := by
  let X := ∀ i, ↥(P i)
  let val := fun (f : X) i => (f i).val
  let test := fun (i : Fin m) f => A∪(Finset.univ.erase i).image (val f)
  let bad := fun (i : Fin m) (f : X) =>
    Finset.univ.filter fun z : P i => p.ρ (p.support z.val \ seen p (test i f)) <= K
  have aux (i : Fin m) (f : X) (v : P i) : bad i (Function.update f i v) = bad i f := by
    have eq : test i (Function.update f i v) = test i f := by
      unfold test
      apply congrArg (fun D => A∪D)
      apply Finset.image_congr
      intro j hj
      simp only [val,Function.update_of_ne (Finset.mem_erase.mp hj).1]
    simp only [bad,eq]
  have few (i : Fin m) (f : X) : (bad i f).card <= n := by
    have st : ↑(test i f)⊆U := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx|hx
      · exact sub hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact a.sub (inside j (f j).property)
    have sz : (test i f).card <= n :=
      (Finset.card_union_le _ _).trans ((Nat.add_le_add_left
        (Finset.card_image_le.trans (by simp)) _).trans size)
    refine (Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn).trans
      (a.test _ st sz)
    intro z hz
    exact Finset.mem_filter.mpr ⟨inside _ z.property,(Finset.mem_filter.mp hz).2⟩
  obtain ⟨f,hf⟩ := sample (fun i => ↥(P i)) bad aux few (fun i => by simpa using big i)
  have gt (i : Fin m) : K < p.ρ (p.support (val f i) \ seen p (test i f)) :=
    lt_of_not_ge fun le => hf i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le⟩)
  refine ⟨val f,fun i => (f i).property,?_,gt⟩
  intro i j e
  by_contra ne
  have no : p.support (val f i) \ seen p (test i f) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro u ⟨hu,hn⟩
    exact hn ⟨val f i,Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨j,Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ _⟩,e.symm⟩),hu⟩
  exact (gt i).not_ge ((p.card _).trans (by rw [no,Set.ncard_empty]; omega))
variable {k : ℕ}
theorem inducedStar (u : p.B) (l : Fin r) (f : Fin d -> g.V)
    (inj : Function.Injective f) (sub : ∀ i,f i ∈ p.X)
    (edge : ∀ i,g.G.Adj (f i) (p.pos (u,l)))
    (ind : ∀ i j, ¬ g.G.Adj (f i) (f j))
    (priv : ∀ i,K < p.ρ (p.kept (Set.range f) (f i))) :
    p.Result d 1 K := by
  let Y : Addr d 1 -> g.V := fun a => a.val.head?.elim (p.pos (u,l)) f
  have fi : Function.Injective Y := by
    intro a b e
    rcases heightOneCases a with rfl|⟨i,rfl⟩ <;> rcases heightOneCases b with rfl|⟨j,rfl⟩
    · rfl
    · exact ((edge j).ne e.symm).elim
    · exact ((edge i).ne e).elim
    · exact congrArg tip (inj e)
  have fa : ∀ {a b},g.G.Adj (Y a) (Y b) ↔ (Full d 1).Adj a b := by
    intro a b
    rcases heightOneCases a with rfl|⟨i,rfl⟩ <;> rcases heightOneCases b with rfl|⟨j,rfl⟩
    · simp
    · exact iff_of_true (edge j).symm (Or.inr ⟨j,rfl⟩)
    · exact iff_of_true (edge i) (Or.inl ⟨i,rfl⟩)
    · exact iff_of_false (ind i j) (by simp [Full,tip])
  refine ⟨l,⟨⟨Y,fi⟩,fa⟩,?_,?_⟩
  · intro x
    rcases heightOneCases x with rfl|⟨i,rfl⟩
    · exact Or.inr ⟨u,rfl⟩
    · exact Or.inl (sub i)
  intro x hx
  rcases heightOneCases x with rfl|⟨i,rfl⟩
  · simp [root] at hx
  refine ⟨sub i,(priv i).trans_le (p.mono ?_)⟩
  rintro b ⟨hb,no⟩
  refine ⟨hb,?_⟩
  rintro y ⟨⟨z,rfl⟩,hz⟩ ne
  rcases heightOneCases z with rfl|⟨j,rfl⟩
  · exact (p.outside _ hz).elim
  · exact no (f j) ⟨j,rfl⟩ ne
theorem fewAt (clique : g.G.cliqueNum <= k) (fail : ¬ p.Result (d+1) 1 K)
    (adm : Admissible p 1 n K U C) (sub : U⊆p.X) (enough : (k+d).choose k <= n)
    (u : p.B) (l : Fin r) :
    (C.filter fun z => g.G.Adj z (p.pos (u,l))).card <= (k+d).choose k * n := by
  by_contra! gt
  let m := (k+d).choose k
  let P := C.filter fun z => g.G.Adj z (p.pos (u,l))
  obtain ⟨f,hf,inj,priv⟩ := adm.samplePrivate (m := m) (fun _ => P)
    (fun _ => Finset.filter_subset _ _) ∅ (by simp) (by simpa using enough) (fun _ => gt)
  let S := Finset.univ.image f
  have size : S.card = m := by simp [S,Finset.card_image_of_injective _ inj]
  rcases ramsey g.G S k d (by rw [size]) with ⟨A,_,hc⟩|⟨A,hA,hc,ind⟩
  · exact ((clique_iff _ _).mp clique) A hc
  let e : A ≃ Fin (d+1) := Fintype.equivFinOfCardEq (by simpa using hc)
  have all (i : Fin (d+1)) : ∃ j,f j = (e.symm i).val := by
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp (hA (e.symm i).property)
    exact ⟨j,eq⟩
  choose row eq using all
  apply fail
  apply inducedStar u l (fun i => f (row i))
  · intro i j he
    dsimp only at he
    rw [eq,eq] at he
    exact e.symm.injective (Subtype.ext he)
  · intro i
    exact sub (adm.sub (Finset.mem_filter.mp (hf _)).1)
  · intro i
    exact (Finset.mem_filter.mp (hf _)).2
  · intro i j adj
    rw [eq,eq] at adj
    exact g.G.isIndepSet_iff.mp ind (e.symm i).property (e.symm j).property adj.ne adj
  intro i
  refine (priv (row i)).trans_le (p.mono ?_)
  rintro b ⟨hb,hn⟩
  refine ⟨hb,?_⟩
  rintro _ ⟨j,rfl⟩ ne seen'
  have dif : row j ≠ row i := fun he => ne (congrArg f he)
  exact hn ⟨_,Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨_,Finset.mem_erase.mpr ⟨dif,Finset.mem_univ _⟩,rfl⟩),seen'⟩
def names (p : Blocks g r) (C : Finset g.V) (u : p.B) :=
  C.filter fun z => u ∈ p.support z
theorem width (clique : g.G.cliqueNum <= k) (fail : ¬ p.Result (d+1) 1 K)
    (adm : Admissible p 1 n K U C) (sub : U⊆p.X) (enough : (k+d).choose k <= n)
    (u : p.B) : (names p C u).card <= r*((k+d).choose k*n) := by
  let J := fun l : Fin r => C.filter fun z => g.G.Adj z (p.pos (u,l))
  have bound := Finset.card_biUnion_le_card_mul Finset.univ J _
    (fun l _ => fewAt clique fail adm sub enough u l)
  rw [Finset.card_univ,Fintype.card_fin] at bound
  refine (Finset.card_le_card ?_).trans bound
  intro z hz
  obtain ⟨hc,l,he⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hc,he⟩⟩
theorem trace (reg : p.Regular σ w) (adm : Admissible p h n K U C)
    (sub : U⊆p.X) (z : g.V) :
    p.κ {u | z ∈ names p C u} p.X <= σ := by
  by_cases hz : z ∈ C
  · refine (p.kappa_rows _ _).trans ((chi_mono _ ?_).trans (reg.1 _ (sub (adm.sub hz))))
    rintro x ⟨hx,u,hu,hs⟩
    exact ⟨hx,u,(Finset.mem_filter.mp hu).2,hs⟩
  · exact (p.kappa_rows _ _).trans (by simp [names,hz,chi_zero])
structure Record (p : Blocks g r) (h n K B E : ℕ) (U : Set g.V) where
  domain : Set g.V
  sub : domain⊆U
  C : Finset g.V
  adm : Admissible p h n K domain C
  Y : Set g.V
  rows : Y⊆domain
  anti : 2 <= h -> ∀ x ∈ Y, ∀ z ∈ C, ¬ g.G.Adj x z
  A : Type
  I : p.B -> Finset A
  R : g.V -> Finset A
  permanent : g.V ↪ A
  owns : ∀ z y,permanent y ∈ R z ↔ y = z
  lengths : (∀ z,(R z).card <= B) /\ (∀ u,(I u).card <= B)
  traces : ∀ a,p.κ {u | a ∈ I u} p.X <= B
  exceptional : Set p.B
  error : ∀ y ∈ Y,p.ρ (exceptional∩p.support y) <= E
  meet : ∀ z ∈ C, ∀ u ∈ p.support z,u ∉ exceptional -> ¬ Disjoint (I u) (R z)
def Production (s : FailedC F d h r σ K w) (L : Finset (Fin r)) (t n K' B E : ℕ)
    (H : ∀ i,Set (s.g i).V -> Prop) : Prop :=
  ∀ b, ∃ N, ∀ i (W : Set (s.p i).B) (U : Set (s.g i).V),U⊆(s.p i).X →
    TwoLists (s.p i) W U (lost (s.p i) L) t →
    H i U -> N < (s.p i).κ W U →
    ∃ recd : Record (s.p i) h n K' B E U,b < (s.p i).κ (W∩touched (s.p i) L recd.C) recd.Y
theorem starProduction {s : FailedC F (d+1) 1 r σ K w}
    (clique : ∀ i,(s.g i).G.cliqueNum <= k)
    (rep : Lemma10 s L t) (esc : GoodEscape s L t)
    (enough : (k+d).choose k <= n) (K' : ℕ) (le : K <= K') :
    Production s L t n K' (1+σ+r*((k+d).choose k*n)) 0 (fun _ _ => True) := by
  intro b
  obtain ⟨N,hn⟩ := claim13 rep esc n K' b 0
  refine ⟨N,?_⟩
  intro i W U sub ls _ big
  obtain ⟨Y,hY,C,adm,gt⟩ := hn i W U sub ls (cleanOne _ _ _ _) big
  let p := s.p i
  have relax : Admissible p 1 n K Y C := by
    refine ⟨adm.sub,adm.ind,?_⟩
    intro A sa sz
    refine (Finset.card_le_card ?_).trans (adm.test A sa sz)
    intro z hz
    obtain ⟨hc,lo⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hc,lo.trans le⟩
  have wi := width (clique i) (s.fails i) relax (hY.trans sub) enough
  have tr := trace (s.reg i) adm (hY.trans sub)
  refine ⟨⟨Y,hY,C,adm,Y,Set.Subset.refl _,by omega,(s.g i).V,names p C,fun x => {x},
    Function.Embedding.refl _,by simp,⟨?_,?_⟩,?_,∅,?_,?_⟩,gt⟩
  · intro z
    rw [Finset.card_singleton]
    omega
  · intro u
    exact (wi u).trans (Nat.le_add_left _ _)
  · intro z
    exact (tr z).trans (by omega)
  · intro y _
    exact (p.card _).trans (by simp)
  · intro z hz u hu _
    exact Finset.not_disjoint_iff.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,hu⟩,by simp⟩
structure Controls (p : Blocks g r) (C : Finset g.V) (Y : Set g.V) (a E : ℕ) where
  A : Type
  J : p.B -> Finset A
  Lz : g.V -> Finset A
  wj : ∀ u,(J u).card <= a
  wl : ∀ z,(Lz z).card <= a
  tr : ∀ z,p.κ {u | z ∈ J u} p.X <= a
  B₀ : Set p.B
  bound : p.κ B₀ Y <= E
  missed : ∀ u ∉ B₀,(C.filter fun z =>
    u ∈ p.support z /\ Disjoint (J u) (Lz z)).card <= a
def survivors (g : Graph) (h : ℕ) (U : Set g.V) (C : Finset g.V) :=
  U \ near h g C
def Controlled (p : Blocks g r) (h n K a E : ℕ) (U : Set g.V) : Prop :=
  Clean p h n K U a ∧
  ∀ Z⊆U, ∀ C,Admissible p h n K Z C →
    Nonempty (Controls p C (survivors g h Z C) a E)
theorem highRecord {a E : ℕ} {Z : Set g.V}
    (reg : p.Regular σ w) (sub : U⊆p.X) (ok : Controlled p h n K a E U)
    (hz : Z⊆U) (adm : Admissible p h n K Z C) :
    ∃ recd : Record p h n K (1+σ+a+a) E U,recd.C = C /\ χ g.G (Z \ recd.Y) <= a+E := by
  obtain ⟨c⟩ := ok.2 Z hz C adm
  let D := survivors g h Z C
  let F₀ := {y | y ∈ D /\ E < p.ρ (c.B₀∩p.support y)}
  have loss : χ g.G F₀ <= E := (p.kappa_le _ _ _).mp c.bound
  let Y := D \ F₀
  let missed := fun u => if u ∈ c.B₀ then (∅ : Finset g.V) else
    C.filter fun z => u ∈ p.support z /\ Disjoint (c.J u) (c.Lz z)
  let I := fun u => (c.J u).map (Function.Embedding.inl : c.A ↪ c.A ⊕ g.V) ∪
    (missed u).map Function.Embedding.inr
  let R := fun z => (c.Lz z).map (Function.Embedding.inl : c.A ↪ c.A ⊕ g.V)∪{Sum.inr z}
  refine ⟨⟨Z,hz,C,adm,Y,fun _ hy => hy.1.1,?_,c.A ⊕ g.V,I,R,
    Function.Embedding.inr,?_,⟨?_,?_⟩,?_,c.B₀,?_,?_⟩,rfl,?_⟩
  · intro hh x hx z hc e
    exact hx.1.2 ⟨hh,z,hc,e⟩
  · simp [R]
  · intro z
    apply le_trans (Finset.card_union_le _ _)
    rw [Finset.card_map,Finset.card_singleton]
    have := c.wl z
    omega
  · intro u
    apply le_trans (Finset.card_union_le _ _)
    rw [Finset.card_map,Finset.card_map]
    have : (missed u).card <= a := by
      by_cases he : u ∈ c.B₀
      · simp [missed,he]
      · simpa only [missed,if_neg he] using c.missed u he
    have := c.wj u
    omega
  · rintro (x|x)
    · apply le_trans (b := a) _ (by omega)
      simpa [I,GS.inlValue,GS.inrValue] using c.tr x
    · refine le_trans ((p.kappa_mono ?_ (Set.Subset.refl _)).trans
        (trace reg adm (hz.trans sub) x)) (by omega)
      intro u hu
      simp only [Set.mem_ofPred_eq] at hu
      have hmem : x ∈ missed u := by
        simpa [I,GS.inlValue,GS.inrValue] using hu
      by_cases he : u ∈ c.B₀
      · simp [missed,he] at hmem
      simp only [missed,if_neg he] at hmem
      obtain ⟨hx,hu,_⟩ := Finset.mem_filter.mp hmem
      exact Finset.mem_filter.mpr ⟨hx,hu⟩
  · intro y hy
    exact le_of_not_gt fun gt => hy.2 ⟨hy.1,gt⟩
  · intro z hc u hu ok'
    by_cases dis : Disjoint (c.J u) (c.Lz z)
    · have hm : z ∈ missed u := by
        simp only [missed,if_neg ok']
        exact Finset.mem_filter.mpr ⟨hc,hu,dis⟩
      exact Finset.not_disjoint_iff.mpr ⟨Sum.inr z,by simp [I,hm],
        by simp [R]⟩
    · obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp dis
      exact Finset.not_disjoint_iff.mpr ⟨Sum.inl x,by simp [I,hx],
        by simp [R,hy]⟩
  · refine (chi_mono _ ?_).trans ((chi_union _ _ _).trans
      (Nat.add_le_add (ok.1 Z hz C adm) loss))
    rintro x ⟨hx,hn⟩
    by_cases ne : x ∈ near h g C
    · exact Or.inl ⟨hx,ne⟩
    exact Or.inr (Classical.byContradiction fun no => hn ⟨⟨hx,ne⟩,no⟩)
theorem highProduction (rep : Lemma10 s L t) (esc : GoodEscape s L t)
    (n K' a E : ℕ) :
    Production s L t n K' (1+σ+a+a) E
      (fun i => Controlled (s.p i) h n K' a E) := by
  intro b
  obtain ⟨N,hn⟩ := claim13 rep esc n K' (b+(a+E)) a
  refine ⟨N,?_⟩
  intro i W U sub ls ok big
  obtain ⟨Z,hZ,C,adm,gt⟩ := hn i W U sub ls ok.1 big
  obtain ⟨recd,eq,loss⟩ := highRecord (s.reg i) sub ok hZ adm
  refine ⟨recd,?_⟩
  rw [eq]
  by_contra! le
  apply gt.not_ge
  refine ((s.p i).kappa_mono (Set.Subset.refl _)
    (show Z⊆recd.Y∪(Z \ recd.Y) from fun x hx =>
      (em (x ∈ recd.Y)).imp_right fun h => ⟨hx,h⟩)).trans
        (((s.p i).kappa_subadd_rows _ _ _).trans (Nat.add_le_add le ?_))
  refine ((s.p i).kappa_rows _ _).trans ((chi_mono _ ?_).trans loss)
  exact fun _ hx => hx.1
structure AfterProduction (F : Graph -> Prop) (k : ℕ) : Prop where
  low : ∀ d : ℕ,2 <= d+1 -> ∀ r : ℕ,0 < r -> ∀ σ K w,
    ∀ s : FailedC F (d+1) 1 r σ K w,s.Escape -> Vertex F 1 -> Cover F 0 →
      Rich s Finset.univ 0 -> GoodEscape s Finset.univ 0 →
      (∀ n,(k+d).choose k <= n -> ∀ K' ≥ K,
        Production s Finset.univ 0 n K' (1+σ+r*((k+d).choose k*n)) 0 (fun _ _ => True)) →
      Nonempty (StarSurvivors s k)
  high : ∀ h d : ℕ,2 <= d -> ∀ r : ℕ,0 < r -> ∀ σ K w,
    ∀ s : FailedC F d (h+2) r σ K w,s.Escape →
      Vertex F (h+2) -> Vertex F h -> Cover F (h+1) -> Cover F h →
      ∀ L t,GoodSet s L t →
      (∀ n K' a E,Production s L t n K' (1+σ+a+a) E
        (fun i => Controlled (s.p i) (h+2) n K' a E)) →
      ∃ M, ∀ n, ∃ v, ∀ b,Nonempty (PendingHigh s L t M n v b)
variable {Z : Type} {T : SimpleGraph Z} {β : ℕ -> ℕ}
theorem beforeOfProduction (norm : Normal T k F β)
    (rep : ∀ {d h r σ K w} (s : FailedC F d h r σ K w) L t,BoundedSlots s L t -> Lemma10 s L t)
    (later : AfterProduction F k) : BeforeSelection F k := by
  constructor
  · intro d hd r hr σ K w s esc ver c rich ge bd
    exact later.low d hd r hr σ K w s esc ver c rich ge
      (fun _ enough => starProduction (fun i => norm.clique _ (s.member i)) (rep s _ _ bd) ge enough)
  · intro h d hd r hr σ K w s esc ver ver' c c' L t good bd
    exact later.high h d hd r hr σ K w s esc ver ver' c c' L t good
      (highProduction (rep s L t bd) good.escape)
theorem roundsOfProduction (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.System T a),(∀ i,(R.g i).G.cliqueNum <= k) -> Shadow.Conclusion R)
    (lists : ∀ a,BipartiteLists T a)
    (later : AfterProduction F k) : ExtractRounds F k :=
  extractFromRecords (recordsFromSelection norm lists (beforeOfProduction norm
      (fun s _ _ bd => lemma10 s norm lemma6 bd) later))
end
end Records
end GS
end M12
section M13
namespace GS
namespace Records
open SimpleGraph Layer Shadow Sampling
open scoped Classical
noncomputable section
variable {g : Graph} {r d h k σ K n a b : ℕ} {p : Blocks g r}
  {W : Set p.B} {U Y Q : Set g.V} {C : Finset g.V} {w : ℕ -> ℕ}
  {F : Graph -> Prop} {Z : Type} {T : SimpleGraph Z} {β : ℕ -> ℕ}
abbrev shoots (d h : ℕ) := EndPt d h × Fin d
def places (d h : ℕ) := Nat.card (Addr d h) + Nat.card (shoots d h)
def Need (d h n : ℕ) := Nat.card (shoots d h)*n + Nat.card (Addr d h)
def subcover (g : Graph) (Q Y : Set g.V) (sep : Disjoint Q Y)
    (ind : ∀ x ∈ Q, ∀ y ∈ Q, ¬ g.G.Adj x y) : Blocks g 1 :=
  ⟨Y,Q,inferInstance,
    ⟨fun z => z.1.val,fun _ _ e => Prod.ext (Subtype.ext e) (Subsingleton.elim _ _)⟩,
    fun z => Set.disjoint_left.mp sep z.1.property,
    fun _ x y => ind x x.property y y.property,Set.ncard,
    fun _ _ h => Set.ncard_le_ncard h,Set.ncard_union_le,fun _ => le_rfl⟩
theorem raiseTree (hr : 0 < r) (hn : places d (h+1) <= n)
    (adm : Admissible p (h+2) n K U C) (sub : U⊆p.X)
    (cq : Q⊆↑C) (cy : Y⊆U)
    (sep : Disjoint Q Y) (ind : ∀ x ∈ Q, ∀ y ∈ Q, ¬ g.G.Adj x y)
    (res : (subcover g Q Y sep ind).Result d (h+1) (Need d (h+1) n)) :
    p.Result d (h+2) K := by
  let := Fintype.ofFinite (Addr d (h+1))
  let := Fintype.ofFinite (shoots d (h+1))
  let m := Fintype.card (shoots d (h+1))
  let e : shoots d (h+1) ≃ Fin m := Fintype.equivFin _
  let q := subcover g Q Y sep ind
  obtain ⟨i,f,inside,priv⟩ := res
  let A := Finset.univ.image f
  have mem : ↑A⊆U := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    rcases inside u with hu|⟨b,hb⟩
    · exact cy hu
    rw [hb]
    exact adm.sub (cq b.property)
  have card : A.card <= Nat.card (Addr d (h+1)) := by
    simpa [A,Nat.card_eq_fintype_card] using (Finset.card_image_le (f:=f) (s:=Finset.univ))
  have count : A.card + m <= n := by
    unfold places at hn
    rw [Nat.card_eq_fintype_card (α := shoots d (h+1))] at hn
    exact (Nat.add_le_add_right card _).trans hn
  let keep (x : EndPt d (h+1)) := q.kept (Set.range f∩q.X) (f x.val)
  let B (x : EndPt d (h+1)) := Subtype.val '' (keep x : Set Q)
  let := Fintype.ofFinite g.V
  let P (j : Fin m) := (B (e.symm j).1).toFinset \ A
  have inc (j) : P j⊆C := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := Set.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1
    exact cq z.property
  have big (j) : m*n < (P j).card := by
    have gt := (priv (e.symm j).1.val (e.symm j).1.property).2
    have eq : (B (e.symm j).1).toFinset.card = (keep (e.symm j).1).ncard := by
      have tmp : (B (e.symm j).1).ncard = (keep (e.symm j).1).ncard :=
        Set.ncard_image_of_injective _ Subtype.val_injective
      rw [← Set.ncard_eq_toFinset_card']; exact tmp
    have lower : Need d (h+1) n < (B (e.symm j).1).toFinset.card := by rw [eq]; exact gt
    unfold Need at lower
    rw [Nat.card_eq_fintype_card (α := shoots d (h+1))] at lower
    refine lt_of_lt_of_le ?_ (Finset.le_card_sdiff _ _)
    unfold m
    omega
  obtain ⟨y,hy,inj,avoid⟩ := adm.samplePrivate P inc A mem count big
  have atQ (j) : y j ∈ Q := by
      obtain ⟨z,_,eq⟩ := Set.mem_toFinset.mp (Finset.mem_sdiff.mp (hy j)).1
      exact eq ▸ z.property
  have outside (u) (z : shoots d (h+1)) : f u ≠ y (e z) :=
    fun eq => (Finset.mem_sdiff.mp (hy (e z))).2 (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,eq⟩)
  have attach (u) (z : shoots d (h+1)) : g.G.Adj (f u) (y (e z)) ↔ u = z.1.val := by
    obtain ⟨b,hb,eq⟩ := Set.mem_toFinset.mp (Finset.mem_sdiff.mp (hy (e z))).1
    rw [e.symm_apply_apply] at hb
    rw [← eq]
    constructor
    · intro edge
      rcases inside u with hu|⟨v,hv⟩
      · by_contra ne
        exact hb.2 _ ⟨⟨u,rfl⟩,hu⟩ (f.injective.ne ne) ⟨0,edge⟩
      rw [hv] at edge
      exact (ind _ v.property _ b.property edge).elim
    · rintro rfl
      obtain ⟨_,edge⟩ := hb.1
      exact edge
  obtain ⟨f',old,new⟩ := graft f (fun z => y (e z)) (inj.comp e.injective)
    outside attach (fun _ _ => ind _ (atQ _) _ (atQ _))
  have all (u) : f' u ∈ p.X := by
    apply sub
    rcases split u with ⟨x,rfl⟩|⟨z,rfl⟩
    · rw [old]
      exact mem (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
    rw [new]
    exact adm.sub (inc _ (hy _))
  refine ⟨⟨0,hr⟩,f',fun u => Or.inl (all u),?_⟩
  intro u hu
  obtain ⟨z,hz⟩ := exact_depth (d:=d) (h:=h+1) ⟨u,hu⟩
  change u = child z at hz
  refine ⟨all u,?_⟩
  rw [hz,new]
  refine lt_of_lt_of_le (avoid (e z)) (p.mono ?_)
  rintro b ⟨hb,miss⟩
  refine ⟨hb,?_⟩
  rintro _ ⟨⟨v,rfl⟩,_⟩ ne mem'
  apply miss
  refine ⟨f' v,?_,mem'⟩
  rcases split v with ⟨x,rfl⟩|⟨t,rfl⟩
  · rw [old]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  rw [new] at ne ⊢
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨e t,Finset.mem_erase.mpr ⟨fun h => ne (congrArg y h),Finset.mem_univ _⟩,rfl⟩)
theorem regSub (sep : Disjoint Q Y) (ind : ∀ x ∈ Q, ∀ y ∈ Q, ¬ g.G.Adj x y)
    (cost : ∀ x ∈ Y, χ g.G (shadow g.G Q Y x) <= b) :
    (subcover g Q Y sep ind).Regular b (fun t => t+1) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    refine le_trans (chi_mono _ ?_) (cost x hx)
    rintro y ⟨hy,v,⟨_,hxv⟩,⟨_,hyv⟩⟩
    exact ⟨hy,v.val,⟨v.property,hxv⟩,hyv⟩
  · intro D i
    refine le_trans (chi_mono _ (U := ∅) ?_) ((chi_zero _).le.trans (Nat.zero_le _))
    rintro x ⟨⟨hx,v,hv,⟨_,e⟩⟩,hn⟩
    exact (hn ⟨hx,v,hv,e⟩).elim
  · intro t D gt
    obtain ⟨V,hv,sz⟩ := Set.exists_subset_card_eq (s:=D) (show t+1 <= D.ncard from gt)
    exact ⟨V,hv,sz.le,by change t < V.ncard; omega⟩
theorem finishClean (norm : Normal T k F β) (cover : Cover F (h+1))
    (hd : 2 <= d) (hr : 0 < r) (hn : places d (h+1) <= n) (b : ℕ) :
    ∃ l, ∀ g,F g -> ∀ p : Blocks g r, ¬ p.Result d (h+2) K →
    ∀ U⊆p.X, ∀ C,Admissible p (h+2) n K U C →
    ∀ Q⊆(↑C : Set g.V), ∀ Y⊆U,Disjoint Q Y -> l < χ g.G Y →
      (∀ x ∈ Y, ∃ v ∈ Q,g.G.Adj x v) →
      (∀ x ∈ Y, χ g.G (shadow g.G Q Y x) <= b) -> False := by
  obtain ⟨l,tree⟩ := cover d hd 1 (by decide) b (Need d (h+1) n) (fun t => t+1)
  refine ⟨l+β l,?_⟩
  intro g hg p fail U sub C adm Q cq Y cy sep big touch low
  let V := {x | x ∈ Y /\ l < (Q∩g.G.neighborSet x).ncard}
  have vsub : V⊆Y := fun _ h => h.1
  have high : l < χ g.G V := by
    have inc : Y⊆V∪{x | x ∉ Q /\ 1 <= (Q∩g.G.neighborSet x).ncard ∧
        (Q∩g.G.neighborSet x).ncard <= l} := by
      intro x hx
      rcases lt_or_ge l (Q∩g.G.neighborSet x).ncard with lt|le
      · exact Or.inl ⟨hx,lt⟩
      obtain ⟨v,hv,e⟩ := touch _ hx
      exact Or.inr ⟨Set.disjoint_left.mp sep.symm hx,(Set.ncard_pos (Set.toFinite _)).mpr ⟨v,hv,e⟩,le⟩
    exact Nat.lt_of_add_lt_add_right (big.trans_le ((chi_mono _ inc).trans
      ((chi_union _ _ _).trans (Nat.add_le_add le_rfl (norm.sparse _ hg Q l)))))
  have ind : ∀ x ∈ Q, ∀ y ∈ Q, ¬ g.G.Adj x y :=
    fun _ hx _ hy => adm.ind (by omega) _ (cq hx) _ (cq hy)
  have sep' := sep.mono_right vsub
  apply fail
  apply raiseTree hr hn adm sub cq (vsub.trans cy) sep' ind
  refine tree g hg _ (regSub sep' ind ?_) high ?_
  · intro x hx
    refine le_trans (chi_mono _ ?_) (low _ (vsub hx))
    exact fun _ h => ⟨vsub h.1,h.2⟩
  intro x hx
  let q := subcover g Q V sep' ind
  apply lt_of_lt_of_le hx.2
  refine le_trans (Set.ncard_le_ncard (t := Subtype.val '' (q.support x : Set Q)) ?_)
    Set.ncard_image_le
  rintro y ⟨hy,e⟩
  exact ⟨⟨y,hy⟩,⟨0,e⟩,rfl⟩
def kPair (p : Blocks g r) (W : Set p.B) (adm : Admissible p (h+2) n K U C) :
    Pair g.G where
  C := C
  D := U∩near (h+2) g C
  mu Q D := p.κ W (hit g.G Q D)
  empty _ := Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans (by simp [hit,chi_zero]))
  empty' _ := Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans (by simp [hit,chi_zero]))
  mono hq hd := by
    refine p.kappa_mono (Set.Subset.refl _) ?_
    rintro x ⟨hx,y,hy,e⟩
    exact ⟨hd hx,y,hq hy,e⟩
  sub Q A B := by
    refine le_trans (p.kappa_mono (Set.Subset.refl _) ?_) (p.kappa_subadd_rows _ _ _)
    rintro x ⟨hx,e⟩
    exact hx.imp (fun h => ⟨h,e⟩) (fun h => ⟨h,e⟩)
  sub' A B D := by
    refine le_trans (p.kappa_mono (Set.Subset.refl _) ?_) (p.kappa_subadd_rows _ _ _)
    rintro x ⟨hx,y,hy,e⟩
    exact hy.imp (fun h => ⟨hx,y,h,e⟩) (fun h => ⟨hx,y,h,e⟩)
  sep := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨_,_,y,hy,e⟩
    exact adm.ind (by omega) _ hx _ hy e
  indep := g.G.isIndepSet_iff.mpr (fun _ hx _ hy _ => adm.ind (by omega) _ hx _ hy)
def cleanWorld (norm : Normal T k F β) (hg : F g) (p : Blocks g r)
    (W : Set p.B) (U : Set g.V) (h n K : ℕ) : World g.G (β 1+1) where
  ok q := ∃ V⊆U, ∃ C,Admissible p (h+2) n K V C /\ q.C⊆↑C /\ q.D⊆V ∧
    ∀ Q D,q.mu Q D = p.κ W (hit g.G Q D)
  trim := by
    rintro q ⟨V,sv,C,adm,hc,hd,hm⟩ Q D hq hz
    exact ⟨V,sv,C,adm,hq.trans hc,hz.trans hd,hm⟩
  point := by
    rintro q ⟨V,sv,C,adm,hc,hd,hm⟩ x hx
    rw [hm]
    refine le_trans ((p.kappa_rows _ _).trans (chi_mono _ ?_))
      ((chi_le _ _ _).mpr (localFromM norm _ hg x) |>.trans (Nat.le_succ _))
    rintro y ⟨⟨_,_,rfl,e⟩,_⟩
    exact e.symm
  cost := by
    rintro q ⟨V,sv,C,adm,hc,hd,hm⟩ D
    rw [hm]
    refine le_trans ((p.kappa_rows _ _).trans (chi_mono _ ?_)) (costFar norm hg D)
    exact fun _ h => h.1.1.2
theorem makePair (norm : Normal T k F β) (hg : F g) (p : Blocks g r)
    (W : Set p.B) (U : Set g.V) (h n K l t : ℕ)
    (no : ∀ V⊆U,t < p.κ W V -> ¬ Clean p (h+2) n K V l)
    (big : max t l < p.κ W U) :
    ∃ q,(cleanWorld norm hg p W U h n K).ok q /\ l < q.total /\ q.C⊆U /\ q.D⊆U := by
  obtain ⟨V,sv,gt,high⟩ := (p.kappa_large _ _ _).mp big
  have bad := no V sv ((p.kappa_large _ _ _).mpr
    ⟨V,Set.Subset.refl _,(le_max_left _ _).trans_lt gt,
      fun x hx => (le_max_left _ _).trans_lt (high x hx)⟩)
  unfold Clean at bad
  push Not at bad
  obtain ⟨Y,sy,C,adm,rich⟩ := bad
  refine ⟨kPair p W adm,⟨Y,sy.trans sv,C,adm,Set.Subset.refl _,Set.inter_subset_left,
    fun _ _ => rfl⟩,?_,adm.sub.trans (sy.trans sv),fun _ hx => sv (sy hx.1)⟩
  apply (p.kappa_large _ _ _).mpr
  refine ⟨_,?_,rich,fun x hx => (le_max_right _ _).trans_lt (high x (sy hx.1))⟩
  rintro x ⟨hy,a,y,hy',e⟩
  exact ⟨⟨hy,a,y,hy',e⟩,y,hy',e⟩
theorem claim12 (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.System T a),(∀ i,(R.g i).G.cliqueNum <= k) -> Shadow.Conclusion R)
    (s : FailedC F d (h+2) r σ K w) (hd : 2 <= d) (hr : 0 < r) (cover : Cover F (h+1))
    (hn : places d (h+1) <= n)
    (P : ∀ i,Set (s.p i).B -> Set (s.g i).V -> Prop)
    (closed : ∀ i W U,P i W U -> ∀ V⊆U,P i W V)
    (large : ∀ j, ∃ i W U,U⊆(s.p i).X /\ P i W U /\ j < (s.p i).κ W U) :
    ∃ a, ∀ j, ∃ i W U,U⊆(s.p i).X /\ P i W U /\ j < (s.p i).κ W U ∧
      Clean (s.p i) (h+2) n K U a := by
  by_contra! bad
  choose t ht using bad
  let I := {x : Positions.Rep.Input s // x.U⊆(s.p x.i).X /\ P x.i x.W x.U}
  let v := fun x : I => cleanWorld norm (s.member x.val.i) (s.p x.val.i) x.val.W x.val.U h n K
  have give : ∀ l, ∃ x : I, ∃ q,(v x).ok q /\ l < q.total := by
    intro l
    obtain ⟨i,W,U,sub,hp,big⟩ := large (max (t l) l)
    obtain ⟨q,ok,gt,_⟩ := makePair norm (s.member i) (s.p i) W U h n K l (t l)
      (fun V sv => ht l i W V (sv.trans sub) (closed _ _ _ hp _ sv)) big
    exact ⟨⟨⟨i,W,U⟩,sub,hp⟩,q,ok,gt⟩
  have ex : ∃ R : Shadow.System T (β 1+1),(∀ i,(R.g i).G.cliqueNum <= k) ∧
      ¬ Shadow.Conclusion R := by
    refine ⟨⟨I,fun x => s.g x.val.i,fun _ => norm.free _ (s.member _),v,give,?_⟩,
      fun _ => norm.clique _ (s.member _),?_⟩
    · intro b m
      refine ⟨max (t m) m + b*(β 1+1),?_⟩
      rintro x q ⟨V,sv,C,adm,hc,hd,hm⟩ big B hb
      let G := (s.g x.val.i).G
      let p := s.p x.val.i
      let W := x.val.W
      let Y := {y | y ∈ hit G q.C q.D /\ Far G B y}
      have sy : Y⊆x.val.U := fun _ hy => sv (hd hy.1.1)
      have gt : max (t m) m < p.κ W Y := by
        let H := {y | ¬ Far G B y}
        have inc : hit G q.C q.D⊆Y∪H := fun y hy =>
          (em (Far G B y)).imp_left (fun h => ⟨hy,h⟩)
        have cost : p.κ W H <= b*(β 1+1) :=
          ((p.kappa_rows _ _).trans (chi_mono _ (Set.sep_subset _ _))).trans
            ((costFar norm (s.member x.val.i) B).trans (Nat.mul_le_mul_right _ hb))
        have bound : q.total <= p.κ W Y + b*(β 1+1) := by
          unfold Pair.total
          rw [hm]
          exact (p.kappa_mono (Set.Subset.refl W) inc).trans
            ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add le_rfl cost))
        exact Nat.lt_of_add_lt_add_right (big.trans_le bound)
      obtain ⟨q',⟨V',sv',C',adm',hc',hd',hm'⟩,rich,sC,sD⟩ :=
        makePair norm (s.member x.val.i) p W Y h n K m (t m)
          (fun Z' sz => ht m x.val.i W Z' (sz.trans (sy.trans x.property.1))
            (closed _ _ _ x.property.2 _ (sz.trans sy))) gt
      refine ⟨q',⟨V',sv'.trans sy,C',adm',hc',hd',hm'⟩,rich,fun _ e => (sD e).1.1,?_,?_⟩
      · exact fun _ e => ⟨fun hy => Set.disjoint_left.mp q.sep hy (sC e).1.1,(sC e).2⟩
      intro D inc
      rw [hm,hm']
      exact p.kappa_mono (Set.Subset.refl _) (fun _ h => ⟨h.1,(sD (inc h.1)).1.2⟩)
    · rintro ⟨b,low⟩
      obtain ⟨l,finish⟩ := finishClean (K:=K) norm cover hd hr hn b
      obtain ⟨x,q,⟨V,sv,C,adm,hc,hd',hm⟩,rich,light⟩ := low (max l b)
      unfold Pair.total at rich
      rw [hm] at rich
      obtain ⟨Y,sy,gt,high⟩ := ((s.p x.val.i).kappa_large _ _ _).mp rich
      refine finish _ (s.member x.val.i) _ (s.fails _) V (sv.trans x.property.1) C adm q.C hc Y
        (fun _ hy => hd' (sy hy).1) (q.sep.mono_right (fun _ hy => (sy hy).1))
        ((le_max_left _ _).trans_lt gt) (fun _ hy => (sy hy).2) ?_
      intro y hy
      have bound := light y (sy hy).1
      unfold Pair.value at bound
      rw [hm] at bound
      refine le_trans (chi_mono _ ?_) (((s.p x.val.i).kappa_le _ _ _).mp bound)
      exact fun z hz => ⟨⟨(sy hz.1).1,hz.2⟩,(le_max_right _ _).trans_lt (high _ hz.1)⟩
  obtain ⟨R,cl,no⟩ := ex
  exact no (lemma6 _ R cl)
end
end Records
end GS
end M13
section M14
namespace GS
namespace Records
open SimpleGraph Positions
open scoped Classical
noncomputable section
variable {g : Graph} {r d h σ K n b H a D c : ℕ} {p : Blocks g r}
  {U Y : Set g.V} {C : Finset g.V} {A : Type} {i : Fin r}
  {J : p.B -> Finset A} {L : g.V -> Finset A}
def touchedAt (p : Blocks g r) (i : Fin r) (S : Finset g.V) :=
  {b | ∃ z ∈ S,b ∈ p.slice i z}
def reached (p : Blocks g r) (i : Fin r) (Y : Set g.V) (M : Set p.B) :=
  {y | y ∈ Y /\ ∃ u ∈ M,u ∈ p.slice i y}
structure Marks (p : Blocks g r) (H a : ℕ) where
  A : Type
  J : p.B -> Finset A
  names : ∀ u,(J u).Nonempty
  width : ∀ u,(J u).card <= a
  tr : ∀ z,p.κ {u | z ∈ J u} p.X <= a
  drain : ∀ (i : Fin r) (S : Finset g.V), ↑S⊆p.X →
    (∀ x ∈ S, ∀ y ∈ S, ¬ g.G.Adj x y) →
    ∀ Y⊆p.X,(∀ y ∈ Y,y ∉ S /\ ∀ z ∈ S, ¬ g.G.Adj y z) →
    ∀ M : Set p.B,(∀ z ∈ S, ∃ B,Eligible J (M∩p.slice i z) B /\ B.card = H) →
    p.κ (touchedAt p i S) (Y \ reached p i Y M) <= a
def served (p : Blocks g r) (C : Finset g.V) (J : p.B -> Finset A)
    (i : Fin r) (L : g.V -> Finset A) (R : Finset p.B) :=
  C.filter fun z => ∃ u ∈ R,u ∈ p.slice i z /\ Disjoint (J u) (L z)
def Maximises (p : Blocks g r) (C : Finset g.V) (J : p.B -> Finset A)
    (i : Fin r) (L : g.V -> Finset A) (D : ℕ) (R : Finset p.B) :=
  ∀ M,(served p C J i L M).card + D*R.card <= (served p C J i L R).card + D*M.card
theorem maximise (p : Blocks g r) (C : Finset g.V) (J : p.B -> Finset A)
    (i : Fin r) (L : g.V -> Finset A) (D : ℕ) :
    ∃ R,Maximises p C J i L D R := by
  let := p.fin
  let := Fintype.ofFinite p.B
  let N := Fintype.card p.B
  let f := fun R : Finset p.B => (served p C J i L R).card + D*(N - R.card)
  obtain ⟨R,_,mx⟩ := Finset.univ.exists_max_image f (Finset.univ_nonempty)
  refine ⟨R,?_⟩
  intro M
  have h := mx M (Finset.mem_univ _)
  dsimp only [f] at h
  have l (V : Finset p.B) : D*(N - V.card) + D*V.card = D*N := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (Finset.card_le_univ _)]
  have := l R
  have := l M
  omega
theorem addition {R : Finset p.B} (mx : Maximises p C J i L D R) (u : p.B) :
    (C.filter fun z => z ∉ served p C J i L R /\ u ∈ p.slice i z ∧
      Disjoint (J u) (L z)).card <= D := by
  let B := C.filter fun z => z ∉ served p C J i L R /\ u ∈ p.slice i z /\ Disjoint (J u) (L z)
  have dis : Disjoint (served p C J i L R) B :=
    Finset.disjoint_left.mpr fun _ hs hb => (Finset.mem_filter.mp hb).2.1 hs
  have inc : served p C J i L R∪B⊆served p C J i L (insert u R) := by
    intro z hz
    rcases Finset.mem_union.mp hz with hs|hb
    · obtain ⟨hc,v,hv,e⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hc,v,Finset.mem_insert_of_mem hv,e⟩
    · obtain ⟨hc,_,e⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hc,u,Finset.mem_insert_self _ _,e⟩
  have le := Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint dis] at le
  have up := Nat.mul_le_mul_left D (Finset.card_insert_le u R)
  rw [Nat.mul_succ] at up
  have := mx (insert u R)
  change B.card <= _
  omega
theorem deletion {R : Finset p.B} (mx : Maximises p C J i L D R) (u : p.B) (hu : u ∈ R) :
    D <= (served p C J i L R \ served p C J i L (R.erase u)).card := by
  have low := mx (R.erase u)
  have eq : D*R.card = D*(R.erase u).card + D := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Finset.card_erase_add_one hu]
  have le := Finset.le_card_sdiff (served p C J i L (R.erase u)) (served p C J i L R)
  omega
def Hold (p : Blocks g r) (C : Finset g.V) (J : p.B -> Finset A)
    (i : Fin r) (Y : Set g.V) (H a D c : ℕ) :=
  ∀ L : g.V -> Finset A,(∀ z,(L z).card <= H*a) →
    ∀ R,Maximises p C J i L D R -> χ g.G (reached p i Y ↑R) <= c
structure Stack (p : Blocks g r) (C : Finset g.V) (J : p.B -> Finset A)
    (i : Fin r) (Y : Set g.V) (a D c t : ℕ) where
  M : Set p.B
  S : Finset g.V
  L : g.V -> Finset A
  sub : S⊆C
  cost : χ g.G (reached p i Y M) <= t*c
  width : ∀ z,(L z).card <= t*a
  matchings : ∀ z ∈ S, ∃ B,Eligible J (M∩p.slice i z) B /\ B.card = t ∧
    ∀ u ∈ B,J u⊆L z
  missed : ∀ u,(C.filter fun z => z ∉ S /\ u ∈ p.slice i z ∧
    Disjoint (J u) (L z)).card <= t*D
theorem buildStack (names : ∀ u,(J u).Nonempty) (width : ∀ u,(J u).card <= a)
    (small : Hold p C J i Y H a D c) (t : ℕ) (ht : t <= H) :
    Nonempty (Stack p C J i Y a D c t) := by
  induction t with
  | zero =>
    exact ⟨⟨∅,C,fun _ => ∅,Finset.Subset.refl _,by simp [reached,chi_zero],
      by simp,fun _ _ => ⟨∅,by simp [Eligible,Separated],rfl,by simp⟩,by simp; grind⟩⟩
  | succ t ih =>
    obtain ⟨q⟩ := ih (by omega)
    obtain ⟨R,mx⟩ := maximise p C J i q.L D
    let T := served p C J i q.L R
    have chooseRow (z : g.V) : ∃ P : Finset A,P.card <= a ∧
        (z ∈ T -> ∃ u ∈ R,u ∈ p.slice i z /\ Disjoint (J u) (q.L z) /\ P = J u) := by
      by_cases hz : z ∈ T
      · obtain ⟨_,u,hu,he,dis⟩ := Finset.mem_filter.mp hz
        exact ⟨J u,width u,fun _ => ⟨u,hu,he,dis,rfl⟩⟩
      · exact ⟨∅,by simp,fun h => (hz h).elim⟩
    choose P wp pick using chooseRow
    refine ⟨⟨q.M∪↑R,q.S∩T,fun z => q.L z∪P z,Finset.Subset.trans
      Finset.inter_subset_left q.sub,?_,?_,?_,?_⟩⟩
    · have lt := small q.L (fun z => (q.width z).trans (Nat.mul_le_mul_right _ (by omega))) R mx
      rw [Nat.succ_mul]
      refine (chi_mono _ ?_).trans ((chi_union _ _ _).trans (Nat.add_le_add q.cost lt))
      rintro y ⟨hy,u,hu,e⟩
      exact hu.imp (fun h => ⟨hy,u,h,e⟩) (fun h => ⟨hy,u,h,e⟩)
    · intro z
      rw [Nat.succ_mul]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (q.width z) (wp z))
    · intro z hz
      obtain ⟨hs,hT⟩ := Finset.mem_inter.mp hz
      obtain ⟨B,good,sz,sub⟩ := q.matchings z hs
      obtain ⟨u,hu,he,dis,eq⟩ := pick z hT
      have no : u ∉ B := by
        intro h
        obtain ⟨x,hx⟩ := names u
        exact Finset.disjoint_left.mp dis hx (sub u h hx)
      refine ⟨insert u B,⟨?_,?_⟩,by rw [Finset.card_insert_of_notMem no,sz],?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact ⟨Or.inr hu,he⟩
        · exact ⟨Or.inl (good.1 hv).1,(good.1 hv).2⟩
      · intro v hv v' hv' ne
        rcases Finset.mem_insert.mp hv with rfl|hvB
        · exact dis.mono_right (sub _ ((Finset.mem_insert.mp hv').resolve_left ne.symm))
        rcases Finset.mem_insert.mp hv' with rfl|hv'
        · exact (dis.mono_right (sub _ hvB)).symm
        · exact good.2 v hvB v' hv' ne
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · rw [eq]
          exact Finset.subset_union_right
        · exact (sub _ hv).trans Finset.subset_union_left
    · intro u
      rw [Nat.succ_mul]
      refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (q.missed u) (addition mx u)))
      intro z hz
      obtain ⟨hc,no,he,dis⟩ := Finset.mem_filter.mp hz
      have dis' := dis.mono_right Finset.subset_union_left
      by_cases hs : z ∈ q.S
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hc,fun h => no (Finset.mem_inter.mpr ⟨hs,h⟩),he,dis'⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc,hs,he,dis'⟩)
theorem kappaSum {I : Type} (p : Blocks g r) (M : I -> Set p.B) (Y : Set g.V)
    (D : Finset I) (b : ℕ) (low : ∀ i ∈ D,p.κ (M i) Y <= b) :
    p.κ {u | ∃ i ∈ D,u ∈ M i} Y <= D.card*b := by
  induction D using Finset.induction_on with
  | empty => exact (p.kappa_rows _ _).trans (by simp [chi_zero])
  | @insert i D hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans
      ((p.kappa_subadd _ _ _).trans (Nat.add_le_add
        (ih fun j hj => low _ (Finset.mem_insert_of_mem hj)) (low i (Finset.mem_insert_self _ _))))
    rintro u ⟨j,hj,e⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Or.inr e
    · exact Or.inl ⟨j,hj,e⟩
def outsideRows (g : Graph) (h : ℕ) (U : Set g.V) (C : Finset g.V) :=
  survivors g h U C \ ↑C
theorem drainStack (m : Marks p H a)
    (sub : U⊆p.X) (adm : Admissible p (h+2) n K U C)
    (q : Stack p C m.J i (outsideRows g (h+2) U C) a D c H) :
    p.κ (touchedAt p i q.S) (survivors g (h+2) U C) <= a + H*c + 1 := by
  let Y := outsideRows g (h+2) U C
  have low : p.κ (touchedAt p i q.S) (Y \ reached p i Y q.M) <= a := by
    refine m.drain i q.S (fun z hz => sub (adm.sub (q.sub hz))) ?_ Y
      (fun _ h => sub h.1.1) ?_ q.M ?_
    · exact fun _ hx _ hy => adm.ind (by omega) _ (q.sub hx) _ (q.sub hy)
    · exact fun _ hy => ⟨fun h => hy.2 (q.sub h),
        fun z hz e => hy.1.2 ⟨by omega,z,q.sub hz,e⟩⟩
    · intro z hz
      obtain ⟨B,hB,eq,_⟩ := q.matchings z hz
      exact ⟨B,hB,eq⟩
  have cost : p.κ (touchedAt p i q.S) (reached p i Y q.M) <= H*c :=
    (p.kappa_rows _ _).trans ((chi_mono _ (by exact fun _ h => h.1)).trans q.cost)
  have ind : χ g.G ↑C <= 1 := by
    apply (chi_le _ _ _).mpr
    exact ⟨fun _ => 0,by simp,fun x hx y hy e => (adm.ind (by omega) _ hx _ hy e).elim⟩
  have one : p.κ (touchedAt p i q.S) ↑C <= 1 :=
    (p.kappa_rows _ _).trans ((chi_mono _ (by exact fun _ h => h.1)).trans ind)
  refine (p.kappa_mono (Set.Subset.refl _) ?_).trans
    ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add
      ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add low cost)) one))
  intro y hy
  by_cases hc : y ∈ C
  · exact Or.inr hc
  exact Or.inl ((em (y ∈ reached p i Y q.M)).symm.imp_left fun h => ⟨⟨hy,hc⟩,h⟩)
def listBound (r H a D : ℕ) := a + r*(H*a) + r*(H*D)
theorem makeControls (m : Marks p H a)
    (sub : U⊆p.X) (adm : Admissible p (h+2) n K U C)
    (small : ∀ i,Hold p C m.J i (outsideRows g (h+2) U C) H a D c)
    (enough : listBound r H a D <= b) :
    Nonempty (Controls p C (survivors g (h+2) U C) b (r*(a + H*c + 1))) := by
  let q := fun i => Classical.choice (buildStack m.names m.width (small i) H le_rfl)
  let M := fun i => touchedAt p i (q i).S
  let B₀ := {u | ∃ i ∈ (Finset.univ : Finset (Fin r)),u ∈ M i}
  let L := fun z => Finset.univ.biUnion fun i => (q i).L z
  unfold listBound at enough
  refine ⟨⟨m.A,m.J,L,fun u => (m.width u).trans (by omega),?_,
    fun z => (m.tr z).trans (by omega),B₀,?_,?_⟩⟩
  · intro z
    refine (Finset.card_biUnion_le_card_mul Finset.univ (fun i => (q i).L z) (H*a)
      (fun i _ => (q i).width z)).trans ?_
    rw [Finset.card_univ,Fintype.card_fin]
    omega
  · have low := kappaSum p M _ Finset.univ _ (fun i _ => drainStack m sub adm (q i))
    simpa only [Finset.card_univ,Fintype.card_fin] using low
  · intro u hu
    let X := fun i => C.filter fun z => z ∉ (q i).S /\ u ∈ p.slice i z ∧
      Disjoint (m.J u) ((q i).L z)
    have low := Finset.card_biUnion_le_card_mul Finset.univ X _ (fun i _ => (q i).missed u)
    rw [Finset.card_univ,Fintype.card_fin] at low
    refine (Finset.card_le_card ?_).trans (low.trans (by omega))
    intro z hz
    obtain ⟨hc,⟨i,e⟩,dis⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨hc,fun h => hu ⟨i,Finset.mem_univ _,z,h,e⟩,e,dis.mono_right
        (Finset.subset_biUnion_of_mem (fun i => (q i).L z) (Finset.mem_univ i))⟩⟩
structure Witnesses (p : Blocks g r) (C : Finset g.V) (J : p.B -> Finset A)
    (i : Fin r) (R : Finset p.B) (D v : ℕ) where
  pool : p.B -> Finset g.V
  sub : ∀ u ∈ R,pool u⊆C
  size : ∀ u ∈ R,(pool u).card = D
  sep : ∀ u ∈ R, ∀ u' ∈ R,u ≠ u' -> Disjoint (pool u) (pool u')
  contact : ∀ u ∈ R, ∀ z ∈ pool u,u ∈ p.slice i z
  T : p.B -> Finset A
  width : ∀ u ∈ R,(T u).card <= D*v
  safe : ∀ u ∈ R,Disjoint (J u) (T u)
  meet : ∀ u ∈ R, ∀ v ∈ R,u ≠ v →
    v ∈ touchedAt p i (pool u) -> ¬ Disjoint (J v) (T u)
theorem witnessPools {R : Finset p.B} {v : ℕ}
    (mx : Maximises p C J i L D R) (wl : ∀ z,(L z).card <= v) :
    Nonempty (Witnesses p C J i R D v) := by
  have aux : ∀ u, ∃ P : Finset g.V,u ∈ R →
      P.card = D /\ ∀ z ∈ P,z ∈ C /\ u ∈ p.slice i z /\ Disjoint (J u) (L z) ∧
        ∀ v ∈ R,u ≠ v -> v ∈ p.slice i z -> ¬ Disjoint (J v) (L z) := by
    intro u
    by_cases hu : u ∈ R
    · obtain ⟨P,hP,sz⟩ := Finset.exists_subset_card_eq (deletion mx u hu)
      refine ⟨P,fun _ => ⟨sz,?_⟩⟩
      intro z hz
      obtain ⟨hs,no⟩ := Finset.mem_sdiff.mp (hP hz)
      obtain ⟨hc,v,hv,e,dis⟩ := Finset.mem_filter.mp hs
      have only (w) (hw : w ∈ R) (ne : u ≠ w) (edge : w ∈ p.slice i z)
          (ok : Disjoint (J w) (L z)) : False :=
        no (Finset.mem_filter.mpr ⟨hc,w,Finset.mem_erase.mpr ⟨ne.symm,hw⟩,edge,ok⟩)
      have eq : u = v := Classical.byContradiction fun h => only _ hv h e dis
      subst v
      exact ⟨hc,e,dis,only⟩
    · exact ⟨∅,fun h => (hu h).elim⟩
  choose P hp using aux
  refine ⟨⟨P,fun u hu _ hz => ((hp u hu).2 _ hz).1,fun u hu => (hp u hu).1,
    ?_,fun u hu _ hz => ((hp u hu).2 _ hz).2.1,fun u => (P u).biUnion L,?_,?_,?_⟩⟩
  · intro u hu v hv ne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨_,e,dis,_⟩ := (hp v hv).2 z hz'
    exact ((hp u hu).2 z hz).2.2.2 v hv ne e dis
  · intro u hu
    exact (Finset.card_biUnion_le_card_mul _ _ _ (fun z _ => wl z)).trans
      (by rw [(hp u hu).1])
  · intro u hu
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨z,hz,hx'⟩ := Finset.mem_biUnion.mp hx'
    exact Finset.disjoint_left.mp ((hp u hu).2 _ hz).2.2.1 hx hx'
  · rintro u hu v hv ne ⟨z,hz,e⟩ dis
    exact ((hp u hu).2 _ hz).2.2.2 v hv ne e
      (dis.mono_right (Finset.subset_biUnion_of_mem L hz))
variable {F : Graph -> Prop} {w : ℕ -> ℕ} {k : ℕ} {β : ℕ -> ℕ}
    {Z : Type} {T : SimpleGraph Z}
def PoolsBound (F : Graph -> Prop) : Prop :=
  ∀ h d,2 <= d -> ∀ r,0 < r -> ∀ σ K w, ∀ s : FailedC F d (h+2) r σ K w,
    Vertex F h -> Cover F h -> ∀ n,places d (h+1) <= n -> ∀ a H, ∃ D c,
    ∀ j, ∀ U⊆(s.p j).X, ∀ C,Admissible (s.p j) (h+2) n K U C →
    ∀ (A : Type) (J : (s.p j).B -> Finset A),(∀ u,(J u).card <= a) →
    ∀ (i : Fin r) (R : Finset (s.p j).B),Nonempty (Witnesses (s.p j) C J i R D (H*a)) →
    χ (s.g j).G (reached (s.p j) i (outsideRows (s.g j) (h+2) U C) ↑R) <= c
def MarkedSequence (F : Graph -> Prop) : Prop :=
  ∀ h d,2 <= d -> ∀ r,0 < r -> ∀ σ K w,FailedC F d (h+2) r σ K w →
    ∃ H a, ∃ s : FailedC F d (h+2) r σ K w, ∀ i,Nonempty (Marks (s.p i) H a)
theorem Admissible.relax {K' : ℕ} (adm : Admissible p h n K' U C) (le : K <= K') :
    Admissible p h n K U C := by
  refine ⟨adm.sub,adm.ind,?_⟩
  intro A sub size
  refine (Finset.card_le_card ?_).trans (adm.test A sub size)
  intro z hz
  obtain ⟨hc,lo⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hc,lo.trans le⟩
def Initial (s : FailedC F d h r σ K w) (L : Finset (Fin r)) (t n : ℕ) :=
  ∃ e B E,(∀ j, ∃ i W U,U⊆(s.p i).X ∧
    TwoLists (s.p i) W U (lost (s.p i) L) t /\ j < (s.p i).κ W U ∧
    Clean (s.p i) h n K U e) ∧
    ∀ K' ≥ K,Production s L t n K' B E (fun i U => Clean (s.p i) h n K U e)
theorem initial (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.System T a),(∀ i,(R.g i).G.cliqueNum <= k) -> Shadow.Conclusion R)
    (pools : PoolsBound F)
    (s : FailedC F d (h+2) r σ K w) (hd : 2 <= d) (hr : 0 < r)
    (ver : Vertex F h) (cov : Cover F (h+1)) (cov' : Cover F h)
    (hn : places d (h+1) <= n) (marks : ∀ i,Nonempty (Marks (s.p i) H a))
    {L : Finset (Fin r)} {t : ℕ} (good : GoodSet s L t) (rep : Lemma10 s L t) :
    Initial s L t n := by
  let P := fun j W U => TwoLists (s.p j) W U (lost (s.p j) L) t
  obtain ⟨e,large⟩ := claim12 norm lemma6 s hd hr cov hn P
    (fun _ _ _ ls _ sv => Positions.restrictLists ls (Set.Subset.refl _) sv) good.rich
  obtain ⟨D,c,low⟩ := pools h d hd r hr σ K w s ver cov' n hn a H
  let b := e + listBound r H a D
  let E := r * (a + H*c + 1)
  refine ⟨e,1+σ+b+b,E,large,?_⟩
  intro K' le v
  obtain ⟨N,prod⟩ := highProduction rep good.escape n K' b E v
  refine ⟨N,?_⟩
  intro j W U sub ls clean gt
  apply prod j W U sub ls _ gt
  constructor
  · intro Z hZ C adm
    exact (clean Z hZ C (adm.relax le)).trans (Nat.le_add_right _ _)
  · intro Z hZ C adm
    obtain ⟨m⟩ := marks j
    refine makeControls (D := D) (c := c) m (hZ.trans sub) adm ?_ (Nat.le_add_left _ _)
    intro i Lz wl R mx
    exact low j Z (hZ.trans sub) C (adm.relax le) m.A m.J m.width i R (witnessPools mx wl)
structure AfterInitial (F : Graph -> Prop) (k : ℕ) : Prop where
  low : ∀ d : ℕ,2 <= d+1 -> ∀ r : ℕ,0 < r -> ∀ σ K w,
    ∀ s : FailedC F (d+1) 1 r σ K w,s.Escape -> Vertex F 1 -> Cover F 0 →
      Rich s Finset.univ 0 -> GoodEscape s Finset.univ 0 →
      (∀ n,(k+d).choose k <= n -> ∀ K' ≥ K,
        Production s Finset.univ 0 n K' (1+σ+r*((k+d).choose k*n)) 0 (fun _ _ => True)) →
      Nonempty (StarSurvivors s k)
  high : ∀ h d : ℕ,2 <= d -> ∀ r : ℕ,0 < r -> ∀ σ K w,
    ∀ s : FailedC F d (h+2) r σ K w,s.Escape →
      Vertex F (h+2) -> Vertex F h -> Cover F (h+1) -> Cover F h →
      ∀ L t,GoodSet s L t →
      (∀ n,places d (h+1) <= n -> Initial s L t n) →
      ∃ M, ∀ n, ∃ v, ∀ b,Nonempty (PendingHigh s L t M n v b)
theorem stopMarked (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.System T a),(∀ i,(R.g i).G.cliqueNum <= k) -> Shadow.Conclusion R)
    (lists : ∀ a,BipartiteLists T a) (pools : PoolsBound F) (later : AfterInitial F k)
    (s : FailedC F d (h+2) r σ K w) (hd : 2 <= d) (hr : 0 < r)
    (ver : Vertex F (h+2)) (ver' : Vertex F h) (cov : Cover F (h+1)) (cov' : Cover F h)
    (marks : ∀ i,Nonempty (Marks (s.p i) H a)) : False := by
  have bd := boundedDescriptions s norm.hereditary ver hd hr
  obtain ⟨L,t,good⟩ := chooseGood s bd
  have rep := lemma10 s norm lemma6 (boundedSlots s norm lists bd L t)
  obtain ⟨M,req⟩ := later.high h d hd r hr σ K w s (s.escape norm.hereditary ver hd hr)
    ver ver' cov cov' L t good
    (fun n hn => initial norm lemma6 pools s hd hr ver' cov cov' hn marks good rep)
  obtain ⟨n,ready⟩ := commonPools hd cov' σ M
  obtain ⟨v,rest⟩ := req n
  obtain ⟨b,hb⟩ := good.bound v n
  obtain ⟨pending⟩ := rest b
  obtain ⟨a⟩ := prepareHigh hd hb pending
  let := (s.p a.j).fin
  obtain ⟨W',hw,Y,hy,z,D,hD,flat,⟨top⟩⟩ := ready _ (s.member a.j) r _ w
    (s.reg a.j) a.U a.sub a.W a.J _ _ _ a.label hr a.rounds a.large a.good
  obtain ⟨u,m,R,_,_,kind,⟨template⟩,del⟩ := a.assemble W' hw Y hy z D hD flat top
  exact s.fails a.j (R.higher template kind del)
theorem roundsOfInitial (norm : Normal T k F β)
    (lemma6 : ∀ a (R : Shadow.System T a),(∀ i,(R.g i).G.cliqueNum <= k) -> Shadow.Conclusion R)
    (lists : ∀ a,BipartiteLists T a) (marked : MarkedSequence F)
    (pools : PoolsBound F) (later : AfterInitial F k) : ExtractRounds F k := by
  apply roundsOfProduction norm lemma6 lists
  refine ⟨later.low,?_⟩
  intro h d hd r hr σ K w s _ ver ver' cov cov' _ _ _ _
  obtain ⟨H,a,s',marks⟩ := marked h d hd r hr σ K w s
  exact (stopMarked norm lemma6 lists pools later s' hd hr ver ver' cov cov' marks).elim
end
end Records
end GS
namespace GS.Records
noncomputable section
variable {g : Graph} {r : ℕ}
structure On (p : Blocks g r) (I : Finset (Fin r)) (H a : ℕ) where
  W : Set p.B
  Y : Set g.V
  sy : Y⊆p.X
  A : Type
  J : p.B -> Finset A
  names : ∀ u,(J u).Nonempty
  width : ∀ u,(J u).card <= a
  tr : ∀ z,p.κ {u | u ∈ W /\ z ∈ J u} Y <= a
  drain : ∀ i ∈ I, ∀ S : Finset g.V, ↑S⊆Y →
    (∀ x ∈ S, ∀ y ∈ S, ¬ g.G.Adj x y) →
    ∀ U⊆Y,(∀ y ∈ U,y ∉ S /\ ∀ z ∈ S, ¬ g.G.Adj y z) →
    ∀ M : Set p.B,M⊆W -> (∀ z ∈ S, ∃ B,Eligible J (M∩p.slice i z) B /\ B.card = H) →
    p.κ (W∩touchedAt p i S) (U \ reached p i U M) <= a
def RestrictionMark (F : Graph -> Prop) : Prop :=
  ∀ h d,2 <= d -> ∀ r,0 < r -> ∀ σ K w, ∀ s : FailedC F d (h+2) r σ K w,
    ∃ H a, ∀ n, ∃ i, ∃ b : On (s.p i) Finset.univ H a,n < (s.p i).κ b.W b.Y
end
end GS.Records
end M14
section M15
namespace GS.Records
open SimpleGraph
open scoped Classical
noncomputable section
variable {g : Graph} {r d h K H a σ : ℕ} {p : Blocks g r} {w : ℕ -> ℕ}
    {I : Finset (Fin r)}
namespace On
variable (b : On p I H a) (U : Set g.V) (sub : U⊆b.Y)
def reduced (sub : U⊆b.Y) : Blocks g r := by
  letI := p.fin
  let pos : b.W × Fin r ↪ g.V := ⟨fun z => p.pos (z.1.val,z.2),by
    intro x y e
    have h := p.pos.injective e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Prod.mk.inj h).2⟩
  refine ⟨U,b.W,inferInstance,pos,fun _ h => p.outside _ (b.sy (sub h)),
    fun i x y => p.independent i x.val y.val,
    fun D => p.ρ (Subtype.val '' D),fun _ _ h => p.mono (Set.image_mono h),?_,?_⟩
  · intro D E
    rw [Set.image_union]
    exact p.subadd _ _
  · intro D
    exact (p.card _).trans (Set.ncard_image_le)
theorem regular (reg : p.Regular σ w) : (b.reduced U sub).Regular σ w := by
  let := p.fin
  let q := b.reduced U sub
  constructor
  · intro x hx
    refine (chi_mono _ ?_).trans (reg.1 x (b.sy (sub hx)))
    rintro y ⟨hy,u,⟨i,e⟩,⟨j,e'⟩⟩
    exact ⟨b.sy (sub hy),u.val,⟨i,e⟩,j,e'⟩
  constructor
  · intro D i
    refine (chi_mono _ ?_).trans (reg.2.1 (Subtype.val '' D) i)
    rintro y ⟨⟨hy,u,hu,j,e⟩,no⟩
    refine ⟨⟨b.sy (sub hy),u.val,⟨u,hu,rfl⟩,j,e⟩,?_⟩
    rintro ⟨_,_,⟨v,hv,rfl⟩,e'⟩
    exact no ⟨hy,v,hv,e'⟩
  · intro t D gt
    obtain ⟨E,hE,sz,big⟩ := reg.2.2 t (Subtype.val '' D) gt
    let F := {u : b.W | u.val ∈ E}
    have fe : Subtype.val '' F = E := by
      ext u
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact hv
      · intro hu
        obtain ⟨v,_,rfl⟩ := hE hu
        exact ⟨v,hu,rfl⟩
    refine ⟨F,?_,?_,?_⟩
    · intro v hv
      obtain ⟨u,hu,eq⟩ := hE hv
      exact (Subtype.ext eq : u = v) ▸ hu
    · exact le_trans (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h => h)
        Subtype.val_injective.injOn) sz
    · change t < p.ρ (Subtype.val '' F)
      rw [fe]
      exact big
theorem support (x : g.V) :
    (b.reduced U sub).ρ ((b.reduced U sub).support x) = p.ρ (b.W∩p.support x) := by
  apply congrArg p.ρ
  ext u
  constructor
  · rintro ⟨v,⟨i,e⟩,rfl⟩
    exact ⟨v.property,i,e⟩
  · rintro ⟨hw,i,e⟩
    exact ⟨⟨u,hw⟩,⟨i,e⟩,rfl⟩
theorem liftResult (res : (b.reduced U sub).Result d h K) : p.Result d h K := by
  obtain ⟨i,f,inside,leaves⟩ := res
  refine ⟨i,f,?_,?_⟩
  · intro x
    rcases inside x with hx|⟨v,eq⟩
    · exact Or.inl (b.sy (sub hx))
    · exact Or.inr ⟨v.val,eq⟩
  intro x hx
  obtain ⟨hu,gt⟩ := leaves x hx
  refine ⟨b.sy (sub hu),?_⟩
  let q := b.reduced U sub
  change K < p.ρ (Subtype.val '' q.kept (Set.range f∩U) (f x)) at gt
  refine gt.trans_le (p.mono ?_)
  rintro _ ⟨v,⟨⟨j,e⟩,no⟩,rfl⟩
  refine ⟨⟨j,e⟩,?_⟩
  rintro y ⟨⟨z,rfl⟩,hy⟩ ne ⟨l,he⟩
  rcases inside z with hz|⟨u,eq⟩
  · exact no (f z) ⟨⟨z,rfl⟩,hz⟩ ne ⟨l,he⟩
  · exact p.outside (u.val,i) (eq ▸ hy)
theorem transfer (D : Set b.W) (E : Set p.B) (V : Set g.V)
    (inc : ∀ u ∈ D,u.val ∈ E) : (b.reduced U sub).κ D V <= p.κ E V := by
  apply ((b.reduced U sub).kappa_le _ _ _).mpr
  apply (chi_mono _ _).trans ((p.kappa_le E V _).mp le_rfl)
  rintro y ⟨hy,gt⟩
  refine ⟨hy,?_⟩
  change _ < p.ρ (Subtype.val '' (D∩(b.reduced U sub).support y)) at gt
  refine gt.trans_le (p.mono ?_)
  rintro _ ⟨v,⟨hv,i,e⟩,rfl⟩
  exact ⟨inc v hv,i,e⟩
end On
theorem reducedMarks (b : On p Finset.univ H a) (U : Set g.V) (sub : U⊆b.Y) :
    Nonempty (Marks (b.reduced U sub) H a) := by
  let q := b.reduced U sub
  let J := fun v : b.W => b.J v.val
  refine ⟨⟨b.A,J,fun v => b.names _,fun v => b.width _,?_,?_⟩⟩
  · intro z
    refine (b.transfer U sub _ _ _ ?_).trans
      ((p.kappa_mono (Set.Subset.refl _) sub).trans (b.tr z))
    exact fun u hu => ⟨u.property,hu⟩
  intro i S hS ind Y hY anti M hall
  let A := Subtype.val '' M
  have am : A⊆b.W := by rintro _ ⟨u,_,rfl⟩; exact u.property
  have lift : ∀ z ∈ S, ∃ D,Eligible b.J (A∩p.slice i z) D /\ D.card = H := by
    intro z hz
    obtain ⟨B,hB,sz⟩ := hall z hz
    let f : b.W ↪ p.B := Function.Embedding.subtype _
    refine ⟨B.map f,⟨?_,?_⟩,by erw [Finset.card_map,sz]⟩
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hu
      exact ⟨⟨v,(hB.1 hv).1,rfl⟩,(hB.1 hv).2⟩
    · intro u hu v hv ne
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hv
      exact hB.2 x hx y hy (fun e => ne (congrArg f e))
  have low := b.drain i (Finset.mem_univ _) S (hS.trans sub) ind Y (hY.trans sub) anti A am lift
  refine (b.transfer U sub _ (b.W∩touchedAt p i S) _ ?_).trans
    ((p.kappa_mono (Set.Subset.refl _) ?_).trans low)
  · rintro u ⟨z,hz,e⟩
    exact ⟨u.property,z,hz,e⟩
  · rintro y ⟨hy,no⟩
    refine ⟨hy,?_⟩
    rintro ⟨_,_,⟨v,hv,rfl⟩,e⟩
    exact no ⟨hy,v,hv,e⟩
theorem markedOfRestriction {F : Graph -> Prop} (mk : RestrictionMark F) :
    MarkedSequence F := by
  intro h d hd r hr σ K w s
  obtain ⟨H,a,large⟩ := mk h d hd r hr σ K w s
  have pick (n : ℕ) : ∃ i, ∃ p : Blocks (s.g i) r,
      p.Regular σ w /\ n < χ (s.g i).G p.X ∧
      (∀ x ∈ p.X,n < p.ρ (p.support x)) ∧
      ¬ p.Result d (h+2) K /\ Nonempty (Marks p H a) := by
    obtain ⟨i,b,big⟩ := large n
    obtain ⟨U,sub,gt,rho⟩ := ((s.p i).kappa_large _ _ _).mp big
    refine ⟨i,b.reduced U sub,b.regular U sub (s.reg i),gt,?_,
      fun h => s.fails i (b.liftResult U sub h),reducedMarks b U sub⟩
    intro x hx
    rw [b.support U sub]
    exact rho x hx
  choose i p reg large mass fail marks using pick
  exact ⟨H,a,⟨fun j => s.g (i j),fun j => s.member (i j),p,reg,large,mass,fail⟩,marks⟩
end
end GS.Records
end M15
section M16
namespace GS.Mark
open SimpleGraph Shadow
open scoped Classical
noncomputable section
variable {W : Type} {T : SimpleGraph W} {p : BipHost} {d : Bool} {b : ℕ}
def nb (p : BipHost) (X : Set p.V) := {y | ∃ x ∈ X,p.g.G.Adj x y}
structure Cover (p : BipHost) (d : Bool) (b : ℕ) where
  C : Set p.V
  D : Set p.V
  sc : ∀ x ∈ C,p.side x = d
  sd : ∀ x ∈ D,p.side x ≠ d
  ν : Set p.V -> ℕ
  zero : ν ∅ = 0
  mono : Monotone ν
  sub : ∀ X Y, ν (X∪Y) <= ν X + ν Y
  cov : D⊆nb p C
  shadow : ∀ x ∈ D, ν (D∩nb p (C∩p.g.G.neighborSet x)) <= b
structure Thin (c : Cover p d b) (t : ℕ) where
  U : Set p.V
  V : Set p.V
  uc : U⊆c.C
  vd : V⊆c.D
  cov : V⊆nb p U
  A : Type
  K : p.V -> Finset A
  I : p.V -> Finset A
  widthK : ∀ x,(K x).card <= t
  widthI : ∀ y,(I y).card <= t
  cross : ∀ x ∈ U, ∀ y ∈ V,p.g.G.Adj x y -> ¬ Disjoint (K x) (I y)
  trK : ∀ a,c.ν (V∩nb p {x | x ∈ U /\ a ∈ K x}) <= t
  trI : ∀ a,c.ν {y | y ∈ V /\ a ∈ I y} <= t
abbrev Family := ∀ (p : BipHost),Set p.V -> Set p.V -> Prop
def Fair (T : SimpleGraph W) (d : Bool) (R : Family) : Prop :=
  ∀ b (g : ℕ -> BipHost) (c : ∀ i,Cover (g i) d b),
    (∀ i, ¬ T ⊴ (g i).g.G) -> (∀ i,R (g i) (c i).D (c i).C) →
    (∀ i,i < (c i).ν (c i).D) →
    ∃ t, ∀ m, ∃ i, ∃ u : Thin (c i) t,m < (c i).ν u.V
structure Start (T : SimpleGraph W) (E O : Set W) : Prop where
  ne : E.Nonempty
  dis : Disjoint E O
  even : ∀ x ∈ E, ∀ y ∈ E, ¬ T.Adj x y
  odd : ∀ x ∈ O, ∀ y ∈ O, ¬ T.Adj x y
  closed : ∀ x ∈ O, ∀ y,T.Adj x y -> y ∈ E
  conn : ∀ A : Set W, ∀ x ∈ E∪O,x ∈ A →
    (∀ y ∈ E∪O,y ∈ A -> ∀ z ∈ E∪O,T.Adj y z -> z ∈ A) -> E∪O⊆A
structure Grow (T : SimpleGraph W) (E O : Set W) (x y : W) (K : Set W) : Prop where
  xe : x ∈ E
  out : y ∉ E∪O
  leaf : ∀ u ∈ E,T.Adj y u ↔ u = x
  fresh : ∀ v ∈ K,v ∉ E∪O
  att : ∀ v ∈ K,T.Adj y v
  avoid : ∀ v ∈ K, ∀ u ∈ O, ¬ T.Adj u v
variable {E O K : Set W} {x y : W}
theorem grow (ht : T.IsTree) (st : Start T E O) (sub : E∪O ≠ Set.univ) :
    ∃ x y K,Grow T E O x y K /\ Start T (E∪K) (insert y O) := by
  have pick : ∃ x ∈ E, ∃ y ∉ E∪O,T.Adj x y := by
    by_contra! no
    obtain ⟨a,ha⟩ := st.ne
    have aux {b c : W} (u : T.Walk b c) (hb : b ∈ E∪O) : c ∈ E∪O := by
      induction u with
      | nil => exact hb
      | cons e _ ih =>
        apply ih
        rcases hb with hb|hb
        · exact by_contra fun hn => no _ hb _ hn e
        exact Or.inl (st.closed _ hb _ e)
    exact sub (Set.eq_univ_of_forall fun b => (ht.connected a b).elim fun u => aux u (.inl ha))
  obtain ⟨x,hx,y,hy,edge⟩ := pick
  obtain ⟨A,ax,ay,cross⟩ := cut ht.isAcyclic edge
  have sa : E∪O⊆A := st.conn A _ (Or.inl hx) ax (by
    intro u _ hu v hv e
    exact by_contra fun hn => hy (((cross u hu v hn).mp e).2 ▸ hv))
  let K := T.neighborSet y \ {x}
  have ka (v) (hv : v ∈ K) : v ∉ A := by
    intro av
    exact hv.2 ((cross v av y ay).mp hv.1.symm).1
  have miss (u) (hu : u ∈ E∪O) (v) (hv : v ∈ K) : ¬ T.Adj u v := by
    intro e
    exact hv.1.ne ((cross _ (sa hu) v (ka v hv)).mp e).2.symm
  have gr : Grow T E O x y K := ⟨hx,hy,fun u hu =>
    ⟨fun e => ((cross u (sa (.inl hu)) y ay).mp e.symm).1,by rintro rfl; exact edge.symm⟩,
    fun v hv h => ka v hv (sa h),fun _ h => h.1,fun _ hv _ hu => miss _ (.inr hu) _ hv⟩
  refine ⟨x,y,K,gr,⟨⟨x,.inl hx⟩,?_,?_,?_,?_,?_⟩⟩
  · apply Set.disjoint_left.mpr
    rintro v (he|hk) (rfl|ho)
    · exact hy (.inl he)
    · exact Set.disjoint_left.mp st.dis he ho
    · exact hk.1.ne rfl
    · exact gr.fresh _ hk (.inr ho)
  · rintro u (hu|hu) v (hv|hv)
    · exact st.even u hu v hv
    · exact miss u (.inl hu) v hv
    · exact fun e => miss v (.inl hv) u hu e.symm
    · intro e
      have k := isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic e
      obtain ⟨B,bu,bv,c⟩ := cut ht.isAcyclic e
      by_cases h : y ∈ B
      · exact hu.1.ne ((c y h v bv).mp hv.1).1
      exact hv.1.ne ((c u bu y h).mp hu.1.symm).2
  · rintro u (rfl|hu) v (rfl|hv)
    · exact T.loopless.irrefl _
    · exact fun e => hy (.inl (st.closed _ hv _ e.symm))
    · exact fun e => hy (.inl (st.closed _ hu _ e))
    · exact st.odd u hu v hv
  · rintro u (rfl|hu) v e
    · by_cases h : v = x
      · exact Or.inl (h.symm ▸ hx)
      · exact Or.inr ⟨e,h⟩
    · exact Or.inl (st.closed _ hu _ e)
  · intro B v hv bv step
    have inc : E∪O⊆(E∪K)∪insert y O :=
      fun _ h => h.imp Or.inl Or.inr
    have yn : y ∈ (E∪K)∪insert y O := .inr (.inl rfl)
    have old : ∃ u ∈ E∪O,u ∈ B := by
      rcases hv with (he|hk)|(rfl|ho)
      · exact ⟨_,.inl he,bv⟩
      · exact ⟨x,.inl hx,step y yn (step v (.inl (.inr hk)) bv y yn hk.1.symm)
          x (inc (.inl hx)) edge.symm⟩
      · exact ⟨x,.inl hx,step _ yn bv x (inc (.inl hx)) edge.symm⟩
      · exact ⟨_,.inr ho,bv⟩
    obtain ⟨u,hu,hb⟩ := old
    have old' := st.conn B u hu hb (fun _ hi h _ hj => step _ (inc hi) h _ (inc hj))
    have yb := step x (inc (.inl hx)) (old' (.inl hx)) y yn edge
    rintro z ((he|hk)|(rfl|ho))
    · exact old' (.inl he)
    · exact step _ yn yb _ (.inl (.inr hk)) hk.1
    · exact yb
    · exact old' (.inr ho)
end
end GS.Mark
end M16
section M17
namespace GS.Records
namespace Drain
open SimpleGraph Shadow Sampling
open scoped Classical
noncomputable section
variable {Z : Type} {T : SimpleGraph Z} {F : Graph -> Prop} {β w : ℕ -> ℕ}
  {g : Graph} {r d h k σ K b H a m n : ℕ} {p : Blocks g r}
  {i : Fin r} {I : Finset (Fin r)}
def fence (g : Graph) (S : Set g.V) : SimpleGraph g.V where
  Adj x y := g.G.Adj x y /\ x ∈ S /\ y ∈ S
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩
theorem free (ht : T.IsTree) (fr : ¬ T ⊴ g.G) (S : Set g.V) : ¬ T ⊴ fence g S := by
  rintro ⟨f⟩
  apply fr
  refine ⟨⟨f.toEmbedding,?_⟩⟩
  intro x y
  change g.G.Adj (f x) (f y) ↔ T.Adj x y
  by_cases eq : x = y
  · simp [eq]
  have inside (x y : Z) (ne : x ≠ y) : f x ∈ S := by
    obtain ⟨u⟩ := ht.connected x y
    cases u with
    | nil => exact (ne rfl).elim
    | cons e _ => exact (f.map_rel_iff.mpr e).2.1
  exact ⟨fun e => f.map_rel_iff.mp ⟨e,inside x y eq,inside y x (Ne.symm eq)⟩,
    fun e => (f.map_rel_iff.mpr e).1⟩
theorem cl (le : g.G.cliqueNum <= k) (S : Set g.V) : (fence g S).cliqueNum <= k := by
  apply (clique_iff _ _).mpr
  intro s hs
  exact (clique_iff _ _).mp le s ⟨fun _ ha _ hb ne => (hs.isClique ha hb ne).1,hs.card_eq⟩
def v (p : Blocks g r) (i : Fin r) (u : p.B) := p.pos (u,i)
theorem vinj (p : Blocks g r) (i : Fin r) : Function.Injective (v p i) :=
  fun _ _ e => congrArg Prod.fst (p.pos.injective e)
def board (p : Blocks g r) (i : Fin r) := p.X∪Set.range (v p i)
def arena (p : Blocks g r) (i : Fin r) := fence g (board p i)
theorem single (p : Blocks g r) (u : p.B) (Y : Set g.V) : p.κ {u} Y <= 1 := by
  apply (p.kappa_le _ _ _).mpr
  unfold Blocks.small
  have h (x) : p.ρ ({u}∩p.support x) <= 1 :=
    (p.card _).trans ((Set.ncard_le_ncard Set.inter_subset_left).trans (by simp))
  simp [not_lt.mpr (h _),chi_zero]
theorem zero (p : Blocks g r) (Y : Set g.V) : p.κ ∅ Y = 0 := by
  exact Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans (by simp [chi_zero]))
theorem localBlock (reg : p.Regular σ w) (i : Fin r) {Y : Set g.V} (sy : Y⊆p.X)
    (x : g.V) : p.κ {u | (arena p i).Adj x (v p i u)} Y <= σ := by
  by_cases hx : x ∈ p.X
  · refine (p.kappa_rows _ _).trans ((chi_mono _ ?_).trans (reg.1 x hx))
    rintro y ⟨hy,u,hu,e⟩
    exact ⟨sy hy,u,⟨i,hu.1⟩,e⟩
  have eq : {u | (arena p i).Adj x (v p i u)} = ∅ := by
    ext u
    refine iff_of_false (fun h => ?_) (by simp)
    obtain ⟨z,rfl⟩ := h.2.1.resolve_left hx
    exact p.independent i z u h.1
  rw [eq,zero]; omega
theorem localClosed (reg : p.Regular σ w) (i : Fin r) {Y : Set g.V} (sy : Y⊆p.X)
    (x : g.V) : p.κ {u | Near (arena p i) x (v p i u)} Y <= 1+σ := by
  have eq : p.κ {u | x = v p i u} Y <= 1 := by
    rcases ({u | x = v p i u} : Set p.B).eq_empty_or_nonempty with e|⟨u,hu⟩
    · rw [e,zero]; omega
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans (single p u Y)
    exact fun _ h => vinj _ _ ((Eq.symm h).trans hu)
  exact (p.kappa_subadd _ _ _).trans (Nat.add_le_add eq (localBlock reg i sy x))
theorem farBlock (reg : p.Regular σ w) (i : Fin r) {Y : Set g.V} (sy : Y⊆p.X)
    (E : Set g.V) : p.κ {u | ¬ Far (arena p i) E (v p i u)} Y <= E.ncard * (1+σ) := by
  have hf := Set.toFinite E
  induction E,hf using Set.Finite.induction_on with
  | empty => simp [Far,zero]
  | @insert x E hx _ ih =>
    rw [Set.ncard_insert_of_notMem hx,Nat.succ_mul]
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans ((p.kappa_subadd _ _ _).trans
      (Nat.add_le_add ih (localClosed reg i sy x)))
    intro u hu
    by_contra hn
    apply hu
    rintro y (rfl|hy)
    · exact fun e => hn (.inr e)
    · exact fun e => hn (.inl fun h => h y hy e)
theorem farRow (norm : Normal T k F β) (hg : F g) (p : Blocks g r) (i : Fin r)
    (E : Set g.V) : χ g.G {y | ¬ Far (arena p i) E y} <= E.ncard * (1+β 1) := by
  have hf := Set.toFinite E
  induction E,hf using Set.Finite.induction_on with
  | empty => simp [Far,chi_zero]
  | @insert x E hx _ ih =>
    have low := (chi_le _ _ _).mpr (localFromM norm _ hg x)
    rw [Set.ncard_insert_of_notMem hx,Nat.succ_mul]
    refine (chi_mono _ ?_).trans ((chi_union _ _ _).trans
      (Nat.add_le_add ih ((chi_union _ _ _).trans (Nat.add_le_add (nameTrace g.G x) low))))
    intro u hu
    by_contra hn
    apply hu
    rintro y (rfl|hy)
    · rintro (e|e)
      · exact hn (.inr (.inl e.symm))
      · exact hn (.inr (.inr e.1))
    · exact fun e => hn (.inl fun h => h y hy e)
theorem restore (reg : p.Regular σ w)
    (i : Fin r) (M : Set p.B) {Y : Set g.V} (sy : Y⊆p.X) :
    p.κ M (Y \ reached p i Y M) <= σ := by
  refine (p.kappa_rows _ _).trans ((chi_mono _ ?_).trans (reg.2.1 M i))
  rintro x ⟨⟨hx,no⟩,u,hu,e⟩
  exact ⟨⟨sy hx,u,hu,e⟩,fun h => no ⟨hx,h.2⟩⟩
variable (q : On p I H a)
def domain (p : Blocks g r) (i : Fin r) (A B : Set g.V) :=
  {u | v p i u ∈ B /\ ∃ y ∈ A,u ∈ p.slice i y}
structure Zone (i : Fin r) (L : ℕ) (u : Pair (arena p i)) where
  X : Set p.B
  Y : Set g.V
  M : Set p.B
  sub : X⊆q.W
  vu : u.D = v p i '' X
  rows : u.C⊆q.Y
  yd : Y⊆q.Y
  mc : M⊆q.W
  away : ∀ y ∈ Y, ∀ z ∈ u.C,y ≠ z /\ ¬ g.G.Adj y z
  miss : ∀ y ∈ Y, ∀ b ∈ M,b ∉ p.slice i y
  sat : ∀ z ∈ u.C, ∃ B,Eligible q.J (M∩p.slice i z) B /\ B.card = L
  val : ∀ A B,u.mu A B = p.κ (domain p i A B) Y
def pair (p : Blocks g r) (i : Fin r) (S : Finset g.V)
    (sy : ↑S⊆p.X) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ g.G.Adj x y) (X : Set p.B) (Y : Set g.V) :
    Pair (arena p i) where
  C := S
  D := v p i '' X
  mu A B := p.κ (domain p i A B) Y
  empty := by intro; simp [domain,zero]
  empty' := by intro; simp [domain,zero]
  mono := by
    intro A A' B B' hA hB
    apply p.kappa_mono _ (Set.Subset.refl _)
    rintro b ⟨hb,x,hx,e⟩
    exact ⟨hB hb,x,hA hx,e⟩
  sub := by
    intro A B C
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans (p.kappa_subadd _ _ _)
    rintro b ⟨hb,h⟩
    exact hb.imp (fun h' => ⟨h',h⟩) (fun h' => ⟨h',h⟩)
  sub' := by
    intro A B C
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans (p.kappa_subadd _ _ _)
    rintro b ⟨hb,x,hx,e⟩
    exact hx.imp (fun h => ⟨hb,x,h,e⟩) (fun h => ⟨hb,x,h,e⟩)
  sep := Set.disjoint_left.mpr (by
    rintro _ h ⟨u,_,rfl⟩
    exact p.outside _ (sy h))
  indep := (arena p i).isIndepSet_iff.mpr fun x hx y hy _ h => ind x hx y hy h.1
variable {L : ℕ} {u : Pair (arena p i)}
theorem dx (z : Zone q i L u) {b : p.B} (hb : v p i b ∈ u.D) : b ∈ z.X := by
  rw [z.vu] at hb
  obtain ⟨b',hb',e⟩ := hb
  exact vinj _ _ e ▸ hb'
def world (reg : p.Regular σ w) (i : Fin r) (L : ℕ) : World (arena p i) (1+σ) where
  ok u := Nonempty (Zone q i L u)
  trim := by
    rintro u ⟨z⟩ A B ha hb
    refine ⟨⟨{b | v p i b ∈ B},z.Y,z.M,fun _ h => z.sub (dx q z (hb h)),?_,
      ha.trans z.rows,z.yd,z.mc,fun y hy x hx => z.away y hy x (ha hx),z.miss,
      fun x hx => z.sat x (ha hx),z.val⟩⟩
    apply Set.Subset.antisymm _ (by rintro _ ⟨b,hb,rfl⟩; exact hb)
    intro y hy
    have h := hb hy
    rw [z.vu] at h
    obtain ⟨b,_,rfl⟩ := h
    exact ⟨b,hy,rfl⟩
  point := by
    rintro u ⟨z⟩ y hy
    rw [z.val]
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans
      (localClosed reg i (z.yd.trans q.sy) y)
    rintro b ⟨_,x,(rfl : x = y),e⟩
    exact Or.inr ⟨e,Or.inl (q.sy (z.rows hy)),Or.inr ⟨b,rfl⟩⟩
  cost := by
    rintro u ⟨z⟩ E
    rw [z.val]
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans
      (farBlock reg i (z.yd.trans q.sy) E)
    exact fun _ h => h.1.2
theorem drainOld {X : Set p.B} {Y : Set g.V} (xw : X⊆q.W) (yy : Y⊆q.Y)
    (hi : i ∈ I) {S : Finset g.V} (sy : ↑S⊆Y) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ g.G.Adj x y)
    {U : Set g.V} (su : U⊆Y) (sep : ∀ y ∈ U,y ∉ S /\ ∀ z ∈ S, ¬ g.G.Adj y z)
    {M : Set p.B} (mx : M⊆X) (hh : H <= L)
    (sat : ∀ z ∈ S, ∃ B,Eligible q.J (M∩p.slice i z) B /\ B.card = L) :
    p.κ (X∩touchedAt p i S) (U \ reached p i U M) <= a := by
  refine (p.kappa_mono (Set.inter_subset_inter_left _ xw) (Set.Subset.refl _)).trans
    (q.drain i hi S (sy.trans yy) ind U (su.trans yy) sep M (mx.trans xw) ?_)
  intro z hz
  obtain ⟨B,hB,ct⟩ := sat z hz
  obtain ⟨C,cb,hc⟩ := Finset.exists_subset_card_eq (hh.trans ct.ge)
  exact ⟨C,eligible_subset _ cb hB,hc⟩
def Bounded (p : Blocks g r) (I : Finset (Fin r)) (L a n : ℕ) :=
  ∀ f : On p I L a,p.κ f.W f.Y <= n
theorem extract (reg : p.Regular σ w) (hl : H <= L)
    (fail : Bounded p (insert i I) L (a+(m+σ)) n)
    (X : Set p.B) (A : Set g.V) (xw : X⊆q.W) (ay : A⊆q.Y)
    (big : n < p.κ X A) :
    ∃ u : Pair (arena p i), ∃ z : Zone q i L u,
      m < u.total /\ u.C⊆A /\ z.X⊆X /\ z.Y⊆A := by
  have bad : ¬ (∀ S : Finset g.V, ↑S⊆A →
      (∀ x ∈ S, ∀ y ∈ S, ¬ g.G.Adj x y) →
      ∀ U⊆A,(∀ y ∈ U,y ∉ S /\ ∀ z ∈ S, ¬ g.G.Adj y z) →
      ∀ M⊆X,(∀ z ∈ S, ∃ B,Eligible q.J (M∩p.slice i z) B /\ B.card = L) →
      p.κ (X∩touchedAt p i S) (U \ reached p i U M) <= a+(m+σ)) := by
    intro yes
    refine big.not_ge (fail ⟨X,A,ay.trans q.sy,q.A,q.J,q.names,
      fun b => (q.width b).trans (by omega),?_,?_⟩)
    · intro c
      refine (p.kappa_mono ?_ ay).trans ((q.tr c).trans (by omega))
      exact fun _ h => ⟨xw h.1,h.2⟩
    · intro j hj S sy ind U su sep M mx sat
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact yes S sy ind U su sep M mx sat
      · exact (drainOld q xw ay h sy ind su sep mx hl sat).trans (by omega)
  push Not at bad
  obtain ⟨S,sa,ind,U,ua,apart,M,mx,sat,large⟩ := bad
  let V := (X∩touchedAt p i S) \ M
  let Y := U \ reached p i U M
  have mass : m < p.κ V Y := by
    have inc : X∩touchedAt p i S⊆V∪M :=
      fun _ h => or_iff_not_imp_right.mpr fun hn => ⟨h,hn⟩
    have le := (p.kappa_mono inc (Set.Subset.refl Y)).trans ((p.kappa_subadd _ _ _).trans
      (Nat.add_le_add le_rfl (restore reg i M (ua.trans (ay.trans q.sy)))))
    change a+(m+σ) < p.κ _ Y at large
    omega
  refine ⟨pair p i S (sa.trans (ay.trans q.sy)) ind V Y,
    ⟨V,Y,M,fun _ h => xw h.1.1,rfl,sa.trans ay,fun _ h => ay (ua h.1),mx.trans xw,
      fun y hy z hz => ⟨fun e => (apart y hy.1).1 (e.symm ▸ hz),(apart y hy.1).2 z hz⟩,
      fun _ hy b hb e => hy.2 ⟨hy.1,b,hb,e⟩,sat,fun _ _ => rfl⟩,?_,sa,
      fun _ h => h.1.1,fun _ h => ua h.1⟩
  exact mass.trans_le (p.kappa_mono (fun b h => ⟨⟨b,h,rfl⟩,h.1.2⟩) (Set.Subset.refl _))
variable (norm : Normal T k F β) (ht : T.IsTree)
theorem second (norm : Normal T k F β) (hg : F g) (reg : p.Regular σ w) (hl : H <= L)
    (fail : Bounded p (insert i I) L (a+(m+σ)) n)
    (u : Pair (arena p i)) (z : Zone q i L u) (E : Set g.V) (few : E.ncard <= b)
    (big : n+b*(1+β 1) < u.total) :
    ∃ j : Pair (arena p i),Nonempty (Zone q i L j) /\ m < j.total /\ j.D⊆u.D ∧
      (∀ y ∈ j.C,y ∉ u.C /\ Far (arena p i) E y) ∧
      ∀ Z⊆j.D,j.mu j.C Z <= u.mu u.C Z := by
  let X := domain p i u.C u.D
  let A := {y | y ∈ z.Y /\ Far (arena p i) E y}
  let B := {y | ¬ Far (arena p i) E y}
  have low : p.κ X B <= b*(1+β 1) := by
    refine (p.kappa_rows _ _).trans ((chi_mono _ (by exact fun _ h => h.1)).trans
      ((farRow norm hg p i E).trans (Nat.mul_le_mul_right _ few)))
  have large : n < p.κ X A := by
    have cov : z.Y⊆A∪B :=
      fun _ h => or_iff_not_imp_right.mpr fun hn => ⟨h,not_not.mp hn⟩
    have le := (p.kappa_mono (Set.Subset.refl X) cov).trans (p.kappa_subadd_rows _ _ _)
    rw [Pair.total,z.val] at big
    change n+b*(1+β 1) < p.κ X z.Y at big
    omega
  obtain ⟨j,t,h,ja,tx,ta⟩ := extract q reg hl fail X A
    (fun _ h => z.sub (dx q z h.1)) (fun _ h => z.yd h.1) large
  refine ⟨j,⟨t⟩,h,?_,fun y hy => ⟨fun h => (z.away y (ja hy).1 y h).1 rfl,(ja hy).2⟩,?_⟩
  · rw [t.vu]
    rintro _ ⟨x,hx,rfl⟩
    exact (tx hx).1
  intro Z hz
  rw [t.val,z.val]
  exact p.kappa_mono (fun b h => ⟨h.1,(tx (dx q t (hz h.1))).2⟩) (fun _ h => (ta h).1)
variable {G : ℕ -> Graph} {P : ∀ n,Blocks (G n) r} (Q : ∀ n,On (P n) I H a)
def system (norm : Normal T k F β) (ht : T.IsTree)
    (hg : ∀ n,F (G n)) (reg : ∀ n,(P n).Regular σ w)
    (hl : H <= L) (fail : ∀ m, ∃ n, ∀ j,Bounded (P j) (insert i I) L (a+(m+σ)) n)
    (big : ∀ n,n < (P n).κ (Q n).W (Q n).Y) :
    System T (1+σ) where
  I := ℕ
  g j := ⟨(G j).V,(G j).fin,arena (P j) i⟩
  free j := free ht (norm.free _ (hg j)) _
  w j := world (Q j) (reg j) i L
  large := by
    intro m
    obtain ⟨n,hn⟩ := fail m
    obtain ⟨u,z,gt,_⟩ := extract (Q n) (reg n) hl (hn n) _ _
      (Set.Subset.refl _) (Set.Subset.refl _) (big n)
    exact ⟨n,u,⟨z⟩,gt⟩
  second := by
    intro b m
    obtain ⟨n,hn⟩ := fail m
    refine ⟨n+b*(1+β 1),?_⟩
    rintro j u ⟨z⟩ gt E few
    exact second (Q j) norm (hg j) (reg j) hl (hn j) u z E few gt
variable {q}
theorem indC (z : Zone q i L u) {x y : g.V} (hx : x ∈ u.C) (hy : y ∈ u.C) :
    ¬ g.G.Adj x y := by
  intro e
  exact (arena p i).isIndepSet_iff.mp u.indep hx hy e.ne
    ⟨e,.inl (q.sy (z.rows hx)),.inl (q.sy (z.rows hy))⟩
theorem indD (z : Zone q i L u) {x y : g.V} (hx : x ∈ u.D) (hy : y ∈ u.D) :
    ¬ g.G.Adj x y := by
  rw [z.vu] at hx hy
  obtain ⟨a,_,rfl⟩ := hx
  obtain ⟨b,_,rfl⟩ := hy
  exact p.independent _ _ _
def host (z : Zone q i L u) : BipHost where
  g := ⟨g.V,g.fin,fence g (u.C∪u.D)⟩
  side x := decide (x ∈ u.C)
  split := by
    rintro x y ⟨e,hx,hy⟩ eq
    have he : x ∈ u.C ↔ y ∈ u.C := by simpa using eq
    by_cases h : x ∈ u.C
    · exact indC z h (he.mp h) e
    exact indD z (hx.resolve_left h) (hy.resolve_left (mt he.mpr h)) e
  mass _ _ := 0
  empty _ := rfl
  mono _ _ _ _ := le_rfl
  subadd _ _ _ := le_rfl
def cover (z : Zone q i L u) (low : ∀ x ∈ u.D,u.value x <= b) :
    Mark.Cover (host z) true b where
  C := u.C
  D := u.D∩Mark.nb (host z) u.C
  sc _ h := decide_eq_true h
  sd _ h := by
    change decide (_ ∈ u.C) ≠ true
    intro e
    exact Set.disjoint_left.mp u.sep (of_decide_eq_true e) h.1
  ν B := p.κ (v p i ⁻¹' B) z.Y
  zero := zero p z.Y
  mono _ _ h := p.kappa_mono (Set.preimage_mono h) (Set.Subset.refl _)
  sub A B := p.kappa_subadd (v p i ⁻¹' A) (v p i ⁻¹' B) z.Y
  cov _ h := h.2
  shadow x hx := by
    have le := low x hx.1
    erw [Pair.value,z.val] at le
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans le
    rintro a ⟨ha,y,⟨hy,e⟩,e'⟩
    obtain ⟨a',_,eq⟩ := (show x ∈ v p i '' z.X by rw [← z.vu]; exact hx.1)
    subst x
    exact ⟨ha.1,y,⟨hy,e.1,Or.inr ⟨a',rfl⟩,Or.inl (q.sy (z.rows hy))⟩,e'.1⟩
theorem total (z : Zone q i L u) (low : ∀ x ∈ u.D,u.value x <= b) :
    u.total <= (cover z low).ν (cover z low).D := by
  rw [Pair.total,z.val]
  refine p.kappa_mono ?_ (Set.Subset.refl _)
  rintro a ⟨ha,y,hy,e⟩
  exact ⟨ha,y,hy,e,Or.inl hy,Or.inr ha⟩
structure Rev (q : On p I H a) (q' : On p I H b) (i : Fin r) (L : ℕ) : Prop where
  src : q'.W⊆q.W
  tgt : q'.Y⊆q.Y
  old : ∀ x y,Disjoint (q'.J x) (q'.J y) -> Disjoint (q.J x) (q.J y)
  lift : ∀ x ∈ q'.W, ∃ z ∈ q.Y,(∀ y ∈ q'.Y,z ≠ y /\ ¬ g.G.Adj z y) /\ x ∈ p.slice i z ∧
    (∀ y ∈ q'.W,Disjoint (q'.J x) (q'.J y) -> y ∉ p.slice i z) ∧
    ∃ M⊆q.W, ∃ B,Eligible q.J (M∩p.slice i z) B /\ B.card = L ∧
      ∀ y ∈ q'.Y, ∀ c ∈ M,c ∉ p.slice i y
variable {t : ℕ}
theorem advance (z : Zone q i L u) {low : ∀ x ∈ u.D,u.value x <= b}
    (a' : Mark.Thin (cover z low) t) :
    ∃ q' : On p I H (a+(t+t)),Rev q q' i L /\ p.κ q'.W q'.Y = (cover z low).ν a'.V := by
  let X := v (g := g) p i ⁻¹' a'.V
  have get : ∀ x,x ∈ X -> ∃ y ∈ a'.U,(host z).g.G.Adj y (v (g := g) p i x) :=
    fun _ h => a'.cov h
  let r := fun x => if hx : x ∈ X then (get x hx).choose else v (g := g) p i x
  have hr (x) (hx : x ∈ X) : r x ∈ a'.U /\ (host z).g.G.Adj (r x) (v (g := g) p i x) := by
    have eq : r x = (get x hx).choose := dif_pos hx
    erw [eq]
    exact (get x hx).choose_spec
  let D := fun x => a'.I (v (g := g) p i x)∪a'.K (r x)
  let J := fun x => ((q.J x).map (Function.Embedding.inl (β := a'.A))) ∪
    ((D x).map Function.Embedding.inr)
  have xw : X⊆q.W := fun _ h => z.sub (dx q z (a'.vd h).1)
  have old : ∀ x y,Disjoint (J x) (J y) -> Disjoint (q.J x) (q.J y) := by
    intro x y dis
    exact Finset.disjoint_left.mpr fun c hx hy => Finset.disjoint_left.mp dis
      (show Sum.inl c ∈ J x by simp [J,hx])
      (by simp [J,hy])
  let q' : On p I H (a+(t+t)) := by
    refine ⟨X,z.Y,z.yd.trans q.sy,q.A ⊕ a'.A,J,?_,?_,?_,?_⟩
    · intro x
      obtain ⟨c,hc⟩ := q.names x
      exact ⟨Sum.inl c,by simp [J,hc]⟩
    · intro x
      exact (Finset.card_union_le _ _).trans (by
        simpa using Nat.add_le_add (q.width x)
          ((Finset.card_union_le _ _).trans (Nat.add_le_add (a'.widthI (v (g := g) p i x)) (a'.widthK (r x)))))
    · rintro (c|c)
      · refine (p.kappa_mono ?_ z.yd).trans ((q.tr c).trans (by omega))
        exact fun _ h => ⟨xw h.1,by simpa [J,GS.inlValue,GS.inrValue] using h.2⟩
      · refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans ((p.kappa_subadd _ _ _).trans
          ((Nat.add_le_add (a'.trI c) (a'.trK c)).trans (by omega)))
        rintro x ⟨hx,hc⟩
        have hh : c ∈ D x := by simpa [J,GS.inlValue,GS.inrValue] using hc
        exact (Finset.mem_union.mp hh).imp (And.intro hx) (fun h =>
          ⟨hx,r x,⟨(hr x hx).1,h⟩,(hr x hx).2⟩)
    · intro j hj S sy ind U su sep M mx sat
      refine (drainOld q xw z.yd hj sy ind su sep mx le_rfl ?_).trans (by omega)
      intro y hy
      obtain ⟨B,hB,sz⟩ := sat y hy
      exact ⟨B,⟨hB.1,fun _ hi _ hk ne => old _ _ (hB.2 _ hi _ hk ne)⟩,sz⟩
  refine ⟨q',⟨xw,z.yd,old,?_⟩,rfl⟩
  intro x hx
  have hc : r x ∈ u.C := a'.uc (hr x hx).1
  obtain ⟨B,hB,cnt⟩ := z.sat _ hc
  refine ⟨r x,z.rows hc,fun y hy => ⟨(z.away y hy _ hc).1.symm,
    fun e => (z.away y hy _ hc).2 e.symm⟩,(hr x hx).2.1,?_,z.M,z.mc,B,hB,cnt,z.miss⟩
  intro y hy dis e
  have edge : (host z).g.G.Adj (r x) (v (g := g) p i y) :=
    ⟨e,Or.inl hc,Or.inr (a'.vd hy).1⟩
  obtain ⟨c,hl,hc'⟩ := Finset.not_disjoint_iff.mp (a'.cross _ (hr x hx).1 _ hy edge)
  change Disjoint (J x) (J y) at dis
  exact Finset.disjoint_left.mp dis
    (show Sum.inr c ∈ J x by simp [J,D,hl])
    (by simp [J,D,hc'])
theorem round [Finite Z] (norm : Normal T k F β) (ht : T.IsTree) (hfair : Mark.Fair T true (fun _ _ _ => True)) (heps : Sampling.EpsilonNet)
    (hg : ∀ n,F (G n)) (reg : ∀ n,(P n).Regular σ w)
    (hl : H <= L) (fail : ∀ m, ∃ n, ∀ j,Bounded (P j) (insert i I) L (a+(m+σ)) n)
    (big : ∀ n,n < (P n).κ (Q n).W (Q n).Y) :
    ∃ t, ∀ m, ∃ j, ∃ c : On (P j) I H t,Rev (Q j) c i L /\ m < (P j).κ c.W c.Y := by
  let R := system Q norm ht hg reg hl fail big
  obtain ⟨b,hb⟩ := lemma6 ht R k (fun j => cl (norm.clique _ (hg j)) _) heps
  have pick (m : ℕ) : ∃ j, ∃ u : Pair (arena (P j) i), ∃ _ : Zone (Q j) i L u,
      m < u.total /\ ∀ x ∈ u.D,u.value x <= b := by
    obtain ⟨j,u,⟨z⟩,hu,low⟩ := hb m
    exact ⟨j,u,z,hu,low⟩
  choose j u z hu low using pick
  let c := fun m => cover (z m) (low m)
  obtain ⟨t,thin⟩ := hfair b (fun m => host (z m)) c
    (fun m => free ht (norm.free _ (hg (j m))) _) (fun _ => trivial)
    (fun m => (hu m).trans_le (total (z m) (low m)))
  refine ⟨a+(t+t),?_⟩
  intro m
  obtain ⟨n,f,hf⟩ := thin m
  obtain ⟨q',rev,eq⟩ := advance (z n) f
  exact ⟨j n,q',rev,by rw [eq]; exact hf⟩
variable {x y : Z} {E O R : Set Z}
structure Placed (q : On p I H a) (i : Fin r) (T : SimpleGraph Z) (E O : Set Z) where
  e : Z -> p.B
  o : Z -> g.V
  src : ∀ x ∈ E,e x ∈ q.W
  tgt : ∀ y ∈ O,o y ∈ q.Y
  dis : ∀ x ∈ E, ∀ y ∈ E,x ≠ y -> Disjoint (q.J (e x)) (q.J (e y))
  inj : Set.InjOn o O
  ind : ∀ x ∈ O, ∀ y ∈ O, ¬ g.G.Adj (o x) (o y)
  adj : ∀ x ∈ E, ∀ y ∈ O,e x ∈ p.slice i (o y) ↔ T.Adj y x
theorem complete (st : Mark.Start T E O) (eq : E∪O = Set.univ)
    (u : Placed q i T E O) : T ⊴ g.G := by
  let j := fun x => if x ∈ E then v p i (u.e x) else u.o x
  have eo (x) (hx : x ∉ E) : x ∈ O := Or.resolve_left (show x ∈ E∪O by simp [eq]) hx
  have ne (x) (y) (hy : y ∈ O) : v p i (u.e x) ≠ u.o y :=
    fun e => p.outside _ (e.symm ▸ q.sy (u.tgt y hy))
  refine ⟨⟨⟨j,?_⟩,?_⟩⟩
  · intro x y e
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp only [j,hx,hy,ite_true,ite_false] at e
    · by_contra h
      obtain ⟨a,ha⟩ := q.names (u.e x)
      exact Finset.disjoint_left.mp (u.dis x hx y hy h) ha (vinj p i e ▸ ha)
    · exact (ne x y (eo y hy) e).elim
    · exact (ne y x (eo x hx) e.symm).elim
    · exact u.inj (eo x hx) (eo y hy) e
  · intro x y
    change g.G.Adj (j x) (j y) ↔ _
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp only [j,hx,hy,ite_true,ite_false]
    · exact iff_of_false (p.independent i _ _) (st.even x hx y hy)
    · rw [g.G.adj_comm,T.adj_comm]; exact u.adj x hx y (eo y hy)
    · exact u.adj y hy x (eo x hx)
    · exact iff_of_false (u.ind x (eo x hx) y (eo y hy)) (st.odd x (eo x hx) y (eo y hy))
theorem lift [Fintype Z] {q' : On p I H t} (gr : Mark.Grow T E O x y R)
    (step : Rev q q' i (H + (Fintype.card Z * a + Fintype.card Z))) (u : Placed q' i T E O) :
    Nonempty (Placed q i T (E∪R) (insert y O)) := by
  obtain ⟨z,hz,na,ea,miss,M,mc,B,hB,big,away⟩ := step.lift _ (u.src x gr.xe)
  let D := Finset.univ.biUnion fun j => q.J (u.e j)
  let n := Fintype.card Z
  have width : D.card + n <= B.card := by
    rw [big]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add_right (Finset.card_biUnion_le_card_mul _ _ a (fun _ _ => q.width _)) _
  obtain ⟨A,ab,cnt,good⟩ := avoidUsed q.J B D hB.2 n width
  let r := (Fintype.equivOfCardEq (α := Z) (β := A) (by simpa [n] using cnt.symm))
  let k := fun j => (r j).val
  have kb j : k j ∈ B := ab (r j).property
  have kd j l : Disjoint (q.J (k j)) (q.J (u.e l)) :=
    (good _ (r j).property).mono_right (Finset.subset_biUnion_of_mem
      (fun j => q.J (u.e j)) (Finset.mem_univ l))
  have ok j l (hl : l ∈ O) : k j ∉ p.slice i (u.o l) :=
    away _ (u.tgt l hl) _ (hB.1 (kb j)).1
  let e := fun j => if j ∈ E then u.e j else k j
  let o := fun j => if j = y then z else u.o j
  have ek (j) (hj : j ∈ R) : e j = k j := if_neg fun h => gr.fresh _ hj (.inl h)
  have oo (j) (hj : j ∈ O) : o j = u.o j :=
    if_neg fun (h : j = y) => gr.out (.inr (h ▸ hj))
  refine ⟨⟨e,o,?_,?_,?_,?_,?_,?_⟩⟩
  · rintro j (hj|hj)
    · rw [show e j = u.e j from if_pos hj]; exact step.src (u.src j hj)
    · rw [ek j hj]; exact mc (hB.1 (kb j)).1
  · rintro j (rfl|hj)
    · simpa [o] using hz
    · rw [oo _ hj]; exact step.tgt (u.tgt _ hj)
  · rintro j (hj|hj) l (hl|hl) hn
    · simp only [e,hj,hl,ite_true]; exact step.old _ _ (u.dis j hj l hl hn)
    · rw [ek l hl,show e j = u.e j from if_pos hj]; exact (kd l j).symm
    · rw [ek j hj,show e l = u.e l from if_pos hl]; exact kd j l
    · rw [ek j hj,ek l hl]
      exact hB.2 _ (kb j) _ (kb l) (fun h => hn (r.injective (Subtype.ext h)))
  · rintro j (rfl|hj) l (rfl|hl) he
    · rfl
    · rw [oo _ hl,show o _ = z from if_pos rfl] at he
      exact ((na _ (u.tgt _ hl)).1 he).elim
    · rw [oo _ hj,show o _ = z from if_pos rfl] at he
      exact ((na _ (u.tgt _ hj)).1 he.symm).elim
    · rw [oo _ hj,oo _ hl] at he; exact u.inj hj hl he
  · rintro j (rfl|hj) l (rfl|hl)
    · exact g.G.loopless.irrefl _
    · rw [oo _ hl,show o _ = z from if_pos rfl]; exact (na _ (u.tgt _ hl)).2
    · rw [oo _ hj,show o _ = z from if_pos rfl]; exact fun e => (na _ (u.tgt _ hj)).2 e.symm
    · rw [oo _ hj,oo _ hl]; exact u.ind _ hj _ hl
  · rintro j (hj|hj) l (rfl|hl)
    · rw [show e j = u.e j from if_pos hj,show o _ = z from if_pos rfl,gr.leaf j hj]
      exact ⟨fun h => by_contra fun hn => miss _ (u.src j hj) (u.dis x gr.xe j hj (Ne.symm hn)) h,
        by rintro rfl; exact ea⟩
    · rw [show e j = u.e j from if_pos hj,oo _ hl]; exact u.adj j hj _ hl
    · rw [ek j hj,show o _ = z from if_pos rfl]
      exact iff_of_true (hB.1 (kb j)).2 (gr.att _ hj)
    · rw [ek j hj,oo _ hl]; exact iff_of_false (ok j l hl) (gr.avoid j hj l hl)
def Fails (P : ∀ n,Blocks (G n) r) (J : Finset (Fin r)) :=
  ∀ L a, ∃ n, ∀ j,Bounded (P j) J L a n
def Force (T : SimpleGraph Z) (F : Graph -> Prop) (I : Finset (Fin r)) (i : Fin r)
    (E O : Set Z) :=
  ∀ H a σ w (G : ℕ -> Graph) (P : ∀ n,Blocks (G n) r) (Q : ∀ n,On (P n) I H a),
    (∀ j,F (G j)) -> (∀ j,(P j).Regular σ w) →
    (∀ j,j < (P j).κ (Q j).W (Q j).Y) -> Fails P (insert i I) →
    ∃ j,Nonempty (Placed (Q j) i T E O)
theorem one (T : SimpleGraph Z) (F : Graph -> Prop) (I : Finset (Fin r)) (i : Fin r)
    (x : Z) : Force T F I i {x} ∅ := by
  intro H a σ w G P Q _ _ big _
  have ne : (Q 0).W.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro e
    have h := big 0
    rw [e,zero] at h
    omega)
  obtain ⟨b,hb⟩ := ne
  exact ⟨0,⟨⟨fun _ => b,fun _ => v (P 0) i b,fun _ _ => hb,by simp,by simp,
    by simp [Set.InjOn],by simp,by simp⟩⟩⟩
theorem more [Fintype Z] (norm : Normal T k F β) (ht : T.IsTree) (hfair : Mark.Fair T true (fun _ _ _ => True)) (heps : Sampling.EpsilonNet)
    (gr : Mark.Grow T E O x y R) (ih : Force T F I i E O) :
    Force T F I i (E∪R) (insert y O) := by
  intro H a σ w G P Q hg reg big fail
  let L := H + (Fintype.card Z * a + Fintype.card Z)
  obtain ⟨t,h⟩ := round Q norm ht hfair heps hg reg (show H <= L from Nat.le_add_right _ _)
    (fun m => fail L (a+(m+σ))) big
  choose j V rev large using h
  have bad : Fails (fun m => P (j m)) (insert i I) := by
    intro L a
    obtain ⟨n,hn⟩ := fail L a
    exact ⟨n,fun m => hn _⟩
  obtain ⟨m,⟨u⟩⟩ := ih H t σ w (fun m => G (j m)) (fun m => P (j m)) V
    (fun _ => hg _) (fun _ => reg _) large bad
  exact ⟨j m,lift gr (rev m) u⟩
theorem full [Fintype Z] (norm : Normal T k F β) (ht : T.IsTree) (hfair : Mark.Fair T true (fun _ _ _ => True)) (heps : Sampling.EpsilonNet)
    (I : Finset (Fin r)) (i : Fin r) :
    ∃ E O,Mark.Start T E O /\ E∪O = Set.univ /\ Force T F I i E O := by
  obtain ⟨x⟩ := ht.connected.nonempty
  let S := Finset.univ.filter fun O : Finset Z => ∃ E,Mark.Start T E O /\ Force T F I i E O
  have st : Mark.Start T {x} ∅ :=
    ⟨⟨x,rfl⟩,by simp,by simp,by simp,by simp,by simp⟩
  have ns : S.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simpa using (show ∃ E,Mark.Start T E ∅ /\ Force T F I i E ∅ from ⟨_,st,one _ _ _ _ x⟩)⟩⟩
  obtain ⟨O,hO,mx⟩ := S.exists_max_image Finset.card ns
  obtain ⟨E,st,force⟩ := (Finset.mem_filter.mp hO).2
  refine ⟨E,O,st,?_,force⟩
  by_contra hn
  obtain ⟨x,y,R,gr,st'⟩ := Mark.grow ht st hn
  have le := mx (insert y O) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [Finset.coe_insert]
    exact ⟨_,st',more norm ht hfair heps gr force⟩⟩)
  rw [Finset.card_insert_of_notMem (show y ∉ O from fun h => gr.out (.inr h))] at le
  omega
theorem step [Finite Z] (norm : Normal T k F β) (ht : T.IsTree) (hfair : Mark.Fair T true (fun _ _ _ => True)) (heps : Sampling.EpsilonNet)
    (hg : ∀ j,F (G j)) (reg : ∀ j,(P j).Regular σ w)
    (big : ∀ j,j < (P j).κ (Q j).W (Q j).Y) (i : Fin r) :
    ∃ L t, ∀ n, ∃ j, ∃ v : On (P j) (insert i I) L t,n < (P j).κ v.W v.Y := by
  let _ := Fintype.ofFinite Z
  obtain ⟨E,O,st,eq,force⟩ := full norm ht hfair heps I i
  by_contra! bad
  obtain ⟨j,⟨u⟩⟩ := force H a σ w G P Q hg reg big bad
  exact norm.free _ (hg j) (complete st eq u)
def init (p : Blocks g r) : On p ∅ 1 1 where
  W := Set.univ
  Y := p.X
  sy := Set.Subset.refl _
  A := p.B
  J u := {u}
  names := by simp
  width := by simp
  tr := by
    intro u
    refine (p.kappa_mono ?_ (Set.Subset.refl _)).trans (single p u p.X)
    exact fun _ h => (Finset.mem_singleton.mp h.2).symm
  drain := by simp
theorem many [Finite Z] (norm : Normal T k F β) (ht : T.IsTree) (hfair : Mark.Fair T true (fun _ _ _ => True)) (heps : Sampling.EpsilonNet)
    (s : FailedC F d h r σ K w) (I : Finset (Fin r)) :
    ∃ H a, ∀ n, ∃ j, ∃ v : On (s.p j) I H a,n < (s.p j).κ v.W v.Y := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨1,1,fun n => ⟨n,init (s.p n),((s.p n).kappa_large _ _ _).mpr
      ⟨(s.p n).X,Set.Subset.refl _,s.large n,?_⟩⟩⟩
    intro y hy
    simpa [init] using s.support n y hy
  | @insert i I _ ih =>
    obtain ⟨H,a,large⟩ := ih
    choose j V big using large
    obtain ⟨L,t,pick⟩ := step V norm ht hfair heps (fun n => s.member (j n)) (fun n => s.reg (j n)) big i
    refine ⟨L,t,?_⟩
    intro n
    obtain ⟨m,u,h⟩ := pick n
    exact ⟨j m,u,h⟩
end
end Drain
open SimpleGraph
theorem markedSequence {W : Type} [Finite W] {T : SimpleGraph W} {k F β}
    (ht : T.IsTree) (a : Normal T k F β) (hfair : Mark.Fair T true (fun _ _ _ => True)) (heps : Sampling.EpsilonNet) : MarkedSequence F := by
  apply markedOfRestriction
  intro h d _ r _ σ K w s
  exact Drain.many a ht hfair heps s Finset.univ
end GS.Records
end M17
section M18
namespace GS
namespace Records
open SimpleGraph Layer
open scoped Classical
noncomputable section
namespace Serving
variable {A B : Type} {J T : B -> Finset A} {R : Set B} {u m n : ℕ}
theorem peel (u : ℕ) (q : ℕ -> ℕ) :
    ∃ l, ∀ {A B : Type} (J T : B -> Finset A) (R : Set B) (μ : Set B -> ℕ),
      μ ∅ = 0 -> Monotone μ -> (∀ U V, μ (U∪V) <= μ U + μ V) →
      (∀ x ∈ R,(J x∪T x).card <= u) -> (∀ x ∈ R,Disjoint (J x) (T x)) →
      l < μ R →
      ∃ S⊆R, ∃ D : Finset A, ∃ b,q b < μ S ∧
        (∀ x ∈ S,D⊆J x∪T x) ∧
        (∀ x ∈ S, ∀ y ∈ S, ∀ a ∈ J x,a ∈ T y -> a ∉ D) ∧
        ∀ a, μ {x | x ∈ S /\ a ∈ (J x∪T x) \ D} <= b := by
  induction u with
  | zero =>
    refine ⟨q 0,?_⟩
    intro A B J T R μ zero mono add width safe big
    refine ⟨R,Set.Subset.refl _,∅,0,big,by simp,by simp,?_⟩
    intro a
    have e : {x | x ∈ R /\ a ∈ (J x∪T x) \ ∅} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨hx,h⟩
      simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (width x hx))] at h
    rw [e]
    exact zero.le
  | succ u ih =>
    obtain ⟨l,ih⟩ := ih
    refine ⟨q (l+l),?_⟩
    intro A B J T R μ zero mono add width safe big
    by_cases low : ∀ a, μ {x | x ∈ R /\ a ∈ J x∪T x} <= l+l
    · exact ⟨R,Set.Subset.refl _,∅,l+l,big,by simp,by simp,by simpa using low⟩
    push Not at low
    obtain ⟨a,ha⟩ := low
    have choose : ∃ S⊆R,l < μ S /\ ((∀ x ∈ S,a ∈ J x) \/ (∀ x ∈ S,a ∈ T x)) := by
      let U := {x | x ∈ R /\ a ∈ J x}
      let V := {x | x ∈ R /\ a ∈ T x}
      have inc : {x | x ∈ R /\ a ∈ J x∪T x}⊆U∪V := fun x hx =>
        (Finset.mem_union.mp hx.2).imp (fun h => ⟨hx.1,h⟩) (fun h => ⟨hx.1,h⟩)
      by_cases hi : l < μ U
      · exact ⟨U,Set.sep_subset _ _,hi,Or.inl (fun _ h => h.2)⟩
      have bound := ha.trans_le ((mono inc).trans (add U V))
      exact ⟨V,Set.sep_subset _ _,by omega,Or.inr (fun _ h => h.2)⟩
    obtain ⟨S,sub,hs,side⟩ := choose
    have mem (x) (hx : x ∈ S) : a ∈ J x∪T x :=
      Finset.mem_union.mpr (side.imp (fun h => h _ hx) (fun h => h _ hx))
    have eq (x) : (J x).erase a∪(T x).erase a = (J x∪T x).erase a := by
      ext; simp; tauto
    have small (x) (hx : x ∈ S) : ((J x).erase a∪(T x).erase a).card <= u := by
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
theorem coverMatching [Finite B] (L : B -> Finset A) (S : Set B) :
    ∃ E : Finset B,Eligible L S E /\ E.card = mat L S ∧
      ∀ x ∈ S,x ∉ E -> ¬ Disjoint (L x) (E.biUnion L) := by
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
    ∃ l, ∀ {A B : Type} [Finite B] (J T : B -> Finset A) (R : Set B),
      (∀ x ∈ R,(J x∪T x).card <= u) -> (∀ x ∈ R,Disjoint (J x) (T x)) →
      l < R.ncard →
      ∃ (P : Finset B) (D : Finset A),(↑P : Set B)⊆R /\ m < P.card ∧
        (∀ x ∈ P,D⊆J x∪T x) ∧
        (∀ x ∈ P, ∀ y ∈ P,Disjoint (J x) (T y)) ∧
        Separated (fun x => (J x∪T x) \ D) P := by
  obtain ⟨l,applyPeel⟩ := peel u (fun b => m + m*u*b)
  refine ⟨l,?_⟩
  intro A B _ J T R width safe big
  let := Fintype.ofFinite B
  obtain ⟨S,sub,D,b,gt,common,ok,tr⟩ :=
    applyPeel J T R Set.ncard (Set.ncard_empty _)
      (fun _ _ h => Set.ncard_le_ncard h) Set.ncard_union_le width safe big
  let L := fun x => (J x∪T x) \ D
  obtain ⟨P,hp,_,hits⟩ := coverMatching L S
  refine ⟨P,D,hp.1.trans sub,?_,fun _ h => common _ (hp.1 h),?_,hp.2⟩
  · by_contra! small
    let F := P.biUnion L
    let trace := fun a => {x | x ∈ S /\ a ∈ L x}
    have card : F.card <= m*u := by
      exact (Finset.card_biUnion_le_card_mul _ _ u (fun x hx =>
        (Finset.card_le_card Finset.sdiff_subset).trans (width _ (sub (hp.1 hx))))).trans
          (Nat.mul_le_mul_right _ small)
    have inc : S.toFinset⊆P∪F.biUnion (fun a => (trace a).toFinset) := by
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
    {U Y : Set g.V} {C : Finset g.V} {W : Set p.B} {w : ℕ -> ℕ}
    {F : Graph -> Prop} {σ : ℕ}
structure Canopy (p : Blocks g r) (Y : Set g.V) (W : Set p.B)
    (i : Fin r) (J T : p.B -> Finset A) (d h : ℕ) where
  tree : Full d h ↪g g.G
  top : Finset p.B
  sub : ↑top⊆W
  layout : ∀ u,tree u ∈ Y \/ ∃ b ∈ top,tree u = p.pos (b,i)
  childAt : shoots d h -> p.B
  mem : ∀ z,childAt z ∈ W
  outside : ∀ z,childAt z ∉ top
  inj : Function.Injective childAt
  edge : ∀ x z,g.G.Adj (tree x) (p.pos (childAt z,i)) ↔ x = z.1.val
  guard : ∀ z b,b ∈ top \/ b ∈ Set.range childAt -> Disjoint (J b) (T (childAt z))
theorem finishCanopy {R : Finset p.B} {J : p.B -> Finset A}
    (sub : U⊆p.X) (adm : Admissible p (h+2) n K U C)
    (hn : places d (h+1) <= n) (large : Nat.card (shoots d (h+1))*n < D)
    (wit : Witnesses p C J i R D v) (sw : W⊆↑R)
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
  have inside (l) : P l⊆C := wit.sub _ (bs _)
  have count : X.card + m <= n := by
    have card : X.card <= Nat.card (Addr d (h+1)) := by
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
  have layout (x) : f x ∈ V \/ ∃ u ∈ can.top∪Finset.univ.image b,f x = p.pos (u,i) := by
    let := Fintype.ofFinite (shoots d h)
    rcases split x with ⟨w,rfl⟩|⟨w,rfl⟩
    · rw [old]
      rcases can.layout w with h|⟨u,hu,rfl'⟩
      · exact Or.inl h
      exact Or.inr ⟨u,Finset.mem_union_left _ hu,rfl'⟩
    rw [new]
    exact Or.inr ⟨b w,Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩),rfl⟩
  have miss (z : shoots d (h+1)) (u) (hu : u ∈ can.top \/ u ∈ Set.range b)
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
theorem canopyLarge {J T : p.B -> Finset A}
    (width : ∀ x,(J x∪T x).card <= u)
    (safe : ∀ x ∈ W,Disjoint (J x) (T x))
    (names : ∀ x ∈ W,(J x∪T x).Nonempty)
    (top : TopPools p Y W i (fun x => J x∪T x) d h (room d h u u)) :
    Nonempty (Canopy p Y W i J T d h) := by
  let L := fun x => J x∪T x
  let E := top.top.biUnion L
  have count : E.card <= Nat.card (Addr d h)*u :=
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
structure Bouquet (J T : B -> Finset A) (R : Set B) (u m : ℕ) where
  H : Finset A
  width : H.card <= u
  hit : ∀ x ∈ R, ¬ Disjoint (J x∪T x) H
  trace : ∀ a ∈ H, ∃ x ∈ R,a ∈ J x∪T x
  pool : Finset B
  sub : ↑pool⊆R
  big : m < pool.card
  core : Finset A
  part : core⊆H
  sep : Separated (fun x => (J x∪T x) \ core) pool
  ok : ∀ x ∈ pool, ∀ y ∈ pool,Disjoint (J x) (T y)
theorem bouquets (u m n : ℕ) :
    ∃ l, ∀ {A B : Type} [Finite B] (J T : B -> Finset A) (R : Set B),
      (∀ x ∈ R,(J x∪T x).card <= u) -> (∀ x ∈ R,Disjoint (J x) (T x)) →
      (∀ x ∈ R,(J x∪T x).Nonempty) →
      mat (fun x => J x∪T x) R <= n -> l < R.ncard →
      Nonempty (Bouquet J T R (n*u+u) m) := by
  obtain ⟨l,hl⟩ := sunflower u m
  refine ⟨l,?_⟩
  intro A B _ J T R width safe names low high
  obtain ⟨P,D,sub,big,common,ok,sep⟩ := hl J T R width safe high
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt big)
  let L := fun x => J x∪T x
  obtain ⟨E,he,eq,hit⟩ := coverMatching L R
  refine ⟨⟨E.biUnion L∪D,?_,?_,?_,P,sub,big,D,Finset.subset_union_right,sep,ok⟩⟩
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
theorem canopySmall {J T : p.B -> Finset A}
    (width : ∀ x,(J x∪T x).card <= u)
    (kits : ∀ y : Y,Bouquet J T (W∩p.slice i y.val) v (room d h v (u+1)))
    (tree : Full d h ↪g g.G) (mem : ∀ x,tree x ∈ Y)
    (avoid : ∀ z : EndPt d h, ∀ x,z.val ≠ x →
      Disjoint (kits ⟨tree z.val,mem _⟩).H (kits ⟨tree x,mem _⟩).H) :
    Nonempty (Canopy p Y W i J T d h) := by
  let := Fintype.ofFinite (Addr d h)
  let k := fun x => kits ⟨tree x,mem x⟩
  let H := fun x => (k x).H
  let D := Finset.univ.biUnion H
  have count : D.card <= Nat.card (Addr d h)*v :=
    (Finset.card_biUnion_le_card_mul _ _ v (fun x _ => (k x).width)).trans (by
      simp [Nat.card_eq_fintype_card])
  let L := fun b => J b∪T b
  let diff := fun x b => L b \ (k x).core
  let lab := fun z : Addr d h × p.B =>
    (insert (.inr z.2) ((diff z.1 z.2).map Function.Embedding.inl) : Finset (A ⊕ p.B))
  let pack (x : Addr d h) : p.B ↪ Addr d h × p.B :=
    ⟨fun b => (x,b),fun _ _ eq => congrArg Prod.snd eq⟩
  let pool := fun x => (k x).pool.map (pack x)
  have narrow (z) : (lab z).card <= u+1 := by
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
  have pick (z : shoots d h) : b z ∈ (k z.1.val).pool /\ f z = (z.1.val,b z) := by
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
def Canopy.enlarge {J T : p.B -> Finset A} (can : Canopy p Y W i J T d h)
    (sub : Y⊆U) : Canopy p U W i J T d h :=
  {can with layout := fun x => (can.layout x).imp_left (fun h => sub h)}
variable {Z : Type} {G : SimpleGraph Z} {β : ℕ -> ℕ} {k : ℕ}
theorem lowDegree (norm : Normal G k F β) (hg : F g) (sub : Y⊆p.X) (i : Fin r)
    (W : Set p.B) (M : ℕ) :
    χ g.G {y | y ∈ reached p i Y W /\ (W∩p.slice i y).ncard <= M} <= β M := by
  let := p.fin
  let f := fun b => p.pos (b,i)
  let S := f '' W
  have inj : Function.Injective f := fun _ _ e => congrArg Prod.fst (p.pos.injective e)
  refine le_trans (chi_mono _ ?_) (norm.sparse g hg S M)
  rintro x ⟨⟨hx,b,hb,e⟩,low⟩
  refine ⟨?_,(Set.ncard_pos (Set.toFinite _)).mpr ⟨f b,⟨b,hb,rfl⟩,e⟩,?_⟩
  · rintro ⟨b,_,rfl⟩
    exact p.outside _ (sub hx)
  have inc : S∩g.G.neighborSet x⊆f '' (W∩p.slice i x) := by
    rintro _ ⟨⟨b,hb,rfl⟩,e⟩
    exact ⟨b,⟨hb,e⟩,rfl⟩
  exact (Set.ncard_le_ncard inc).trans ((Set.ncard_image_of_injective _ inj).le.trans low)
theorem construct (norm : Normal G k F β) (hd : 2 <= d)
    (ver : Vertex F h) (cov : Cover F h) (σ u a : ℕ) :
    ∃ N, ∀ g,F g -> ∀ r (p : Blocks g r) (w : ℕ -> ℕ),p.Regular σ w →
      ∀ (i : Fin r) (Y : Set g.V),Y⊆p.X -> ∀ W : Set p.B,
      ∀ {A : Type} (J T : p.B -> Finset A),
        (∀ x,(J x∪T x).card <= u) -> (∀ x ∈ W,Disjoint (J x) (T x)) →
        (∀ x ∈ W,(J x∪T x).Nonempty) →
        (∀ z, χ g.G (reached p i Y {x | x ∈ W /\ z ∈ J x∪T x}) <= a) →
        N < χ g.G (reached p i Y W) -> Nonempty (Canopy p Y W i J T d h) := by
  obtain ⟨n,top⟩ := topThreshold hd cov σ (room d h u u)
  let v := n*u+u
  let m := room d h v (u+1)
  obtain ⟨M,bouquet⟩ := bouquets u m n
  obtain ⟨l,tree⟩ := ver d hd v a
  refine ⟨n + β M + l,?_⟩
  intro g hg r p w reg i Y sub W A J T width safe names trace big
  let := p.fin
  let L := fun b => J b∪T b
  let Q := reached p i Y W
  let rich := {x | x ∈ Q /\ n < mat L (W∩p.slice i x)}
  have sr : rich⊆Y := fun _ h => h.1.1
  by_cases high : n < χ g.G rich
  · obtain ⟨pools⟩ := top g hg r p w reg rich (sr.trans sub) i W L high (fun _ h => h.2)
    obtain ⟨can⟩ := canopyLarge width safe names pools
    exact ⟨can.enlarge sr⟩
  let poor := {x | x ∈ Q /\ mat L (W∩p.slice i x) <= n /\ M < (W∩p.slice i x).ncard}
  have sp : poor⊆Y := fun _ h => h.1.1
  have high' : l < χ g.G poor := by
    by_contra! low
    apply big.not_ge
    refine le_trans (chi_mono _ ?_) ((chi_union _ _ _).trans (Nat.add_le_add
      ((chi_union _ _ _).trans (Nat.add_le_add (not_lt.mp high)
        (lowDegree norm hg sub i W M))) low))
    intro x hx
    rcases lt_or_ge n (mat L (W∩p.slice i x)) with lt|le
    · exact Or.inl (Or.inl ⟨hx,lt⟩)
    rcases lt_or_ge M (W∩p.slice i x).ncard with gt|lo
    · exact Or.inr ⟨hx,le,gt⟩
    exact Or.inl (Or.inr ⟨hx,lo⟩)
  let kits := fun x : poor =>
    Classical.choice (bouquet J T (W∩p.slice i x.val) (fun b _ => width b)
      (fun b h => safe b h.1) (fun b h => names b h.1) x.property.2.1 x.property.2.2)
  have tr (z) : χ (g.sub poor).G {x : poor | z ∈ (kits x).H} <= a := by
    obtain ⟨f,hf,pf⟩ := (chi_le _ _ _).mp (trace z)
    have inc (x : poor) (hx : z ∈ (kits x).H) :
        x.val ∈ reached p i Y {b | b ∈ W /\ z ∈ J b∪T b} := by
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
theorem erasure (norm : Normal G k F β) (hd : 2 <= d)
    (ver : Vertex F h) (cov : Cover F h) (σ u : ℕ) :
    ∃ N, ∀ g,F g -> ∀ r (p : Blocks g r) (w : ℕ -> ℕ),p.Regular σ w →
      ∀ (i : Fin r) (Y : Set g.V),Y⊆p.X -> ∀ R : Set p.B,
      ∀ {A : Type} (J T : p.B -> Finset A),
        (∀ x ∈ R,(J x∪T x).card <= u) -> (∀ x ∈ R,Disjoint (J x) (T x)) →
        N < χ g.G (reached p i Y R) -> Nonempty (Canopy p Y R i J T d h) := by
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
  have add (S V) : μ (S∪V) <= μ S + μ V := by
    refine le_trans (chi_mono _ ?_) (chi_union _ _ _)
    rintro y ⟨hy,b,hb,he⟩
    exact hb.imp (fun h => ⟨hy,b,h,he⟩) (fun h => ⟨hy,b,h,he⟩)
  obtain ⟨W,sw,D,a,gt,_,ok,cost⟩ := applyPeel J T R μ zero mono add width safe big
  let : DecidableEq (A ⊕ p.B) := Classical.typeDecidableEq _
  let left := fun x => (if x ∈ W then
    insert (.inr x) (((J x) \ D).map Function.Embedding.inl) else ∅ : Finset (A ⊕ p.B))
  let right := fun x => (if x ∈ W then
    ((T x \ D).map Function.Embedding.inl) else ∅ : Finset (A ⊕ p.B))
  have memL (x) (hx : x ∈ W) (a) : Sum.inl a ∈ left x ↔ a ∈ J x /\ a ∉ D := by
    simp [left,hx]
  have memR (x) (hx : x ∈ W) (a) : Sum.inl a ∈ right x ↔ a ∈ T x /\ a ∉ D := by
    simp [right,hx]
  have names (x) (hx : x ∈ W) (b) : Sum.inr b ∈ left x∪right x ↔ b = x := by
    simp [left,right,hx]
  have narrow (x) : (left x∪right x).card <= u+1 := by
    by_cases hx : x ∈ W
    · have inc : left x∪right x⊆insert (Sum.inr x) ((J x∪T x).map Function.Embedding.inl) := by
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
  have tr (z : A ⊕ p.B) : μ {b | b ∈ W /\ z ∈ left b∪right b} <= a + β 1 := by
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
theorem claim14 {Z : Type} {G : SimpleGraph Z} {β : ℕ -> ℕ} {k : ℕ} {F : Graph -> Prop}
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
end M18
section M19
namespace GS.Overlap
open Records Positions
open scoped Classical
noncomputable section
variable {g : Graph} {r h n K B E σ k d : ℕ} {p : Blocks g r} {X : Set g.V}
  {A : Type} {w : ℕ -> ℕ} {F : Graph -> Prop}
def heavy (q : Proxy p) (C : Finset g.V) (i : Fin r) (S : Set p.B) (t : ℕ) :=
  {x | x ∈ C /\ t < q.ν (S∩p.slice i x)}
theorem heavyMono (q : Proxy p) (C : Finset g.V) (i : Fin r)
    {S T : Set p.B} (sub : S⊆T) {t u : ℕ} (le : t <= u) :
    heavy q C i S u⊆heavy q C i T t := fun _ hx =>
  ⟨hx.1,lt_of_le_of_lt le (lt_of_lt_of_le hx.2
    (q.mono (Set.inter_subset_inter sub (Set.Subset.refl _))))⟩
variable (q : Proxy p) (C : Finset g.V) (J : g.V -> Finset A) (i : Fin r)
theorem existsSmall (S : Set p.B) : ∃ t,mat J (heavy q C i S t) <= t := by
  refine ⟨q.ν S,(matCard _ _).trans ?_⟩
  have he : heavy q C i S (q.ν S) = ∅ := Set.eq_empty_of_forall_notMem fun _ h =>
    h.2.not_ge (q.mono Set.inter_subset_left)
  simp [he]
def score (S : Set p.B) := Nat.find (existsSmall q C J i S)
theorem score_le (S : Set p.B) (t : ℕ) :
    score q C J i S <= t ↔ mat J (heavy q C i S t) <= t := by
  refine ⟨fun h => ?_,Nat.find_min' (existsSmall q C J i S)⟩
  exact (matMono J (heavyMono q C i (Set.Subset.refl _) h)).trans
    ((Nat.find_spec (existsSmall q C J i S)).trans h)
theorem score_dom (S : Set p.B) : score q C J i S <= q.ν S := by
  rw [score_le]
  have he : heavy q C i S (q.ν S) = ∅ := Set.eq_empty_of_forall_notMem fun _ h =>
    h.2.not_ge (q.mono Set.inter_subset_left)
  exact (matCard _ _).trans (by simp [he])
def next (q : Proxy p) (C : Finset g.V) (J : g.V -> Finset A) (i : Fin r) : Proxy p where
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
    have := q.add (S∩p.slice i x) (T∩p.slice i x)
    exact or_iff_not_imp_left.mpr fun hh => ⟨hx,by
      have low := le_of_not_gt fun h => hh ⟨hx,h⟩
      omega⟩
theorem options (S : Set p.B) (t : ℕ) : t < (next q C J i).ν S ↔
    ∃ D : Finset g.V,t < D.card /\ Separated J D ∧
      ∀ x ∈ D,x ∈ C /\ t < q.ν (S∩p.slice i x) := by
  change t < score q C J i S ↔ _
  rw [← not_le,score_le,not_le]
  constructor
  · intro gt
    obtain ⟨D,hd,e⟩ := matWitness J (heavy q C i S t)
    exact ⟨D,e.symm ▸ gt,hd.2,fun _ hx => hd.1 hx⟩
  · rintro ⟨D,gt,sep,sub⟩
    exact gt.trans_le (matBound J ⟨fun _ hx => sub _ hx,sep⟩)
def Witness (q : Proxy p) (w : ℕ -> ℕ) :=
  ∀ t S,t < q.ν S -> ∃ Z⊆S,Set.ncard Z <= w t /\ t < q.ν Z
theorem supportWitness (hw : Witness q w) :
    Witness (next q C J i) (fun t => (t+1)*w t) := by
  intro t S gt
  obtain ⟨D,size,sep,h⟩ := (options q C J i S t).mp gt
  obtain ⟨Y,sub,num⟩ := Finset.exists_subset_card_eq (s := D) (show t+1 <= D.card from size)
  have one (x) (hx : x ∈ Y) := hw t _ (h x (sub hx)).2
  choose! Z contained bound big using one
  let U := {b | ∃ x ∈ Y,b ∈ Z x}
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
inductive Chain (p : Blocks g r) (h n K B E t : ℕ) : ℕ -> Proxy p -> Set g.V -> Prop
| start (X : Set g.V) (sub : X⊆p.X) : Chain p h n K B E t 0 (base p) X
| step {l : ℕ} {q : Proxy p} {X : Set g.V} (prev : Chain p h n K B E t l q X) {U : Set g.V} (sub : U⊆X)
    (rec : Record p h n K B E U) (i : Fin r)
    (big : ∀ x ∈ U,t < q.ν (p.slice i x)) :
    Chain p h n K B E t (l+1) (next q rec.C rec.R i) rec.Y
def Stops (s : FailedC F d h r σ k w) (n K B E : ℕ) :=
  ∃ l t, ∀ j q X,Chain (s.p j) h n K B E t l q X →
    ∀ Y⊆X,(∀ x ∈ Y,t < q.ν ((s.p j).support x)) -> χ (s.g j).G Y <= t
def ControlledOverlap (q : Proxy p) (X : Set g.V) (h n K B E c : ℕ) :=
  ∀ U⊆X, ∀ rec : Record p h n K B E U,
    ∃ Y⊆rec.Y, χ g.G (rec.Y \ Y) <= c ∧
      ∃ H : g.V -> Finset rec.A,(∀ y,(H y).card <= c*B) ∧
        ∀ z ∈ rec.C, ∀ y ∈ Y,Disjoint (rec.R z) (H y) →
          q.ν (p.support z∩p.support y) <= c
end
end GS.Overlap
end M19
section M20
namespace GS.Overlap
open Records Positions
open scoped Classical
noncomputable section
variable {g : Graph} {r h n K B E σ k d t c : ℕ} {p : Blocks g r} {X : Set g.V}
  {w : ℕ -> ℕ} {F : Graph -> Prop}
theorem hitting (q : Proxy p) (u : Record p h n K B E X) (y : g.V) (t : ℕ)
    (low : ∀ i,(next q u.C u.R i).ν (p.support y) <= t) :
    ∃ H : Finset u.A,H.card <= r*t*B ∧
      ∀ z ∈ u.C,Disjoint (u.R z) H -> q.ν (p.support z∩p.support y) <= r*t := by
  let E := fun i => heavy q u.C i (p.support y) t
  have num (i) : mat u.R (E i) <= t := (score_le _ _ _ _ _ t).mp (low i)
  choose D hd eq using fun i => matWitness u.R (E i)
  let M := Finset.univ.biUnion D
  have bd : M.card <= r*t := by
    refine Finset.card_biUnion_le.trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (D i).card) t
      (fun i _ => (eq i).le.trans (num i))
  refine ⟨M.biUnion u.R,(RoundData.sizeUnion _ _ _ u.lengths.1).trans
    (Nat.mul_le_mul_right _ bd),?_⟩
  intro z hz dis
  have avoid (i) : q.ν (p.support y∩p.slice i z) <= t := by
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
      · have sub (x) (hx : x ∈ D i) : u.R x⊆M.biUnion u.R :=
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
  let U := fun S : Finset (Fin r) => {v | v ∈ p.support y /\ ∃ i ∈ S,v ∈ p.slice i z}
  have aux (S) : q.ν (U S) <= S.card*t := by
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
    (big : Fintype.card (Fin r -> Bool)*b < χ g.G X) :
    ∃ Y⊆X,b < χ g.G Y /\ ∀ i,(∀ x ∈ Y,a < q.ν (p.slice i x)) ∨
      (∀ x ∈ Y,q.ν (p.slice i x) <= a) := by
  let test := fun x (i : Fin r) => decide (a < q.ν (p.slice i x))
  let Z := fun f => {x | x ∈ X /\ test x = f}
  by_cases small : ∀ f, χ g.G (Z f) <= b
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
    {H : ∀ i,Set (s.g i).V -> Prop}
def Long (s : FailedC F d h r σ k w) (L : Finset (Fin r)) (t : ℕ)
    (H : ∀ i,Set (s.g i).V -> Prop) (n K B E l : ℕ) :=
  ∀ a, ∃ j W X Y q,Chain (s.p j) h n K B E a l q X /\ Y⊆X /\ Y⊆(s.p j).X ∧
    TwoLists (s.p j) W Y (lost (s.p j) L) t /\ (∀ Z⊆Y,H j Z) ∧
    (∀ y ∈ Y,a < q.ν ((s.p j).support y)) /\ a < (s.p j).κ W Y
theorem weaken {l a b} {q : Proxy p} (ch : Chain p h n K B E a l q X) (le : b <= a) :
    Chain p h n K B E b l q X := by
  induction ch with
  | start Y sub => exact .start Y sub
  | step prev sub u i big ih => exact .step ih sub u i (fun _ hx => le.trans_lt (big _ hx))
theorem longest (rich : ∀ j, ∃ i W U,U⊆(s.p i).X ∧
    TwoLists (s.p i) W U (lost (s.p i) L) t /\ j < (s.p i).κ W U /\ ∀ Z⊆U,H i Z)
    (stop : Stops s n K B E) :
    ∃ l,Long s L t H n K B E l /\ ¬ Long s L t H n K B E (l+1) := by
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
  have all : ∀ b,Long s L t H n K B E b := Nat.rec zero no
  obtain ⟨i,W,X,Y,q,ch,sy,_,_,_,large,big⟩ := all l a
  obtain ⟨Z,sz,gt,_⟩ := ((s.p i).kappa_large _ _ _).mp big
  exact gt.not_ge ((chi_mono _ sz).trans (hl i q X ch Y sy large))
theorem claim16 (rich : ∀ j, ∃ i W U,U⊆(s.p i).X ∧
    TwoLists (s.p i) W U (lost (s.p i) L) t /\ j < (s.p i).κ W U /\ ∀ Z⊆U,H i Z)
    (stop : Stops s n K B E) :
    ∃ c, ∀ b, ∃ i W U q,U⊆(s.p i).X /\ TwoLists (s.p i) W U (lost (s.p i) L) t ∧
      (∀ Z⊆U,H i Z) /\ ControlledOverlap q U h n K B E c ∧
      (∀ x ∈ U,k+n*c < q.ν ((s.p i).support x)) /\ b < (s.p i).κ W U := by
  obtain ⟨l,long,no⟩ := longest rich stop
  unfold Long at no
  push Not at no
  obtain ⟨a,ha⟩ := no
  refine ⟨r*a,?_⟩
  intro b
  let M := a + b + k+n*(r*a) + Fintype.card (Fin r -> Bool)*b
  obtain ⟨i,W,X,Y,q,ch,xy,sub,ls,dom,large,big⟩ := long M
  obtain ⟨Z,zy,zbig,cost⟩ := ((s.p i).kappa_large _ _ _).mp big
  obtain ⟨U,uz,ub,flat⟩ := stableRows q Z a b (lt_of_le_of_lt (by dsimp [M]; omega) zbig)
  have uy := uz.trans zy
  have keep (V) (sv : V⊆U) := Positions.restrictLists ls (Set.Subset.refl _) (sv.trans uy)
  have mass (x) (hx : x ∈ U) := cost x (uz hx)
  refine ⟨i,W,U,q,uy.trans sub,keep U (Set.Subset.refl _),fun V sv => dom _ (sv.trans uy),?_,
    fun x hx => lt_of_le_of_lt (by dsimp [M]; omega) (large x (uy hx)),
    ((s.p i).kappa_large _ _ _).mpr ⟨U,Set.Subset.refl _,ub,
      fun x hx => lt_of_le_of_lt (by dsimp [M]; omega) (mass x hx)⟩⟩
  intro V vu recd
  have sy := recd.rows.trans (recd.sub.trans vu)
  let R := fun j => next q recd.C recd.R j
  let bad := fun j => {y | y ∈ recd.Y /\ a < (R j).ν ((s.p i).support y)}
  have low (j) : χ (s.g i).G (bad j) <= a := by
    rcases flat j with hi|lo
    · have hq : Chain (s.p i) h n K B E a (l+1) (R j) recd.Y :=
        .step (weaken ch (by dsimp [M]; omega)) (vu.trans (uy.trans xy)) recd j
          (fun x hx => hi _ (vu hx))
      have u : bad j⊆U := fun _ hy => sy hy.1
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
  let Y' := {y | y ∈ recd.Y /\ ∀ j,(R j).ν ((s.p i).support y) <= a}
  refine ⟨Y',fun _ hy => hy.1,?_,?_⟩
  · have bound := chi_cover (s.g i).G Finset.univ bad a (fun j _ => low j)
    rw [Finset.card_univ,Fintype.card_fin] at bound
    refine (chi_mono _ ?_).trans bound
    rintro y ⟨hy,hn⟩
    have ex : ¬ ∀ j,(R j).ν ((s.p i).support y) <= a := fun he => hn ⟨hy,he⟩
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
end M20
section M21
namespace GS.Overlap
open Records SimpleGraph
open scoped Classical
noncomputable section
variable {g : Graph} {r h n K B E σ k d u m c a z t l Q : ℕ} {p : Blocks g r}
    {U X : Set g.V} {W : Set p.B} {i : Fin r} {w : ℕ -> ℕ} {F : Graph -> Prop}
    {I : Type} [Fintype I] {S : I -> Set p.B} {T : Finset g.V} {Z : Finset p.B}
structure Selected (p : Blocks g r) (h n K B u : ℕ) (i : Fin r)
    (T : Finset g.V) (Z : Finset p.B) (S : I -> Set p.B) where
  row : Fin u -> I -> g.V
  block : I -> p.B
  blocks : ∀ j,block j ∈ S j
  adj : ∀ k j,g.G.Adj (row k j) (p.pos (block j,i))
  inj : ∀ k j l v,row k j = row l v -> k = l /\ j = v
  avoid : ∀ k j,row k j ∉ T
  inside : ∀ k j,row k j ∈ p.X
  anti : 2 <= h -> ∀ k j l v, ¬ g.G.Adj (row k j) (row l v)
  antitop : 2 <= h -> ∀ k j y,y ∈ T -> ¬ g.G.Adj (row k j) y
  miss : ∀ k j b,b ∈ Z -> b ∉ p.support (row k j)
  priv : ∀ k j (A : Finset g.V), ↑A⊆(↑T : Set g.V)∪Set.range (Function.uncurry row) →
    A.card <= n -> K < p.ρ (p.kept (↑A) (row k j))
  few : ∀ v k,(Finset.univ.filter fun j => block v ∈ p.support (row k j)).card <= B
def reserveCost (c a b : ℕ) := c*(2^(a+c)*b)
def badCost (c a z n B : ℕ) := a + z*B + c*B + 2^(a+c)*n
def budget (c B n b : ℕ) : ℕ -> ℕ -> ℕ -> ℕ
  | 0,_,_ => 0
  | u+1,a,z => max (c * badCost c a z n B)
    (budget c B n b u (a+c) (z + reserveCost c a b))
def Supply (p : Blocks g r) (h n K B u : ℕ) (w : ℕ -> ℕ)
    (q : Proxy p) (X : Set g.V) (W : Set p.B) (i : Fin r) : Prop :=
  ∀ {I : Type} [Fintype I] (c a z Q : ℕ),Fintype.card I <= c →
    budget c B n (w K) u a z <= Q →
    ∀ (T : Finset g.V) (Z : Finset p.B),T.card <= a -> Z.card <= z -> ↑T⊆X -> ↑Z⊆W →
    ∀ S : I -> Set p.B,(∀ j,S j⊆W) -> (∀ j,Q < q.ν (S j)) →
      Nonempty (Selected p h n K B u i T Z S)
section Pick
theorem countMeet {α β : Type} (D : Finset α) (J : α -> Finset β)
    (sep : Separated J D) (A : Finset β) :
    (D.filter fun x => ¬ Disjoint (J x) A).card <= A.card := by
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
    exact (show R.card <= A.card by simp [empty])
def testsFor (n : ℕ) (D : Finset g.V) :=
  D.powerset.filter (fun A => A.card <= n)
theorem testCount (D : Finset g.V) (bound : D.card <= a+c) :
    (testsFor n D).card <= 2^(a+c) := by
  apply (Finset.card_filter_le _ _).trans
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) bound
variable (R : Record p h n K B E U)
theorem sampleRows (D : I -> Finset g.V)
    (sep : ∀ j,Separated R.R (D j)) (sub : ∀ j,D j⊆R.C)
    (top : ↑T⊆R.domain) (ready : ∀ b ∈ Z,b ∉ R.exceptional)
    (ci : Fintype.card I <= c) (ta : T.card <= a) (zz : Z.card <= z)
    (big : ∀ j,c * badCost c a z n B < (D j).card) :
    ∃ f : I -> g.V,(∀ j,f j ∈ D j) /\ Function.Injective f ∧
      (∀ j,f j ∉ T) /\ (∀ j b,b ∈ Z -> b ∉ p.support (f j)) ∧
      (∀ j v,j ≠ v -> Disjoint (R.R (f j)) (R.R (f v))) ∧
      ∀ j (A : Finset g.V),A⊆T∪(Finset.univ.erase j).image f -> A.card <= n →
        K < p.ρ (p.support (f j) \ seen p A) := by
  let X := ∀ j, ↥(D j)
  let val := fun (f : X) j => (f j).val
  let others := fun (j : I) f => (Finset.univ.erase j).image (val f)
  let hit := fun j L => (D j).filter fun y => ¬ Disjoint (R.R y) L
  let test := fun A => R.C.filter fun y => p.ρ (p.support y \ seen p A) <= K
  let excl := fun j (f : X) =>
    ((T∪Z.biUnion (fun b => hit j (R.I b))) ∪
      (others j f).biUnion (fun y => hit j (R.R y))) ∪
      (testsFor n (T∪others j f)).biUnion test
  let bad := fun j f => Finset.univ.filter fun y : D j => y.val ∈ excl j f
  have stable (j) (f : X) (v : D j) : bad j (Function.update f j v) = bad j f := by
    have eq : others j (Function.update f j v) = others j f := by
      apply Finset.image_congr
      intro l hl
      simp only [val,Function.update_of_ne (Finset.mem_erase.mp hl).1]
    simp only [bad,excl,eq]
  have few (j) (f : X) : (bad j f).card <= badCost c a z n B := by
    have oc : (others j f).card <= c :=
      Finset.card_image_le.trans ((Finset.card_le_univ _).trans ci)
    have tc : (T∪others j f).card <= a+c :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add ta oc)
    have low (A) (hA : A ∈ testsFor n (T∪others j f)) : (test A).card <= n := by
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
    X⊆(s.p j).X -> Witness q (fun u => (u+1)^(r*m)*w u) →
    Supply (s.p j) h n K B m w q X W i →
    t < χ (s.g j).G X -> (∀ x ∈ X,t < q.ν (W∩(s.p j).slice i x)) -> False
theorem reserve {b : ℕ} (reg : p.Regular σ w) (f : I -> g.V)
    (ci : Fintype.card I <= c) (ta : T.card <= a)
    (loss : ∀ j,p.ρ (p.support (f j) \ W) <= b)
    (test : ∀ j (A : Finset g.V),A⊆T∪(Finset.univ.erase j).image f -> A.card <= n →
        K+b < p.ρ (p.support (f j) \ seen p A)) :
    ∃ H : Finset p.B, ↑H⊆W /\ H.card <= reserveCost c a (w K) ∧
      ∀ j (A : Finset g.V),A⊆T∪(Finset.univ.erase j).image f -> A.card <= n →
        K < p.ρ (↑H∩(p.support (f j) \ seen p A)) := by
  let := p.fin
  let D := fun j => T∪(Finset.univ.erase j).image f
  let L := fun j => testsFor n (D j)
  have ll (j) : (L j).card <= 2^(a+c) := testCount _
    ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ta (Finset.card_image_le.trans ((Finset.card_le_univ _).trans ci))))
  have one (j) (A : Finset g.V) (ha : A ∈ L j) :
      ∃ V : Finset p.B, ↑V⊆W∩(p.support (f j) \ seen p A) /\ V.card <= w K /\ K < p.ρ ↑V := by
    obtain ⟨sub,le⟩ := Finset.mem_filter.mp ha
    have gt := test j A (Finset.mem_powerset.mp sub) le
    have high : K < p.ρ (W∩(p.support (f j) \ seen p A)) := by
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
theorem fewLists {A : Type} (J : I -> Finset A) (D : Finset A)
    (dis : ∀ j v,j ≠ v -> Disjoint (J j) (J v)) {P : I -> Prop}
    (hit : ∀ j,P j -> ¬ Disjoint D (J j)) :
    (Finset.univ.filter P).card <= D.card :=
  (Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j,
    show ¬ Disjoint (J j) D from fun e => hit j (Finset.mem_filter.mp hj).2 e.symm⟩)).trans
    (countMeet Finset.univ J (fun j _ v _ => dis j v) D)
theorem prepend {f : I -> g.V} {H : Finset p.B}
    (tail : Selected p h n K B u i (T∪Finset.univ.image f) (Z∪H)
      (fun j => S j∩p.slice i (f j)))
    (inj : Function.Injective f)
    (sub : ∀ j,f j ∈ p.X) (avoid : ∀ j,f j ∉ T)
    (ind : 2 <= h -> ∀ j v, ¬ g.G.Adj (f j) (f v))
    (anti : 2 <= h -> ∀ j y,y ∈ T -> ¬ g.G.Adj (f j) y)
    (miss : ∀ j b,b ∈ Z -> b ∉ p.support (f j))
    (priv : ∀ j (A : Finset g.V),A⊆T∪(Finset.univ.erase j).image f -> A.card <= n →
        K < p.ρ (↑H∩(p.support (f j) \ seen p A)))
    (few : ∀ v,(Finset.univ.filter fun j => tail.block v ∈ p.support (f j)).card <= B) :
    Nonempty (Selected p h n K B (u+1) i T Z S) := by
  let r : Fin (u+1) -> I -> g.V := Fin.cons f tail.row
  have zero (j) : r 0 j = f j := rfl
  have succ (k : Fin u) (j) : r k.succ j = tail.row k j := rfl
  have ft (j) : f j ∈ T∪Finset.univ.image f :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ _))
  have up (A : Finset g.V) (sub : ↑A⊆(↑T : Set g.V)∪Set.range (Function.uncurry r)) :
      ↑A⊆(↑(T∪Finset.univ.image f) : Set g.V)∪Set.range (Function.uncurry tail.row) := by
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
      let M := T∪(Finset.univ.erase j).image f
      refine (priv j (A∩M) Finset.inter_subset_right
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
    {X' : Set g.V} {W' : Set p.B} (xs : X'⊆X) (ws : W'⊆W)
    (dom : ∀ S,q'.ν S <= q.ν S) : Supply p h n K B u w q' X' W' i := by
  intro I _ c a z Q ci budget T Z ta zz sub inside S mem high
  exact old c a z Q ci budget T Z ta zz (sub.trans xs) (inside.trans ws)
    S (fun j => (mem j).trans ws) (fun j => (high j).trans_le (dom _))
theorem Supply.step {b : ℕ} (old : Supply p h n K B u w q X W i)
    (reg : p.Regular σ w) (sub : X⊆p.X) (loss : ∀ x ∈ X,p.ρ (p.support x \ W) <= b)
    (R : Record p h n (K+b) B E U) (us : U⊆X) :
    Supply p h n K B (u+1) w (next q R.C R.R i) R.Y (W \ R.exceptional) i := by
  intro I _ c a z Q ci budget T Z ta zz top inside S mem high
  rw [Overlap.budget,max_le_iff] at budget
  have one (j) := (options q R.C R.R i _ Q).mp (high j)
  choose D big sep good using one
  have top' : ↑T⊆R.domain := top.trans R.rows
  have subC (j) : D j⊆R.C := fun _ hx => (good j _ hx).1
  obtain ⟨f,hf,inj,av,miss,dis,test⟩ := sampleRows R D sep subC top'
    (fun b hb => (inside hb).2) ci ta zz (fun j => lt_of_le_of_lt budget.1 (big j))
  have fc (j) : f j ∈ R.C := subC j (hf j)
  have fx (j) : f j ∈ X := us (R.sub (R.adm.sub (fc j)))
  obtain ⟨H,hw,card,priv⟩ := reserve reg f ci ta (fun j => loss _ (fx j)) test
  have ts : ↑(T∪Finset.univ.image f)⊆X := by
    intro x hx
    rcases Finset.mem_union.mp hx with ht|ht
    · exact us (R.sub (top' ht))
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    exact fx j
  have zs : ↑(Z∪H)⊆W := by
    intro b hb
    exact (Finset.mem_union.mp hb).elim (fun a => (inside a).1) (fun a => hw a)
  obtain ⟨tail⟩ := old c (a+c) (z + reserveCost c a (w K)) Q ci budget.2
    (T∪Finset.univ.image f) (Z∪H)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add ta
      (Finset.card_image_le.trans (by simpa using ci))))
    ((Finset.card_union_le _ _).trans (Nat.add_le_add zz card)) ts zs
    (fun j => S j∩p.slice i (f j)) (fun j _ h => (mem j h.1).1)
    (fun j => (good j _ (hf j)).2)
  refine prepend tail inj (fun j => sub (fx j)) av
    (fun hh j v => R.adm.ind hh _ (fc j) _ (fc v))
    (fun hh j y hy e => R.anti hh _ (top hy) _ (fc j) e.symm) miss priv ?_
  intro v
  have outside := (mem v (tail.blocks v).1).2
  exact (fewLists (fun j => R.R (f j)) (R.I (tail.block v)) dis
    (fun j h => R.meet _ (fc j) _ h outside)).trans (R.lengths.2 _)
def Ended (p : Blocks g r) (h n K B m t : ℕ) (w : ℕ -> ℕ) :=
  ∀ (q : Proxy p) (X : Set g.V) (W : Set p.B) (i : Fin r),
    X⊆p.X -> Witness q (fun u => (u+1)^(r*m)*w u) →
    Supply p h n K B m w q X W i →
    t < χ g.G X -> (∀ x ∈ X,t < q.ν (W∩p.slice i x)) -> False
theorem countChain (reg : p.Regular σ w) (stop : Ended p h n K B m t w)
    (ch : Chain p h n (K+r*m*E) B E (t+r*m*E) l q X)
    (len : l <= r*m+1) (large : t+r*m*E < χ g.G X) :
    X⊆p.X /\ Witness q (fun u => (u+1)^l*w u) ∧
    ∃ (W : Set p.B) (N : Fin r -> ℕ),(∑ i,N i) = l ∧
      (∀ x ∈ X,p.ρ (p.support x \ W) <= l*E) ∧
      ∀ i,N i <= m /\ Supply p h n K B (N i) w q X W i := by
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
    have ll : l <= r*m := by omega
    obtain ⟨sub,hw,W,N,sum,loss,all⟩ := ih (by omega) (lu.trans_le (chi_mono _ us))
    have low (x) (hx : x ∈ X) : p.ρ (p.support x \ W) <= r*m*E :=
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
  have le : ∑ i,N i <= r*m := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (all i).1))
  omega
theorem lowTerm {s : FailedC F (d+1) 1 r σ K w}
    (clique : ∀ i,(s.g i).G.cliqueNum <= k) (n B : ℕ)
    (enough : (k+d).choose k <= n) : Termination s n B ((k+d).choose k) := by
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
  have one (v : Fin (d+1)) : ∃ l,f l = (e.symm v).val := by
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
    have st : (↑S : Set (s.g j).V)⊆↑(∅ : Finset (s.g j).V) ∪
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
    (clique : ∀ i,(s.g i).G.cliqueNum <= k) (n B : ℕ)
    (enough : (k+d).choose k <= n) : Stops s n K B 0 := by
  simpa only [Nat.mul_zero,Nat.add_zero] using stops (lowTerm clique n B (s := s) enough) 0
end
end GS.Overlap
end M21
section M22
namespace GS.Overlap
open Records SimpleGraph
open scoped Classical
noncomputable section
variable {g : Graph} {r d h n K B : ℕ} {p : Blocks g r}
    {i : Fin r} {T : Finset g.V} {Z : Finset p.B}
theorem prune {J : Type} [Fintype J] {m : ℕ} {S : J × Fin m -> Set p.B}
    (a : Selected p (h+2) n K B d i T Z S)
    (room : Fintype.card J * (Fintype.card J * (d*B)) < m) :
    ∃ f : J -> Fin m, ∀ j k,j ≠ k -> ∀ x,a.block (j,f j) ∉ p.support (a.row x (k,f k)) := by
  let victims := fun (k : J) (v : J × Fin m) (x : Fin d) =>
    Finset.univ.filter fun t => a.block v ∈ p.support (a.row x (k,t))
  let targets := fun k v => Finset.univ.biUnion (victims k v)
  let bad := fun (k : J) (f : J -> Fin m) =>
    (Finset.univ.erase k).biUnion (fun j => targets k (j,f j))
  have cost (k v x) : (victims k v x).card <= B := by
    refine (Finset.card_le_card_of_injOn (fun t => (k,t)) ?_ ?_).trans (a.few v x)
    · exact fun _ ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ht).2⟩
    · exact fun _ _ _ _ e => (Prod.mk.inj e).2
  have total (k v) : (targets k v).card <= d*B := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_biUnion_le_card_mul Finset.univ (victims k v) B (fun x _ => cost k v x)
  have stable (k : J) (f : J -> Fin m) (v : Fin m) : bad k (Function.update f k v) = bad k f := by
    unfold bad
    apply Finset.biUnion_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have few (k f) : (bad k f).card <= Fintype.card J * (d*B) :=
    (Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => total _ _)).trans
      (Nat.mul_le_mul_right _ (Finset.card_le_univ _))
  obtain ⟨f,hf⟩ := sample (fun _ : J => Fin m) bad stable few (fun _ => by simpa using room)
  refine ⟨f,?_⟩
  intro j k ne x e
  exact hf k (Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,
    Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩⟩)
end
end GS.Overlap
end M22
section M23
namespace GS.Overlap
open SimpleGraph Records Layer
open scoped Classical
noncomputable section
variable {g : Graph} {r h d n K σ B Q : ℕ} {p : Blocks g r} {w : ℕ -> ℕ}
   {X : Set g.V} {W : Set p.B} {F : Graph -> Prop} {q : Proxy p} {i : Fin r}
def zoom (p : Blocks g r) (q : Proxy p) (X : Set g.V) (sub : X⊆p.X)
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
theorem zoom_reg (reg : p.Regular σ w) (sub : X⊆p.X) {v : ℕ -> ℕ} (wit : Witness q v)
    (W : Set p.B) (i : Fin r) : (zoom p q X sub W i).Regular σ v := by
  let := p.fin
  have orig := p.posRegular reg X sub i W (fun _ => (∅ : Finset Unit))
  refine ⟨orig.1,orig.2.1,?_⟩
  intro t U gt
  obtain ⟨Z,sz,small,big⟩ := wit t (Subtype.val '' U) gt
  let A : Set W := Subtype.val ⁻¹' Z
  have incl : A⊆U := by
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
theorem zoom_mass (sub : X⊆p.X) (y : g.V) :
    q.ν (W∩p.slice i y) ≤
      (zoom p q X sub W i).ρ ((zoom p q X sub W i).support y) := by
  apply q.mono
  exact fun b hb => ⟨⟨b,hb.1⟩,⟨0,hb.2⟩,rfl⟩
structure Canopy (p : Blocks g r) (q : Proxy p) (X : Set g.V) (W : Set p.B) (i : Fin r)
    (d h Q : ℕ) where
  f : Full d h ↪g g.G
  T : Finset g.V
  Z : Finset p.B
  sites : EndPt d h -> Set p.B
  rows : ↑T⊆X
  used : ↑Z⊆W
  numT : T.card <= Nat.card (Addr d h)
  numZ : Z.card <= Nat.card (Addr d h)
  shape : ∀ x,f x ∈ T \/ ∃ b ∈ Z,f x = p.pos (b,i)
  ins : ∀ u,sites u⊆W
  mass : ∀ u,Q < q.ν (sites u)
  fresh : ∀ u, ∀ b ∈ sites u,b ∉ Z
  adj : ∀ u, ∀ b ∈ sites u, ∀ x,g.G.Adj (f x) (p.pos (b,i)) ↔ x = u.val
theorem canopy (sub : X⊆p.X)
    (res : (zoom p q X sub W i).Result d h (Q + Nat.card (Addr d h))) :
    Nonempty (Canopy p q X W i d h Q) := by
  let := p.fin
  let := Fintype.ofFinite p.B
  let := Fintype.ofFinite (Addr d h)
  obtain ⟨_,f,shape,leaf⟩ := res
  let T := (Finset.univ.image f).filter (· ∈ X)
  let Z := Finset.univ.filter (fun b : p.B => b ∈ W /\ p.pos (b,i) ∈ Set.range f)
  have sz : Z.card <= Nat.card (Addr d h) := by
    rw [Nat.card_eq_fintype_card,← Finset.card_univ]
    refine le_trans ?_ (Finset.card_image_le (f := f))
    apply Finset.card_le_card_of_injOn (fun b => p.pos (b,i))
    · intro b hb
      obtain ⟨u,hu⟩ := (Finset.mem_filter.mp hb).2.2
      exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu⟩
    · exact fun _ _ _ _ eq => congrArg Prod.fst (p.pos.injective eq)
  let D := fun u : EndPt d h => (zoom p q X sub W i).kept (Set.range f∩X) (f u.val)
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
    have cov : S u⊆(S u \ ↑Z)∪↑Z := fun _ hx => or_iff_not_imp_right.mpr fun hn => ⟨hx,hn⟩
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
theorem finishHigh (hd : 2 <= d) (hn : Nat.card (Addr d (h+2)) <= n)
    (sub : X⊆p.X) (t : Canopy p q X W i d h Q)
    [Fintype (Site d h)] {m : ℕ}
    (a : Selected p (h+2) n K B d i t.T t.Z
      (fun x : Site d h × Fin m => t.sites x.1.1))
    (u : Site d h -> Fin m)
    (avoid : ∀ j k,j ≠ k -> ∀ x,a.block (j,u j) ∉ p.support (a.row x (k,u k))) :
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
  have shape (x) : f' x ∈ t.T \/ f' x ∈ Set.range (Function.uncurry a.row) ∨
      ∃ b,f' x = p.pos (b,i) := by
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
    let U := Set.range f'∩p.X
    let A := (Set.toFinite U).toFinset
    have subA : ↑A⊆(↑t.T : Set g.V)∪Set.range (Function.uncurry a.row) := by
      rw [show (↑A : Set g.V) = U by simp [A]]
      rintro v ⟨⟨x,rfl⟩,hv⟩
      rcases shape x with h|h|⟨u,e⟩
      · exact .inl h
      · exact .inr h
      · exact (p.outside _ (e ▸ hv)).elim
    have size : A.card <= n := by
      rw [← Set.ncard_eq_toFinset_card]
      exact (Set.ncard_le_ncard (Set.inter_subset_left (s := Set.range f') (t := p.X))).trans
        ((Set.ncard_range_of_injective f'.injective).le.trans hn)
    refine ⟨a.inside _ _,?_⟩
    have ok := a.priv z.2 (back z.1,u (back z.1)) A subA size
    simpa only [A,Set.Finite.coe_toFinset] using ok
theorem highTerm {s : FailedC F d (h+2) r σ K w} (hd : 2 <= d) (cover : Cover F h)
    (n B : ℕ) (enough : Nat.card (Addr d (h+2)) <= n) : Termination s n B d := by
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
end M23
section M24
namespace GS.Designation
open SimpleGraph Positions
variable {g : Graph} {r : ℕ}
structure Book (p : Blocks g r) (L : Finset (Fin r)) (h n K c u v m : ℕ)
    (W : Set p.B) (U : Set g.V) where
  q : Proxy p
  big : ∀ x ∈ U,K+n*c < q.ν (p.support x)
  sub : U⊆p.X
  A : Type
  J : p.B -> Finset A
  width : ∀ b,(J b).card <= v
  names : ∀ b,(J b).Nonempty
  traces : ∀ a,p.κ {b | b ∈ W /\ a ∈ J b} U <= v
  label : p.B -> Fin m -> Fin r × Bool
  uses : ∀ b ∈ W, ∀ i,(label b i).1 ∈ L
  value : Fin m -> p.B -> g.V
  rows : ∀ i, ∀ b ∈ W,value i b ∈ p.X
  touch : ∀ i, ∀ b ∈ W,g.G.Adj (value i b) (p.pos (b,(label b i).1))
  mass : ∀ i, ∀ b ∈ W,K+n*c < q.ν (p.support (value i b))
  anti : 2 <= h -> ∀ i j, ∀ b ∈ W, ∀ b' ∈ W, ¬ g.G.Adj (value i b) (value j b')
  avoids : 2 <= h -> ∀ i, ∀ b ∈ W, ∀ y ∈ U, ¬ g.G.Adj (value i b) y
  tag : Fin m -> p.B -> Finset A
  H : Fin m -> g.V -> Finset A
  narrow : ∀ i y,(H i y).card <= u
  tagSub : ∀ i, ∀ b ∈ W,tag i b⊆J b
  record : ∀ i, ∀ b ∈ W, ∀ b' ∈ W,b' ∈ p.support (value i b) -> ¬ Disjoint (tag i b) (J b')
  overlap : ∀ i, ∀ b ∈ W, ∀ y,(y ∈ U \/ ∃ j > i, ∃ b' ∈ W,y = value j b') →
    Disjoint (tag i b) (H i y) -> q.ν (p.support (value i b)∩p.support y) <= c
  same : ∀ i j,i < j -> ∀ b ∈ W,(label b j).2 = true -> Disjoint (tag i b) (H i (value j b))
  second : ∀ i, ∀ b ∈ W,(label b i).2 = false -> ∀ t,t <= n -> ∀ Y : Fin t -> g.V, ∀ j : Fin t,
    Y j = value i b -> (∀ j' < j, ∃ i' < i, ∃ b' ∈ W,Y j' = value i' b') →
    (∀ j' > j,Y j' ∈ U \/ ∃ i' > i, ∃ b' ∈ W,Y j' = value i' b') →
    Nonempty (SecondRecord p Y j K)
def Books {F : Graph -> Prop} {d h σ K : ℕ} {w : ℕ -> ℕ}
    (s : FailedC F d h r σ K w) (L : Finset (Fin r)) (t n c u m : ℕ) :=
  ∃ v, ∀ b, ∃ (i : ℕ) (W : Set (s.p i).B) (U : Set (s.g i).V),
    TwoLists (s.p i) W U (lost (s.p i) L) t /\ b < (s.p i).κ W U ∧
    Nonempty (Book (s.p i) L h n K c u v m W U)
end GS.Designation
end M24
section M25
namespace GS.Records
open SimpleGraph Positions
open scoped Classical
noncomputable section
variable {r h n K B E σ : ℕ} {w : ℕ -> ℕ}
    {g : Graph} {p : Blocks g r} {U : Set g.V}
def culled (R : Record p h n K B E U) (S : Set g.V) :=
  R.C.filter fun z => z ∈ S
theorem mem_culled {R : Record p h n K B E U} {S : Set g.V} {z : g.V} :
    z ∈ culled R S ↔ z ∈ R.C /\ z ∈ S := Finset.mem_filter
def nonpermanent (R : Record p h n K B E U) (z : g.V) :=
  (R.R z).filter fun x => x ∉ Set.range R.permanent
def removed (R : Record p h n K B E U) (D : Finset R.A) :=
  {u | ∃ x ∈ D,x ∈ R.I u}
def remain (R : Record p h n K B E U) (D : Finset R.A) :=
  {y | y ∈ R.Y /\ p.ρ (removed R D∩p.support y) <= B*B}
theorem eraseCost (R : Record p h n K B E U) (sub : U⊆p.X)
    (D : Finset R.A) (size : D.card <= B) :
    χ g.G (R.Y \ remain R D) <= B*B := by
  have le : p.κ (removed R D) R.Y <= B*B :=
    (p.kappa_mono (Set.Subset.refl _) (R.rows.trans (R.sub.trans sub))).trans
      ((kappaSum p (fun x => {u | x ∈ R.I u}) _ D B (fun x _ => R.traces x)).trans
        (Nat.mul_le_mul_right _ size))
  refine (chi_mono _ ?_).trans ((p.kappa_le _ _ _).mp le)
  exact fun _ h => ⟨h.1,lt_of_not_ge fun hn => h.2 ⟨h.1,hn⟩⟩
def eraseRecord (R : Record p h n K B E U) (S : Set g.V) (D : Finset R.A)
    (safe : ∀ x ∈ D,x ∉ Set.range R.permanent) :
    Record p h n K B (E+B*B) U where
  domain := R.domain
  sub := R.sub
  C := culled R S
  adm := by
    have inc : culled R S⊆R.C := Finset.filter_subset _ _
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
  exceptional := R.exceptional∪removed R D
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
    (S : Set g.V) := p.κ (W∩touched p L (culled R S)) R.Y
theorem chargeZero (R : Record p h n K B E U) (W : Set p.B) (L : Finset (Fin r)) :
    charge R W L ∅ = 0 := by
  exact Nat.eq_zero_of_le_zero ((p.kappa_rows _ _).trans (by simp [culled,touched,chi_zero]))
theorem eraseOne (R : Record p h n K B E U) (sub : U⊆p.X)
    (reg : p.Regular σ w) (W : Set p.B) (L : Finset (Fin r))
    (S : Set g.V) (D : Finset R.A) (b T : ℕ)
    (big : b+B*B < charge R W L S) (common : ∀ z ∈ S,D⊆nonpermanent R z)
    (low : ∀ a ∉ D,charge R W L {z | z ∈ S /\ a ∈ nonpermanent R z} <= T) :
    ∃ Q : Record p h n K B (E+B*B) U,
      b < p.κ (W∩touched p L Q.C) Q.Y ∧
      ∀ a,p.κ {u | u ∈ W /\ ∃ z ∈ Q.C,u ∈ good p L z /\ a ∈ Q.R z} Q.Y <= max σ T := by
  have ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => by
    rw [h,chargeZero] at big
    omega
  obtain ⟨z,hz⟩ := ne
  have size := ((Finset.card_le_card (common _ hz)).trans
    (Finset.card_le_card (Finset.filter_subset _ _))).trans (R.lengths.1 z)
  have safe : ∀ x ∈ D,x ∉ Set.range R.permanent :=
    fun _ hx => (Finset.mem_filter.mp (common _ hz hx)).2
  let Q := eraseRecord R S D safe
  have rows : Q.Y⊆R.Y := fun _ h => h.1
  refine ⟨Q,?_,?_⟩
  · by_contra! le
    apply big.not_ge
    refine (p.kappa_mono (Set.Subset.refl _)
      (show R.Y⊆Q.Y∪(R.Y \ Q.Y) from fun _ h =>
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
theorem eraseSequence (g : ℕ -> Graph) (p : ∀ i,Blocks (g i) r)
    (W : ∀ i,Set (p i).B) (U : ∀ i,Set (g i).V) (L : Finset (Fin r))
    (reg : ∀ i,(p i).Regular σ w) (sub : ∀ i,U i⊆(p i).X)
    (recd : ∀ i,Record (p i) h n K B E (U i))
    (large : ∀ i,i < (p i).κ (W i∩touched (p i) L (recd i).C) (recd i).Y) :
    ∃ T, ∀ b, ∃ i > b, ∃ R : Record (p i) h n K B (E+B*B) (U i),
      b < (p i).κ (W i∩touched (p i) L R.C) R.Y ∧
      ∀ a,(p i).κ {u | u ∈ W i /\ ∃ z ∈ R.C,u ∈ good (p i) L z /\ a ∈ R.R z} R.Y <= T := by
  have big : ∀ j, ∃ i,j < charge (recd i) (W i) L Set.univ := by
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
end M25
section M26
namespace GS.Designation
open SimpleGraph Positions Records Overlap
open scoped Classical
noncomputable section
variable {g : Graph} {r h d n K c u v m B E K' T σ t : ℕ} {w : ℕ -> ℕ}
    {p : Blocks g r} {L : Finset (Fin r)} {W : Set p.B} {U D : Set g.V}
    {F : Graph -> Prop}
namespace Book
def active (W : Set p.B) (L : Finset (Fin r)) (x : g.V) := W∩good p L x
variable (a : Book p L h n K c u v m W U)
def accepts (b : p.B) (x : g.V) := ∀ i,Disjoint (a.tag i b) (a.H i x)
def reserve (C : Finset g.V) :=
  {b | ∃ x ∈ C,b ∈ active (p:=p) W L x /\ a.accepts b x}
def many (x : g.V) (e : ℕ) :=
  ∀ S : Finset a.A,S.card <= n*(m*u+v) →
    K + n*e < p.ρ {b | b ∈ active (p:=p) W L x /\ Disjoint (a.J b) S}
theorem secondWitness (C : Finset g.V) (z : g.V) (hz : z ∈ C) (e : ℕ)
    (many : a.many z e) {s : ℕ} (le : s <= n) (Y : Fin s -> g.V) (j : Fin s)
    (y : Y j = z)
    (early : ∀ i < j, ∃ l, ∃ b ∈ W,Y i = a.value l b)
    (late : ∀ i > j,p.ρ (a.reserve C∩p.support (Y i)) <= e) :
    Nonempty (SecondRecord p Y j K) := by
  subst z
  have one (i : Fin s) : ∃ R : Finset a.A,R.card <= v ∧
      (i < j -> ∀ b ∈ W,b ∈ p.support (Y i) -> ¬ Disjoint (a.J b) R) := by
    by_cases hi : i < j
    · obtain ⟨l,b,hb,eq⟩ := early i hi
      refine ⟨a.tag l b,(Finset.card_le_card (a.tagSub _ _ hb)).trans (a.width b),?_⟩
      intro _ b' hb' hy dis
      rw [eq] at hy
      exact a.record l b hb b' hb' hy dis.symm
    · exact ⟨∅,by simp,fun h => (hi h).elim⟩
  choose hits bound ht using one
  let avoid := Finset.univ.biUnion (fun l => a.H l (Y j))
  have sz : avoid.card <= m*u := by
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
  domain : D⊆U
  V : Set p.B
  Y : Set g.V
  sub : V⊆W
  sy : Y⊆R.Y
  clean : ∀ b ∈ V,b ∉ R.exceptional
  z : p.B -> g.V
  pos : p.B -> Fin r
  sees : ∀ b ∈ V,z b ∈ R.C /\ pos b ∈ L /\ g.G.Adj (z b) (p.pos (b,pos b))
  H : g.V -> Finset R.A
  width : ∀ y,(H y).card <= u
  overlap : ∀ b ∈ V, ∀ y ∈ Y,Disjoint (R.R (z b)) (H y) →
    a.q.ν (p.support (z b)∩p.support y) <= c
  traces : ∀ x,p.κ {b | b ∈ V /\ x ∈ R.R (z b)} Y <= T
  first : Bool
  accepts : first = true -> ∀ b ∈ V,a.accepts b (z b)
  penalty : ℕ
  many : first = false -> ∀ b ∈ V,a.many (z b) penalty
  low : first = false -> ∀ y ∈ Y,p.ρ (a.reserve R.C∩p.support y) <= penalty
namespace Step
variable {a} {R : Record p h n K' B E D} (s : Step a R T)
theorem rows : s.Y⊆U := s.sy.trans (R.rows.trans (R.sub.trans s.domain))
theorem des (b : p.B) (hb : b ∈ s.V) : s.z b ∈ U :=
  s.domain (R.sub (R.adm.sub (s.sees _ hb).1))
def value : Fin (m+1) -> p.B -> g.V := Fin.lastCases s.z a.value
def label (b : p.B) : Fin (m+1) -> Fin r × Bool :=
  Fin.lastCases (s.pos b,s.first) (a.label b)
theorem future {i : Fin m} {y : g.V}
    (later : y ∈ s.Y \/ ∃ j > i.castSucc, ∃ b' ∈ s.V,y = s.value j b') :
    y ∈ U \/ ∃ j > i, ∃ b' ∈ W,y = a.value j b' := by
  rcases later with hy|⟨j,lt,b,hb,rfl⟩
  · exact Or.inl (s.rows hy)
  induction j using Fin.lastCases with
  | last => exact Or.inl (by simpa [value] using s.des b hb)
  | cast j => exact Or.inr ⟨j,Fin.castSucc_lt_castSucc_iff.mp lt,b,s.sub hb,by simp [value]⟩
theorem second :
    ∀ i, ∀ b ∈ s.V,(s.label b i).2 = false -> ∀ t,t <= n -> ∀ Y : Fin t -> g.V, ∀ j : Fin t,
    Y j = s.value i b -> (∀ j' < j, ∃ i' < i, ∃ b' ∈ s.V,Y j' = s.value i' b') →
    (∀ j' > j,Y j' ∈ s.Y \/ ∃ i' > i, ∃ b' ∈ s.V,Y j' = s.value i' b') →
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
  (a.J b).map Function.Embedding.inl∪(R.I b∪R.R (s.z b)).map Function.Embedding.inr
def tag : Fin (m+1) -> p.B -> Finset (a.A ⊕ R.A) :=
  Fin.lastCases (fun b => (R.R (s.z b)).map Function.Embedding.inr)
    (fun i b => (a.tag i b).map Function.Embedding.inl)
def except : Fin (m+1) -> g.V -> Finset (a.A ⊕ R.A) :=
  Fin.lastCases (fun y => (s.H y).map Function.Embedding.inr)
    (fun i y => (a.H i y).map Function.Embedding.inl)
theorem trace (x) : p.κ {b | b ∈ s.V /\ x ∈ s.J b} s.Y <= v+B+B+T := by
  cases x with
  | inl x =>
    apply le_trans _ (show p.κ {b | b ∈ W /\ x ∈ a.J b} U <= v+B+B+T from
      (a.traces _).trans (by omega))
    apply p.kappa_mono _ s.rows
    intro b hb
    exact ⟨s.sub hb.1,by simpa [J] using hb.2⟩
  | inr x =>
    let V₁ := {b | x ∈ R.I b}
    let V₂ := {b | b ∈ s.V /\ x ∈ R.R (s.z b)}
    have inc : {b | b ∈ s.V /\ Sum.inr x ∈ s.J b}⊆V₁∪V₂ := by
      intro b hb
      have h : x ∈ R.I b \/ x ∈ R.R (s.z b) := by simpa [J] using hb.2
      exact h.imp_right (fun he => ⟨hb.1,he⟩)
    have tr : p.κ V₁ s.Y <= B :=
      (p.kappa_mono (Set.Subset.refl _) (s.rows.trans a.sub)).trans (R.traces _)
    refine (p.kappa_mono inc (Set.Subset.refl _)).trans ((p.kappa_subadd _ _ _).trans
      ((Nat.add_le_add tr (s.traces _)).trans (by omega)))
theorem oldsub (b) : (a.J b).map Function.Embedding.inl⊆s.J b :=
  Finset.subset_union_left
theorem newsub (b) : (R.I b).map Function.Embedding.inr⊆s.J b :=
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
    (loss : χ g.G (U \ D) <= b) : k < p.κ W D := by
  by_contra! no
  have inc : U⊆D∪(U \ D) := fun x hx => (em (x ∈ D)).imp_right (fun h => ⟨hx,h⟩)
  exact size.not_ge ((p.kappa_mono (Set.Subset.refl _) inc).trans
    ((p.kappa_subadd_rows _ _ _).trans (Nat.add_le_add no
      ((p.kappa_rows _ _).trans ((chi_mono _ (by exact fun _ hx => hx.1)).trans loss)))))
theorem shrinkBlocks {k b : ℕ} {S : Set p.B} (size : k+b < p.κ W U)
    (loss : p.κ S U <= b) : k < p.κ (W \ S) U := by
  by_contra! no
  have inc : W⊆(W \ S)∪S := fun x hx => (em (x ∈ S)).symm.imp_left (fun h => ⟨hx,h⟩)
  exact size.not_ge ((p.kappa_mono inc (Set.Subset.refl _)).trans
    ((p.kappa_subadd _ _ _).trans (Nat.add_le_add no loss)))
theorem kappaZero (p : Blocks g r) {S : Set p.B} {U : Set g.V} {b : ℕ}
    (h : ∀ x ∈ U,p.ρ (S∩p.support x) <= b) : p.κ S U <= b := by
  apply (p.kappa_le _ _ _).mpr
  have empty : {x | x ∈ U /\ b < p.ρ (S∩p.support x)} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun _ hx => hx.2.not_ge (h _ hx.1))
  simp [Blocks.small,empty,chi_zero]
namespace Book
theorem dichotomy (a : Book p L h n K c u v m W U) (R : Record p h n K' B E D)
    {Y : Set g.V} (sub : Y⊆R.Y)
    (k e : ℕ) (ek : k+E <= e)
    (big : k+E+e+e < p.κ (W∩touched p L R.C) Y) :
    ∃ (V : Set p.B) (Z : Set g.V) (first : Bool),V⊆W /\ Z⊆Y ∧
      k < p.κ V Z /\ (∀ b ∈ V,b ∉ R.exceptional) ∧
      (∀ b ∈ V, ∃ z ∈ R.C,b ∈ good p L z /\ (first = true -> a.accepts b z)) ∧
      (first = false -> ∀ y ∈ Z,p.ρ (a.reserve R.C∩p.support y) <= e) := by
  let S := W∩touched p L R.C
  let A := a.reserve R.C
  have err := kappaZero p (S:=R.exceptional) (U:=Y) (b:=E)
    (fun x hx => R.error x (sub hx))
  by_cases small : p.κ A Y <= e
  · let Z := {y | y ∈ Y /\ p.ρ (A∩p.support y) <= e}
    have loss : χ g.G (Y \ Z) <= e := by
      refine (chi_mono _ ?_).trans ((p.kappa_le A Y e).mp small)
      exact fun _ h => ⟨h.1,lt_of_not_ge fun le => h.2 ⟨h.1,le⟩⟩
    have rem : k+E+e < p.κ (S \ A) Y := shrinkBlocks big small
    have num := shrinkRows (D:=Z) rem loss
    have zy : Z⊆Y := fun _ h => h.1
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
    (dom : D⊆U) (k e : ℕ) (ek : k+E <= e)
    (many : ∀ x ∈ D,a.many x e)
    (big : k+E+e+e+c < p.κ (W∩touched p L R.C) R.Y)
    (traces : ∀ x,p.κ {b | b ∈ W /\ ∃ z ∈ R.C,b ∈ good p L z /\ x ∈ R.R z} R.Y <= T) :
    ∃ s : Step a R T,k < p.κ s.V s.Y := by
  obtain ⟨Y,sub,cost,H,hw,hover⟩ := ctl D dom R
  obtain ⟨V,Z,flag,vw,zy,num,clean,touch,low⟩ := a.dichotomy R sub k e ek
    (shrinkRows big cost)
  have ne : V.Nonempty := Set.nonempty_iff_ne_empty.mpr fun empty =>
    num.not_ge ((p.kappa_rows _ _).trans (by simp [empty,chi_zero]))
  obtain ⟨b,hb⟩ := ne
  obtain ⟨x,_,⟨i,_⟩,_⟩ := touch b hb
  have one (b : p.B) : ∃ z i,b ∈ V -> z ∈ R.C /\ i ∈ L ∧
      g.G.Adj z (p.pos (b,i)) /\ (flag = true -> a.accepts b z) := by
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
  · exact fun b hb y hy => hover _ (info _ hb).1 _ (zy hy)
  · intro x
    refine (p.kappa_mono ?_ sy).trans (traces x)
    intro b hb
    obtain ⟨hz,hi,e,_⟩ := info b hb.1
    exact ⟨vw hb.1,z b,hz,⟨pos b,hi,e⟩,hb.2⟩
  · exact fun hf b hb => (info _ hb).2.2.2 hf
  · exact fun _ b hb => many _ (R.sub (R.adm.sub (info _ hb).1))
def start (q : Proxy p) (sub : U⊆p.X)
    (big : ∀ x ∈ U,K+n*c < q.ν (p.support x)) : Book p L h n K c u 1 0 W U where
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
    have inc : {x | x ∈ W /\ b ∈ ({x} : Finset p.B)}∩p.support y⊆{b} :=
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
    (H : ∀ i,Set (s.g i).V -> Prop) (t n K' B E c v m : ℕ) where
  i : ℕ
  W : Set (s.p i).B
  U : Set (s.g i).V
  a : Book (s.p i) L h n K c (c*B) v m W U
  ls : TwoLists (s.p i) W U (lost (s.p i) L) t
  dom : ∀ Z⊆U,H i Z
  ctl : ControlledOverlap a.q U h n K' B (E+B*B) c
variable {s : FailedC F d h r σ K w} {H : ∀ i,Set (s.g i).V -> Prop}
def Large (s : FailedC F d h r σ K w) (L : Finset (Fin r))
    (H : ∀ i,Set (s.g i).V -> Prop) (t n K' B E c v m : ℕ) :=
  ∀ j, ∃ z : Work s L H t n K' B E c v m,j < (s.p z.i).κ z.W z.U
theorem prepare (esc : GoodEscape s L t) (prod : Production s L t n K' B E H)
    (large : Large s L H t n K' B E c v m) (j : ℕ) :
    ∃ z : Work s L H t n K' B E c v m, ∃ D⊆z.U,(∀ x ∈ D,z.a.many x j) ∧
      ∃ R : Record (s.p z.i) h n K' B E D,
        j < (s.p z.i).κ (z.W∩touched (s.p z.i) L R.C) R.Y := by
  let v' := v + n*(m*(c*B)+v)
  obtain ⟨M,hm⟩ := esc v' (K+n*j)
  obtain ⟨N,hn⟩ := prod j
  obtain ⟨z,big⟩ := large (N+M)
  let p := s.p z.i
  obtain ⟨U,sub,high,thick⟩ := (p.kappa_large _ _ _).mp big
  let D := {x | x ∈ U /\ z.a.many x j}
  have du : D⊆U := fun _ h => h.1
  have trace (a) : p.κ {b | b ∈ z.W /\ a ∈ z.a.J b} U <= v' :=
    (p.kappa_mono (Set.Subset.refl _) sub).trans
      ((z.a.traces a).trans (Nat.le_add_right _ _))
  have loss : χ (s.g z.i).G (U \ D) <= M := by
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
    ∃ v',Large s L H t n K' B E c v' (m+1) := by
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
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left n (show e <= j by omega)) _)
      (many j x hx S hs)
  obtain ⟨d,sz⟩ := (z j).a.step R' (z j).ctl (sub j) k e le_rfl past gt tr
  exact ⟨⟨(z j).i,d.V,d.Y,d.append,Positions.restrictLists (z j).ls d.sub d.rows,
    fun Z hz => (z j).dom Z (hz.trans d.rows),
    fun Z hz => (z j).ctl Z (hz.trans d.rows)⟩,sz⟩
theorem designate (esc : GoodEscape s L t) (prod : Production s L t n K' B E H)
    (ready : ∀ b, ∃ i W U q,U⊆(s.p i).X /\ TwoLists (s.p i) W U (lost (s.p i) L) t ∧
      (∀ Z⊆U,H i Z) /\ ControlledOverlap q U h n K' B (E+B*B) c ∧
      (∀ x ∈ U,K+n*c < q.ν ((s.p i).support x)) /\ b < (s.p i).κ W U)
    (m : ℕ) : Books s L t n c (c*B) m := by
  have seq (j : ℕ) : ∃ v,Large s L H t n K' B E c v j := by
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
end M26
section M27
namespace GS.Designation
open SimpleGraph Positions
noncomputable section
variable {g : Graph} {r d h n K c u v m q t a : ℕ} {p : Blocks g r}
  {L : Finset (Fin r)} {W : Set p.B} {U : Set g.V}
  {B : Book p L h n K c u v m W U}
theorem selectRounds (D : Finset (Fin m)) (size : q <= D.card) :
    ∃ f : Fin q -> Fin m,StrictMono f /\ ∀ i,f i ∈ D := by
  obtain ⟨S,sub,eq⟩ := Finset.exists_subset_card_eq size
  exact ⟨S.orderEmbOfFin eq,(S.orderEmbOfFin eq).strictMono,
    fun i => sub (S.orderEmbOfFin_mem eq i)⟩
structure Plan (B : Book p L h n K c u v m W U) (q t a : ℕ) where
  block : p.B
  label : Fin r × Bool
  round : Fin q -> Fin m
  inc : StrictMono round
  owner : Fin q -> Fin a
  mono : Monotone owner
  default : Fin a
  old : Fin t -> g.V
  oldMem : ∀ j,old j ∈ U
  top : Finset p.B
  inside : (top : Set p.B)⊆W
  pool : Fin a -> Finset p.B
  active : ∀ i,(pool i : Set p.B)⊆W
  spread : ∀ i,Separated B.J (pool i)
  same : ∀ i, ∀ b ∈ pool i, ∀ j,B.label b (round j) = label
  count : q+t <= n
  room : ∀ i,top.card*v + a*v + (q+t)*(q+t)*u < (pool i).card
namespace Plan
variable (s : Plan B q t a)
def own : Fin (q+t) -> Fin a :=
  Fin.addCases (motive := fun _ => Fin a) s.owner (fun _ => s.default)
def val : Fin (q+t) -> p.B -> g.V :=
  Fin.addCases (motive := fun _ => p.B -> g.V) (fun i => B.value (s.round i))
    (fun j _ => s.old j)
def stamp : Fin (q+t) -> p.B -> Finset B.A :=
  Fin.addCases (motive := fun _ => p.B -> Finset B.A) (fun i => B.tag (s.round i))
    (fun _ _ => ∅)
def avoid : Fin (q+t) -> g.V -> Finset B.A :=
  Fin.addCases (motive := fun _ => g.V -> Finset B.A) (fun i => B.H (s.round i))
    (fun _ _ => ∅)
theorem left (i : Fin q) : (Fin.castAdd t i).val < q := i.isLt
theorem right (j : Fin t) : ¬ (Fin.natAdd q j).val < q := by simp
theorem indexed (i : Fin (q+t)) (hi : i.val < q) :
    ∃ j : Fin q,i = Fin.castAdd t j := ⟨⟨i.val,hi⟩,rfl⟩
theorem previous (i : Fin (q+t)) (hi : ¬ i.val < q) :
    ∃ j : Fin t,i = Fin.natAdd q j :=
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
    simpa only [own,Fin.addCases_left] using s.mono (show i <= j from le_of_lt lt)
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
    s.data.value j b ∈ U \/ ∃ l > s.round i, ∃ x ∈ W,s.data.value j b = B.value l x := by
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
theorem deletion (high : 2 <= h) (i j) (hi : s.data.leaf i)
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
variable {F : Graph -> Prop} {σ k : ℕ} {w : ℕ -> ℕ}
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
inductive Old : g.V -> a.Slot -> Prop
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
    i ≠ .inl j /\ ¬ (graph a).Adj i (.inl j) := by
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
    rw [← Nat.card_congr (childEquiv d h),Nat.card_prod,ih,Nat.card_fin,pow_succ]
structure Layout (a : RoundData p n m K) (d h : ℕ) where
  tree : Full d h ↪g g.G
  cover : ∀ x, ∃ i,Old a (tree x) i
  distinct : ∀ i j, ¬ a.leaf i -> ¬ a.leaf j -> a.value i a.block = a.value j a.block -> i = j
  parent : EndPt d h × Fin d ≃ Fin m
  rows : ∀ z : EndPt d h,tree z.val ∈ p.X
  attach : ∀ i, ¬ a.leaf i -> ∀ z, ∀ b ∈ a.pool (parent z),
    g.G.Adj (a.value i a.block) (p.pos (b,a.position)) ↔ a.value i a.block = tree z.1.val
  number : EndPt d (h+1) × Fin d ↪ Fin n
  newRow : ∀ z,a.leaf (number z)
  group : ∀ z,a.owner (number z) = parent ((childEquiv d h).symm z.1)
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
      change (a.leaf (H.number z) /\ a.owner (H.number z) = H.parent y ∨
        (¬ a.leaf (H.number z) /\ _)) ↔ _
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
    have b := Nat.mul_le_mul_left d (show x.val + 1 <= a from x.isLt)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm d a] at b
    omega⟩
theorem owner (x : Fin a) (i : Fin d) : (slot x i).divNat = x := by
  apply Fin.ext
  change (i.val + d*x.val)/d = x.val
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt),Nat.div_eq_of_lt i.isLt,Nat.zero_add]
theorem unique {x y : Fin a} {i j : Fin d} (eq : slot x i = slot y j) :
    x = y /\ i = j := by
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
theorem buildHigh (hd : 2 <= d)
    (B : Book p L (h+2) (d^(h+2) + Nat.card (Addr d h)) K c u v m W U)
    (W' : Set p.B) (sw : W'⊆W) (Y : Set g.V) (sy : Y⊆U)
    (z : Fin r × Bool) (D : Finset (Fin m)) (size : d^(h+2) <= D.card)
    (flat : Homogeneous p B.label W' z D)
    (T : TopPools p Y W' z.1 B.J d h (room d h u v)) :
    ∃ j l, ∃ a : RoundData p j l K,a.position = z.1 /\ a.top = T.top ∧
      a.Kinds /\ Nonempty (a.Template d (h+2)) ∧
      ∀ i i',a.leaf i -> ∀ b ∈ a.pool (a.owner i), ∀ b' ∈ a.pool (a.owner i'),
        ¬ g.G.Adj (a.value i b) (a.value i' b') := by
  classical
  let a := d^(h+1)
  let q := a*d
  let R := {x : Addr d h // T.tree x ∈ Y}
  let t := Nat.card R
  have total : q = d^(h+2) := (pow_succ _ _).symm
  have oldCount : t <= Nat.card (Addr d h) :=
    Nat.card_le_card_of_injective (fun x : R => x.val) Subtype.val_injective
  have sum : q+t <= d^(h+2)+Nat.card (Addr d h) := by omega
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
    have hrow : s.old i ∈ Set.range T.tree∩Y :=
      ⟨⟨(row.symm i).val,rfl⟩,(row.symm i).property⟩
    have eq := (hit _ b hb).2.2 _ hrow
    rw [parent.symm_apply_apply] at eq
    exact eq
  · intro y
    change s.data.owner (Fin.castAdd t (Shape.slot (parent ((Shape.childEquiv d h).symm y.1)) y.2)) = _
    rw [s.newOwn]
    exact Shape.owner _ _
theorem high {s : FailedC F d (h+2) r σ K w} (hd : 2 <= d)
    (prod : Books s L t (d^(h+2)+Nat.card (Addr d h)) c u (r*2*d^(h+2))) :
    ∃ M, ∀ n, ∃ v, ∀ b,Nonempty (PendingHigh s L t M n v b) := by
  obtain ⟨v,more⟩ := prod
  let m := r*2*d^(h+2)
  refine ⟨room d h u v,fun n => ⟨v,fun b => ?_⟩⟩
  obtain ⟨i,W,U,stage,large,⟨B⟩⟩ := more (Fintype.card (ChoiceLabel r m)*(n+b))
  exact ⟨⟨i,m,le_rfl,W,U,B.sub,stage,B.A,B.J,B.label,B.uses,B.width,fun b _ => B.names b,
    B.traces,large,buildHigh hd B⟩⟩
def Book.reduce {n' : ℕ} (B : Book p L h n K c u v m W U) (le : n' <= n) :
    Book p L h n' K c u v m W U :=
  { B with
    big := fun _ hx => lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right c le) K)
      (B.big _ hx)
    mass := fun i b hb => lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right c le) K)
      (B.mass i b hb)
    second := fun i b hb label j hj => B.second i b hb label j (hj.trans le) }
theorem Books.reduce {s : FailedC F d h r σ K w} {n' : ℕ}
    (books : Books s L t n c u m) (le : n' <= n) : Books s L t n' c u m := by
  obtain ⟨v,more⟩ := books
  refine ⟨v,fun b => ?_⟩
  obtain ⟨i,W,U,tw,gt,⟨B⟩⟩ := more b
  exact ⟨i,W,U,tw,gt,⟨B.reduce le⟩⟩
end
end GS.Designation
end M27
section M28
namespace GS
open SimpleGraph
namespace Thinning
section Ramsey
variable {X C : Type} [LinearOrder X]
def inside (S : Finset X) (L : List X) : Prop :=
  L.Pairwise (· < ·) /\ ∀ x ∈ L,x ∈ S
theorem inside_subset {S T : Finset X} {L : List X} (h : inside S L)
    (sub : S⊆T) : inside T L := ⟨h.1,fun x hx => sub (h.2 x hx)⟩
def hom (k : ℕ) (S : Finset X) (c : List X -> C) : Prop :=
  ∃ a, ∀ L : List X,L.length = k -> inside S L -> c L = a
def Arrow (C : Type) (k n m : ℕ) : Prop :=
  ∀ {X : Type} [LinearOrder X] (S : Finset X),m <= S.card →
    ∀ c : List X -> C, ∃ T⊆S,n <= T.card /\ hom k T c
theorem leastStep (k : ℕ) (ih : ∀ n, ∃ m,Arrow C k n m) (n : ℕ) :
    ∃ m, ∀ {X : Type} [LinearOrder X] (S : Finset X),m <= S.card →
      ∀ c : List X -> C, ∃ T⊆S,n <= T.card ∧
        ∀ x : X, ∃ a : C,x ∈ T -> ∀ L : List X,L.length = k -> inside T L →
          (∀ y ∈ L,x < y) -> c (x::L) = a := by
  classical
  induction n with
  | zero => exact ⟨0,fun S _ c => ⟨∅,Finset.empty_subset _,le_rfl,fun x => ⟨c [],by simp⟩⟩⟩
  | succ n prev =>
    obtain ⟨m,hm⟩ := prev
    obtain ⟨M,hM⟩ := ih m
    refine ⟨M+1,?_⟩
    intro X _ S hs c
    have ne := Finset.card_pos.mp (show 0 < S.card by omega)
    let x := S.min' ne
    have hx : x ∈ S := S.min'_mem ne
    obtain ⟨U,us,hu,a,ha⟩ := hM (S.erase x)
      (by rw [Finset.card_erase_of_mem hx]; omega) (fun L => c (x::L))
    obtain ⟨T,tu,ht,hh⟩ := hm U hu c
    have lt : ∀ y ∈ T,x < y := fun y hy => S.min'_lt_of_mem_erase_min' ne (us (tu hy))
    have nx : x ∉ T := fun he => (lt x he).false
    refine ⟨insert x T,Finset.insert_subset hx (tu.trans (us.trans (Finset.erase_subset _ _))),
      by rw [Finset.card_insert_of_notMem nx]; omega,?_⟩
    intro y
    by_cases e : y = x
    · subst y
      refine ⟨a,fun _ L hL hl big => ha _ hL ⟨hl.1,?_⟩⟩
      exact fun z hz => tu ((Finset.mem_insert.mp (hl.2 z hz)).resolve_left (big z hz).ne')
    obtain ⟨b,hb⟩ := hh y
    refine ⟨b,?_⟩
    intro hy L hL hl big
    have yt := (Finset.mem_insert.mp hy).resolve_left e
    apply hb yt L hL _ big
    exact ⟨hl.1,fun z hz => (Finset.mem_insert.mp (hl.2 z hz)).resolve_left
      ((lt y yt).trans (big z hz)).ne'⟩
theorem finiteRamsey [Fintype C] (k n : ℕ) : ∃ m,Arrow C k n m := by
  classical
  induction k generalizing n with
  | zero =>
    refine ⟨n,fun S h c => ⟨S,Finset.Subset.refl _,h,c [],?_⟩⟩
    intro L len _
    rw [List.length_eq_zero_iff.mp len]
  | succ k ih =>
    obtain ⟨m,hm⟩ := leastStep k ih (Fintype.card C*n + 1)
    refine ⟨m,?_⟩
    intro X _ S large c
    obtain ⟨T,sub,card,h⟩ := hm S large c
    choose g hg using h
    let B := fun a => T.filter fun x => g x = a
    have pigeon : ∃ a,n <= (B a).card := by
      by_contra! small
      have cov : T⊆Finset.univ.biUnion B :=
        fun x hx => Finset.mem_biUnion.mpr ⟨g x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
      have le : T.card <= Fintype.card C*n :=
        (Finset.card_le_card cov).trans (Finset.card_biUnion_le.trans
          ((Finset.sum_le_card_nsmul _ _ _ (fun a _ => (small a).le)).trans (by simp)))
      omega
    obtain ⟨a,ha⟩ := pigeon
    refine ⟨B a,(Finset.filter_subset _ T).trans sub,ha,a,?_⟩
    rintro (_|⟨x,L⟩) len hin
    · simp at len
    obtain ⟨xt,hx⟩ := Finset.mem_filter.mp (hin.2 x (List.mem_cons_self))
    obtain ⟨big,hL⟩ := List.pairwise_cons.mp hin.1
    exact (hg x xt L (by simpa using len) ⟨hL,fun y hy =>
      (Finset.mem_filter.mp (hin.2 y (List.mem_cons_of_mem _ hy))).1⟩ big).trans hx
theorem allLengths [Fintype C] (k n : ℕ) :
    ∃ m, ∀ {X : Type} [LinearOrder X] (S : Finset X),m <= S.card →
      ∀ c : List X -> C, ∃ T⊆S,n <= T.card /\ ∀ j ≤ k,hom j T c := by
  induction k with
  | zero =>
    obtain ⟨m,hm⟩ := finiteRamsey (C := C) 0 n
    refine ⟨m,?_⟩
    intro X _ S hs c
    obtain ⟨T,sub,card,h⟩ := hm S hs c
    exact ⟨T,sub,card,fun j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ h⟩
  | succ k ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨M,hM⟩ := finiteRamsey (C := C) (k+1) m
    refine ⟨M,?_⟩
    intro X _ S hs c
    obtain ⟨U,us,hu,a,ha⟩ := hM S hs c
    obtain ⟨T,tu,ht,hh⟩ := hm U hu c
    refine ⟨T,tu.trans us,ht,?_⟩
    intro j hj
    rcases hj.eq_or_lt with rfl|lt
    · exact ⟨a,fun L len hL => ha L len (inside_subset hL tu)⟩
    · exact hh j (by omega)
end Ramsey
structure Lab (d h N : ℕ) (S : Finset (Fin N)) where
  f : List (Fin d) -> Fin N
  mem : ∀ a : List (Fin d),a.length <= h -> f a ∈ S
  lt : ∀ a b : List (Fin d),a.length <= h -> b.length <= h -> a < b -> f a < f b
variable {d h N : ℕ} {S : Finset (Fin N)}
theorem labelling (d h : ℕ) (size : Nat.card (Addr d h) <= S.card) :
    Nonempty (Lab d h N S) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  let A := (Finset.univ : Finset (Addr d h)).image Subtype.val
  have card : A.card = Nat.card (Addr d h) := by
    unfold A
    rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ,
      Nat.card_eq_fintype_card]
  obtain ⟨T,sub,eq⟩ := Finset.exists_subset_card_eq (card.le.trans size)
  let g := ((A.orderIsoOfFin rfl).symm.trans (T.orderIsoOfFin eq))
  have mem (a : List (Fin d)) (ha : a.length <= h) : a ∈ A :=
    Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,rfl⟩
  let f := fun a : List (Fin d) =>
    (g (if ha : a.length <= h then ⟨a,mem _ ha⟩ else ⟨[],mem [] (Nat.zero_le _)⟩)).val
  refine ⟨⟨f,fun a _ => sub (g _).property,?_⟩⟩
  intro a b ha hb ab
  unfold f
  rw [dif_pos ha,dif_pos hb]
  exact g.strictMono (show (⟨a,mem _ ha⟩ : A) < ⟨b,mem _ hb⟩ from ab)
namespace Lab
variable (L : Lab d h N S)
def down (s : List (Fin d)) : List (Fin d) -> List (Fin N)
  | [] => []
  | x :: t => L.f (s ++ [x]) :: down (s ++ [x]) t
theorem len (s t : List (Fin d)) : (L.down s t).length = t.length := by
  induction t generalizing s with
  | nil => rfl
  | cons x t ih => simp [down,ih]
theorem join (s a b : List (Fin d)) :
    L.down s (a ++ b) = L.down s a ++ L.down (s ++ a) b := by
  induction a generalizing s with
  | nil => simp [down]
  | cons x a ih => simp [down,ih]
theorem member {s t : List (Fin d)} {x : Fin N}
    (hx : x ∈ L.down s t) :
    ∃ y u,t = y :: u /\ ∃ v,x = L.f (s ++ y :: v) /\ v.length <= u.length := by
  induction t generalizing s with
  | nil => simp [down] at hx
  | cons y u ih =>
    refine ⟨y,u,rfl,?_⟩
    rw [down] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨[],rfl,Nat.zero_le _⟩
    obtain ⟨a,b,rfl,v,rfl,hv⟩ := ih hx
    exact ⟨a::v,by simp,by simpa using hv⟩
theorem inside_down (s t : List (Fin d)) (ht : s.length + t.length <= h) :
    inside S (L.down s t) := by
  induction t generalizing s with
  | nil => simp [inside,down]
  | cons a t ih =>
    rw [List.length_cons] at ht
    have ha : (s ++ [a]).length <= h := by simp; omega
    have it := ih (s ++ [a]) (by simp;omega)
    rw [down]
    refine ⟨List.pairwise_cons.mpr ⟨?_,it.1⟩,List.forall_mem_cons.mpr ⟨L.mem _ ha,it.2⟩⟩
    intro x hx
    obtain ⟨y,u,rfl,v,rfl,hv⟩ := L.member hx
    rw [List.length_cons] at ht
    apply L.lt _ _ ha (by simp;omega)
    have hlex : List.Lex (· < ·) (s ++ [a]) (s ++ [a] ++ y :: v) := by
      simpa using List.Lex.append_left (· < ·) (List.Lex.nil (r := (· < ·)) (a := y) (l := v)) (s ++ [a])
    exact (List.lt_iff_lex_lt _ _).mpr hlex
theorem fork (s t u : List (Fin d)) (a b : Fin d) (ab : a < b)
    (ht : (s ++ a::t).length <= h) (hu : (s ++ b::u).length <= h) :
    ∀ x ∈ L.down s (a::t), ∀ y ∈ L.down s (b::u),x < y := by
  intro x hx y hy
  obtain ⟨a',t',e,v,rfl,hv⟩ := L.member hx
  obtain ⟨b',u',e',w,rfl,hw⟩ := L.member hy
  cases e
  cases e'
  apply L.lt _ _ (by simp at ht ⊢;omega) (by simp at hu ⊢;omega)
  exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (List.Lex.rel ab) s)
theorem monoDown (s a b : List (Fin d))
    (ha : s.length + a.length <= h) (hb : s.length + b.length <= h)
    (lt : a < b) : L.down s a < L.down s b := by
  have lex := (List.lt_iff_lex_lt a b).mp lt
  clear lt
  apply (List.lt_iff_lex_lt _ _).mpr
  induction lex generalizing s with
  | nil => simp only [down]; exact List.Lex.nil
  | rel ab =>
    simp only [List.length_cons] at ha hb
    apply List.Lex.rel
    apply L.lt _ _ (by simp;omega) (by simp;omega)
    exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (List.Lex.rel ab) s)
  | cons _ ih =>
    simp only [List.length_cons] at ha hb
    simp only [down]
    apply List.Lex.cons
    exact ih _ (by simp;omega) (by simp;omega)
theorem down_inj (s a b : List (Fin d))
    (ha : s.length + a.length <= h) (hb : s.length + b.length <= h)
    (e : L.down s a = L.down s b) : a = b := by
  induction a generalizing s b with
  | nil => cases b <;> simp_all [down]
  | cons x a ih =>
    cases b with
    | nil => simp [down] at e
    | cons y b =>
      simp only [List.length_cons] at ha hb
      rw [down,down] at e
      have head := (List.cons.inj e).1
      have eq : s ++ [x] = s ++ [y] := by
        rcases lt_trichotomy (s++[x]) (s++[y]) with lt|eq|gt
        · exact ((L.lt _ _ (by simp;omega) (by simp;omega) lt).ne head).elim
        · exact eq
        · exact ((L.lt _ _ (by simp;omega) (by simp;omega) gt).ne head.symm).elim
      have he : x = y := by simpa using eq
      subst y
      exact congrArg (x::·) (ih (s++[x]) b (by simp;omega) (by simp;omega) (List.cons.inj e).2)
def image (x : Addr d h) : Addr N h :=
  ⟨(L.down [] x.val.reverse).reverse,by simpa [len] using x.property⟩
theorem depth (x : Addr d h) : (L.image x).val.length = x.val.length := by simp [image,len]
theorem image_inj : Function.Injective L.image := by
  intro x y eq
  apply Subtype.ext
  apply List.reverse_injective
  apply L.down_inj [] _ _ (by simpa using x.property) (by simpa using y.property)
  exact List.reverse_injective (congrArg Subtype.val eq)
theorem child (x y : Addr d h) : (∃ i,(L.image x).val = i :: (L.image y).val) ↔
    (∃ j,x.val = j :: y.val) := by
  constructor
  · rintro ⟨i,e⟩
    rcases x with ⟨_ | ⟨a,t⟩,h⟩
    · simp [image,down] at e
    · change (L.down [] (a::t).reverse).reverse = i :: (L.image y).val at e
      rw [List.reverse_cons,L.join] at e
      simp only [down,List.reverse_append,List.reverse_singleton,List.singleton_append] at e
      have ht : t.length <= _ := Nat.le_of_succ_le h
      have he : L.image ⟨t,ht⟩ = L.image y := Subtype.ext (List.cons.inj e).2
      exact ⟨a,congrArg (fun z : Addr d _ => a :: z.val) (L.image_inj he)⟩
  · rintro ⟨a,he⟩
    refine ⟨L.f (y.val.reverse ++ [a]),?_⟩
    simp [image,he,L.join,down]
def embedding : Full d h ↪g Full N h :=
  ⟨⟨L.image,L.image_inj⟩,fun {x y} => or_congr (L.child x y) (L.child y x)⟩
end Lab
def Before (a b : List (Fin d)) : Prop :=
  a = [] \/ b = [] \/ ∃ i j A B,a = i::A /\ b = j::B /\ i < j
def Pattern (s a b : List (Fin d)) (x y : Addr d h) : Prop :=
  x.val.reverse = s ++ a /\ y.val.reverse = s ++ b /\ Before a b
namespace Lab
variable (L : Lab d h N S)
def triple (s a b : List (Fin d)) := (L.down [] s ++ L.down s a) ++ L.down s b
theorem sorted {s a b : List (Fin d)} {x y : Addr d h} (p : Pattern s a b x y) :
    inside S (L.triple s a b) := by
  obtain ⟨ex,ey,ord⟩ := p
  have ha : (s ++ a).length <= h := by rw [← ex,List.length_reverse]; exact x.property
  have hb : (s ++ b).length <= h := by rw [← ey,List.length_reverse]; exact y.property
  have i1 := L.inside_down [] (s++a) (by simpa using ha)
  have i2 := L.inside_down [] (s++b) (by simpa using hb)
  rw [L.join,List.nil_append] at i1 i2
  have i := List.pairwise_append.mp i2.1
  unfold triple
  refine ⟨List.pairwise_append.mpr ⟨i1.1,i.2.1,?_⟩,
    List.forall_mem_append.mpr ⟨i1.2,fun u hu => i2.2 u (List.mem_append_right _ hu)⟩⟩
  intro u hu v hv
  rcases List.mem_append.mp hu with hs|hs
  · exact i.2.2 u hs v hv
  rcases ord with rfl|rfl|⟨a,b,t,w,rfl,rfl,ab⟩
  · simp [down] at hs
  · simp [down] at hv
  · exact L.fork s t w a b ab ha hb u hs v hv
end Lab
def address (h : ℕ) (L : List (Fin N)) : Addr N h :=
  if hl : L.length <= h then ⟨L.reverse,by simpa using hl⟩ else ⟨[],Nat.zero_le _⟩
variable {C : Type}
def read (c : Addr N h -> Addr N h -> C) (L : List (Fin N)) (r t : ℕ) : C × C :=
  let x := address h (L.take (r+t))
  let y := address h (L.take r ++ L.drop (r+t))
  (c x y,c y x)
theorem read_block (c : Addr N h -> Addr N h -> C) (S A B : List (Fin N)) :
    read c ((S ++ A) ++ B) S.length A.length =
      (c (address h (S ++ A)) (address h (S ++ B)),
       c (address h (S ++ B)) (address h (S ++ A))) := by
  have eq : ((S ++ A) ++ B).take S.length = S := by
    rw [List.append_assoc,List.take_left]
  unfold read
  rw [eq,← List.length_append,List.take_left,List.drop_left]
theorem Lab.decode (L : Lab d h N S) (c : Addr N h -> Addr N h -> C)
    {s a b : List (Fin d)} {x y : Addr d h} (p : Pattern s a b x y) :
    read c (L.triple s a b) s.length a.length =
      (c (L.embedding x) (L.embedding y),c (L.embedding y) (L.embedding x)) := by
  have one (z : Addr d h) (t : List (Fin d)) (e : z.val.reverse = s ++ t) :
      address h (L.down [] s ++ L.down s t) = L.embedding z := by
    have he : L.down [] z.val.reverse = L.down [] s ++ L.down s t := by
      rw [e,L.join,List.nil_append]
    rw [← he,address,dif_pos (by simpa [len] using z.property)]
    rfl
  have block := read_block c (L.down [] s) (L.down s a) (L.down s b)
  rw [L.len,L.len,one x a p.1,one y b p.2.1] at block
  exact block
def Regular (c : Addr N h -> Addr N h -> C) (f : Full d h ↪g Full N h) : Prop :=
  ∀ {x y u v : Addr d h} {s a b t A B : List (Fin d)},
    Pattern s a b x y -> Pattern t A B u v →
    s.length = t.length -> a.length = A.length -> b.length = B.length →
    (c (f x) (f y),c (f y) (f x)) = (c (f u) (f v),c (f v) (f u))
theorem pairs (C : Type) [Finite C] (d h : ℕ) :
    ∃ M, ∀ N ≥ M, ∀ c : Addr N h -> Addr N h -> C,
      ∃ f : Full d h ↪g Full N h,(∀ x,(f x).val.length = x.val.length) ∧
        (∀ x y : Addr d h,x.val.reverse < y.val.reverse →
          (f x).val.reverse < (f y).val.reverse) /\ Regular c f := by
  classical
  let := Fintype.ofFinite C
  obtain ⟨M,hM⟩ := allLengths (C := Fin (h+1) -> Fin (h+1) -> C × C)
    (2*h) (Nat.card (Addr d h))
  refine ⟨M,?_⟩
  intro N hn c
  let palette := fun L (r t : Fin (h+1)) => read c L r t
  obtain ⟨T,_,card,stable⟩ := hM (Finset.univ : Finset (Fin N)) (by simpa using hn) palette
  obtain ⟨L⟩ := labelling d h card
  refine ⟨L.embedding,L.depth,?_,?_⟩
  · intro x y lt
    change (L.down [] x.val.reverse).reverse.reverse < (L.down [] y.val.reverse).reverse.reverse
    simp only [List.reverse_reverse]
    exact L.monoDown [] _ _ (by simpa using x.property) (by simpa using y.property) lt
  · intro x y u v s a b t A B p q hs ha hb
    have hx : s.length + a.length <= h := by
      rw [← List.length_append,← p.1,List.length_reverse]
      exact x.property
    have hy : s.length + b.length <= h := by
      rw [← List.length_append,← p.2.1,List.length_reverse]
      exact y.property
    obtain ⟨z,hz⟩ := stable (s.length+a.length+b.length) (by omega)
    have eq := (hz _ (by simp [Lab.triple,Lab.len,Nat.add_assoc]) (L.sorted p)).trans
      (hz _ (by simp [Lab.triple,Lab.len,hs,ha,hb,Nat.add_assoc]) (L.sorted q)).symm
    have e := congrFun (congrFun eq ⟨s.length,by omega⟩) ⟨a.length,by omega⟩
    rw [← L.decode c p,← L.decode c q,← hs,← ha]
    exact e
end Thinning
end GS
end M28
section M29
namespace GS
theorem depthPath (a j H : ℕ) (big : (a+1)^j < H) (rel : ℕ -> ℕ -> Prop)
    (consec : ∀ i,i < H -> rel i (i+1))
    (few : ∀ i,i <= H -> ∀ X : Finset ℕ,(∀ x ∈ X,x < i /\ rel x i) -> X.card <= a) :
    ∃ p : ℕ -> ℕ,StrictMono p /\ p j <= H ∧
      ∀ i k,i < k -> k <= j -> (rel (p i) (p k) ↔ k = i+1) := by
  classical
  let N := fun i => insert i ((Finset.range i).filter (fun x => rel x i))
  let B : ℕ -> Finset ℕ := Nat.rec {H} (fun _ S => S.biUnion N)
  have step (x n : ℕ) : x ∈ B (n+1) ↔ ∃ y ∈ B n,x = y \/ x < y /\ rel x y := by
    change x ∈ (B n).biUnion N ↔ _
    simp [N]
  have mono : Monotone B := monotone_nat_of_le_succ fun n x hx =>
    (step x n).mpr ⟨x,hx,Or.inl rfl⟩
  have bound (n x : ℕ) (hx : x ∈ B n) : x <= H := by
    induction n generalizing x with
    | zero => exact le_of_eq (Finset.mem_singleton.mp hx)
    | succ n ih =>
      obtain ⟨y,hy,e⟩ := (step _ _).mp hx
      exact le_trans (e.elim le_of_eq (fun e => e.1.le)) (ih _ hy)
  have card (n : ℕ) : (B n).card <= (a+1)^n := by
    induction n with
    | zero => change ({H} : Finset ℕ).card <= _; simp
    | succ n ih =>
      rw [pow_succ]
      refine le_trans (Finset.card_biUnion_le_card_mul (B n) N (a+1) ?_)
        (Nat.mul_le_mul_right _ ih)
      intro i hi
      refine le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
        (few i (bound n i hi) _ ?_) _)
      intro x hx
      simpa using hx
  have far : ∃ x,x < H /\ x ∉ B j := by
    apply Classical.byContradiction
    intro bad
    push Not at bad
    have sub : Finset.range H⊆B j := fun x hx => bad x (Finset.mem_range.mp hx)
    have sz := (Finset.card_le_card sub).trans (card j)
    rw [Finset.card_range] at sz
    exact big.not_ge sz
  have reach (x : ℕ) (hx : x <= H) : ∃ n,x ∈ B n := by
    induction hx using Nat.decreasingInduction with
    | self => exact ⟨0,Finset.mem_singleton.mpr rfl⟩
    | of_succ x hx ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,(step _ _).mpr ⟨x+1,hn,Or.inr ⟨by omega,consec x hx⟩⟩⟩
  have build (n x : ℕ) (hx : x ∈ B n) (minim : ∀ m,x ∈ B m -> n <= m) :
      ∃ p : ℕ -> ℕ,StrictMono p /\ p 0 = x ∧
        (∀ i,i <= n -> p i ∈ B (n-i)) ∧
        ∀ i k,i < k -> k <= n -> (rel (p i) (p k) ↔ k = i+1) := by
    induction n generalizing x with
    | zero =>
      refine ⟨fun i => x+i,fun i k lt => by dsimp; omega,rfl,?_,fun i k lt le => by omega⟩
      intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact hx
    | succ n ih =>
      obtain ⟨y,hy,hxy⟩ := (step _ _).mp hx
      rcases hxy with e | ⟨lt,ed⟩
      · subst y
        exact False.elim (Nat.not_succ_le_self _ (minim n hy))
      have ym (m : ℕ) (hm : y ∈ B m) : n <= m :=
        Nat.le_of_succ_le_succ (minim (m+1) ((step _ _).mpr ⟨y,hm,Or.inr ⟨lt,ed⟩⟩))
      obtain ⟨q,hq,qy,qB,qrel⟩ := ih y hy ym
      let p : ℕ -> ℕ := fun i => Nat.casesOn (motive := fun _ => ℕ) i x q
      have hp : StrictMono p := by
        apply strictMono_nat_of_lt_succ
        rintro (_|i)
        · change x < q 0
          rwa [qy]
        · exact hq (Nat.lt_succ_self i)
      refine ⟨p,hp,rfl,?_,?_⟩
      · rintro (_|i) hi
        · exact hx
        · simpa [p] using qB i (by omega)
      · rintro (_|i) (_|k) hik hk
        · omega
        · change rel x (q k) ↔ _
          constructor
          · intro e
            have lt' : x < q k := lt.trans_le (qy ▸ hq.monotone (Nat.zero_le k))
            have low := minim (n-k+1) ((step _ _).mpr
              ⟨q k,qB k (by omega),Or.inr ⟨lt',e⟩⟩)
            omega
          · intro e
            have : k = 0 := by omega
            rwa [this,qy]
        · omega
        · exact (qrel i k (by omega) (by omega)).trans (by omega)
  obtain ⟨x,hx,farx⟩ := far
  have least (P : ℕ -> Prop) (ex : ∃ n,P n) : ∃ n,P n /\ ∀ m,P m -> n <= m :=
    ⟨Nat.find ex,Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩
  obtain ⟨n,hn,hm⟩ := least (fun i => x ∈ B i) (reach x hx.le)
  obtain ⟨p,hp,_,pB,pe⟩ := build n x hn hm
  have large : j <= n := by
    by_contra! lt
    exact farx (mono lt.le hn)
  exact ⟨p,hp,bound _ _ (pB j large),fun i k h h' => pe i k h (h'.trans large)⟩
end GS
end M29
section M30
namespace GS
open SimpleGraph
namespace Layer
variable {d h k b t q m : ℕ} {W : Type} {T : SimpleGraph W} {F β}
  {g : Graph} {A : Type} {L : g.V -> Finset A} {Y : Set g.V}
theorem pruneBad (a : Normal T k F β) (lb : ListBound T) (q b t : ℕ) (hq : 2 <= q) :
    ∃ n : ℕ, ∀ g,F g -> ∀ {A : Type} (L : g.V -> Finset A),(∀ x,(L x).card <= t) →
    (∀ c, χ g.G {x | c ∈ L x} <= b) -> ∀ Y, χ g.G {x | x ∈ Y /\ ¬ Green g.G L q x Y} <= n := by
  classical
  obtain ⟨n,v⟩ := vertexOne a lb q hq t b
  refine ⟨n,?_⟩
  intro g hg A L width tr Y
  let S := {x | x ∈ Y /\ ¬ Green g.G L q x Y}
  by_contra! large
  obtain ⟨f,hf⟩ := v (g.sub S) (a.hereditary _ hg S)
    (by rw [chi_sub]; exact large) (fun x : S => L x.val) (fun x => width x.val)
    (fun c => (chi_trace_sub g S {x | c ∈ L x}).trans
      ((chi_mono _ Set.inter_subset_right).trans (tr c)))
  let z := fun u => (show S from f u).val
  let y := fun i : Fin q => z (tip i)
  have inj : Function.Injective y := by
    intro i j e
    have e' : tip i = tip j := f.injective (Subtype.ext e)
    exact (List.cons.inj (congrArg Subtype.val e')).1
  apply (show S from f (root q)).property.2
  refine ⟨Finset.univ.image y,by rw [Finset.card_image_of_injective _ inj]; simp,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(show S from f (tip i)).property.1,
      f.map_rel_iff.mpr (show (Full q 1).Adj (root q) (tip i) from Or.inr ⟨i,rfl⟩)⟩
  · intro u hu w hw e
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    refine ⟨fun he => ?_,hf (tip i) rfl (tip j) (fun h => e (congrArg z h))⟩
    have edge : (Full q 1).Adj (tip i) (tip j) := f.map_rel_iff.mp he
    simp [Full,tip] at edge
structure Weak (g : Graph) (L : g.V -> Finset A) (Y : Set g.V) (d h : ℕ) where
  f : Addr d h -> g.V
  mem : ∀ x,f x ∈ Y
  edge : ∀ x y,(Full d h).Adj x y -> g.G.Adj (f x) (f y)
  sep : ∀ x y,x ≠ y -> Disjoint (L (f x)) (L (f y))
theorem growStep (width : ∀ x,(L x).card <= t) (room : Room d h t < q)
    (w : Weak g L {x | x ∈ Y /\ Green g.G L q x Y} d h) :
    Nonempty (Weak g L Y d (h+1)) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  choose B many hits pair using fun x : EndPt d h => (w.mem x.val).2
  let D := Finset.univ.biUnion fun x => L (w.f x)
  have small : D.card <= Nat.card (Addr d h) * t := by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun j _ => width (w.f j))).trans
    simp [Nat.card_eq_fintype_card]
  obtain ⟨s,hs,ps⟩ := chooseAll (I := EndPt d h × Fin d) L (fun z => B z.1) D t width
    (fun z x hx y hy he => (pair z.1 x hx y hy he).2)
    (fun z => lt_of_lt_of_le (lt_of_le_of_lt (Nat.add_le_add_right small _) room) (many z.1))
  let j := fun x : Addr d (h+1) =>
    if hx : x.val.length <= h then w.f ⟨x.val,hx⟩ else
      s (exact_depth (d := d) (h := h) ⟨x,Nat.le_antisymm x.property (Nat.lt_of_not_ge hx)⟩).choose
  have old (x : Addr d h) : j (up x) = w.f x := by simp [j,up,x.property]
  have new (z : EndPt d h × Fin d) : j (child z) = s z := by
    unfold j
    rw [dif_neg (by rw [child_depth]; omega)]
    apply congrArg s
    apply child_inj
    exact (exact_depth ⟨child z,child_depth z⟩).choose_spec.symm
  have sep (z : EndPt d h × Fin d) (x : Addr d h) : Disjoint (L (s z)) (L (w.f x)) :=
    (hs z).2.mono_right (Finset.subset_biUnion_of_mem (fun u => L (w.f u)) (Finset.mem_univ x))
  refine ⟨j,?_,?_,?_⟩
  · intro x
    rcases split x with ⟨u,rfl⟩|⟨z,rfl⟩
    · rw [old]; exact (w.mem u).1
    · rw [new]; exact (hits z.1 _ (hs z).1).1
  · intro x y e
    rcases split x with ⟨u,rfl⟩|⟨z,rfl⟩ <;>
      rcases split y with ⟨v,rfl⟩|⟨r,rfl⟩ <;> simp only [old,new]
    · exact w.edge u v e
    · rw [(adj_up_child _ _).mp e]; exact (hits r.1 _ (hs r).1).2
    · rw [(adj_up_child _ _).mp e.symm]; exact (hits z.1 _ (hs z).1).2.symm
    · exact (child_indep _ _ e).elim
  · intro x y ne
    rcases split x with ⟨u,rfl⟩|⟨z,rfl⟩ <;>
      rcases split y with ⟨v,rfl⟩|⟨r,rfl⟩ <;> simp only [old,new]
    · exact w.sep u v (fun e => ne (congrArg up e))
    · exact (sep _ _).symm
    · exact sep _ _
    · exact ps z r (fun e => ne (congrArg child e))
theorem grow (a : Normal T k F β) (lb : ListBound T) (d h b t : ℕ) :
    ∃ n : ℕ, ∀ g,F g -> ∀ {A : Type} (L : g.V -> Finset A),(∀ x,(L x).card <= t) →
      (∀ c, χ g.G {x | c ∈ L x} <= b) -> ∀ Y,n < χ g.G Y -> Nonempty (Weak g L Y d h) := by
  classical
  induction h with
  | zero =>
    refine ⟨0,?_⟩
    intro g hg A L _ _ Y big
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr (show Y ≠ ∅ by
      rintro rfl; rw [chi_zero] at big; omega)
    obtain ⟨f,hf⟩ := point g.G x d
    exact ⟨f,fun z => (hf z).symm ▸ hx,fun _ _ => f.map_rel_iff.mpr,
      fun u v h => (h (f.injective ((hf u).trans (hf v).symm))).elim⟩
  | succ h ih =>
    obtain ⟨n,build⟩ := ih
    let q := Room d h t + 2
    obtain ⟨l,prune⟩ := pruneBad a lb q b t (by unfold q; omega)
    refine ⟨n+l,?_⟩
    intro g hg A L width tr Y big
    let S := {x | x ∈ Y /\ Green g.G L q x Y}
    let R := {x | x ∈ Y /\ ¬ Green g.G L q x Y}
    have inc : Y⊆S∪R := fun x hx => (em (Green g.G L q x Y)).imp
      (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
    have cost := (chi_mono g.G inc).trans
      ((chi_union _ _ _).trans (Nat.add_le_add_left (prune _ hg _ width tr Y) _))
    obtain ⟨w⟩ := build _ hg _ width tr S (by omega)
    exact growStep width (by unfold q; omega) w
open Thinning
def Weak.Uniform (w : Weak g L Y d h) : Prop :=
  ∀ {x y u v : Addr d h} {s a b t A B : List (Fin d)},
    Pattern s a b x y -> Pattern t A B u v →
    s.length = t.length -> a.length = A.length -> b.length = B.length →
    (g.G.Adj (w.f x) (w.f y) ↔ g.G.Adj (w.f u) (w.f v))
theorem growUniform (a : Normal T k F β) (lb : ListBound T) (d h b t : ℕ) :
    ∃ n : ℕ, ∀ g,F g -> ∀ {A : Type} (L : g.V -> Finset A),(∀ x,(L x).card <= t) →
      (∀ c, χ g.G {x | c ∈ L x} <= b) -> ∀ Y,n < χ g.G Y -> ∃ w : Weak g L Y d h,w.Uniform := by
  classical
  obtain ⟨D,thin⟩ := pairs Prop d h
  obtain ⟨n,build⟩ := grow a lb D h b t
  refine ⟨n,?_⟩
  intro g hg A L width tr Y big
  obtain ⟨w⟩ := build _ hg _ width tr Y big
  obtain ⟨f,_,_,hf⟩ := thin D le_rfl (fun x y => g.G.Adj (w.f x) (w.f y))
  refine ⟨⟨w.f ∘ f,fun x => w.mem (f x),fun x y e => w.edge _ _ (f.map_rel_iff.mpr e),
    fun x y ne => w.sep _ _ (f.injective.ne ne)⟩,?_⟩
  intro x y u v s a b t A B p r hs ha hb
  exact Iff.of_eq (congrArg Prod.fst (hf p r hs ha hb))
def Obtained (g : Graph) (L : g.V -> Finset A) (Y : Set g.V) (m : ℕ) : Prop :=
  ∃ v : Fin ((2*m+1)+(2*m+1)) -> g.V,Set.range v⊆Y /\ Single g L m v
theorem Weak.inj (w : Weak g L Y d h) (ne : ∀ x,(L x).Nonempty) :
    Function.Injective w.f := by
  intro x y e
  by_contra hn
  obtain ⟨c,hc⟩ := ne (w.f x)
  exact Finset.disjoint_left.mp (w.sep _ _ hn) hc (e ▸ hc)
def number (k m : ℕ) := (k+2*m).choose k
theorem Weak.cross (w : Weak g L Y d h) (ne : ∀ x,(L x).Nonempty)
    (hk : g.G.cliqueNum <= k) (X Z : Fin (number k m) -> Addr d h)
    (hx : Function.Injective X) (hz : Function.Injective Z)
    (adj : ∀ i j,g.G.Adj (w.f (X i)) (w.f (Z j))) :
    Obtained g L Y m := by
  classical
  have one (U : Fin (number k m) -> Addr d h) (hu : Function.Injective U) :
      ∃ B : Finset g.V,B.card = 2*m+1 /\ g.G.IsIndepSet B ∧
        ∀ x ∈ B, ∃ i,w.f (U i) = x := by
    let S := Finset.univ.image (w.f ∘ U)
    have size : (k+2*m).choose k <= S.card := by
      unfold S
      rw [Finset.card_image_of_injective _ ((w.inj ne).comp hu)]
      rw [Finset.card_univ,Fintype.card_fin]; exact le_rfl
    rcases ramsey g.G S k (2*m) size with ⟨B,_,hc⟩|⟨B,sub,hc,hi⟩
    · exact (((clique_iff g.G k).mp hk) B hc).elim
    refine ⟨B,hc,hi,?_⟩
    intro x hx
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (sub hx)
    exact ⟨i,eq⟩
  obtain ⟨P,pc,pii,ph⟩ := one X hx
  obtain ⟨Q,qc,qi,qh⟩ := one Z hz
  have complete : ∀ x ∈ P, ∀ y ∈ Q,g.G.Adj x y := by
    intro x px y qy
    obtain ⟨i,rfl⟩ := ph _ px
    obtain ⟨j,rfl⟩ := qh _ qy
    exact adj i j
  have card : (P∪Q).card = (2*m+1)+(2*m+1) := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr
      (fun _ hp hq => (complete _ hp _ hq).ne rfl)),pc,qc]
  let e : ↥(P∪Q : Finset g.V) ≃ Fin ((2*m+1)+(2*m+1)) :=
    Fintype.equivFinOfCardEq (by simpa using card)
  let v := fun i => (e.symm i).val
  have vr (x : g.V) : x ∈ Set.range v ↔ x ∈ P∪Q := by
    constructor
    · rintro ⟨i,rfl⟩; exact (e.symm i).property
    · intro hx
      exact ⟨e ⟨x,hx⟩,by simp [v]⟩
  have src {x} (hx : x ∈ P∪Q) : ∃ u,w.f u = x := by
    rcases Finset.mem_union.mp hx with hp|hq
    · obtain ⟨i,hi⟩ := ph x hp
      exact ⟨X i,hi⟩
    obtain ⟨i,hi⟩ := qh x hq
    exact ⟨Z i,hi⟩
  have sep {x y} (hx : x ∈ P∪Q) (hy : y ∈ P∪Q) (hxy : x ≠ y) : Disjoint (L x) (L y) := by
    obtain ⟨i,rfl⟩ := src hx
    obtain ⟨j,rfl⟩ := src hy
    exact w.sep _ _ (fun e => hxy (congrArg w.f e))
  refine ⟨v,?_,fun i j he => e.symm.injective (Subtype.ext he),?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := src ((vr x).mp hx)
    exact w.mem _
  intro x hx
  rcases Finset.mem_union.mp ((vr x).mp hx) with px|qx
  · have inc : Q⊆P∪Q := Finset.subset_union_right
    exact ⟨Q,by omega,fun y hy => ⟨(vr y).mpr (inc hy),complete _ px y hy⟩,
      fun _ hy _ hz n => ⟨(g.G.isIndepSet_iff.mp qi) hy hz n,sep (inc hy) (inc hz) n⟩⟩
  have inc : P⊆P∪Q := Finset.subset_union_left
  exact ⟨P,by omega,fun y hy => ⟨(vr y).mpr (inc hy),(complete y hy _ qx).symm⟩,
    fun _ hy _ hz n => ⟨(g.G.isIndepSet_iff.mp pii) hy hz n,sep (inc hy) (inc hz) n⟩⟩
def forked (x y : List (Fin d)) : Prop :=
  ∃ s i j a b,x = s ++ i::a /\ y = s ++ j::b /\ i < j
theorem wordCases (x y : List (Fin d)) : x <+: y \/ y <+: x \/ forked x y \/ forked y x := by
  induction x generalizing y with
  | nil => exact Or.inl List.nil_prefix
  | cons i x ih =>
    cases y with
    | nil => exact Or.inr (Or.inl List.nil_prefix)
    | cons j y =>
      rcases lt_trichotomy i j with lt|rfl|gt
      · exact Or.inr (Or.inr (Or.inl ⟨[],i,j,x,y,rfl,rfl,lt⟩))
      · rcases ih y with ⟨a,e⟩|⟨a,e⟩|⟨s,u,v,a,b,e,f,l⟩|⟨s,u,v,a,b,e,f,l⟩
        · exact Or.inl ⟨a,congrArg (i :: ·) e⟩
        · exact Or.inr (Or.inl ⟨a,congrArg (i :: ·) e⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨i::s,u,v,a,b,congrArg (i :: ·) e,congrArg (i :: ·) f,l⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨i::s,u,v,a,b,congrArg (i :: ·) e,congrArg (i :: ·) f,l⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨[],j,i,y,x,rfl,rfl,gt⟩))
def word (h : ℕ) (l : List (Fin d)) (hl : l.length <= h) : Addr d h :=
  ⟨l.reverse,by simpa using hl⟩
@[simp] theorem word_rev {l : List (Fin d)} {hl : l.length <= h} :
    (word h l hl).val.reverse = l := List.reverse_reverse l
@[simp] theorem word_len {l : List (Fin d)} {hl : l.length <= h} :
    (word h l hl).val.length = l.length := List.length_reverse
theorem Weak.comparable (w : Weak g L Y d h) (uni : w.Uniform)
    (ne : ∀ x,(L x).Nonempty) (hk : g.G.cliqueNum <= k)
    (hd : 2*number k m <= d) (no : ¬ Obtained g L Y m)
    (x y : Addr d h) (e : g.G.Adj (w.f x) (w.f y)) :
    x.val.reverse <+: y.val.reverse \/ y.val.reverse <+: x.val.reverse := by
  have fork {u v : Addr d h} (f : forked u.val.reverse v.val.reverse)
      (edge : g.G.Adj (w.f u) (w.f v)) : False := by
    obtain ⟨s,i,j,a,b,eu,ev,lt⟩ := f
    have bound (l : List (Fin d)) (p : Fin d) (z : Addr d h)
        (eq : z.val.reverse = s ++ p::l) (r : Fin d) : (s ++ r::l).length <= h := by
      have hs : z.val.reverse.length <= h := by simpa using z.property
      rw [eq] at hs
      simpa using hs
    let early : Fin (number k m) -> Fin d := fun n => ⟨n,by omega⟩
    let late : Fin (number k m) -> Fin d := fun n => ⟨number k m + n,by omega⟩
    let X := fun n => word h _ (bound a i u eu (early n))
    let Z := fun n => word h _ (bound b j v ev (late n))
    apply no
    apply w.cross ne hk X Z
    · intro n r he
      have e' := congrArg (fun z : Addr d h => z.val.reverse) he
      simp only [X,word_rev] at e'
      exact Fin.ext (congrArg (@Fin.val d) (List.cons.inj (List.append_cancel_left e')).1)
    · intro n r he
      have e' := congrArg (fun z : Addr d h => z.val.reverse) he
      simp only [Z,word_rev] at e'
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val
        (List.cons.inj (List.append_cancel_left e')).1))
    · intro n r
      have src : Pattern s (i::a) (j::b) u v :=
        ⟨eu,ev,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,lt⟩)⟩
      have tgt : Pattern s (early n :: a) (late r :: b) (X n) (Z r) :=
        ⟨word_rev,word_rev,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,by
          change n.val < number k m + r.val
          omega⟩)⟩
      exact (uni src tgt rfl rfl rfl).mp edge
  rcases wordCases x.val.reverse y.val.reverse with p|p|p|p
  · exact Or.inl p
  · exact Or.inr p
  · exact (fork p e).elim
  · exact (fork p e.symm).elim
def Weak.links (w : Weak g L Y d h) (i j : ℕ) : Prop :=
  ∃ x y,x.val.length = i /\ y.val.length = j /\ x.val.reverse <+: y.val.reverse ∧
    g.G.Adj (w.f x) (w.f y)
theorem Weak.link_iff (w : Weak g L Y d h) (uni : w.Uniform)
    {x y : Addr d h} (p : x.val.reverse <+: y.val.reverse) :
    w.links x.val.length y.val.length ↔ g.G.Adj (w.f x) (w.f y) := by
  refine ⟨?_,fun e => ⟨x,y,rfl,rfl,p,e⟩⟩
  rintro ⟨u,v,hu,hv,⟨r,hr⟩,e⟩
  obtain ⟨t,ht⟩ := p
  have src : Pattern u.val.reverse [] r u v :=
    ⟨by simp,hr.symm,Or.inl rfl⟩
  have tgt : Pattern x.val.reverse [] t x y :=
    ⟨by simp,ht.symm,Or.inl rfl⟩
  have eq : r.length = t.length := by
    have a := congrArg List.length hr
    have b := congrArg List.length ht
    simp only [List.length_append,List.length_reverse] at a b
    omega
  exact (uni src tgt (by simpa using hu) rfl eq).mp e
theorem Weak.consec (w : Weak g L Y d h) (c : Fin d) (i : ℕ) (hi : i < h) :
    w.links i (i+1) := by
  let x : Addr d h := ⟨List.replicate i c,by simp; omega⟩
  let y : Addr d h := ⟨c :: x.val,by simp [x]; omega⟩
  exact ⟨x,y,by simp [x],by simp [x,y],by simp [y],
    w.edge _ _ (Or.inr ⟨c,rfl⟩)⟩
theorem Weak.few (w : Weak g L Y d h) (uni : w.Uniform)
    (ne : ∀ x,(L x).Nonempty) (hk : g.G.cliqueNum <= k)
    (hd : number k m <= d) (no : ¬ Obtained g L Y m)
    (c : Fin d) (j : ℕ) (hj : j <= h) (S : Finset ℕ)
    (hs : ∀ i ∈ S,i < j /\ w.links i j) : S.card <= number k m := by
  classical
  by_contra! thick
  have pos : 0 < j := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt thick)
    exact Nat.zero_lt_of_lt (hs i hi).1
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (number k m)) <= Fintype.card S by
      rw [Fintype.card_fin,Fintype.card_coe]; exact thick.le)
  let X := fun i => word h (List.replicate (e i).val c)
    (by rw [List.length_replicate]; exact (hs _ (e i).property).1.le.trans hj)
  let Z := fun i : Fin (number k m) => word h (List.replicate (j-1) c ++ [i.castLE hd])
    (by simp; omega)
  have lenX (i) : (X i).val.length = (e i).val := by simp [X]
  have lenZ (i) : (Z i).val.length = j := by simp [Z]; omega
  apply no
  apply w.cross ne hk X Z
  · intro i l eq
    apply e.injective
    apply Subtype.ext
    rw [← lenX,← lenX,eq]
  · intro i l eq
    have eq' := congrArg (fun z : Addr d h => z.val.reverse) eq
    simp only [Z,word_rev] at eq'
    exact Fin.ext (congrArg (@Fin.val d) (List.cons.inj (List.append_cancel_left eq')).1)
  · intro i l
    obtain ⟨lt,link⟩ := hs _ (e i).property
    have pre : (X i).val.reverse <+: (Z l).val.reverse := by
      simp only [X,Z,word_rev]
      refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
      refine ⟨List.replicate (j-1-(e i).val) c,?_⟩
      rw [← List.replicate_add,Nat.add_sub_of_le (by omega)]
    apply (w.link_iff uni pre).mp
    rw [lenX,lenZ]
    exact link
section Skip
variable {D j : ℕ} (hd : d <= D) (c : Fin D) (p : ℕ -> ℕ)
def expand : List (Fin d) -> List (Fin D)
  | [] => List.replicate (p 0) c
  | i::x => expand x ++ i.castLE hd :: List.replicate (p (x.length+1) - (p x.length+1)) c
theorem expand_len (hp : StrictMono p) (x : List (Fin d)) :
    (expand hd c p x).length = p x.length := by
  induction x with
  | nil => simp [expand]
  | cons i x ih =>
    have lt : p x.length < p (x.length + 1) := hp (Nat.lt_succ_self x.length)
    simp only [expand,List.length_append,List.length_cons,List.length_replicate,ih]
    omega
theorem expand_inj (hp : StrictMono p) : Function.Injective (expand hd c p) := by
  intro x y eq
  have len := hp.injective (show p x.length = p y.length by rw [← expand_len hd c p hp,eq,
    expand_len hd c p hp])
  induction x generalizing y with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons i x ih =>
    cases y with
    | nil => simp at len
    | cons r y =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [expand] at eq
      obtain ⟨hx,hi⟩ := List.append_inj eq (by rw [expand_len hd c p hp,expand_len hd c p hp,len])
      rw [Fin.castLE_injective _ (List.cons.inj hi).1,ih hx len]
theorem expand_parent (hp : StrictMono p) (x y : List (Fin d)) (len : y.length = x.length+1)
    (pre : expand hd c p x <+: expand hd c p y) : ∃ i,y = i::x := by
  cases y with
  | nil => simp at len
  | cons i y =>
    simp only [List.length_cons,Nat.succ.injEq] at len
    have hp' : expand hd c p y <+: expand hd c p (i::y) := List.prefix_append _ _
    have eq := List.prefix_iff_eq_take.mp pre
    rw [show (expand hd c p x).length = (expand hd c p y).length by
      rw [expand_len hd c p hp,expand_len hd c p hp,len],
      ← List.prefix_iff_eq_take.mp hp'] at eq
    exact ⟨i,congrArg (i :: ·) (expand_inj hd c p hp eq).symm⟩
include hd c in
theorem Weak.extract (w : Weak g L Y D h) (uni : w.Uniform)
    (ne : ∀ x,(L x).Nonempty)
    (chain : ∀ x y,g.G.Adj (w.f x) (w.f y) →
      x.val.reverse <+: y.val.reverse \/ y.val.reverse <+: x.val.reverse)
    (hp : StrictMono p) (bound : p j <= h)
    (path : ∀ i r,i < r -> r <= j -> (w.links (p i) (p r) ↔ r = i+1)) :
    Private g.G L d j := by
  let u := fun x : Addr d j => word h (expand hd c p x.val)
    (by rw [expand_len hd c p hp]; exact (hp.monotone x.property).trans bound)
  have rev (x) : (u x).val.reverse = expand hd c p x.val := word_rev
  have len (x) : (u x).val.length = p x.val.length := word_len.trans (expand_len hd c p hp _)
  have inj : Function.Injective u := by
    intro x y e
    apply Subtype.ext
    apply expand_inj hd c p hp
    rw [← rev,← rev,e]
  have down {x y : Addr d j} (e : g.G.Adj (w.f (u x)) (w.f (u y)))
      (pre : (u x).val.reverse <+: (u y).val.reverse) : ∃ i,y.val = i::x.val := by
    have le := pre.length_le
    rw [List.length_reverse,List.length_reverse,len,len] at le
    have lt : x.val.length < y.val.length := by
      apply hp.lt_iff_lt.mp
      apply lt_of_le_of_ne le
      intro eq
      have eq' := pre.eq_of_length (by rw [List.length_reverse,List.length_reverse,len,len,eq])
      exact e.ne (congrArg w.f (Subtype.ext (List.reverse_injective eq')))
    have link := (w.link_iff uni pre).mpr e
    rw [len,len] at link
    rw [rev,rev] at pre
    exact expand_parent hd c p hp _ _ ((path _ _ lt y.property).mp link) pre
  have edge {x y : Addr d j} (step : ∃ i,y.val = i::x.val) :
      g.G.Adj (w.f (u x)) (w.f (u y)) := by
    obtain ⟨i,hi⟩ := step
    have pre : (u x).val.reverse <+: (u y).val.reverse := by
      rw [rev,rev,hi]; exact List.prefix_append _ _
    apply (w.link_iff uni pre).mp
    rw [len,len]
    have eq : y.val.length = x.val.length+1 := by rw [hi]; rfl
    exact (path _ _ (by omega) y.property).mpr eq
  refine ⟨⟨⟨w.f ∘ u,(w.inj ne).comp inj⟩,?_⟩,fun x _ y n => w.sep _ _ (inj.ne n)⟩
  intro x y
  change g.G.Adj (w.f (u x)) (w.f (u y)) ↔ _
  constructor
  · intro e
    rcases chain _ _ e with pre|pre
    · exact Or.inr (down e pre)
    · exact Or.inl (down e.symm pre)
  · rintro (step|step)
    · exact (edge step).symm
    · exact edge step
end Skip
theorem claim7 (a : Normal T k F β) (lb : ListBound T) : Claim7 F h := by
  classical
  intro d hd t b m
  let D := d + 2 * number k m
  let H := (number k m + 1)^(h+1) + 1
  let c : Fin D := ⟨0,by unfold D; omega⟩
  obtain ⟨n,grow'⟩ := growUniform a lb D H b t
  refine ⟨(2*m+1)+(2*m+1),n,by omega,?_⟩
  intro g hg A L width ne tr bad Y big
  obtain ⟨w,uni⟩ := grow' _ hg _ width tr Y big
  change Obtained g L Y m
  by_contra no
  have comp := w.comparable uni ne (a.clique g hg) (by unfold D; omega) no
  have few := w.few uni ne (a.clique g hg) (by unfold D; omega) no c
  obtain ⟨p,hp,bound,path⟩ := depthPath (number k m) (h+1) H (Nat.lt_succ_self _)
    w.links (w.consec c) few
  exact bad (w.extract (by unfold D; omega) c p uni ne comp hp bound path)
end Layer
end GS
end M30
section M31
namespace GS
open SimpleGraph Records Positions Overlap Designation
theorem afterInitial {W : Type} {T : SimpleGraph W} {k F β} (a : Normal T k F β) :
    AfterInitial F k := by
  constructor
  · intro d _ r _ σ K w s _ _ _ rich esc prod
    let m := (k+d).choose k
    let B := 1+σ+r*(m*m)
    have term := lowTerm (s := s) (fun i => a.clique _ (s.member i)) m B le_rfl
    have endChain := stops term (0+B*B)
    have large : ∀ j, ∃ i W U,U⊆(s.p i).X ∧
        TwoLists (s.p i) W U (lost (s.p i) Finset.univ) 0 ∧
        j < (s.p i).κ W U /\ ∀ Z : Set (s.g i).V,Z⊆U -> True := by
      intro j
      obtain ⟨i,W,U,sub,ls,big⟩ := rich j
      exact ⟨i,W,U,sub,ls,big,fun _ _ => trivial⟩
    obtain ⟨c,ready⟩ := claim16 (H := fun _ _ => True) large endChain
    exact Designation.star (designate esc (prod m le_rfl _ (Nat.le_add_right _ _)) ready _)
  · intro h d hd r _ σ K w s _ _ _ _ cov L t good initial
    let a := d^(h+2)+Nat.card (Addr d h)
    let n := max a (max (places d (h+1)) (Nat.card (Addr d (h+2))))
    obtain ⟨e,B,E,large,prod⟩ := initial n (le_max_of_le_right (le_max_left _ _))
    let H := fun i U => Clean (s.p i) (h+2) n K U e
    have rich : ∀ j, ∃ i W U,U⊆(s.p i).X ∧
        TwoLists (s.p i) W U (lost (s.p i) L) t ∧
        j < (s.p i).κ W U /\ ∀ Z⊆U,H i Z := by
      intro j
      obtain ⟨i,W,U,sub,ls,big,clean⟩ := large j
      exact ⟨i,W,U,sub,ls,big,fun Z sz Y sy => clean Y (sy.trans sz)⟩
    have term := highTerm (s := s) hd cov n B (le_max_of_le_right (le_max_right _ _))
    obtain ⟨c,ready⟩ := claim16 (H := H) rich (stops term (E+B*B))
    have book := designate good.escape (prod _ (Nat.le_add_right _ _)) ready (r*2*d^(h+2))
    exact Designation.high hd (book.reduce (le_max_left _ _))
end GS
end M31
end GSProofLocal
theorem OMA.solution : OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R3.H3 := by
  classical
  open SimpleGraph GSProofLocal in
  intro W _ T ht hlist hbip hfair heps_in k hk β hmany
  have hlb : GS.ListBound T := by
    intro r b
    obtain ⟨c,hc⟩ := hlist r b
    refine ⟨c,fun {V A} _ G L hfree hw htr hhit => hc G L hfree hw ?_ hhit⟩
    intro a
    exact (GS.paint_iff G _ b).mp ((GS.chi_le G _ b).mp (htr a))
  have hbl : ∀ a,GS.BipartiteLists T a := by
    intro a
    obtain ⟨b,hb⟩ := hbip a
    refine ⟨b,fun p hp => ?_⟩
    obtain ⟨A,L,hw,htr,hhit⟩ := hb p.g.G p.side p.mass hp.1 (fun _ _ h => p.split h)
      (fun d => ⟨p.empty d,p.mono d,p.subadd d⟩) hp.2
    exact ⟨A,L,hw,htr,fun z hz => hhit z.1 z.2 hz⟩
  have hmf : GS.Mark.Fair T true (fun _ _ _ => True) := by
    intro b g c hfree _ hbig
    obtain ⟨t,ht'⟩ := hfair b (fun i => (g i).V) (fun i => (g i).g.G) (fun i => (g i).side)
      (fun i => (c i).C) (fun i => (c i).D) (fun i => (c i).ν)
      (fun i => ⟨hfree i,fun _ _ h => (g i).split h,(c i).sc,(c i).sd,
        (c i).zero,(c i).mono,(c i).sub,(c i).cov,
        fun x hx => by
          have heq : {y ∈ (c i).D | ∃ z ∈ (c i).C,(g i).g.G.Adj x z /\ (g i).g.G.Adj z y} =
              (c i).D∩GS.Mark.nb (g i) ((c i).C∩(g i).g.G.neighborSet x) := by
            ext y
            constructor
            · rintro ⟨hyD,z,hzC,hxz,hzy⟩; exact ⟨hyD,z,⟨hzC,hxz⟩,hzy⟩
            · rintro ⟨hyD,z,⟨hzC,hxz⟩,hzy⟩; exact ⟨hyD,z,hzC,hxz,hzy⟩
          rw [heq]
          exact (c i).shadow x hx,
        hbig i⟩)
    refine ⟨t,fun m => ?_⟩
    obtain ⟨i,U,V',huc,hvd,hcov,hm,A,K,I,hwK,hwI,hcross,htrK,htrI⟩ := ht' m
    refine ⟨i,⟨U,V',huc,hvd,hcov,A,K,I,hwK,hwI,hcross, ?_,htrI⟩,hm⟩
    intro a
    have heq : V'∩GS.Mark.nb (g i) {x | x ∈ U /\ a ∈ K x} =
        {y ∈ V' | ∃ x ∈ U,a ∈ K x /\ (g i).g.G.Adj x y} := by
      ext y
      constructor
      · rintro ⟨hyV,x,⟨hxU,hax⟩,hxy⟩; exact ⟨hyV,x,hxU,hax,hxy⟩
      · rintro ⟨hyV,x,hxU,hax,hxy⟩; exact ⟨hyV,x,⟨hxU,hax⟩,hxy⟩
    rw [heq]
    exact htrK a
  have heps : GS.Sampling.EpsilonNet := by
    intro k N m hm
    obtain ⟨l,hl,hnet⟩ := heps_in k N m hm
    refine ⟨l,hl,fun {X Y} _ _ A B r _ hgrow f hf => ?_⟩
    have hmass_univ : GS.Sampling.mass A f Set.univ = ∑ x ∈ A,f x := by
      unfold GS.Sampling.mass; simp
    have hmass_r : ∀ y,GS.Sampling.mass A f {x | r y x} = ∑ x ∈ A.filter (r y),f x := by
      intro y; unfold GS.Sampling.mass; congr 1; ext x; simp
    obtain ⟨D,hDA,hDl,hhit⟩ := hnet A B r hgrow f (by rw [← hmass_univ]; exact hf)
    refine ⟨D,hDA,hDl,fun y hy hheavy => hhit y hy ?_⟩
    rw [← hmass_univ, ← hmass_r]
    exact hheavy
  let F : GS.Graph → Prop := fun j =>
    (¬ T ⊴ j.G) /\ j.G.cliqueNum ≤ k /\ GS.Sparse j β
  have norm : GS.Normal T k F β := by
    refine ⟨?_, ?_,fun _ h => h.1,fun _ h => h.2.1,fun _ h => h.2.2⟩
    · intro m
      obtain ⟨V,hfin,G,hfree,hcl,hncol,hsp⟩ := hmany m
      refine ⟨⟨V,hfin,G⟩,⟨hfree,hcl, ?_⟩, ?_⟩
      · intro S t
        exact (GS.chi_le G _ (β t)).mpr ((GS.paint_iff G _ (β t)).mpr (hsp S t))
      · exact lt_of_not_ge fun h => hncol ((GS.chi_univ G m).mp h)
    · intro j hj S
      have inc := GS.subContained j S
      exact ⟨fun he => hj.1 (he.trans inc),GS.pullClique inc hj.2.1,
        GS.pullSparse (Classical.choice inc) hj.2.2⟩
  have hlem6 : ∀ a (s : GS.Shadow.System T a),
      (∀ i,(s.g i).G.cliqueNum ≤ k) → GS.Shadow.Conclusion s :=
    fun a s hc => GS.Shadow.lemma6 ht s k hc heps
  have hvsucc : ∀ h,GS.Cover F (h + 1) → GS.Vertex F (h + 2) :=
    fun _ c => GS.Layer.vertexStep norm
      (GS.Layer.fromClaim7 norm hlem6 (GS.Layer.claim7 norm hlb)) c
  have hsteps : GS.Steps F :=
    GS.stepsFromRounds norm
      (GS.Records.roundsOfInitial norm hlem6 hbl
        (GS.Records.markedSequence ht norm hmf heps)
        (GS.Records.claim14 norm)
        (GS.afterInitial norm))
      hvsucc
  exact GS.finish ht norm fun h =>
    (GS.heights (GS.Vertex F) (GS.Cover F)
      (GS.vertexZero F) (GS.vertexOne norm hlb)
      (GS.coverZero F) hsteps.first hsteps.vertex hsteps.cover h).1
