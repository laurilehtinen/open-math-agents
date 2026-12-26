import OMAReductions.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R3
import Mathlib

/-
Copyright 2026 Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
Modifications Copyright 2026 Lauri Lehtinen (bundled for Left to Solve on Lean v4.33.1,
adapted from https://github.com/PalomarArchive/RaphaelSteiner21--gyarfas-sumner--bb3c4fa8f0a9).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

namespace GSProofLocal

section Mod_GS
namespace GS
open SimpleGraph
def Bound {W : Type} (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ c : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
    G.cliqueNum ≤ k → ¬ Nonempty (T ↪g G) → G.Colorable c
def Paper : Prop :=
  ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree → ∀ k : ℕ, 0 < k → Bound T k
def ByFunction {W : Type} (T : SimpleGraph W) (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ SimpleGraph.IsIndContained T G → G.chromaticNumber ≤ f G.cliqueNum
def Registry : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
    T.IsTree → ∃ f : ℕ → ℕ, ByFunction T f
theorem compatibility : Paper ↔ Registry := by
  classical
  constructor
  · intro hp W _ _ T _ ht
    have hb := fun n : ℕ => hp T ht (n+1) (Nat.succ_pos n)
    refine ⟨fun n => Classical.choose (hb n), ?_⟩
    intro V _ _ G _ hG
    exact (Classical.choose_spec (hb G.cliqueNum) G (Nat.le_succ _) hG).chromaticNumber_le
  · intro hr W _ T ht k _
    let := Fintype.ofFinite W
    obtain ⟨f,hf⟩ := hr T ht
    refine ⟨(Finset.range (k+1)).sup f, ?_⟩
    intro V _ G hk hG
    let := Fintype.ofFinite V
    exact (chromaticNumber_le_iff_colorable.mp (hf G hG)).mono
      (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
theorem clique_iff {V : Type} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.cliqueNum ≤ k ↔ G.CliqueFree (k+1) := by
  constructor
  · intro h s hs
    have hle := IsClique.card_le_cliqueNum (tc := hs.isClique)
    rw [hs.card_eq] at hle
    exact Nat.not_succ_le_self k (hle.trans h)
  · intro h
    by_contra! hlt
    obtain ⟨s,hs⟩ := G.exists_isNClique_cliqueNum
    exact h.mono hlt s hs
def Forcing : Prop :=
  ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree →
    ∀ t : ℕ, 0 < t → ∃ c : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      G.CliqueFree t → ¬ G.Colorable c → T ⊴ G
theorem forcing_iff : Forcing ↔ Paper := by
  classical
  constructor
  · intro h W _ T ht k _
    obtain ⟨c,hc⟩ := h T ht (k+1) (Nat.succ_pos _)
    exact ⟨c, fun G hk hf => by_contra fun hn => hf (hc G ((clique_iff G k).mp hk) hn)⟩
  · intro h W _ T ht t hpos
    obtain ⟨c,hc⟩ := h T ht t hpos
    refine ⟨c, ?_⟩
    intro V _ G hf hn
    exact by_contra fun he => hn (hc G ((clique_iff G t).mpr (hf.mono (Nat.le_succ t))) he)
abbrev Addr (d h : ℕ) := {l : List (Fin d) // l.length ≤ h}
def Full (d h : ℕ) : SimpleGraph (Addr d h) where
  Adj x y := (∃ a, x.val = a :: y.val) ∨ (∃ a, y.val = a :: x.val)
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
    p.support = x :: q.support ∨ q.support = y :: p.support := by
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
      rw [Walk.support_cons, et]
  · right
    have eq := (ht.existsUnique_path _ _).unique hq (hp.cons (h := h.symm) hy)
    rw [eq, Walk.support_cons]
theorem universal [Fintype W] (ht : T.IsTree) {d : ℕ} (f : W ↪ Fin d) :
    T ⊴ Full d (Fintype.card W) := by
  classical
  obtain ⟨r⟩ := ht.connected.nonempty
  choose p hp using fun x => ht.connected.exists_isPath x r
  let g : W → Addr d (Fintype.card W) := fun x =>
    ⟨(p x).support.map f, by
      rw [List.length_map]
      exact (hp x).support_nodup.length_le_card⟩
  refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · intro x y e
    exact sameHead _ _ (List.map_injective_iff.mpr f.injective (congrArg Subtype.val e) :
      (p x).support = (p y).support)
  · intro x y
    change ((∃ a, (p x).support.map f = a :: (p y).support.map f) ∨
      (∃ a, (p y).support.map f = a :: (p x).support.map f)) ↔ T.Adj x y
    have reflect : ∀ x y a, (p x).support.map f = a :: (p y).support.map f →
        T.Adj x y := by
      intro u v a e
      obtain ⟨b,l,el⟩ := List.exists_cons_of_ne_nil (p u).support_ne_nil
      rw [el,List.map_cons] at e
      have et := List.map_injective_iff.mpr f.injective (List.cons.inj e).2
      exact stepAdj _ _ b (by rw [el, et] : (p u).support = b :: (p v).support)
    constructor
    · rintro (⟨a,e⟩ | ⟨a,e⟩)
      · exact reflect x y a e
      · exact (reflect y x a e).symm
    · intro h
      rcases adjStep ht _ _ (hp x) (hp y) h with e | e
      · exact Or.inl ⟨f x, by rw [e,List.map_cons]⟩
      · exact Or.inr ⟨f y, by rw [e,List.map_cons]⟩
end Paths
theorem reduceFull
    (full : ∀ d h : ℕ, 2 ≤ d → ∀ k : ℕ, 0 < k → Bound (Full d h) k) : Paper := by
  classical
  intro W _ T ht k hk
  let := Fintype.ofFinite W
  let d := Fintype.card W + 2
  let f : W ↪ Fin d := (Fintype.equivFin W).toEmbedding.trans
    (Fin.castLEEmb (by unfold d; omega))
  obtain ⟨c,hc⟩ := full d (Fintype.card W) (by unfold d; omega) k hk
  refine ⟨c, ?_⟩
  intro V _ G hG hn
  exact hc G hG fun he => hn ((universal ht f).trans he)
theorem heights (V C : ℕ → Prop) (v0 : V 0) (v1 : V 1) (c0 : C 0)
    (c1 : V 1 → C 0 → C 1)
    (vertex : ∀ h, C (h+1) → V (h+2))
    (cover : ∀ h, V (h+2) → V h → C (h+1) → C h → C (h+2)) :
    ∀ h, V h ∧ C h := by
  suffices ∀ h, (V h ∧ C h) ∧ (V (h+1) ∧ C (h+1)) from fun h => (this h).1
  intro h
  induction h with
  | zero => exact ⟨⟨v0,c0⟩,v1,c1 v1 c0⟩
  | succ h ih =>
    have v := vertex h ih.2.2
    exact ⟨ih.2,v,cover h v ih.1.1 ih.2.2 ih.1.2⟩
theorem eraseCommon {I : Type*} {X A : I → Type}
    (L : ∀ i, X i → Finset (A i)) (μ : ∀ i, Set (X i) → ℕ)
    (zero : ∀ i, μ i ∅ = 0) (r : ℕ) (width : ∀ i x, (L i x).card ≤ r)
    (large : ∀ n, ∃ i, n < μ i Set.univ) :
    ∃ b : ℕ, ∀ n : ℕ, ∃ (i : I) (U : Set (X i)) (D : Finset (A i)),
      n < μ i U ∧ (∀ x ∈ U, D ⊆ L i x) ∧
      ∀ a ∉ D, μ i {x | x ∈ U ∧ a ∈ L i x} ≤ b := by
  classical
  let P := fun j : ℕ => ∀ n : ℕ, ∃ (i : I) (U : Set (X i)) (D : Finset (A i)),
    n < μ i U ∧ (∀ x ∈ U, D ⊆ L i x) ∧ D.card = j
  have p0 : P 0 := by
    intro n
    obtain ⟨i,hi⟩ := large n
    exact ⟨i,Set.univ,∅,hi,fun _ _ => Finset.empty_subset _,rfl⟩
  have bounded : ∀ j, P j → j ≤ r := by
    intro j hj
    obtain ⟨i,U,D,hu,hd,rfl⟩ := hj 0
    have hu' : U.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro e; rw [e,zero] at hu; exact Nat.lt_irrefl _ hu)
    obtain ⟨x,hx⟩ := hu'
    exact (Finset.card_le_card (hd x hx)).trans (width i x)
  obtain ⟨j,pj,pnext⟩ : ∃ j, P j ∧ ¬ P (j+1) := by
    by_contra! h
    have all : ∀ j, P j := fun j => Nat.rec p0 h j
    exact Nat.not_succ_le_self r (bounded _ (all (r+1)))
  by_contra! bad
  apply pnext
  intro b
  obtain ⟨n,hn⟩ := bad b
  obtain ⟨i,U,D,hu,hd,hj⟩ := pj n
  obtain ⟨a,ha,hm⟩ := hn i U D hu hd
  refine ⟨i,{x | x ∈ U ∧ a ∈ L i x},insert a D,hm,?_,by rw [Finset.card_insert_of_notMem ha,hj]⟩
  exact fun x hx => Finset.insert_subset hx.2 (hd x hx.1)
section Selection
variable {I : Type} [Preorder I]
def LargeClosed (size : I → ℕ) (S : Set I) : Prop :=
  (∀ n, ∃ x ∈ S, n < size x) ∧ ∀ ⦃x y⦄, x ∈ S → y ≤ x → y ∈ S
def Unavoidable (size : I → ℕ) (S : Set I) (out : I → ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ m, ∃ n, ∀ x ∈ S, n < size x → m < out x b
theorem selection (size : I → ℕ) (out : I → ℕ → ℕ)
    (restrict : ∀ {x y}, x ≤ y → ∀ b, out x b ≤ out y b)
    (large : ∀ n, ∃ x, n < size x)
    (supply : ∀ S, LargeClosed size S → ∃ b, ∀ m, ∃ x ∈ S, m < out x b) :
    ∃ S, LargeClosed size S ∧ ∃ b, Unavoidable size S out b := by
  classical
  by_contra! bad
  let Family := {S : Set I // LargeClosed size S}
  have step (b : ℕ) (S : Family) :
      ∃ R : Family, R.val ⊆ S.val ∧ ∃ m, ∀ x ∈ R.val, out x b ≤ m := by
    have h := bad S.val S.property b
    unfold Unavoidable at h
    push Not at h
    obtain ⟨m,hm⟩ := h
    let R := {x | x ∈ S.val ∧ out x b ≤ m}
    have hr : LargeClosed size R := by
      constructor
      · intro n
        obtain ⟨x,hx,hn,ho⟩ := hm n
        exact ⟨x,⟨hx,ho⟩,hn⟩
      · intro x y hx hy
        exact ⟨S.property.2 hx.1 hy, (restrict hy b).trans hx.2⟩
    exact ⟨⟨R,hr⟩, fun _ hx => hx.1,m,fun _ hx => hx.2⟩
  let first : Family := ⟨Set.univ,fun n => by
    obtain ⟨x,hx⟩ := large n
    exact ⟨x,Set.mem_univ _,hx⟩,fun _ _ _ _ => Set.mem_univ _⟩
  let S : ℕ → Family := Nat.rec first (fun b s => (step b s).choose)
  have down (n : ℕ) : (S (n+1)).val ⊆ (S n).val := (step n (S n)).choose_spec.1
  have nested : Antitone (fun n => (S n).val) := antitone_nat_of_succ_le down
  choose x hx hsize using fun n => (S n).property.1 n
  let D := {y | ∃ n, y ≤ x n}
  have hd : LargeClosed size D := by
    refine ⟨fun n => ⟨x n,⟨n,le_rfl⟩,hsize n⟩,?_⟩
    rintro y z ⟨n,hn⟩ hzy
    exact ⟨n,hzy.trans hn⟩
  obtain ⟨b,hb⟩ := supply D hd
  obtain ⟨m,hm⟩ : ∃ m, ∀ y ∈ (S (b+1)).val, out y b ≤ m := (step b (S b)).choose_spec.2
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
  ∃ f : V → ℕ, (∀ x ∈ S, f x < n) ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y
theorem paint_iff (S : Set V) (n : ℕ) :
    Paint G S n ↔ (G.induce S).Colorable n := by
  classical
  constructor
  · rintro ⟨f,h,p⟩
    exact ⟨Coloring.mk (fun x => ⟨f x, h x x.property⟩) fun {x y} e eq =>
      p x x.property y y.property e (congrArg Fin.val eq)⟩
  · rintro ⟨c⟩
    refine ⟨fun x => if h : x ∈ S then (c ⟨x,h⟩).val else 0,?_,?_⟩
    · intro x hx; simp [hx]
    · intro x hx y hy e
      simp only [dif_pos hx,dif_pos hy]
      exact fun eq => c.valid (show (G.induce S).Adj ⟨x,hx⟩ ⟨y,hy⟩ from e) (Fin.ext eq)
theorem paintUnion {S U : Set V} {n m : ℕ} (p : Paint G S n) (q : Paint G U m) :
    Paint G (S ∪ U) (n+m) := by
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
theorem paintExists (S : Set V) : ∃ n, Paint G S n := by
  classical
  let := Fintype.ofFinite S
  exact ⟨_, (paint_iff G S _).mpr (colorable_of_fintype _)⟩
noncomputable def χ (S : Set V) : ℕ := by
  classical
  exact Nat.find (paintExists G S)
theorem chi_le (S : Set V) (n : ℕ) : χ G S ≤ n ↔ Paint G S n := by
  classical
  constructor
  · intro h
    obtain ⟨f,hf,pf⟩ := Nat.find_spec (paintExists G S)
    exact ⟨f,fun x hx => lt_of_lt_of_le (hf x hx) h,pf⟩
  · exact Nat.find_min' (paintExists G S)
theorem chi_zero : χ G ∅ = 0 :=
  Nat.eq_zero_of_le_zero ((chi_le G _ _).mpr ⟨fun _ => 0,by simp,by simp⟩)
theorem chi_mono {S U : Set V} (h : S ⊆ U) : χ G S ≤ χ G U := by
  obtain ⟨f,hf,pf⟩ := (chi_le G U _).mp le_rfl
  exact (chi_le G _ _).mpr ⟨f,fun x hx => hf x (h hx),fun x hx y hy => pf x (h hx) y (h hy)⟩
theorem chi_union (S U : Set V) : χ G (S ∪ U) ≤ χ G S + χ G U :=
  (chi_le G _ _).mpr (paintUnion G ((chi_le G S _).mp le_rfl) ((chi_le G U _).mp le_rfl))
theorem chi_cover {A : Type} (D : Finset A) (S : A → Set V) (b : ℕ)
    (h : ∀ a ∈ D, χ G (S a) ≤ b) :
    χ G {x | ∃ a ∈ D, x ∈ S a} ≤ D.card * b := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [chi_zero]
  | @insert a D ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]
    refine le_trans (chi_mono G (U := {x | ∃ i ∈ D, x ∈ S i} ∪ S a) ?_)
      ((chi_union G _ _).trans (Nat.add_le_add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
        (h a (Finset.mem_insert_self _ _))))
    rintro x ⟨i,hi,hx⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Or.inr hx
    · exact Or.inl ⟨i,hi,hx⟩
end Size
section Star
variable {V A : Type} (G : SimpleGraph V) (L : V → Finset A)
def Star (x : V) (d : ℕ) : Prop :=
  ∃ y : Fin d → V, Function.Injective y ∧
    (∀ i, G.Adj x (y i) ∧ Disjoint (L x) (L (y i))) ∧
    ∀ i j, i ≠ j → ¬ G.Adj (y i) (y j) ∧ Disjoint (L (y i)) (L (y j))
theorem greedy (x : V) (U : Set V) (adj : ∀ y ∈ U, G.Adj x y)
    (indep : ∀ y ∈ U, ∀ z ∈ U, ¬ G.Adj y z)
    (r : ℕ) (width : ∀ y, (L y).card ≤ r) (ne : ∀ y, (L y).Nonempty)
    (d : ℕ) (no : ¬ Star G L x d) :
    ∃ H : Finset A, H.card ≤ (d+1)*r ∧ ∀ y ∈ U, ¬ Disjoint H (L y) := by
  classical
  have aux (n : ℕ) (D : Finset A) :
      (∃ H : Finset A, H.card ≤ D.card + n*r ∧ ∀ y ∈ U, ¬ Disjoint H (L y)) ∨
      (∃ f : Fin n → V, (∀ i, f i ∈ U ∧ Disjoint D (L (f i))) ∧
        ∀ i j, i ≠ j → Disjoint (L (f i)) (L (f j))) := by
    induction n generalizing D with
    | zero => exact Or.inr ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ n ih =>
      by_cases hit : ∀ y ∈ U, ¬ Disjoint D (L y)
      · exact Or.inl ⟨D,Nat.le_add_right _ _,hit⟩
      push Not at hit
      obtain ⟨y,hy,dy⟩ := hit
      rcases ih (D ∪ L y) with ⟨H,hH,hh⟩ | ⟨f,hf,pf⟩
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
theorem hitting (r b d : ℕ) (width : ∀ y, (L y).card ≤ r)
    (ne : ∀ y, (L y).Nonempty) (localBound : ∀ x, Paint G {y | G.Adj x y} b)
    (no : ∀ x, ¬ Star G L x d) :
    ∃ H : V → Finset A, (∀ x, (H x).card ≤ b*((d+1)*r)) ∧
      ∀ x y, G.Adj x y → ¬ Disjoint (H x) (L y) := by
  classical
  suffices ∀ x, ∃ H : Finset A, H.card ≤ b*((d+1)*r) ∧
      ∀ y, G.Adj x y → ¬ Disjoint H (L y) by
    choose H hs hh using this
    exact ⟨H,hs,hh⟩
  intro x
  obtain ⟨c,hc,pc⟩ := localBound x
  let U := fun i : ℕ => {y | G.Adj x y ∧ c y = i}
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
  ∀ r b : ℕ, ∃ c : ℕ, ∀ {V A : Type} [Finite V] (G : SimpleGraph V) (L : V → Finset A),
    ¬ T ⊴ G → (∀ x, (L x).card ≤ r) →
    (∀ a, χ G {x | a ∈ L x} ≤ b) →
    (∀ x y, G.Adj x y → ¬ Disjoint (L x) (L y)) → G.Colorable c
theorem restrictLists {W V A : Type} [Finite V] {T : SimpleGraph W}
    (lb : ListBound T) (G : SimpleGraph V) (free : ¬ T ⊴ G)
    (r b : ℕ) (U : Set V) (L : V → Finset A)
    (width : ∀ x, (L x).card ≤ r)
    (traces : ∀ a, χ G {x | x ∈ U ∧ a ∈ L x} ≤ b)
    (hit : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → ¬ Disjoint (L x) (L y)) :
    χ G U ≤ (lb r b).choose := by
  classical
  rw [chi_le, paint_iff]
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
    (r b s t : ℕ) (L H : V → Finset A)
    (width : ∀ x, (L x).card ≤ r) (short : ∀ x, (H x).card ≤ s)
    (traces : ∀ a, χ G {x | a ∈ L x} ≤ b)
    (hits : ∀ x y, G.Adj x y → ¬ Disjoint (H x) (L y))
    (U : Set V) (D : Finset A) (common : ∀ x ∈ U, D ⊆ H x)
    (remTraces : ∀ a ∉ D, χ G {x | x ∈ U ∧ a ∈ H x} ≤ t) :
    χ G U ≤ (lb (s+r) (t+b)).choose + s*b := by
  classical
  by_cases empty : U = ∅
  · simp [empty,chi_zero]
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr empty
  let B := {y | ∃ a ∈ D, a ∈ L y}
  have small : χ G B ≤ s*b := (chi_cover G D (fun a => {y | a ∈ L y}) b
    (fun a _ => traces a)).trans (Nat.mul_le_mul_right _ ((Finset.card_le_card
      (common x hx)).trans (short x)))
  refine (chi_mono G (show U ⊆ (U \ B) ∪ B from fun y hy =>
    or_iff_not_imp_right.mpr fun h => ⟨hy,h⟩)).trans ((chi_union G _ _).trans
      (Nat.add_le_add ?_ small))
  apply restrictLists lb G free (s+r) (t+b) (U \ B) (fun y => (H y \ D) ∪ L y)
  · intro y
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_le_card Finset.sdiff_subset).trans (short y)) (width y))
  · intro a
    let P := {y | y ∈ U ∧ a ∈ H y \ D}
    have hp : χ G P ≤ t := by
      by_cases ha : a ∈ D
      · have ep : P = ∅ := by ext; simp [P,ha]
        simp [ep,chi_zero]
      · exact (chi_mono G (S := P) (U := {y | y ∈ U ∧ a ∈ H y}) fun y hy => ⟨hy.1,(Finset.mem_sdiff.mp hy.2).1⟩).trans (remTraces a ha)
    refine (chi_mono G (U := P ∪ {y | a ∈ L y}) ?_).trans
      ((chi_union G _ _).trans (Nat.add_le_add hp (traces a)))
    rintro y ⟨hy,he⟩
    exact (Finset.mem_union.mp he).imp_left fun hm => ⟨hy.1,hm⟩
  · intro y _ z hz e
    obtain ⟨a,ha,hz'⟩ := Finset.not_disjoint_iff.mp (hits y z e)
    exact Finset.not_disjoint_iff.mpr ⟨a,Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨ha,fun h => hz.2 ⟨a,h,hz'⟩⟩),Finset.mem_union_right _ hz'⟩
theorem starFromLists {W : Type} {I : Type*} {T : SimpleGraph W} (lb : ListBound T)
    {V A : I → Type} [∀ i, Finite (V i)] (G : ∀ i, SimpleGraph (V i))
    (L : ∀ i, V i → Finset (A i)) (r b q d : ℕ)
    (free : ∀ i, ¬ T ⊴ G i)
    (width : ∀ i x, (L i x).card ≤ r) (ne : ∀ i x, (L i x).Nonempty)
    (traces : ∀ i a, χ (G i) {x | a ∈ L i x} ≤ b)
    (localBound : ∀ i x, Paint (G i) {y | (G i).Adj x y} q)
    (large : ∀ n, ∃ i, n < χ (G i) Set.univ) :
    ∃ i x, Star (G i) (L i) x d := by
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
def Many (F : Graph → Prop) := ∀ n, ∃ g, F g ∧ n < χ g.G Set.univ
structure Normal {W : Type} (T : SimpleGraph W) (k : ℕ) (F : Graph → Prop)
    (β : ℕ → ℕ) : Prop where
  many : Many F
  hereditary : ∀ g, F g → ∀ S, F (g.sub S)
  free : ∀ g, F g → ¬ T ⊴ g.G
  clique : ∀ g, F g → g.G.cliqueNum ≤ k
  sparse : ∀ g, F g → ∀ (S : Set g.V) (t : ℕ),
    χ g.G {x | x ∉ S ∧ 1 ≤ (S ∩ g.G.neighborSet x).ncard ∧
      (S ∩ g.G.neighborSet x).ncard ≤ t} ≤ β t
theorem localFromM {W : Type} {T : SimpleGraph W} {k F β} (a : Normal T k F β)
    (g : Graph) (hg : F g) (x : g.V) : Paint g.G {y | g.G.Adj x y} (β 1) := by
  apply (chi_le _ _ _).mp
  refine le_trans (chi_mono _ ?_) (a.sparse g hg {x} 1)
  intro y hy
  have h : g.G.Adj x y := hy
  have e : ({x} : Set g.V) ∩ g.G.neighborSet y = {x} :=
    Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr h.symm)
  exact ⟨h.ne.symm,by simp [e],by simp [e]⟩
def Private {V A : Type} (G : SimpleGraph V) (L : V → Finset A) (d h : ℕ) : Prop :=
  ∃ f : Full d h ↪g G, ∀ x : Addr d h, x.val.length = h →
    ∀ y, x ≠ y → Disjoint (L (f x)) (L (f y))
def Vertex (F : Graph → Prop) (h : ℕ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r b : ℕ, ∃ n : ℕ, ∀ g, F g → n < χ g.G Set.univ →
    ∀ {A : Type} (L : g.V → Finset A), (∀ x, (L x).card ≤ r) →
      (∀ a, χ g.G {x | a ∈ L x} ≤ b) → Private g.G L d h
theorem addressZero {d : ℕ} (x : Addr d 0) : x.val = [] :=
  List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero x.property)
theorem point {V : Type} (G : SimpleGraph V) (v : V) (d : ℕ) :
    ∃ f : Full d 0 ↪g G, ∀ x, f x = v := by
  have all (x y : Addr d 0) : x = y :=
    Subtype.ext ((addressZero x).trans (addressZero y).symm)
  refine ⟨⟨⟨fun _ => v, fun {x y} _ => all x y⟩,?_⟩,fun _ => rfl⟩
  intro x y
  rw [all x y]
  exact iff_of_false (G.loopless.irrefl _) ((Full d 0).loopless.irrefl _)
theorem vertexZero (F : Graph → Prop) : Vertex F 0 := by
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
theorem heightOneCases {d : ℕ} (x : Addr d 1) : x = root d ∨ ∃ i, x = tip i := by
  rcases x with ⟨_ | ⟨i,_ | ⟨j,l⟩⟩,h⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩
  · simp at h
theorem starPrivate {V A : Type} {G : SimpleGraph V} {L : V → Finset A}
    {d : ℕ} {x : V} (h : Star G L x d) : Private G L d 1 := by
  obtain ⟨y,inj,cen,pair⟩ := h
  let f : Addr d 1 → V := fun a => a.val.head?.elim x y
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
  have fa : ∀ {a b}, G.Adj (f a) (f b) ↔ (Full d 1).Adj a b := by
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
variable {V A : Type} [Finite V] (G : SimpleGraph V) (L : V → Finset A)
noncomputable def named (x : V) : Finset (A ⊕ V) := by
  classical
  exact insert (.inr x) ((L x).map (Function.Embedding.inl))
omit [Finite V] in
theorem namedWidth {r : ℕ} (w : ∀ x, (L x).card ≤ r) (x : V) :
    (named L x).card ≤ r+1 := by
  classical
  unfold named
  exact (Finset.card_insert_le _ _).trans (by simpa using w x)
theorem nameTrace (x : V) : χ G {y | y = x} ≤ 1 := by
  refine (chi_le _ _ _).mpr ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
  intro y hy z hz e
  exact (e.ne ((show y = x from hy).trans (show z = x from hz).symm)).elim
omit [Finite V] in
theorem inlValue (a : A) : (Function.Embedding.inl : A ↪ A ⊕ V) a = Sum.inl a := rfl
omit [Finite V] in
theorem inrValue (v : V) : (Function.Embedding.inr : V ↪ A ⊕ V) v = Sum.inr v := rfl
theorem namedTrace {b : ℕ} (h : ∀ a, χ G {x | a ∈ L x} ≤ b) (a : A ⊕ V) :
    χ G {x | a ∈ named L x} ≤ b+1 := by
  classical
  cases a with
  | inl a =>
    simpa [named, inlValue] using (h a).trans (Nat.le_succ b)
  | inr v =>
    simpa [named, inlValue,eq_comm] using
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
  outside : ∀ p, pos p ∉ X
  independent : ∀ i a b, ¬ g.G.Adj (pos (a,i)) (pos (b,i))
  ρ : Set B → ℕ
  mono : Monotone ρ
  subadd : ∀ U W, ρ (U ∪ W) ≤ ρ U + ρ W
  card : ∀ U, ρ U ≤ U.ncard
namespace Blocks
variable {g : Graph} {r : ℕ} (p : Blocks g r)
def support (x : g.V) : Set p.B := {b | ∃ i, g.G.Adj x (p.pos (b,i))}
def rows (U : Set p.B) : Set g.V := {x | x ∈ p.X ∧ ∃ b ∈ U, b ∈ p.support x}
def rowsAt (U : Set p.B) (i : Fin r) : Set g.V :=
  {x | x ∈ p.X ∧ ∃ b ∈ U, g.G.Adj x (p.pos (b,i))}
def Regular (σ : ℕ) (w : ℕ → ℕ) : Prop :=
  (∀ x ∈ p.X, χ g.G (p.rows (p.support x)) ≤ σ) ∧
  (∀ U i, χ g.G (p.rows U \ p.rowsAt U i) ≤ σ) ∧
  ∀ t U, t < p.ρ U → ∃ D ⊆ U, Set.ncard D ≤ w t ∧ t < p.ρ D
def kept (S : Set g.V) (x : g.V) : Set p.B :=
  {b | b ∈ p.support x ∧ ∀ y ∈ S, y ≠ x → b ∉ p.support y}
def Result (d h K : ℕ) : Prop :=
  ∃ (i : Fin r) (f : Full d h ↪g g.G),
    (∀ u, f u ∈ p.X ∨ ∃ b, f u = p.pos (b,i)) ∧
    ∀ u : Addr d h, u.val.length = h →
      f u ∈ p.X ∧ K < p.ρ (p.kept (Set.range f ∩ p.X) (f u))
end Blocks
def Cover (F : Graph → Prop) (h : ℕ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r : ℕ, 0 < r → ∀ (σ K : ℕ) (w : ℕ → ℕ),
    ∃ n : ℕ, ∀ g, F g → ∀ p : Blocks g r, p.Regular σ w →
      n < χ g.G p.X → (∀ x ∈ p.X, n < p.ρ (p.support x)) → p.Result d h K
theorem coverZero (F : Graph → Prop) : Cover F 0 := by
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
    χ G Set.univ ≤ n ↔ G.Colorable n := by
  rw [chi_le]
  constructor
  · rintro ⟨f,hf,pf⟩
    exact ⟨Coloring.mk (fun x => ⟨f x,hf x trivial⟩) fun {x y} e he =>
      pf x trivial y trivial e (congrArg Fin.val he)⟩
  · rintro ⟨c⟩
    exact ⟨fun x => (c x).val,fun x _ => (c x).isLt,fun x _ y _ e he => c.valid e (Fin.ext he)⟩
theorem finish {W : Type} [Finite W] {T : SimpleGraph W} (ht : T.IsTree)
    {k F β} (a : Normal T k F β) (all : ∀ h, Vertex F h) : False := by
  classical
  let := Fintype.ofFinite W
  let d := Fintype.card W + 2
  let f : W ↪ Fin d := (Fintype.equivFin W).toEmbedding.trans
    (Fin.castLEEmb (by unfold d; omega))
  obtain ⟨n,hn⟩ := all (Fintype.card W) d (by unfold d; omega) 1 1
  obtain ⟨g,hg,he⟩ := a.many n
  obtain ⟨e,_⟩ := hn g hg he (fun x => {x} : g.V → Finset g.V) (by simp)
    (fun x => by simpa [eq_comm] using nameTrace g.G x)
  exact a.free g hg ((universal ht f).trans ⟨e⟩)
def Normalization {W : Type} (T : SimpleGraph W) (k : ℕ) : Prop :=
  Many (fun g => ¬ T ⊴ g.G ∧ g.G.cliqueNum ≤ k) → ∃ F β, Normal T k F β
structure Steps (F : Graph → Prop) : Prop where
  vertex : ∀ h, Cover F (h+1) → Vertex F (h+2)
  first : Vertex F 1 → Cover F 0 → Cover F 1
  cover : ∀ h, Vertex F (h+2) → Vertex F h → Cover F (h+1) → Cover F h → Cover F (h+2)
theorem conditionalBound {W : Type} [Finite W] {T : SimpleGraph W} (ht : T.IsTree)
    (k : ℕ) (norm : Normalization T k) (lists : ListBound T)
    (steps : ∀ F β, Normal T k F β → Steps F) : Bound T k := by
  classical
  by_contra failure
  unfold Bound at failure
  push Not at failure
  have many : Many (fun g => ¬ T ⊴ g.G ∧ g.G.cliqueNum ≤ k) := by
    intro n
    obtain ⟨V,fin,G,hk,hf,hc⟩ := failure n
    exact ⟨⟨V,fin,G⟩,⟨fun ⟨e⟩ => hf.false e,hk⟩,lt_of_not_ge (fun h => hc ((chi_univ G n).mp h))⟩
  obtain ⟨F,β,a⟩ := norm many
  have s := steps F β a
  exact finish ht a fun h => (heights (Vertex F) (Cover F) (vertexZero F)
    (vertexOne a lists) (coverZero F) s.first s.vertex s.cover h).1
theorem conditionalRegistry
    (norm : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree →
      ∀ k : ℕ, 0 < k → Normalization T k)
    (lists : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree → ListBound T)
    (steps : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree →
      ∀ k : ℕ, 0 < k → ∀ F β, Normal T k F β → Steps F) : Registry := by
  apply compatibility.mp
  intro W _ T ht k hk
  exact conditionalBound ht k (norm T ht k hk) (lists T ht) (steps T ht k hk)
theorem chi_sub (g : Graph) (S : Set g.V) :
    χ (g.sub S).G Set.univ = χ g.G S := by
  apply Nat.le_antisymm
  · apply (chi_univ _ _).mpr
    exact (paint_iff _ _ _).mp ((chi_le _ _ _).mp le_rfl)
  · apply (chi_le _ _ _).mpr
    exact (paint_iff _ _ _).mpr ((chi_univ _ _).mp le_rfl)
theorem chi_trace_sub (g : Graph) (S U : Set g.V) :
    χ (g.sub S).G {x : S | x.val ∈ U} ≤ χ g.G (S ∩ U) := by
  obtain ⟨f,hf,pf⟩ := (chi_le g.G (S ∩ U) _).mp le_rfl
  exact (chi_le _ _ _).mpr ⟨fun x : S => f x,fun (x : S) hx => hf x ⟨x.property,hx⟩,
    fun (x : S) hx (y : S) hy => pf x ⟨x.property,hx⟩ y ⟨y.property,hy⟩⟩
theorem crossTree {I : Type*} {A : I → Type} {F : Graph → Prop} {d h : ℕ}
    (her : ∀ g, F g → ∀ S, F (g.sub S)) (v : Vertex F h) (hd : 2 ≤ d)
    (g : I → Graph) (hg : ∀ i, F (g i)) (U : ∀ i, Set (g i).V)
    (L R : ∀ i, (g i).V → Finset (A i)) (r t e : ℕ)
    (wl : ∀ i x, (L i x).card ≤ r) (wr : ∀ i x, (R i x).card ≤ t)
    (tr : ∀ i a, χ (g i).G {x | x ∈ U i ∧ a ∈ R i x} ≤ e)
    (large : ∀ n, ∃ i, n < χ (g i).G (U i)) :
    ∃ i, ∃ f : Full d h ↪g (g i).G, (∀ u, f u ∈ U i) ∧
      ∀ u : Addr d h, u.val.length = h → ∀ z, u ≠ z → Disjoint (L i (f u)) (R i (f z)) := by
  classical
  obtain ⟨b,hb⟩ := eraseCommon L (fun i S => χ (g i).G (S ∩ U i))
    (fun i => by simp [chi_zero]) r wl (by simpa using large)
  obtain ⟨n,hn⟩ := v d hd (r+t) (b+e)
  obtain ⟨i,Y,D,hy,com,rem⟩ := hb (n+r*e)
  have ny : Y.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    rintro rfl; simp [chi_zero] at hy)
  obtain ⟨x,hx⟩ := ny
  let B := {y | ∃ a ∈ D, y ∈ U i ∧ a ∈ R i y}
  have small : χ (g i).G B ≤ r*e := (chi_cover _ D
    (fun a => {y | y ∈ U i ∧ a ∈ R i y}) e (fun a _ => tr i a)).trans
      (Nat.mul_le_mul_right _ ((Finset.card_le_card (com x hx)).trans (wl i x)))
  let S := (Y ∩ U i) \ B
  have big : n < χ (g i).G S := by
    have sub : Y ∩ U i ⊆ S ∪ B := fun y hy => or_iff_not_imp_right.mpr fun h => ⟨hy,h⟩
    have := (chi_mono _ sub).trans (chi_union (g i).G S B)
    omega
  let J := fun y => (L i y \ D) ∪ R i y
  have wj (y : S) : (J y).card ≤ r+t :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_le_card Finset.sdiff_subset).trans (wl i y)) (wr i y))
  have tj (a : A i) : χ ((g i).sub S).G {y : S | a ∈ J y} ≤ b+e := by
    apply (chi_trace_sub (g i) S {y | a ∈ J y}).trans
    let P := {y | y ∈ Y ∧ a ∈ L i y \ D} ∩ U i
    have hp : χ (g i).G P ≤ b := by
      by_cases ha : a ∈ D
      · simp [P,ha,chi_zero]
      · apply le_trans _ (rem a ha)
        exact chi_mono _ fun y h => ⟨⟨h.1.1,(Finset.mem_sdiff.mp h.1.2).1⟩,h.2⟩
    refine le_trans (chi_mono _ (U := P ∪ {y | y ∈ U i ∧ a ∈ R i y}) ?_)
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
theorem rhoCover {A : Type} (D : Finset A) (S : A → Set p.B) (b : ℕ)
    (h : ∀ a ∈ D, p.ρ (S a) ≤ b) :
    p.ρ {x | ∃ a ∈ D, x ∈ S a} ≤ D.card * b := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    have := p.card ∅
    simpa using this
  | @insert a D ha ih =>
    rw [Finset.card_insert_of_notMem ha,Nat.succ_mul]
    refine le_trans (p.mono (show _ ⊆ {x | ∃ i ∈ D, x ∈ S i} ∪ S a from ?_))
      ((p.subadd _ _).trans (Nat.add_le_add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
        (h a (Finset.mem_insert_self _ _))))
    rintro x ⟨i,hi,hx⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Or.inr hx
    · exact Or.inl ⟨i,hi,hx⟩
def small (W : Set p.B) (U : Set g.V) (e : ℕ) : Prop :=
  χ g.G {x | x ∈ U ∧ e < p.ρ (W ∩ p.support x)} ≤ e
theorem small_mono {W W' : Set p.B} {U U' : Set g.V} {e e' : ℕ}
    (hs : p.small W U e) (hw : W' ⊆ W) (hu : U' ⊆ U) (he : e ≤ e') :
    p.small W' U' e' := by
  unfold small at *
  exact le_trans (chi_mono g.G (S := {x | x ∈ U' ∧ e' < p.ρ (W' ∩ p.support x)}) (U := {x | x ∈ U ∧ e < p.ρ (W ∩ p.support x)}) fun x hx =>
    ⟨hu hx.1,lt_of_le_of_lt he (lt_of_lt_of_le hx.2 (p.mono (Set.inter_subset_inter hw (Set.Subset.refl _))))⟩)
    (hs.trans he)
theorem small_add {W W' : Set p.B} {U : Set g.V} {a b : ℕ}
    (h : p.small W U a) (h' : p.small W' U b) : p.small (W ∪ W') U (a+b) := by
  let S := {x | x ∈ U ∧ a < p.ρ (W ∩ p.support x)}
  let S' := {x | x ∈ U ∧ b < p.ρ (W' ∩ p.support x)}
  unfold small
  refine (chi_mono _ (U := S ∪ S') ?_).trans ((chi_union _ _ _).trans (Nat.add_le_add h h'))
  rintro x ⟨hx,hx'⟩
  rw [Set.union_inter_distrib_right] at hx'
  by_cases ht : a < p.ρ (W ∩ p.support x)
  · exact Or.inl ⟨hx,ht⟩
  · exact Or.inr ⟨hx,by have := p.subadd (W ∩ p.support x) (W' ∩ p.support x); omega⟩
theorem small_add_rows {W : Set p.B} {U U' : Set g.V} {a b : ℕ}
    (h : p.small W U a) (h' : p.small W U' b) : p.small W (U ∪ U') (a+b) := by
  let S := {x | x ∈ U ∧ a < p.ρ (W ∩ p.support x)}
  let S' := {x | x ∈ U' ∧ b < p.ρ (W ∩ p.support x)}
  unfold small
  refine (chi_mono _ (U := S ∪ S') ?_).trans ((chi_union _ _ _).trans (Nat.add_le_add h h'))
  rintro x ⟨hx|hx,he⟩
  · exact Or.inl ⟨hx,by omega⟩
  · exact Or.inr ⟨hx,by omega⟩
theorem privacy {d h K c : ℕ} (hr : 0 < r) (f : Full d h ↪g g.G)
    (rowsOnly : ∀ u, f u ∈ p.X) (D : g.V → Set p.B)
    (sub : ∀ u, D (f u) ⊆ p.support (f u))
    (big : ∀ u, K + Nat.card (Addr d h)*c < p.ρ (D (f u)))
    (bound : ∀ u : Addr d h, u.val.length = h → ∀ z, u ≠ z →
      p.ρ (D (f u) ∩ p.support (f z)) ≤ c) : p.Result d h K := by
  classical
  let := Fintype.ofFinite (Addr d h)
  refine ⟨⟨0,hr⟩,f,fun u => Or.inl (rowsOnly u),?_⟩
  intro u hu
  refine ⟨rowsOnly u,?_⟩
  let S := Set.range f ∩ p.X
  let J := Finset.univ.erase u
  let A := fun z => D (f u) ∩ p.support (f z)
  let E := {b | ∃ z ∈ J, b ∈ A z}
  have he : p.ρ E ≤ Nat.card (Addr d h)*c := by
    apply (p.rhoCover J A c (fun z hz => bound u hu z (Finset.ne_of_mem_erase hz).symm)).trans
    rw [Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_right c (Finset.card_le_univ J)
  have inc : D (f u) ⊆ p.kept S (f u) ∪ E := by
    intro b hb
    apply or_iff_not_imp_right.mpr
    intro hn
    refine ⟨sub u hb,?_⟩
    rintro y ⟨⟨z,rfl⟩,_⟩ ne hy
    exact hn ⟨z,Finset.mem_erase.mpr ⟨fun e => ne (congrArg f e),Finset.mem_univ _⟩,hb,hy⟩
  exact lt_of_not_ge fun hn =>
    (big u).not_ge ((p.mono inc).trans ((p.subadd _ _).trans (Nat.add_le_add hn he)))
end Blocks
structure Description (F : Graph → Prop) (r s t e E : ℕ) where
  g : Graph
  member : F g
  p : Blocks g r
  U : Set g.V
  sub : U ⊆ p.X
  W : Set p.B
  A : Type
  I : p.B → Finset A
  R : g.V → Finset A
  wi : ∀ b, (I b).card ≤ s
  wr : ∀ x, (R x).card ≤ t
  traces : ∀ a, p.small {b | b ∈ W ∧ a ∈ I b} U e ∨
    χ g.G {x | x ∈ U ∧ a ∈ R x} ≤ e
  error : ∀ y ∈ U, p.ρ {b | b ∈ W ∩ p.support y ∧ Disjoint (I b) (R y)} ≤ E
namespace Description
variable {F : Graph → Prop} {r s t e E : ℕ} (j : Description F r s t e E)
def trace (a : j.A) := {b | b ∈ j.W ∧ a ∈ j.I b}
def retain (x : j.g.V) (a : j.A) :=
  j.p.small (j.trace a) j.U e → e < j.p.ρ (j.trace a ∩ j.p.support x)
noncomputable def right (x : j.g.V) : Finset j.A := by
  classical
  exact (j.R x).filter (j.retain x)
noncomputable def left (D : j.g.V → Finset j.p.B) (x : j.g.V) : Finset j.A := by
  classical
  exact ((D x).biUnion j.I).filter (j.retain x)
theorem rightWidth (x : j.g.V) : (j.right x).card ≤ t := by
  classical
  exact (Finset.card_filter_le _ _).trans (j.wr x)
theorem leftWidth (D : j.g.V → Finset j.p.B) {m : ℕ} (w : ∀ x, (D x).card ≤ m)
    (x : j.g.V) : (j.left D x).card ≤ m*s := by
  classical
  exact (Finset.card_filter_le _ _).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_card_nsmul _ _ _ (fun b _ => j.wi b)).trans
      (by simpa using Nat.mul_le_mul_right s (w x))))
theorem rightTrace {Y : Set j.g.V} (hy : Y ⊆ j.U) (a : j.A) :
    χ j.g.G {x | x ∈ Y ∧ a ∈ j.right x} ≤ e := by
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
theorem overlap (D : j.g.V → Finset j.p.B) {x y : j.g.V} (hy : y ∈ j.U)
    (sub : ↑(D x) ⊆ j.W ∩ j.p.support x)
    (dis : Disjoint (j.left D x) (j.right y)) :
    j.p.ρ ((D x : Set j.p.B) ∩ j.p.support y) ≤ E + t*e := by
  classical
  let B := {b | b ∈ j.W ∩ j.p.support y ∧ Disjoint (j.I b) (j.R y)}
  let A := fun a => {b | b ∈ D x ∧ b ∈ j.p.support y ∧ a ∈ j.I b}
  have low : ∀ a ∈ j.R y, j.p.ρ (A a) ≤ e := by
    intro a ha
    by_contra! h
    have ht (z : j.g.V) (hz : A a ⊆ j.trace a ∩ j.p.support z) : j.retain z a :=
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
  let C := {b | ∃ a ∈ j.R y, b ∈ A a}
  have inc : (D x : Set j.p.B) ∩ j.p.support y ⊆ B ∪ C := by
    rintro b ⟨hb,hby⟩
    by_cases h : Disjoint (j.I b) (j.R y)
    · exact Or.inl ⟨⟨(sub hb).1,hby⟩,h⟩
    obtain ⟨a,hb',ha⟩ := Finset.not_disjoint_iff.mp h
    exact Or.inr ⟨a,ha,hb,hby,hb'⟩
  exact (j.p.mono inc).trans ((j.p.subadd B C).trans (Nat.add_le_add (j.error y hy)
    ((j.p.rhoCover _ _ _ low).trans (Nat.mul_le_mul_right _ (j.wr y)))))
end Description
theorem lemma8 {F : Graph → Prop} {d h : ℕ}
    (her : ∀ g, F g → ∀ S, F (g.sub S)) (v : Vertex F h) (hd : 2 ≤ d)
    (r s t e E σ K : ℕ) (hr : 0 < r) (w : ℕ → ℕ) :
    ∃ n, ∀ j : Description F r s t e E, j.p.Regular σ w →
      ¬ j.p.Result d h K → j.p.small j.W j.U n := by
  classical
  let m := K + Nat.card (Addr d h) * (E + t*e)
  by_contra! bad
  choose j reg fail big using fun n => bad (n+m)
  let Y := fun n => {x | x ∈ (j n).U ∧ n+m < (j n).p.ρ ((j n).W ∩ (j n).p.support x)}
  have large (n : ℕ) : n < χ (j n).g.G (Y n) :=
    lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_not_ge (big n))
  have sub (n : ℕ) : Y n ⊆ (j n).U := fun _ h => h.1
  have wit (n : ℕ) (x : (j n).g.V) :
      ∃ D : Finset (j n).p.B, D.card ≤ w m ∧
        (x ∈ Y n → ↑D ⊆ (j n).W ∩ (j n).p.support x ∧ m < (j n).p.ρ D) := by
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
theorem small_exists (W : Set p.B) (U : Set g.V) : ∃ n, p.small W U n :=
  ⟨χ g.G U, chi_mono _ fun _ h => h.1⟩
noncomputable def κ (W : Set p.B) (U : Set g.V) : ℕ := by
  classical
  exact Nat.find (p.small_exists W U)
theorem kappa_le (W : Set p.B) (U : Set g.V) (n : ℕ) :
    p.κ W U ≤ n ↔ p.small W U n := by
  classical
  exact ⟨fun h => p.small_mono (Nat.find_spec (p.small_exists W U))
    (Set.Subset.refl _) (Set.Subset.refl _) h, Nat.find_min' (p.small_exists W U)⟩
theorem kappa_mono {W W' : Set p.B} {U U' : Set g.V} (hw : W ⊆ W') (hu : U ⊆ U') :
    p.κ W U ≤ p.κ W' U' :=
  (p.kappa_le _ _ _).mpr (p.small_mono ((p.kappa_le W' U' _).mp le_rfl) hw hu le_rfl)
theorem kappa_subadd (W W' : Set p.B) (U : Set g.V) :
    p.κ (W ∪ W') U ≤ p.κ W U + p.κ W' U :=
  (p.kappa_le _ _ _).mpr (p.small_add ((p.kappa_le W U _).mp le_rfl)
    ((p.kappa_le W' U _).mp le_rfl))
theorem kappa_subadd_rows (W : Set p.B) (U U' : Set g.V) :
    p.κ W (U ∪ U') ≤ p.κ W U + p.κ W U' :=
  (p.kappa_le _ _ _).mpr (p.small_add_rows ((p.kappa_le W U _).mp le_rfl)
    ((p.kappa_le W U' _).mp le_rfl))
theorem kappa_rows (W : Set p.B) (U : Set g.V) :
    p.κ W U ≤ χ g.G {x | x ∈ U ∧ ∃ b ∈ W, b ∈ p.support x} := by
  apply (p.kappa_le _ _ _).mpr
  apply chi_mono
  rintro x ⟨hx,hx'⟩
  refine ⟨hx,?_⟩
  have hs : (W ∩ p.support x).Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro h
    have hc := p.card (W ∩ p.support x)
    rw [h,Set.ncard_empty] at hc
    rw [h] at hx'
    omega)
  obtain ⟨b,hb,hb'⟩ := hs
  exact ⟨b,hb,hb'⟩
theorem kappa_large (W : Set p.B) (U : Set g.V) (n : ℕ) :
    n < p.κ W U ↔ ∃ Y ⊆ U, n < χ g.G Y ∧ ∀ y ∈ Y, n < p.ρ (W ∩ p.support y) := by
  rw [← not_le,p.kappa_le]
  unfold small
  constructor
  · intro h
    exact ⟨{x | x ∈ U ∧ n < p.ρ (W ∩ p.support x)},fun _ hx => hx.1,lt_of_not_ge h,fun _ hx => hx.2⟩
  · rintro ⟨Y,hy,hn,hρ⟩ h
    exact hn.not_ge ((chi_mono _ (S := Y) (U := {x | x ∈ U ∧ n < p.ρ (W ∩ p.support x)})
      fun x hx => ⟨hy hx,hρ x hx⟩).trans h)
end Blocks
theorem avoidance {F : Graph → Prop} {d h : ℕ}
    (her : ∀ g, F g → ∀ S, F (g.sub S)) (v : Vertex F h) (hd : 2 ≤ d)
    (r s t e E σ K : ℕ) (hr : 0 < r) (w : ℕ → ℕ) :
    ∃ n, ∀ g, F g → ∀ p : Blocks g r, p.Regular σ w → ¬ p.Result d h K →
    ∀ (W : Set p.B) (U : Set g.V), U ⊆ p.X →
    (∀ x ∈ U, n < p.ρ (W ∩ p.support x)) →
    ∀ {A : Type} (J : p.B → Finset A), (∀ b, (J b).card ≤ s) →
    (∀ a, p.κ {b | b ∈ W ∧ a ∈ J b} U ≤ e) →
    χ g.G {x | x ∈ U ∧ ∃ D : Finset A, D.card ≤ t ∧
      p.ρ {b | b ∈ W ∩ p.support x ∧ Disjoint (J b) D} ≤ E} ≤ n := by
  classical
  obtain ⟨n,hn⟩ := lemma8 her v hd r s t e E σ K hr w
  refine ⟨n,?_⟩
  intro g hg p reg fail W U sub big A J width trace
  let Y := {x | x ∈ U ∧ ∃ D : Finset A, D.card ≤ t ∧
    p.ρ {b | b ∈ W ∩ p.support x ∧ Disjoint (J b) D} ≤ E}
  have select (x : g.V) : ∃ D : Finset A, D.card ≤ t ∧ (x ∈ Y →
      p.ρ {b | b ∈ W ∩ p.support x ∧ Disjoint (J b) D} ≤ E) := by
    by_cases hx : x ∈ Y
    · obtain ⟨D,hd,he⟩ := hx.2
      exact ⟨D,hd,fun _ => he⟩
    · exact ⟨∅,by simp,fun h => (hx h).elim⟩
  choose R wr err using select
  let j : Description F r s t e E :=
    ⟨g,hg,p,Y,fun _ hx => sub hx.1,W,A,J,R,width,wr,
      fun a => Or.inl ((p.kappa_le _ _ _).mp
        ((p.kappa_mono (Set.Subset.refl _) (show Y ⊆ U from fun _ hx => hx.1)).trans
          (trace a))),err⟩
  have le := (p.kappa_le W Y n).mpr (hn j reg fail)
  exact le_of_not_gt fun h => le.not_gt ((p.kappa_large W Y n).mpr
    ⟨Y,Set.Subset.refl _,h,fun x hx => big x hx.1⟩)
theorem ramsey {V : Type} (G : SimpleGraph V) (S : Finset V) (k h : ℕ)
    (size : (k+h).choose k ≤ S.card) :
    (∃ A ⊆ S, G.IsNClique (k+1) A) ∨
    (∃ A ⊆ S, A.card = h+1 ∧ G.IsIndepSet A) := by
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
      have up : U ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have down : D ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      by_cases q : (k+(h+1)).choose k ≤ U.card
      · rcases ih U (h+1) q with ⟨A,ha,hc⟩ | ⟨A,ha,hs,hc⟩
        · exact Or.inl ⟨insert x A, Finset.insert_subset hx (ha.trans up),
            hc.insert fun y hy => (Finset.mem_filter.mp (ha hy)).2⟩
        · exact Or.inr ⟨A,ha.trans up,hs,hc⟩
      · rw [show k+1+(h+1) = k+(h+1)+1 by omega,Nat.choose_succ_succ] at size
        have q' : (k+1+h).choose (k+1) ≤ D.card := by
          rw [show k+1+h = k+(h+1) by omega]
          change (k+(h+1)).choose k.succ ≤ D.card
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
theorem paint_of_degree {V : Type} (G : SimpleGraph V) (S : Finset V) (n : ℕ)
    [DecidableRel G.Adj] (degree : ∀ x, (S.filter (G.Adj x)).card < n) :
    Paint G S n := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert x S hx ih =>
    have deg (y : V) : (S.filter (G.Adj y)).card < n :=
      lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.subset_insert x S))) (degree y)
    obtain ⟨f,hf,pf⟩ := ih deg
    let B := (S.filter (G.Adj x)).image f
    have small : B.card < n := lt_of_le_of_lt Finset.card_image_le (deg x)
    obtain ⟨c,hc,hc'⟩ : ∃ c ∈ Finset.range n, c ∉ B := by
      by_contra! h
      have := Finset.card_le_card (show Finset.range n ⊆ B from fun y hy => h y hy)
      rw [Finset.card_range] at this
      omega
    have avoid (y : V) (hy : y ∈ S) (e : G.Adj x y) : c ≠ f y :=
      fun eq => hc' (eq.symm ▸ Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hy,e⟩))
    refine ⟨fun y => if y = x then c else f y,?_,?_⟩
    · intro y hy
      dsimp only
      split
      · exact Finset.mem_range.mp hc
      · exact hf y ((Finset.mem_insert.mp hy).resolve_left ‹_›)
    · intro y hy z hz e
      dsimp only
      split <;> split
      · exact (e.ne (by subst_vars; rfl)).elim
      · subst y; exact avoid z ((Finset.mem_insert.mp hz).resolve_left ‹_›) e
      · subst z; exact (avoid y ((Finset.mem_insert.mp hy).resolve_left ‹_›) e.symm).symm
      · exact pf y ((Finset.mem_insert.mp hy).resolve_left ‹_›) z
          ((Finset.mem_insert.mp hz).resolve_left ‹_›) e
theorem stars (h k : ℕ) : Bound (Full (h+1) 1) k := by
  classical
  refine ⟨(k+h).choose k,?_⟩
  intro V _ G hk free
  let := Fintype.ofFinite V
  apply (chi_univ G _).mp
  apply (chi_le G _ _).mpr
  rw [← Finset.coe_univ]
  apply paint_of_degree
  intro x
  by_contra! ge
  rcases ramsey G _ k h ge with ⟨A,_,hc⟩ | ⟨A,ha,hs,hi⟩
  · exact ((clique_iff G k).mp hk) A hc
  let e : A ≃ Fin (h+1) := Fintype.equivFinOfCardEq (by simpa using hs)
  let y := fun i => (e.symm i).val
  have inj : Function.Injective y := fun i j he => e.symm.injective (Subtype.ext he)
  have ht : Star G (fun _ => (∅ : Finset ℕ)) x (h+1) := by
    refine ⟨y,inj,fun i => ⟨(Finset.mem_filter.mp (ha (e.symm i).property)).2,by simp⟩,?_⟩
    intro i j ne
    exact ⟨(G.isIndepSet_iff.mp hi) (e.symm i).property (e.symm j).property (inj.ne ne),by simp⟩
  obtain ⟨f,_⟩ := starPrivate ht
  exact free ⟨f⟩
theorem countHits {A I : Type} (L : I → Finset A) (S : Finset I) (D : Finset A)
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (L i) (L j))
    (hit : ∀ i ∈ S, ¬ Disjoint (L i) D) : S.card ≤ D.card := by
  classical
  have h (i : S) : ∃ a : D, a.val ∈ L i := by
    obtain ⟨a,ha,hd⟩ := Finset.not_disjoint_iff.mp (hit i i.property)
    exact ⟨⟨a,hd⟩,ha⟩
  choose f hf using h
  apply Finset.card_le_card_of_injective (f := f)
  intro i j e
  by_contra ne
  have hne : i.val ≠ j.val := fun eq => ne (Subtype.ext eq)
  exact Finset.disjoint_left.mp (dis i i.property j j.property hne) (hf i) (by rw [e]; exact hf j)
theorem avoidUsed {A I : Type} (L : I → Finset A) (S : Finset I) (D : Finset A)
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (L i) (L j))
    (d : ℕ) (room : D.card + d ≤ S.card) :
    ∃ B ⊆ S, B.card = d ∧ ∀ i ∈ B, Disjoint (L i) D := by
  classical
  let P := fun i => Disjoint (L i) D
  have h := countHits L (S.filter fun i => ¬ P i) D
    (fun i hi j hj => dis i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have split := S.card_filter_add_card_filter_not P
  obtain ⟨B,hb,he⟩ := Finset.exists_subset_card_eq (s := S.filter P)
    (show d ≤ (S.filter P).card by omega)
  exact ⟨B,hb.trans (Finset.filter_subset _ _),he,fun i hi => (Finset.mem_filter.mp (hb hi)).2⟩
theorem inequality25 {A I : Type} (S : Finset I) (L : I → Finset A) (c : I → A)
    (C E : Finset A) (R : Finset (Finset A)) (a : A) (ha : a ∈ C)
    (missing : ∀ B ∈ R, a ∉ B) (size : ∀ B ∈ R, C.card ≤ B.card)
    (distinct : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≠ c j)
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ b ∈ L i, b ∈ L j → b ∈ C)
    (rep : ∀ i ∈ S, c i ∈ E ∨ ∃ B ∈ R, B ⊆ L i) :
    S.card ≤ R.card + E.card := by
  classical
  let P := fun i => c i ∈ E
  have exc : (S.filter P).card ≤ E.card := by
    apply Finset.card_le_card_of_injOn c
    · exact fun _ hi => (Finset.mem_filter.mp hi).2
    · intro i hi j hj eq
      exact by_contra fun ne => distinct i (Finset.mem_filter.mp hi).1 j
        (Finset.mem_filter.mp hj).1 ne eq
  let Q := S.filter fun i => ¬ P i
  have get (i : Q) : ∃ B : R, B.val ⊆ L i := by
    obtain ⟨hi,hn⟩ := Finset.mem_filter.mp i.property
    obtain ⟨B,hb,h⟩ := (rep i hi).resolve_left hn
    exact ⟨⟨B,hb⟩,h⟩
  choose f hf using get
  have other : Q.card ≤ R.card := by
    apply Finset.card_le_card_of_injective (f := f)
    intro i j eq
    by_contra ne
    have sub : (f i).val ⊆ C := by
      intro b hb
      exact dis i (Finset.mem_filter.mp i.property).1 j (Finset.mem_filter.mp j.property).1
        (fun e => ne (Subtype.ext e)) b (hf i hb) (hf j (by rw [← eq]; exact hb))
    have e := Finset.eq_of_subset_of_card_le sub (size _ (f i).property)
    exact missing _ (f i).property (by rw [e]; exact ha)
  have split := S.card_filter_add_card_filter_not P
  unfold Q at other
  omega
def Sparse (g : Graph) (β : ℕ → ℕ) : Prop :=
  ∀ (S : Set g.V) (t : ℕ),
    χ g.G {x | x ∉ S ∧ 1 ≤ (S ∩ g.G.neighborSet x).ncard ∧
      (S ∩ g.G.neighborSet x).ncard ≤ t} ≤ β t
theorem pullChi {g j : Graph} (f : g.G ↪g j.G) {S : Set g.V} {U : Set j.V}
    (maps : ∀ x ∈ S, f x ∈ U) : χ g.G S ≤ χ j.G U := by
  obtain ⟨c,hc,pc⟩ := (chi_le j.G U _).mp le_rfl
  exact (chi_le _ _ _).mpr ⟨fun x => c (f x),fun x hx => hc _ (maps x hx),
    fun x hx y hy e => pc _ (maps x hx) _ (maps y hy) (f.map_rel_iff.mpr e)⟩
theorem pullSparse {g j : Graph} (f : g.G ↪g j.G) {β : ℕ → ℕ}
    (a : Sparse j β) : Sparse g β := by
  intro S t
  refine le_trans (pullChi f ?_) (a (f '' S) t)
  intro x hx
  have e : f '' (S ∩ g.G.neighborSet x) = (f '' S) ∩ j.G.neighborSet (f x) := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,ha⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,f.map_rel_iff.mpr ha⟩
    · rintro ⟨⟨z,hz,rfl⟩,ha⟩
      exact ⟨z,⟨hz,f.map_rel_iff.mp ha⟩,rfl⟩
  have card := Set.ncard_image_of_injective (S ∩ g.G.neighborSet x) f.injective
  rw [e] at card
  refine ⟨?_,by rw [card]; exact hx.2.1,by rw [card]; exact hx.2.2⟩
  rintro ⟨y,hy,he⟩
  exact hx.1 (f.injective he ▸ hy)
def Ordinary18 {W : Type} (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ g : ℕ → Graph, (∀ n, ¬ T ⊴ (g n).G) → (∀ n, (g n).G.cliqueNum ≤ k) →
    (∀ n, n < χ (g n).G Set.univ) → ∃ β : ℕ → ℕ, ∀ m, ∃ (n : ℕ) (S : Set (g n).V),
      m < χ (g n).G S ∧ Sparse ((g n).sub S) β
theorem subContained (g : Graph) (S : Set g.V) : (g.sub S).G ⊴ g.G :=
  ⟨⟨Function.Embedding.subtype _,Iff.rfl⟩⟩
theorem pullClique {g j : Graph} {k : ℕ} (h : g.G ⊴ j.G)
    (b : j.G.cliqueNum ≤ k) : g.G.cliqueNum ≤ k :=
  (clique_iff _ _).mpr (((clique_iff _ _).mp b).comap h.isContained)
theorem lemma2 {W : Type} {T : SimpleGraph W} {k : ℕ}
    (ordinary : Ordinary18 T k) : Normalization T k := by
  classical
  intro large
  unfold Many at large
  choose g hg hn using large
  obtain ⟨β,hβ⟩ := ordinary g (fun i => (hg i).1) (fun i => (hg i).2) hn
  let F := fun j : Graph => (¬ T ⊴ j.G) ∧ j.G.cliqueNum ≤ k ∧ Sparse j β
  refine ⟨F,β,?_,?_,fun _ h => h.1,fun _ h => h.2.1,fun _ h => h.2.2⟩
  · intro m
    obtain ⟨n,S,hm,hs⟩ := hβ m
    have inc := subContained (g n) S
    exact ⟨(g n).sub S,⟨fun he => (hg n).1 (he.trans inc),
      pullClique inc (hg n).2,hs⟩,by rw [chi_sub]; exact hm⟩
  · intro j hj S
    have inc := subContained j S
    exact ⟨fun he => hj.1 (he.trans inc),pullClique inc hj.2.1,
      pullSparse (Classical.choice inc) hj.2.2⟩
end GS
namespace GS
open SimpleGraph
theorem fromOrdinary18
    (ordinary : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree →
      ∀ k : ℕ, 0 < k → Ordinary18 T k)
    (lists : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree → ListBound T)
    (steps : ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree →
      ∀ k : ℕ, 0 < k → ∀ F β, Normal T k F β → Steps F) : Paper ∧ Registry ∧ Forcing := by
  have reg : Registry := conditionalRegistry (fun T ht k hk => lemma2 (ordinary T ht k hk)) lists steps
  have pap : Paper := compatibility.mpr reg
  exact ⟨pap,reg,forcing_iff.mpr pap⟩
end GS
end Mod_GS

section Mod_Vertex
namespace GS
open SimpleGraph
abbrev EndPt (d h : ℕ) := {x : Addr d h // x.val.length = h}
namespace Layer
variable {d h : ℕ} {V A : Type} {G : SimpleGraph V}
def up (x : Addr d h) : Addr d (h+1) := ⟨x.val,Nat.le_succ_of_le x.property⟩
def child (z : EndPt d h × Fin d) : Addr d (h+1) :=
  ⟨z.2 :: z.1.val.val, by simp [z.1.property]⟩
theorem child_depth (z : EndPt d h × Fin d) : (child z).val.length = h+1 := by
  simp [child,z.1.property]
theorem child_inj : Function.Injective (@child d h) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  exact Prod.ext (Subtype.ext (Subtype.ext (List.cons.inj (congrArg Subtype.val he)).2))
    (List.cons.inj (congrArg Subtype.val he)).1
theorem exact_depth (u : EndPt d (h+1)) : ∃ z, u.val = child z := by
  rcases u with ⟨⟨_ | ⟨a,l⟩,h⟩,hu⟩
  · simp at hu
  have e : l.length = _ := Nat.succ.inj hu
  exact ⟨(⟨⟨l,e.le⟩,e⟩,a),rfl⟩
theorem split (x : Addr d (h+1)) : (∃ y : Addr d h, x = up y) ∨ ∃ z, x = child z := by
  by_cases h' : x.val.length ≤ h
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
theorem graft (f : Full d h ↪g G) (s : EndPt d h × Fin d → V)
    (inj : Function.Injective s)
    (diff : ∀ x z, f x ≠ s z)
    (attach : ∀ x z, G.Adj (f x) (s z) ↔ x = z.1.val)
    (indep : ∀ z w, ¬ G.Adj (s z) (s w)) :
    ∃ f' : Full d (h+1) ↪g G, (∀ x, f' (up x) = f x) ∧ ∀ z, f' (child z) = s z := by
  classical
  let j := fun x : Addr d (h+1) =>
    if hx : x.val.length ≤ h then f ⟨x.val,hx⟩ else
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
end Mod_Vertex

section Mod_Lists
namespace GS
open SimpleGraph
def Local17 {W : Type} (T : SimpleGraph W) : Prop :=
  ∀ a b : ℕ, ∃ n, ∀ (g : Graph), ¬ T ⊴ g.G → ∀ (A : Type) (c : g.V → A)
    (E : g.V → Finset A) (X : Set g.V), (∀ x ∈ X, (E x).card ≤ a) →
    (∀ x ∈ X, ∀ y ∈ X, g.G.Adj x y → c y ∈ E x) →
    (∀ s, χ g.G {x | c x = s} ≤ b) → χ g.G X ≤ n
namespace Lists
open Finset
theorem sample {I : Type} [Fintype I] {k F : ℕ}
    (room : Fintype.card (I × I) * k < F)
    (bad : I → I → Fin F → Fin F → Prop)
    (diag : ∀ i x y, ¬ bad i i x y)
    (low : ∀ i j y, ∀ S : Finset (Fin F), (∀ x ∈ S, bad i j x y) → S.card ≤ k) :
    ∃ f : I → Fin F, ∀ i j, ¬ bad i j (f i) (f j) := by
  classical
  have : NeZero F := ⟨by omega⟩
  let Ω := I → Fin F
  let B := fun p : I × I => univ.filter (fun f : I → Fin F => bad p.1 p.2 (f p.1) (f p.2))
  have bound (p : I × I) : (B p).card * F ≤ Fintype.card (I → Fin F) * k := by
    rcases p with ⟨i,j⟩
    let E := fun y => univ.filter (fun x => bad i j x y)
    let code (y : Fin F) : E y ↪ Fin k := (Fintype.equivFin (E y)).toEmbedding.trans
      (Fin.castLEEmb (by
        rw [Fintype.card_coe]
        exact low i j y _ (fun _ hx => (mem_filter.mp hx).2)))
    let send (z : B (i,j) × Fin F) : (I → Fin F) × Fin k :=
      (Function.update z.1.val i z.2,code (z.1.val j)
        ⟨z.1.val i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp z.1.property).2⟩⟩)
    have inj : Function.Injective send := by
      rintro ⟨⟨f,hf⟩,a⟩ ⟨⟨g,hg⟩,b⟩ h
      have he : Function.update f i a = Function.update g i b := congrArg Prod.fst h
      have eq (l : I) (ne : l ≠ i) : f l = g l := by
        simpa [Function.update_of_ne ne] using congrFun he l
      have ne : j ≠ i := by
        intro e; subst j; exact diag i _ _ (mem_filter.mp hf).2
      have hi : f i = g i := by
        have hh := congrArg Prod.snd h
        dsimp only [send] at hh
        generalize_proofs ha hb at hh
        have aux : ∀ y z, y = z → ∀ (x : E y) (w : E z), code y x = code z w → x.val = w.val := by
          rintro y _ rfl x w h; exact congrArg Subtype.val ((code y).injective h)
        exact aux _ _ (eq j ne) _ _ hh
      exact Prod.ext (Subtype.ext (funext fun l => by
        by_cases e : l = i
        · exact e.symm ▸ hi
        · exact eq l e)) (by simpa using congrFun he i)
    simpa using Fintype.card_le_of_injective send inj
  by_contra! h
  have incl : (univ : Finset (I → Fin F)) ⊆ univ.biUnion B := by
    intro f _
    obtain ⟨i,j,hf⟩ := h f
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  have up := Nat.mul_le_mul_right F ((card_le_card incl).trans card_biUnion_le)
  rw [card_univ,Finset.sum_mul] at up
  apply (Nat.mul_lt_mul_of_pos_left room (Fintype.card_pos (α := I → Fin F))).not_ge
  apply up.trans
  simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
    (Finset.sum_le_card_nsmul (univ : Finset (I × I)) _ _
      (fun i _ => bound i))
variable {W : Type} {T : SimpleGraph W} {r b d h t : ℕ}
structure Data (T : SimpleGraph W) (r b t : ℕ) where
  g : Graph
  free : ¬ T ⊴ g.G
  A : Type
  S : g.V → Finset A
  c : g.V → A
  K : g.V → Finset A
  width : ∀ x, (S x).card ≤ r
  trace : ∀ a, χ g.G {x | a ∈ S x} ≤ b
  hit : ∀ x y, g.G.Adj x y → ¬ Disjoint (S x) (S y)
  label : ∀ x, c x ∈ S x
  own : ∀ x, c x ∈ K x
  cap : ∀ x, (K x).card ≤ t
variable (D : Data T r b t)
def Tree (X : Set D.g.V) (d h : ℕ) := ∃ f : Full d h ↪g D.g.G, (∀ u, f u ∈ X) ∧
  ∀ u : EndPt d h, ∀ v, v ≠ u.val → D.c (f u.val) ∉ D.K (f v)
def Force (T : SimpleGraph W) (r b d h : ℕ) := ∀ t, ∃ n,
  ∀ D : Data T r b t, ∀ X, n < χ D.g.G X → Tree D X d h
abbrev Slot (d h : ℕ) := (EndPt d h × Fin d) ⊕ Addr d h
def Conflict (z : D.g.V) (P : Prop) (y : D.g.V) :=
  D.c y ∈ D.K z ∨ (P ∧ D.g.G.Adj z y)
theorem conflictSize {F k : ℕ} (z : D.g.V) (P : Prop)
    (L : Fin F → D.g.V) (inj : Function.Injective (fun i => D.c (L i)))
    (hb : P → ∀ S : Finset D.g.V, (∀ y ∈ S, (∃ i, y = L i) ∧ D.g.G.Adj z y) → S.card ≤ k)
    (S : Finset (Fin F)) (hs : ∀ i ∈ S, Conflict D z P (L i)) : S.card ≤ t+k := by
  classical
  let Q := fun i => D.c (L i) ∈ D.K z
  rw [← S.card_filter_add_card_filter_not Q]
  apply Nat.add_le_add
  · exact (card_le_card_of_injOn (fun i => D.c (L i))
      (fun _ hi => (mem_filter.mp hi).2) inj.injOn).trans (D.cap z)
  · let B := S.filter (fun i => ¬ Q i)
    have hh (i) (hi : i ∈ B) := (hs i (mem_filter.mp hi).1).resolve_left (mem_filter.mp hi).2
    by_cases hp : P
    · have hi : Function.Injective L := fun i j he => inj (congrArg D.c he)
      rw [← card_image_of_injective B hi]
      apply hb hp
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact ⟨⟨i,rfl⟩,(hh i hi).2⟩
    · have e : B = ∅ := eq_empty_of_forall_notMem fun i hi => hp (hh i hi).1
      exact (show B.card ≤ k from by simp [e])
theorem graftStep {X : Set D.g.V} (f : Full d h ↪g D.g.G)
    (fx : ∀ u, f u ∈ X) {F k : ℕ} (room : Nat.card (Slot d h × Slot d h) * (t+k) < F)
    (L : EndPt d h → Fin F → D.g.V)
    (lx : ∀ u i, L u i ∈ X)
    (ladj : ∀ u i, D.g.G.Adj (f u.val) (L u i))
    (linj : ∀ u, Function.Injective (fun i => D.c (L u i)))
    (ind : ∀ u i j, ¬ D.g.G.Adj (L u i) (L u j))
    (low : ∀ u v, v ≠ u.val → ∀ z, (z = f v ∨ ∃ (w : EndPt d h) (i : Fin F), w.val = v ∧ z = L w i) →
      ∀ S : Finset D.g.V, (∀ y ∈ S, (∃ i, y = L u i) ∧ D.g.G.Adj z y) → S.card ≤ k) :
    Tree D X d (h+1) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  let := Fintype.ofFinite (EndPt d h)
  let := Fintype.ofFinite (Slot d h)
  let bad : Slot d h → Slot d h → Fin F → Fin F → Prop
    | .inl a, .inl c, i, j => a ≠ c ∧ Conflict D (L c.1 j) (c.1.val ≠ a.1.val) (L a.1 i)
    | .inl a, .inr v, i, _ => Conflict D (f v) (v ≠ a.1.val) (L a.1 i)
    | .inr _, _, _, _ => False
  have hl : ∀ a c j, ∀ S : Finset (Fin F), (∀ i ∈ S, bad a c i j) → S.card ≤ t+k := by
    rintro (a|a) (c|c) j S hs
    · exact conflictSize D _ _ _ (linj a.1) (fun he => low a.1 c.1.val he _
        (Or.inr ⟨c.1,j,rfl,rfl⟩)) S (fun i hi => (hs i hi).2)
    · exact conflictSize D _ _ _ (linj a.1) (fun he => low a.1 c he _ (Or.inl rfl)) S hs
    all_goals
      have : S = ∅ := eq_empty_of_forall_notMem fun i hi => hs i hi
      simp [this]
  obtain ⟨s,hs⟩ := sample (by rwa [← Nat.card_eq_fintype_card]) bad
    (by rintro (i|i) x y <;> simp [bad]) hl
  let g (z : EndPt d h × Fin d) := L z.1 (s (.inl z))
  have old (z : EndPt d h × Fin d) (v : Addr d h) :
      ¬ Conflict D (f v) (v ≠ z.1.val) (g z) := hs (.inl z) (.inr v)
  have new (z w : EndPt d h × Fin d) (ne : z ≠ w) :
      ¬ Conflict D (g w) (w.1.val ≠ z.1.val) (g z) :=
    fun he => hs (.inl z) (.inl w) ⟨ne,he⟩
  have inj : Function.Injective g := by
    intro z w e
    exact by_contra fun ne => new z w ne (Or.inl (by rw [e]; exact D.own _))
  have diff (v z) : f v ≠ g z := fun e => old z v (Or.inl (by rw [← e]; exact D.own _))
  have attach (v z) : D.g.G.Adj (f v) (g z) ↔ v = z.1.val := by
    exact ⟨fun e => by_contra fun ne => old z v (Or.inr ⟨ne,e⟩),fun he => he.symm ▸ ladj _ _⟩
  have independent (z w) : ¬ D.g.G.Adj (g z) (g w) := by
    by_cases e : w.1.val = z.1.val
    · have h : w.1 = z.1 := Subtype.ext e
      unfold g
      rw [h]
      exact ind _ _ _
    · exact fun he => new z w (fun eq => e (eq ▸ rfl)) (Or.inr ⟨e,he.symm⟩)
  obtain ⟨f',up,child⟩ := Layer.graft f g inj diff attach independent
  refine ⟨f',?_,?_⟩
  · intro v
    rcases Layer.split v with ⟨a,rfl⟩|⟨a,rfl⟩
    · rw [up]; exact fx a
    · rw [child]; exact lx _ _
  · intro z v ne
    obtain ⟨a,ha⟩ := Layer.exact_depth z
    rw [ha,child]
    rcases Layer.split v with ⟨w,rfl⟩|⟨w,rfl⟩
    · rw [up]; exact fun he => old a w (Or.inl he)
    · rw [child]
      exact fun he => new a w (fun e => ne ((congrArg Layer.child e.symm).trans ha.symm)) (Or.inl he)
structure Rep (X : Set D.g.V) (x : D.g.V) (a m u e : ℕ) where
  R : Finset (Finset D.A)
  E : Finset D.A
  width : R.card ≤ u
  cap : E.card ≤ e
  small : (R.filter fun B => B.card = a).card ≤ m
  size : ∀ B ∈ R, a ≤ B.card ∧ B.card ≤ r
  meet : ∀ B ∈ R, ¬ Disjoint B (D.S x)
  account : ∀ y ∈ X, D.g.G.Adj x y → D.c y ∈ E ∨ ∃ B ∈ R, B ⊆ D.S y
def Pool (X : Set D.g.V) (x : D.g.V) (C : Finset D.A) (Y : Finset D.g.V) :=
  (∀ y ∈ Y, y ∈ X ∧ D.g.G.Adj x y ∧ C ⊆ D.S y) ∧
  ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → D.c y ≠ D.c z ∧ ∀ i ∈ D.S y, i ∈ D.S z → i ∈ C
def Ready (X : Set D.g.V) (x : D.g.V) (a F : ℕ) :=
  ∃ (C : Finset D.A) (p : D.A) (L : Fin F → D.g.V), C.card = a ∧ p ∈ C ∧ p ∈ D.S x ∧
    (∀ i, L i ∈ X ∧ D.g.G.Adj x (L i)) ∧ (∀ i j, ¬ D.g.G.Adj (L i) (L j)) ∧
    Function.Injective (fun i => D.c (L i)) ∧
    ∀ y z, (∃ i, y = L i) → (∃ j, z = L j) → y ≠ z →
      ∀ i ∈ D.S y, i ∈ D.S z → i ∈ C
variable {D} {X : Set D.g.V} {x : D.g.V} {a u e m F : ℕ}
theorem ready_of_pool {C : Finset D.A} {Y : Finset D.g.V}
    (hc : C.card = a) (meet : ¬ Disjoint C (D.S x)) (hy : Pool D X x C Y)
    (big : b*F < Y.card) : Ready D X x a F := by
  classical
  obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp meet
  obtain ⟨c,hc',pc⟩ := (chi_le _ _ _).mp (D.trace p)
  let B := fun i => Y.filter (fun y => c y = i)
  have : ∃ i, F ≤ (B i).card := by
    by_contra! h
    have inc : Y ⊆ (range b).biUnion B := by
      intro y hy'
      exact mem_biUnion.mpr ⟨c y,mem_range.mpr (hc' y ((hy.1 y hy').2.2 hp)),mem_filter.mpr ⟨hy',rfl⟩⟩
    apply big.not_ge
    apply ((card_le_card inc).trans card_biUnion_le).trans
    simpa using (sum_le_card_nsmul (range b) _ F (fun i _ => (h i).le))
  obtain ⟨i,hi⟩ := this
  obtain ⟨Z,hz,sz⟩ := exists_subset_card_eq hi
  let f := (Fintype.equivFinOfCardEq (by simpa using sz : Fintype.card Z = F)).symm
  let L := fun j => (f j).val
  have l (j) : L j ∈ Y ∧ c (L j) = i := mem_filter.mp (hz (f j).property)
  have hl (j) : L j ∈ X ∧ D.g.G.Adj x (L j) ∧ C ⊆ D.S (L j) := hy.1 _ (l j).1
  refine ⟨C,p,L,hc,hp,hp',fun j => ⟨(hl j).1,(hl j).2.1⟩,?_,?_,?_⟩
  · exact fun j k hadj => pc _ ((hl j).2.2 hp) _ ((hl k).2.2 hp) hadj ((l j).2.trans (l k).2.symm)
  · intro j k he
    apply f.injective
    exact Subtype.ext (by_contra fun ne => (hy.2 _ (l j).1 _ (l k).1 ne).1 he)
  · rintro _ _ ⟨j,rfl⟩ ⟨k,rfl⟩ ne
    exact (hy.2 _ (l j).1 _ (l k).1 ne).2
theorem lower (R : Rep D X x a (m+1) u e) (bad : ¬ Ready D X x a F) :
    Nonempty (Rep D X x a m (u+b*F*r) (e+b*F)) := by
  classical
  by_cases cc : ∃ C ∈ R.R, C.card = a
  case neg =>
    have z : (R.R.filter fun B => B.card = a) = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun B h => cc ⟨B,mem_filter.mp h⟩
    exact ⟨⟨R.R,R.E, R.width.trans (Nat.le_add_right _ _), R.cap.trans (Nat.le_add_right _ _),
      by simp [z], R.size,R.meet,R.account⟩⟩
  obtain ⟨C,hc,sz⟩ := cc
  let := Fintype.ofFinite D.g.V
  let K := univ.filter (Pool D X x C)
  have hn : K.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _, by simp [Pool]⟩⟩
  obtain ⟨Y,hY,maximal⟩ := K.exists_max_image Finset.card hn
  have hy := (mem_filter.mp hY).2
  have le : Y.card ≤ b*F := le_of_not_gt fun h => bad (ready_of_pool sz (R.meet C hc) hy h)
  let W := (Y.biUnion D.S) \ C
  let P := (W.image fun i => insert i C).filter fun B => B.card ≤ r
  have hp {B} (hb : B ∈ P) : C ⊆ B ∧ B.card = a+1 ∧ B.card ≤ r := by
    obtain ⟨hi,hs⟩ := mem_filter.mp hb
    obtain ⟨i,hi2,rfl⟩ := mem_image.mp hi
    exact ⟨subset_insert _ _,by rw [card_insert_of_notMem (mem_sdiff.mp hi2).2,sz],hs⟩
  have pc : P.card ≤ b*F*r := by
    apply ((card_filter_le _ _).trans card_image_le).trans
    apply (card_le_card (show W ⊆ Y.biUnion D.S from sdiff_subset)).trans
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul Y _ r (fun y _ => D.width y)).trans
    simpa using Nat.mul_le_mul_right r le
  refine ⟨⟨R.R.erase C ∪ P,R.E ∪ Y.image D.c,?_,?_,?_,?_,?_,?_⟩⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_le_card (erase_subset _ _)).trans R.width) pc)
  · exact (card_union_le _ _).trans (Nat.add_le_add R.cap (card_image_le.trans le))
  · have sub : ((R.R.erase C ∪ P).filter fun B => B.card = a) ⊆
        (R.R.filter fun B => B.card = a).erase C := by
      intro B hb
      obtain ⟨hs,he⟩ := mem_filter.mp hb
      rcases mem_union.mp hs with h|h
      · exact mem_erase.mpr ⟨(mem_erase.mp h).1,mem_filter.mpr ⟨(mem_erase.mp h).2,he⟩⟩
      · exact (Nat.succ_ne_self a ((hp h).2.1.symm.trans he)).elim
    apply (card_le_card sub).trans
    rw [card_erase_of_mem (mem_filter.mpr ⟨hc,sz⟩)]
    have := R.small
    omega
  · intro B hb
    rcases mem_union.mp hb with h|h
    · exact R.size _ (mem_erase.mp h).2
    · exact ⟨by rw [(hp h).2.1]; omega,(hp h).2.2⟩
  · intro B hb
    rcases mem_union.mp hb with h|h
    · exact R.meet _ (mem_erase.mp h).2
    · exact fun he => R.meet C hc (Disjoint.mono_left (hp h).1 he)
  · intro y hyx adj
    rcases R.account y hyx adj with h|⟨B,hb,sub⟩
    · exact Or.inl (mem_union_left _ h)
    by_cases he : B = C
    case neg => exact Or.inr ⟨B,mem_union_left _ (mem_erase.mpr ⟨he,hb⟩),sub⟩
    subst B
    by_cases ex : D.c y ∈ Y.image D.c
    · exact Or.inl (mem_union_right _ ex)
    right
    by_contra fail
    have yn : y ∉ Y := fun h => ex (mem_image_of_mem D.c h)
    have pair (z) (hz : z ∈ Y) : D.c y ≠ D.c z ∧ ∀ i ∈ D.S y, i ∈ D.S z → i ∈ C := by
      refine ⟨fun e => ex (mem_image.mpr ⟨z,hz,e.symm⟩),?_⟩
      intro i hi hj
      by_contra hn
      have wi : i ∈ W := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨z,hz,hj⟩,hn⟩
      have sub' := insert_subset hi sub
      exact fail ⟨insert i C,mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem _ wi,
        (card_le_card sub').trans (D.width _)⟩),sub'⟩
    have ins : Pool D X x C (insert y Y) := by
      constructor
      · intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact ⟨hyx,adj,sub⟩
        · exact hy.1 z hz
      intro z hz w hw ne
      rcases mem_insert.mp hz with rfl|hz2 <;> rcases mem_insert.mp hw with rfl|hw
      · exact (ne rfl).elim
      · exact pair _ hw
      · exact ⟨(pair _ hz2).1.symm,fun i hi hj => (pair _ hz2).2 i hj hi⟩
      · exact hy.2 z hz2 w hw ne
    have hh := maximal (insert y Y) (mem_filter.mpr ⟨mem_univ _,ins⟩)
    rw [card_insert_of_notMem yn] at hh
    omega
noncomputable def roomFor (d h t u e : ℕ) := Nat.card (Slot d h × Slot d h) * (t+(u+e)) + 1
theorem good (ind : Force T r b d h) (t u e : ℕ) :
    ∃ n, ∀ (D : Data T r b t) (X : Set D.g.V) (a m : ℕ)
      (_rec : ∀ x ∈ X, Nonempty (Rep D X x a m u e)),
      ¬ Tree D X d (h+1) →
      χ D.g.G {x | x ∈ X ∧ Ready D X x a (roomFor d h t u e)} ≤ n := by
  classical
  let F := roomFor d h t u e
  obtain ⟨n,hn⟩ := ind (1 + (u*r + F*(u*r)))
  refine ⟨n,?_⟩
  intro D X a m rec no
  let Y := {x | x ∈ X ∧ Ready D X x a F}
  let R (z) := if hz : z ∈ X then (Classical.choice (rec z hz)).R else ∅
  let U := fun z => (R z).biUnion id
  have uw (z) : (U z).card ≤ u*r := by
    by_cases hz : z ∈ X
    · let B := Classical.choice (rec z hz)
      change ((R z).biUnion id).card ≤ u*r
      rw [show R z = B.R by simp [R,hz,B]]
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul B.R _ r (fun C hc => (B.size C hc).2)).trans
      simpa using Nat.mul_le_mul_right r B.width
    · simp [U,R,hz]
  choose C p L hc hp hx hy hi hj hk using fun z : Y => z.property.2
  let q := fun z => if hz : z ∈ Y then p ⟨z,hz⟩ else D.c z
  let P := fun z i => if hz : z ∈ Y then L ⟨z,hz⟩ i else z
  let H := fun z => ({q z} : Finset D.A) ∪ (U z ∪ univ.biUnion fun i => U (P z i))
  have hw (z) : (H z).card ≤ 1 + (u*r + F*(u*r)) := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add (by simp)
    apply (card_union_le _ _).trans
    apply Nat.add_le_add (uw _)
    apply card_biUnion_le.trans
    simpa using (sum_le_card_nsmul (univ : Finset (Fin F)) _ (u*r) (fun i _ => uw (P z i)))
  have ql (z) : q z ∈ D.S z := by
    by_cases hz : z ∈ Y
    · exact (show q z = _ from dif_pos hz).symm ▸ hx ⟨z,hz⟩
    · simpa [q,hz] using D.label z
  let D' : Data T r b (1+(u*r + F*(u*r))) :=
    ⟨D.g,D.free,D.A,D.S,q,H,D.width,D.trace,D.hit,ql,
      fun _ => mem_union_left _ (mem_singleton_self _),hw⟩
  by_contra! ht
  obtain ⟨f,hf,privateL⟩ := hn D' Y ht
  let Z := fun z => (⟨f z,hf z⟩ : Y)
  apply no
  apply graftStep D (k := u+e) f (fun z => (Z z).property.1)
    (Nat.lt_succ_self _) (fun w => L (Z w.val))
    (fun w i => (hy (Z w.val) i).1) (fun w i => (hy (Z w.val) i).2) (fun w => hj (Z w.val)) (fun w => hi (Z w.val))
  intro w v ne z hz S seen
  let W := Z w.val
  have hz' : z ∈ X ∧ p W ∉ U z := by
    have miss : q (f w.val) ∉ H (f v) := privateL w v ne
    rw [show q (f w.val) = p W from dif_pos (hf w.val)] at miss
    rcases hz with rfl|⟨v',i,rfl,rfl⟩
    · exact ⟨(Z v).property.1,fun h => miss (mem_union_right _ (mem_union_left _ h))⟩
    · refine ⟨(hy _ i).1,fun h => miss (mem_union_right _ (mem_union_right _
        (mem_biUnion.mpr ⟨i,mem_univ _,?_⟩)))⟩
      rw [show P (f v'.val) i = L (Z v'.val) i from dif_pos (hf v'.val)]
      exact h
  let B := Classical.choice (rec z hz'.1)
  apply le_trans _ (Nat.add_le_add B.width B.cap)
  apply inequality25 S D.S D.c (C W) B.E B.R (p W) (hp W)
  · intro T hT hh
    apply hz'.2
    exact mem_biUnion.mpr ⟨T,by simpa [R,hz'.1,B] using hT,hh⟩
  · intro T hT
    rw [hc]
    exact (B.size _ hT).1
  · intro y sy z sz ne he
    obtain ⟨i,rfl⟩ := (seen y sy).1
    obtain ⟨j,rfl⟩ := (seen z sz).1
    exact ne (congrArg (L W) (hj W he))
  · intro y sy z sz ne
    exact hk W y z (seen y sy).1 (seen z sz).1 ne
  · intro y sy
    obtain ⟨⟨i,rfl⟩,adj⟩ := seen y sy
    exact B.account _ (hy W i).1 adj
theorem repBound (loc : Local17 T) (ind : Force T r b d h)
    (t a m u e : ℕ) :
    ∃ n, ∀ (D : Data T r b t) (X : Set D.g.V), (∀ x ∈ X, Nonempty (Rep D X x a m u e)) →
      ¬ Tree D X d (h+1) → χ D.g.G X ≤ n := by
  classical
  by_cases stop : r < a
  · obtain ⟨n,hn⟩ := loc e b
    refine ⟨n,?_⟩
    intro D X rep _
    let E (z) := if hz : z ∈ X then (Classical.choice (rep z hz)).E else ∅
    apply hn D.g D.free D.A D.c E
    · intro z hz
      simpa [E,hz] using (Classical.choice (rep z hz)).cap
    · intro z hz y hy hzy
      let B := Classical.choice (rep z hz)
      rcases B.account y hy hzy with h|⟨C,hc,_⟩
      · simpa [E,hz,B] using h
      · exact (stop.not_ge ((B.size C hc).1.trans (B.size C hc).2)).elim
    · intro i
      apply le_trans _ (D.trace i)
      exact chi_mono _ fun z hz => (show D.c z = i from hz) ▸ D.label z
  cases m with
  | zero =>
    obtain ⟨n,hn⟩ := repBound loc ind t (a+1) u u e
    refine ⟨n,?_⟩
    intro D X rep no
    apply hn D X _ no
    intro x hx
    obtain ⟨B⟩ := rep x hx
    refine ⟨⟨B.R,B.E,B.width,B.cap,(card_filter_le _ _).trans B.width,
      fun C hc => ⟨?_,(B.size C hc).2⟩,B.meet,B.account⟩⟩
    refine Nat.lt_of_le_of_ne (B.size C hc).1 ?_
    intro eq
    exact (not_lt_of_ge B.small) (card_pos.mpr ⟨C,mem_filter.mpr ⟨hc,eq.symm⟩⟩)
  | succ m =>
    let F := roomFor d h t u e
    obtain ⟨n,hn⟩ := good ind t u e
    obtain ⟨n',hn'⟩ := repBound loc ind t a m (u+b*F*r) (e+b*F)
    refine ⟨n+n',?_⟩
    intro D X rep no
    let Y := {x | x ∈ X ∧ Ready D X x a F}
    have sub : X ⊆ Y ∪ (X \ Y) := fun x hx => or_iff_not_imp_left.mpr fun hy => ⟨hx,hy⟩
    apply (chi_mono _ sub).trans
    apply (chi_union _ _ _).trans
    apply Nat.add_le_add (hn D X a (m+1) rep no)
    apply hn' D (X \ Y)
    · intro x hx
      have bad : ¬ Ready D X x a F := fun he => hx.2 ⟨hx.1,he⟩
      obtain ⟨B⟩ := lower (Classical.choice (rep x hx.1)) bad
      exact ⟨⟨B.R,B.E,B.width,B.cap,B.small,B.size,B.meet,fun y hy => B.account y hy.1⟩⟩
    · rintro ⟨f,hf,hp⟩
      exact no ⟨f,fun z => (hf z).1,hp⟩
termination_by (r+1-a,m)
theorem forcing (loc : Local17 T) (r b d h : ℕ) : Force T r b d h := by
  classical
  induction h with
  | zero =>
    intro t
    refine ⟨0,?_⟩
    intro D X large
    obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr (show X ≠ ∅ from by
      rintro rfl; simp [chi_zero] at large)
    obtain ⟨f,hf⟩ := point D.g.G x d
    refine ⟨f,fun z => by rw [hf]; exact hx,?_⟩
    intro u v ne
    exact (ne (Subtype.ext ((addressZero v).trans (addressZero u.val).symm))).elim
  | succ h ih =>
    intro t
    obtain ⟨n,hn⟩ := repBound loc ih t 1 r r 0
    refine ⟨n,?_⟩
    intro D X large
    by_contra no
    apply large.not_ge
    apply hn D X _ no
    intro x _
    let R := (D.S x).image (fun i => ({i} : Finset D.A))
    have width : R.card ≤ r := card_image_le.trans (D.width x)
    refine ⟨⟨R,∅,width,by simp,(card_filter_le _ _).trans width,?_,?_,?_⟩⟩
    · intro B hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      simpa using Nat.succ_le_iff.mpr <| (card_pos.mpr (show (D.S x).Nonempty from ⟨i,hi⟩)).trans_le (D.width x)
    · intro B hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact not_disjoint_iff.mpr ⟨i,mem_singleton_self _,hi⟩
    · intro y _ hxy
      obtain ⟨i,hx,hy⟩ := not_disjoint_iff.mp (D.hit x y hxy)
      exact Or.inr ⟨{i},mem_image_of_mem _ hx,singleton_subset_iff.mpr hy⟩
end Lists
open Finset
theorem listBound_of_local17 {W : Type} [Finite W] {T : SimpleGraph W} (ht : T.IsTree)
    (loc : Local17 T) : ListBound T := by
  classical
  let := Fintype.ofFinite W
  let d := Fintype.card W
  have emb := universal ht (Fintype.equivFin W).toEmbedding
  intro r b
  obtain ⟨n,hn⟩ := Lists.forcing loc (r+1) (b+1) d d 1
  refine ⟨n,?_⟩
  intro V A _ G L free width trace hit
  apply (chi_univ G _).mp
  let D : Lists.Data T (r+1) (b+1) 1 :=
    ⟨⟨V,inferInstance,G⟩,free,A ⊕ V,named L,Sum.inr,fun x => {Sum.inr x},
      namedWidth _ width,namedTrace G _ trace,
      fun x y e => by
        obtain ⟨i,hx,hy⟩ := not_disjoint_iff.mp (hit x y e)
        exact not_disjoint_iff.mpr ⟨Sum.inl i,by simp [named,hx],
          by simp [named,hy]⟩,
      fun x => by simp [named],fun x => by simp,fun x => by simp⟩
  by_contra! large
  obtain ⟨f,_⟩ := hn D Set.univ large
  exact free (emb.trans ⟨f⟩)
def Ordered17 {W : Type} (T : SimpleGraph W) : Prop :=
  ∀ a : ℕ, ∃ n : ℕ, ∀ (g : Graph), ¬ T ⊴ g.G → ∀ γ : g.V → ℕ,
    (∀ x y, g.G.Adj x y → γ x ≠ γ y) →
    (∀ x, {k | ∃ y, g.G.Adj x y ∧ γ y = k ∧ k < γ x}.ncard ≤ a) →
    g.G.Colorable n
theorem local_of_ordered17 {W : Type} {T : SimpleGraph W}
    (ordered : Ordered17 T) : Local17 T := by
  classical
  intro a b
  obtain ⟨n,hn⟩ := ordered (a*b)
  refine ⟨n,?_⟩
  intro g free A c E X width acc tr
  choose f bound proper using fun i => (chi_le _ _ _).mp (tr i)
  let tag := fun x => (c x,f (c x) x)
  let := (Set.finite_range tag).fintype
  let q := Fintype.equivFin (Set.range tag)
  let num := Function.extend (Subtype.val : Set.range tag → A × ℕ) (fun u => (q u).val)
    (fun _ => 0)
  have eq (x) : num (tag x) = (q (Set.rangeFactorization tag x)).val :=
    Subtype.val_injective.extend_apply _ _ (Set.rangeFactorization tag x)
  let γ := fun x : X => num (tag x.val)
  apply (chi_le _ _ _).mpr
  apply (paint_iff _ _ _).mpr
  apply hn (g.sub X) (fun h => free (h.trans (subContained _ _))) γ
  · intro x y e he
    change num (tag x.val) = num (tag y.val) at he
    rw [eq,eq] at he
    have h : tag x.val = tag y.val := congrArg Subtype.val (q.injective (Fin.ext he))
    have ec : c x.val = c y.val := congrArg Prod.fst h
    have ec' : f (c x.val) x.val = f (c y.val) y.val := congrArg Prod.snd h
    rw [ec] at ec'
    exact proper _ _ ec _ rfl e ec'
  · intro x
    let B := ((E x.val) ×ˢ range b).image num
    have small : B.card ≤ a*b := card_image_le.trans (by
      rw [card_product,card_range]
      exact Nat.mul_le_mul_right _ (width _ x.property))
    apply le_trans _ small
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Finset.finite_toSet B)
    rintro k ⟨y,e,rfl,_⟩
    exact mem_image_of_mem num (mem_product.mpr
      ⟨acc _ x.property _ y.property e,mem_range.mpr (bound _ _ rfl)⟩)
theorem lemma3 {W : Type} [Finite W] {T : SimpleGraph W} (ht : T.IsTree)
    (ordered : Ordered17 T) : ListBound T :=
  listBound_of_local17 ht (local_of_ordered17 ordered)
end GS
end Mod_Lists

section Mod_Arrows
namespace GS
open SimpleGraph
structure Frame {W : Type} (T : SimpleGraph W) (a : ℕ) where
  g : Graph
  free : ¬ T ⊴ g.G
  γ : g.V → ℕ
  proper : ∀ x y, g.G.Adj x y → γ x ≠ γ y
  lower : ∀ x, {k | ∃ y, g.G.Adj x y ∧ γ y = k ∧ k < γ x}.ncard ≤ a
  D : g.V → g.V → Prop
  rule : ∀ {x y}, D x y ↔ g.G.Adj x y ∧ γ x < γ y ∧
    ∀ z, g.G.Adj z y → γ z < γ y → γ x ≤ γ z
namespace Frame
variable {W : Type} {T : SimpleGraph W} {a : ℕ} (f : Frame T a)
def H : SimpleGraph f.g.V where
  Adj x y := f.D x y ∨ f.D y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := by
    constructor
    intro x h
    exact ((f.rule.mp (h.elim id id)).1.ne rfl)
def dir (e : Bool) (x y : f.g.V) := if e then f.D x y else f.D y x
def sparse (e : Bool) (Y : Set f.g.V) (β : ℕ → ℕ) : Prop :=
  ∀ C ⊆ Y, ∀ t : ℕ, χ f.H {x | x ∈ Y ∧ x ∉ C ∧
    1 ≤ {y | y ∈ C ∧ f.dir e x y}.ncard ∧ {y | y ∈ C ∧ f.dir e x y}.ncard ≤ t} ≤ β t
end Frame
def ProfileBound {W : Type} (T : SimpleGraph W) (a : ℕ) : Prop :=
  ∀ β : ℕ → ℕ, ∃ n, ∀ f : Frame T a, ∀ Y, (∀ e, f.sparse e Y β) → χ f.H Y ≤ n
def Arrow18 {W : Type} (T : SimpleGraph W) (a : ℕ) : Prop :=
  ∀ (e : Bool) (f : ℕ → Frame T a) (X : ∀ i, Set (f i).g.V),
    (∀ i, i < χ (f i).H (X i)) → ∃ β : ℕ → ℕ, ∀ m,
      ∃ i, ∃ Y ⊆ X i, m < χ (f i).H Y ∧ (f i).sparse e Y β
namespace Frame
variable {W : Type} {T : SimpleGraph W} {a : ℕ} (f : Frame T a)
theorem arrowSub : f.H ≤ f.g.G := by
  intro x y h
  rcases h with h|h
  · exact (f.rule.mp h).1
  · exact (f.rule.mp h).1.symm
theorem dir_symm (e : Bool) (x y : f.g.V) : f.dir (!e) x y ↔ f.dir e y x := by
  cases e <;> simp [dir]
theorem adj_iff_dir (e : Bool) (x y : f.g.V) :
    f.H.Adj x y ↔ f.dir e x y ∨ f.dir e y x := by
  cases e <;> simp [dir,H,or_comm]
theorem inducedPath {n : ℕ} (p : Fin (n+1) → f.g.V)
    (step : ∀ i j : Fin (n+1), i.val+1 = j.val → f.D (p i) (p j)) :
    Function.Injective p ∧ ∀ i j : Fin (n+1), i < j →
      (f.g.G.Adj (p i) (p j) ↔ i.val+1 = j.val) := by
  have inc : StrictMono (fun i => f.γ (p i)) :=
    Fin.strictMono_iff_lt_succ.mpr fun i => (f.rule.mp (step i.castSucc i.succ rfl)).2.1
  refine ⟨fun i j h => inc.injective (congrArg f.γ h),?_⟩
  intro i j lt
  refine ⟨fun he => ?_,fun e => (f.rule.mp (step _ _ e)).1⟩
  let k : Fin (n+1) := ⟨j.val-1,by omega⟩
  have prev : k.val+1 = j.val := by dsimp [k]; omega
  have le := (f.rule.mp (step k j prev)).2.2 _ he (inc lt)
  have : ¬ i < k := fun h => le.not_gt (inc h)
  omega
def smaller (x : f.g.V) : Set ℕ :=
  {i | ∃ y, f.g.G.Adj x y ∧ f.γ y = i ∧ i < f.γ x}
theorem finite_smaller (x : f.g.V) : (f.smaller x).Finite := by
  apply (Set.finite_range f.γ).subset
  rintro i ⟨y,_,he,_⟩
  exact ⟨y,he⟩
theorem clique : f.g.G.cliqueNum ≤ a+1 := by
  classical
  obtain ⟨s,hs⟩ := f.g.G.exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  by_cases hn : s.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨x,hx,high⟩ := s.exists_max_image f.γ hn
  have inj : Set.InjOn f.γ (↑(s.erase x) : Set f.g.V) := by
    intro y hy z hz he
    exact by_contra fun ne => f.proper _ _
      (hs.isClique (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hz).2 ne) he
  have sub : (↑((s.erase x).image f.γ) : Set ℕ) ⊆ f.smaller x := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨ne,hy⟩ := Finset.mem_erase.mp hy
    have e := hs.isClique hx hy ne.symm
    exact ⟨y,e,rfl,lt_of_le_of_ne (high y hy) (f.proper _ _ e.symm)⟩
  have h := (Set.ncard_le_ncard sub (f.finite_smaller x)).trans (f.lower x)
  rw [Set.ncard_coe_finset,Finset.card_image_of_injOn inj,Finset.card_erase_of_mem hx] at h
  omega
theorem hClique : f.H.cliqueNum ≤ a+1 :=
  (clique_iff _ _).mpr (((clique_iff _ _).mp f.clique).anti f.arrowSub)
theorem missesLeast {X : Set f.g.V} (ind : ∀ x ∈ X, ∀ y ∈ X, ¬ f.H.Adj x y)
    (x : X) (hne : (f.smaller x).Nonempty) :
    ∃ i ∈ f.smaller x, ∀ y ∈ X, f.g.G.Adj x y → f.γ y ≠ i := by
  classical
  let i := Nat.find hne
  refine ⟨i,Nat.find_spec hne,?_⟩
  intro y hy adj eq
  have hi := Nat.find_spec hne
  obtain ⟨_,_,_,lt⟩ := hi
  have lt' : f.γ y < f.γ x := eq.symm ▸ lt
  apply ind x x.property y hy
  right
  apply f.rule.mpr
  refine ⟨adj.symm,lt',?_⟩
  intro z hz hz'
  rw [eq]
  exact Nat.find_min' hne ⟨z,hz.symm,rfl,hz'⟩
theorem lowerInClass {X : Set f.g.V} (ind : ∀ x ∈ X, ∀ y ∈ X, ¬ f.H.Adj x y)
    (x : X) :
    {i | ∃ y : X, (f.g.G.induce X).Adj x y ∧ f.γ y = i ∧ i < f.γ x}.ncard ≤ a-1 := by
  let S := {i | ∃ y : X, (f.g.G.induce X).Adj x y ∧ f.γ y = i ∧ i < f.γ x}
  have sub : S ⊆ f.smaller x := by
    rintro i ⟨y,he,hc,hi⟩
    exact ⟨y,he,hc,hi⟩
  change S.ncard ≤ _
  by_cases hn : (f.smaller x).Nonempty
  · obtain ⟨i,hi,miss⟩ := f.missesLeast ind x hn
    have strict : S ⊂ f.smaller x := by
      refine ⟨sub,fun he => ?_⟩
      obtain ⟨y,ha,hc,_⟩ := he hi
      exact miss y y.property ha hc
    have := (Set.ncard_lt_ncard strict (f.finite_smaller x)).trans_le (f.lower x)
    omega
  · have e : S = ∅ := Set.eq_empty_of_forall_notMem (fun _ hs => hn ⟨_,sub hs⟩)
    simp [e]
theorem sparse_restrict {e : Bool} {Y Z : Set f.g.V} {β δ : ℕ → ℕ}
    (s : f.sparse e Y β) (sub : Z ⊆ Y) (le : ∀ t, β t ≤ δ t) :
    f.sparse e Z δ := by
  intro C hc t
  apply le_trans _ ((s C (hc.trans sub) t).trans (le t))
  apply chi_mono
  exact fun x hx => ⟨sub hx.1,hx.2⟩
end Frame
variable {W : Type} {T : SimpleGraph W} {a : ℕ}
theorem bothSparse (thinning : Arrow18 T a) (profile : ProfileBound T a) :
    ∃ n : ℕ, ∀ f : Frame T a, χ f.H Set.univ ≤ n := by
  classical
  by_contra! large
  choose f big using large
  obtain ⟨β,hβ⟩ := thinning true f (fun _ => Set.univ) big
  choose j X _ hx s using hβ
  obtain ⟨δ,hδ⟩ := thinning false (fun i => f (j i)) X hx
  obtain ⟨m,hm⟩ := profile (fun t => max (β t) (δ t))
  obtain ⟨i,Y,sub,high,s'⟩ := hδ m
  apply high.not_ge
  apply hm (f (j i)) Y
  intro e
  cases e with
  | false =>
    exact (f (j i)).sparse_restrict s' (Set.Subset.refl _) (fun _ => le_max_right _ _)
  | true =>
    exact (f (j i)).sparse_restrict (s i) sub (fun _ => le_max_left _ _)
def ColourLevel (T : SimpleGraph W) (a : ℕ) : Prop :=
  ∃ n, ∀ f : Frame T a, f.g.G.Colorable n
theorem colourZero (T : SimpleGraph W) : ColourLevel T 0 := by
  refine ⟨1,fun f => ⟨Coloring.mk (fun _ => 0) ?_⟩⟩
  have zero (x y : f.g.V) (adj : f.g.G.Adj x y) (lt : f.γ y < f.γ x) : False := by
    have h : (f.smaller x).Nonempty := ⟨f.γ y,y,adj,rfl,lt⟩
    exact (f.lower x).not_gt ((Set.ncard_pos (f.finite_smaller x)).mpr h)
  intro x y adj
  rcases lt_or_gt_of_ne (f.proper _ _ adj) with h|h
  · exact (zero y x adj.symm h).elim
  · exact (zero x y adj h).elim
theorem colourSucc (prev : ColourLevel T a)
    (bound : ∃ c : ℕ, ∀ f : Frame T (a+1), χ f.H Set.univ ≤ c) :
    ColourLevel T (a+1) := by
  classical
  obtain ⟨n,hn⟩ := prev
  obtain ⟨c,hc⟩ := bound
  refine ⟨c*n,?_⟩
  intro f
  obtain ⟨p,hp,proper⟩ := (chi_le _ _ _).mp (hc f)
  let X := fun i => {x | p x = i}
  have small (i : ℕ) : χ f.g.G (X i) ≤ n := by
    have ind (x) (hx : x ∈ X i) (y) (hy : y ∈ X i) (h : f.H.Adj x y) : False :=
      proper _ trivial _ trivial h (Eq.trans hx (Eq.symm hy))
    let γ := fun x : X i => f.γ x
    let G := f.g.G.induce (X i)
    let F : Frame T a := ⟨f.g.sub (X i),
      fun e => f.free (e.trans (subContained _ _)),γ,fun (x y : X i) e => f.proper x y e,
      fun x => f.lowerInClass ind x,
      fun x y => G.Adj x y ∧ γ x < γ y ∧ ∀ z, G.Adj z y → γ z < γ y → γ x ≤ γ z,
      Iff.rfl⟩
    exact (chi_le _ _ _).mpr ((paint_iff _ _ _).mpr (hn F))
  apply (chi_univ _ _).mp
  have th := chi_cover f.g.G (Finset.range c) X n (fun i _ => small i)
  rw [Finset.card_range] at th
  apply le_trans _ th
  exact chi_mono _ fun x _ => ⟨p x,Finset.mem_range.mpr (hp x trivial),rfl⟩
theorem ordered17 (thinning : ∀ a, 0 < a → Arrow18 T a)
    (profile : ∀ a, 0 < a → ProfileBound T a) : Ordered17 T := by
  have all : ∀ a, ColourLevel T a := by
    intro a
    induction a with
    | zero => exact colourZero T
    | succ a ih =>
      exact colourSucc ih
        (bothSparse (thinning _ (Nat.succ_pos _)) (profile _ (Nat.succ_pos _)))
  intro a
  obtain ⟨n,hn⟩ := all a
  refine ⟨n,?_⟩
  intro g free γ proper lower
  exact hn ⟨g,free,γ,proper,lower,
    fun x y => g.G.Adj x y ∧ γ x < γ y ∧ ∀ z, g.G.Adj z y → γ z < γ y → γ x ≤ γ z,
    Iff.rfl⟩
theorem lists_of_profiles [Finite W] (tree : T.IsTree)
    (thinning : ∀ a, 0 < a → Arrow18 T a)
    (profile : ∀ a, 0 < a → ProfileBound T a) : ListBound T :=
  lemma3 tree (ordered17 thinning profile)
end GS
end Mod_Arrows

section Mod_Ordinary
namespace GS
open SimpleGraph
abbrev O18Rows (g : ℕ → Graph) := ∀ n, Set (g n).V
def O18Rich {g : ℕ → Graph} (X : O18Rows g) : Prop :=
  ∀ m : ℕ, ∃ n, m < χ (g n).G (X n)
def O18Goal (g : ℕ → Graph) : Prop :=
  ∃ β : ℕ → ℕ, ∀ m : ℕ, ∃ (n : ℕ) (S : Set (g n).V),
    m < χ (g n).G S ∧ Sparse ((g n).sub S) β
theorem o18Uniform {g : ℕ → Graph} {X : O18Rows g} (hx : O18Rich X)
    (h : ∀ t, ∃ b, ∀ n (C : Set (g n).V), C ⊆ X n →
      χ (g n).G {x | x ∈ X n ∧ x ∉ C ∧ 1 ≤ (C ∩ (g n).G.neighborSet x).ncard ∧
        (C ∩ (g n).G.neighborSet x).ncard ≤ t} ≤ b) : O18Goal g := by
  classical
  choose β bound using h
  refine ⟨β,fun m => ?_⟩
  obtain ⟨n,hn⟩ := hx m
  refine ⟨n,X n,hn,?_⟩
  intro S t
  let f : ((g n).sub (X n)).G ↪g (g n).G := ⟨Function.Embedding.subtype _,Iff.rfl⟩
  have sub : f '' S ⊆ X n := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  refine le_trans (pullChi (g := (g n).sub (X n)) (j := g n) f ?_)
    (bound t n (f '' S) sub)
  intro x hx'
  have eq : f '' (S ∩ ((g n).sub (X n)).G.neighborSet x) =
      (f '' S) ∩ (g n).G.neighborSet (f x) := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,ha⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,f.map_rel_iff.mpr ha⟩
    · rintro ⟨⟨z,hz,rfl⟩,ha⟩
      exact ⟨z,⟨hz,f.map_rel_iff.mp ha⟩,rfl⟩
  have card := Set.ncard_image_of_injective (S ∩ ((g n).sub (X n)).G.neighborSet x) f.injective
  rw [eq] at card
  refine ⟨x.property,?_,by rw [card]; exact hx'.2.1,by rw [card]; exact hx'.2.2⟩
  rintro ⟨y,hy,he⟩
  exact hx'.1 (f.injective he ▸ hy)
theorem o18Next {g : ℕ → Graph} (no : ¬ O18Goal g) (X : O18Rows g) (hx : O18Rich X) :
    ∃ (b : ℕ) (A Y : O18Rows g), A ≤ X ∧ Y ≤ X ∧ O18Rich Y ∧
      ∀ n, ∀ x ∈ Y n, x ∉ A n ∧ 1 ≤ (A n ∩ (g n).G.neighborSet x).ncard ∧
        (A n ∩ (g n).G.neighborSet x).ncard ≤ b := by
  classical
  have fail := mt (o18Uniform hx) no
  push Not at fail
  obtain ⟨b,hb⟩ := fail
  let B := fun n (S : Set (g n).V) =>
    {x | x ∈ X n ∧ x ∉ S ∧ 1 ≤ (S ∩ (g n).G.neighborSet x).ncard ∧
      (S ∩ (g n).G.neighborSet x).ncard ≤ b}
  have maxC (n : ℕ) : ∃ C ⊆ X n, ∀ S ⊆ X n, χ (g n).G (B n S) ≤ χ (g n).G (B n C) := by
    let H := {S | S ⊆ X n}
    have fin : H.Finite := (Set.toFinite (X n)).powerset
    obtain ⟨C,hC,hmax⟩ := fin.toFinset.exists_max_image (fun S => χ (g n).G (B n S))
      ⟨∅,fin.mem_toFinset.mpr (Set.empty_subset _)⟩
    exact ⟨C,fin.mem_toFinset.mp hC,fun S hS => hmax S (fin.mem_toFinset.mpr hS)⟩
  choose A ha maj using maxC
  refine ⟨b,A,fun n => B n (A n),ha,fun n _ h => h.1,?_,fun _ _ h => h.2⟩
  intro m
  obtain ⟨n,C,hc,hn⟩ := hb m
  exact ⟨n,hn.trans_le (maj n C hc)⟩
theorem o18Thin {g : ℕ → Graph} {X : O18Rows g} (hx : O18Rich X)
    {α : Type} [Fintype α] (f : ∀ n, (g n).V → α) :
    ∃ a, O18Rich (g := g) (fun n => {x | x ∈ X n ∧ f n x = a}) := by
  classical
  by_contra! h
  unfold O18Rich at h
  push Not at h
  choose b hb using h
  let z := Finset.univ.sup b
  obtain ⟨n,hn⟩ := hx ((Finset.univ : Finset α).card * z : ℕ)
  have cover := chi_cover (g n).G Finset.univ (fun a : α => {x | x ∈ X n ∧ f n x = a}) z
    (fun a ha => (hb a n).trans (Finset.le_sup (f := b) ha))
  refine hn.not_ge (le_trans (chi_mono _ ?_) cover)
  exact fun x hx' => ⟨f n x,Finset.mem_univ _,hx',rfl⟩
structure O18Tower (g : ℕ → Graph) where
  X : ℕ → O18Rows g
  A : ℕ → O18Rows g
  b : ℕ → ℕ
  rich : ∀ i, O18Rich (X i)
  nesting : Antitone X
  inside : ∀ i, A i ≤ X i
  layer : ∀ i n, ∀ x ∈ X (i+1) n,
    x ∉ A i n ∧ 1 ≤ (A i n ∩ (g n).G.neighborSet x).ncard ∧
      (A i n ∩ (g n).G.neighborSet x).ncard ≤ b i
abbrev O18History (g : ℕ → Graph) := List (O18Rows g × ℕ)
def O18Play (g : ℕ → Graph) : Prop :=
  ∀ rule : O18History g → O18Rows g → Prop,
    (∀ L Y, O18Rich (g := g) Y → ∃ Z ≤ Y, O18Rich Z ∧ rule L Z) →
    ∃ (t : O18Tower g) (L : ℕ → O18History g), L 0 = [] ∧
      ∀ i, L (i+1) = (t.A i,t.b i) :: L i ∧ rule (L (i+1)) (t.X (i+1))
theorem o18Tower {g : ℕ → Graph} (start : ∀ n, n < χ (g n).G Set.univ)
    (no : ¬ O18Goal g) : O18Play g := by
  classical
  intro rule thin
  let D := {X : O18Rows g // O18Rich X} × O18History g
  have step (X : D) :
      ∃ (Z : D) (b : ℕ) (A : O18Rows g), A ≤ X.1.val ∧ Z.1.val ≤ X.1.val ∧
        (Z.2 = (A,b) :: X.2 ∧ rule Z.2 Z.1.val) ∧
        ∀ n, ∀ x ∈ Z.1.val n, x ∉ A n ∧ 1 ≤ (A n ∩ (g n).G.neighborSet x).ncard ∧
          (A n ∩ (g n).G.neighborSet x).ncard ≤ b := by
    obtain ⟨b,A,Y,ha,hy,hY,h⟩ := o18Next no _ X.1.property
    obtain ⟨Z,hz,hZ,r⟩ := thin ((A,b)::X.2) Y hY
    exact ⟨(⟨Z,hZ⟩,(A,b)::X.2),b,A,ha,hz.trans hy,⟨rfl,r⟩,fun n x hx => h n x (hz n hx)⟩
  let base : D := (⟨fun _ => Set.univ,fun n => ⟨n,start n⟩⟩,[])
  let X : ℕ → D := Nat.rec base fun _ x => (step x).choose
  choose b A ha le r h using fun i => (step (X i)).choose_spec
  exact ⟨⟨fun i => (X i).1.val,A,b,fun i => (X i).1.property,
    antitone_nat_of_succ_le le,ha,h⟩,fun i => (X i).2,rfl,r⟩
theorem o18Separated {g : ℕ → Graph} (t : O18Tower g)
    {i j : ℕ} (h : i < j) (n : ℕ) :
    Disjoint (t.A i n) (t.A j n) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  exact (t.layer i n x (t.nesting h n (t.inside j n hy))).1 hx
theorem o18Maps {g : ℕ → Graph} (t : O18Tower g) :
    ∃ f : ∀ (_ : ℕ) (n : ℕ), (g n).V → (g n).V,
      ∀ i n, ∀ x ∈ t.X (i+1) n, f i n x ∈ t.A i n ∧ (g n).G.Adj x (f i n x) := by
  classical
  have ex (i n : ℕ) (x : (g n).V) : ∃ y : (g n).V,
      x ∈ t.X (i+1) n → y ∈ t.A i n ∧ (g n).G.Adj x y := by
    by_cases hx : x ∈ t.X (i+1) n
    · have pos := (t.layer i n x hx).2.1
      obtain ⟨y,ha,he⟩ := Set.nonempty_iff_ne_empty.mpr
        (show t.A i n ∩ (g n).G.neighborSet x ≠ ∅ by
          intro e
          rw [e, Set.ncard_empty] at pos
          omega)
      exact ⟨y,fun _ => ⟨ha,he⟩⟩
    · exact ⟨x,fun h => (hx h).elim⟩
  choose f hf using ex
  exact ⟨f,hf⟩
structure O18Gaps where
  D : ℕ → ℕ → ℕ → Prop
  one : ∀ i j, i < j → D i j 1
  b : ℕ → ℕ
  bounded : ∀ i j, i < j → ∀ P : Finset ℕ, (∀ p ∈ P, D i j p) → P.card ≤ b i
def O18Often (A : Set ℕ) : Prop := ∀ n : ℕ, ∃ j ∈ A, n < j
theorem o18Gap (a : O18Gaps) (i : ℕ) (A : Set ℕ) (large : O18Often A) :
    ∃ (p : ℕ) (B : Set ℕ), 0 < p ∧ B ⊆ A ∧ O18Often B ∧
      (∀ j ∈ B, i < j ∧ a.D i j p) ∧
      ∀ q, p < q → ∃ m : ℕ, ∀ j ∈ B, m < j → ¬ a.D i j q := by
  classical
  let V := fun P : Finset ℕ => {j | j ∈ A ∧ i < j ∧ ∀ p ∈ P, a.D i j p}
  let good := fun n => ∃ P : Finset ℕ, P.card = n ∧ O18Often (V P)
  have init : good 1 := by
    refine ⟨{1},rfl,fun n => ?_⟩
    obtain ⟨j,hj,hn⟩ := large (max i n)
    have ij : i < j := by omega
    exact ⟨j,⟨hj,ij,by simpa using a.one i j ij⟩,by omega⟩
  have stop : ∃ n, good n ∧ ¬ good (n+1) ∧ 1 ≤ n := by
    by_contra! cont
    have all (k : ℕ) : good (k+1) := by
      induction k with
      | zero => exact init
      | succ k ih => exact by_contra fun no => (cont _ ih no).not_ge (by omega)
    obtain ⟨P,hp,hh⟩ := all (a.b i)
    obtain ⟨j,⟨_,ij,hj⟩,_⟩ := hh i
    have := a.bounded i j ij P hj
    omega
  obtain ⟨n,⟨P,hp,hh⟩,hn,he⟩ := stop
  have pne : P.Nonempty := Finset.card_pos.mp (by omega)
  let p := P.max' pne
  have high : 1 ≤ p := by
    by_contra! h
    have no : 1 ∉ P := fun h1 => h.not_ge (Finset.le_max' _ _ h1)
    apply hn
    refine ⟨insert 1 P,by rw [Finset.card_insert_of_notMem no,hp],fun m => ?_⟩
    obtain ⟨j,⟨hj,ij,hg⟩,hm⟩ := hh m
    exact ⟨j,⟨hj,ij,by simpa using And.intro (a.one i j ij) hg⟩,hm⟩
  refine ⟨p,V P,high,fun _ h => h.1,hh,fun j h => ⟨h.2.1,h.2.2 p (P.max'_mem pne)⟩,?_⟩
  intro q hq
  by_contra! bad
  have nq : q ∉ P := fun h => hq.not_ge (Finset.le_max' _ _ h)
  apply hn
  refine ⟨insert q P,by rw [Finset.card_insert_of_notMem nq,hp],fun m => ?_⟩
  obtain ⟨j,⟨hj,ij,hg⟩,hm,hd⟩ := bad m
  exact ⟨j,⟨hj,ij,by simpa using And.intro hd hg⟩,hm⟩
structure O18Path (a : O18Gaps) (h : ℕ) where
  i : ℕ → ℕ
  j : ℕ → ℕ
  t : ℕ → ℕ
  last : t h = 0
  between : ∀ l, l < h → i l < j l ∧ j l < i (l+1)
  lower : ∀ l m, l < m → m ≤ h → t m < t l
  edges : ∀ l m, l < m → m ≤ h → (a.D (i l) (i m) (t l - t m) ↔ m = l+1)
  aux : ∀ l, l < h → a.D (i l) (j l) (t l - t (l+1))
def O18Reservoir {a : O18Gaps} {h : ℕ} (x : O18Path a h) (A : Set ℕ) : Prop :=
  O18Often A ∧ ∀ l, l < h → ∀ q : ℕ, 0 < q → ∃ m, ∀ j ∈ A,
    m < j → ¬ a.D (x.i l) j (x.t l + q)
theorem o18Path (a : O18Gaps) (h : ℕ) : ∃ (x : O18Path a h) (A : Set ℕ),
    O18Reservoir x A := by
  classical
  induction h with
  | zero =>
    exact ⟨⟨fun _ => 0,fun _ => 0,fun _ => 0,rfl,by omega,by omega,by omega,by omega⟩,
      Set.univ,fun n => ⟨n+1,trivial,Nat.lt_succ_self _⟩,by omega⟩
  | succ h ih =>
    obtain ⟨x,A,ha,old⟩ := ih
    obtain ⟨p,B,hp,sub,hb,hnew,hfin⟩ := o18Gap a (x.i h) A ha
    choose M hm using fun l : Fin h => old l l.isLt p hp
    obtain ⟨u,hu,_⟩ := hb 0
    obtain ⟨v,hv,vbig⟩ := hb (max u (Finset.univ.sup M))
    let i := fun l => if l ≤ h then x.i l else v
    let j := fun l => if l < h then x.j l else u
    let t := fun l => if l ≤ h then x.t l + p else 0
    have last : t (h+1) = 0 := by simp [t]
    have inter (l : ℕ) (hl : l < h+1) : i l < j l ∧ j l < i (l+1) := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with he | rfl
      · simpa [i,j,he,he.le,show l+1 ≤ h from he] using x.between l he
      · simp [i,j,(hnew u hu).1,show u < v by omega]
    have lower (l m : ℕ) (hl : l < m) (hm' : m ≤ h+1) : t m < t l := by
      by_cases low : m ≤ h
      · simpa [t,low,hl.le.trans low] using x.lower l m hl low
      · have em : m = h+1 := by omega
        rw [em,last]
        simp only [t,if_pos (show l ≤ h by omega)]
        omega
    have edges (l m : ℕ) (hl : l < m) (hm' : m ≤ h+1) :
        a.D (i l) (i m) (t l - t m) ↔ m = l+1 := by
      by_cases low : m ≤ h
      · simp only [i,t,if_pos low,if_pos (hl.le.trans low),Nat.add_sub_add_right]
        exact x.edges l m hl low
      · have em : m = h+1 := by omega
        rw [em,last,Nat.sub_zero]
        simp only [i,t,if_pos (show l ≤ h by omega),if_neg (Nat.not_succ_le_self h)]
        rcases Nat.lt_or_eq_of_le (show l ≤ h by omega) with he | rfl
        · have bound : M ⟨l,he⟩ ≤ Finset.univ.sup M := Finset.le_sup (f := M) (Finset.mem_univ _)
          exact iff_of_false (hm ⟨l,he⟩ v (sub hv) (by omega)) (by omega)
        · simp [x.last,(hnew v hv).2]
    have aux (l : ℕ) (hl : l < h+1) : a.D (i l) (j l) (t l - t (l+1)) := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with he | rfl
      · simp only [i,j,t,if_pos he.le,if_pos he,if_pos (show l+1 ≤ h from he),
          Nat.add_sub_add_right]
        exact x.aux l he
      · simp [i,j,t,x.last,(hnew u hu).2]
    refine ⟨⟨i,j,t,last,inter,lower,edges,aux⟩,B,hb,?_⟩
    intro l hl q hq
    change ∃ m, ∀ z ∈ B, m < z → ¬ a.D (i l) z (t l + q)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with he | rfl
    · obtain ⟨m,em⟩ := old l he (p+q) (by omega)
      refine ⟨m,fun z hz hm' => ?_⟩
      simpa only [i,t,if_pos he.le,Nat.add_assoc] using em z (sub hz) hm'
    · simpa [i,t,x.last] using hfin (p+q) (by omega)
structure O18Words (k h : ℕ) where
  V : Type
  G : SimpleGraph V
  clique : G.CliqueFree (k+1)
  c : ℕ → ℕ → V
  distinct : ∀ i j t u, c i t = c j u → i = j
  f : ℕ → V → V
  arrow : ∀ i j t, i < j → G.Adj (c j t) (f i (c j t))
  step : ∀ i j t, i < j → f i (c j t) = c i (t+1)
  shiftEq : ∀ i t u, c i t = c i u → c i (t+1) = c i (u+1)
  shiftAdj : ∀ i j t u, G.Adj (c j t) (c i u) ↔ G.Adj (c j (t+1)) (c i (u+1))
  ord : V → V → Prop
  ltNe : ∀ x y, ord x y → x ≠ y
  trans : ∀ x y z, ord x y → ord y z → ord x z
  compare : ∀ i t, c i t ≠ c i (t+1) → ord (c i t) (c i (t+1)) ∨ ord (c i (t+1)) (c i t)
  shiftOrd : ∀ i t u, ord (c i t) (c i u) → ord (c i (t+1)) (c i (u+1))
  b : ℕ → ℕ
  cap : ∀ i j, i < j → ∀ P : Finset ℕ, Set.InjOn (c i) P →
    (∀ p ∈ P, G.Adj (c j 0) (c i p)) → P.card ≤ b i
  forced : ∀ i t : ℕ → ℕ,
    (∀ l, l < h → i l < i (l+1)) →
    (∀ l m, l < m → m ≤ h → t m < t l) →
    (∀ l m, l < m → m ≤ h → (G.Adj (c (i m) (t m)) (c (i l) (t l)) ↔ m = l+1)) →
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      G.Adj (c j (t (l+1))) (c (i l) (t l)) →
      f j (c (i (l+1)) (t (l+1))) = c j (t (l+1)+1) →
      c j (t (l+1)) = c j (t (l+1)+1)
theorem o18Rotate {k h : ℕ} (w : O18Words k h) (i t u : ℕ)
    (lt : t < u) (eq : w.c i t = w.c i u) : w.c i t = w.c i (t+1) := by
  by_contra ne
  rcases w.compare i t ne with up | down
  · have rise (s : ℕ) (hs : t < s) : w.ord (w.c i t) (w.c i s) := by
      induction hs with
      | refl => exact up
      | @step s _ ih => exact w.trans _ _ _ up (w.shiftOrd i t s ih)
    exact w.ltNe _ _ (rise u lt) eq
  · have fall (s : ℕ) (hs : t < s) : w.ord (w.c i s) (w.c i t) := by
      induction hs with
      | refl => exact down
      | @step s _ ih => exact w.trans _ _ _ (w.shiftOrd i s t ih) down
    exact w.ltNe _ _ (fall u lt) eq.symm
theorem o18Stable {k h : ℕ} (w : O18Words k h) (i t u : ℕ)
    (lt : t < u) (eq : w.c i t = w.c i u) :
    ∀ s, t ≤ s → w.c i s = w.c i (s+1) := by
  intro s hs
  induction hs with
  | refl => exact o18Rotate w i t u lt eq
  | step _ ih => exact w.shiftEq i _ _ ih
theorem o18DistinctTail {k h : ℕ} (w : O18Words k h) :
    ∃ N, ∀ i : ℕ, N ≤ i → Function.Injective (w.c i) := by
  classical
  let B := {i | ¬ Function.Injective (w.c i)}
  have bound : B.Finite := by
    by_contra bad
    obtain ⟨S,sub,card⟩ := Set.Infinite.exists_subset_card_eq bad (k+1)
    have stage (i : S) : ∃ t, ∀ s, t ≤ s → w.c i s = w.c i (s+1) := by
      have nb : ¬ Function.Injective (w.c i) := sub i.property
      unfold Function.Injective at nb
      push Not at nb
      obtain ⟨x,y,e,ne⟩ := nb
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact ⟨x,o18Stable w i x y lt e⟩
      · exact ⟨y,o18Stable w i y x gt e.symm⟩
    choose start stable using stage
    let t := Finset.univ.sup start
    let c := fun i => w.c i t
    have inject : Function.Injective c := fun _ _ e => w.distinct _ _ _ _ e
    have edge (i j : ℕ) (hi : i ∈ S) (ij : i < j) : w.G.Adj (c j) (c i) := by
      have step := w.arrow i j t ij
      rw [w.step _ _ _ ij,← stable ⟨i,hi⟩ t (Finset.le_sup (f := start) (Finset.mem_univ _))] at step
      exact step
    apply w.clique (S.image c)
    refine ⟨?_,by rw [Finset.card_image_of_injective _ inject,card]⟩
    intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg c e)) with lt | gt
    · exact (edge i j hi lt).symm
    · exact edge j i hj gt
  let M := bound.toFinset.sup id
  refine ⟨M+1,fun i hi => ?_⟩
  by_contra b
  have le : i ≤ M := Finset.le_sup (f := id) (bound.mem_toFinset.mpr b)
  omega
theorem o18Translate {k h : ℕ} (w : O18Words k h) (i j s t : ℕ) (le : s ≤ t) :
    w.G.Adj (w.c j s) (w.c i t) ↔ w.G.Adj (w.c j 0) (w.c i (t-s)) := by
  induction s generalizing t with
  | zero => simp
  | succ s ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [← w.shiftAdj, Nat.succ_sub_succ_eq_sub]
      exact ih t (by omega)
theorem o18Impossible {k h : ℕ} (w : O18Words k h) : False := by
  obtain ⟨N,tail⟩ := o18DistinctTail w
  let a : O18Gaps := {
    D := fun i j p => w.G.Adj (w.c (N+j) 0) (w.c (N+i) p)
    one := by
      intro i j ij
      have lt : N+i < N+j := by omega
      have edge := w.arrow (N+i) (N+j) 0 lt
      rw [w.step _ _ _ lt] at edge
      exact edge
    b := fun i => w.b (N+i)
    bounded := fun i j ij P mem => w.cap _ _ (by omega) P
      (tail (N+i) (by omega)).injOn mem }
  obtain ⟨x,_,_⟩ := o18Path a h
  let i := fun l => N + x.i l
  have mono (l : ℕ) (hl : l < h) : i l < i (l+1) :=
    Nat.add_lt_add_left ((x.between l hl).1.trans (x.between l hl).2) _
  have edges (l m : ℕ) (hl : l < m) (hm : m ≤ h) :
      w.G.Adj (w.c (i m) (x.t m)) (w.c (i l) (x.t l)) ↔ m = l+1 :=
    (o18Translate w _ _ _ _ (x.lower l m hl hm).le).trans (x.edges l m hl hm)
  obtain ⟨l,hl,force⟩ := w.forced i x.t mono x.lower edges
  have left : i l < N + x.j l := Nat.add_lt_add_left (x.between l hl).1 _
  have right : N + x.j l < i (l+1) := Nat.add_lt_add_left (x.between l hl).2 _
  have e := (o18Translate w (i l) (N+x.j l) _ _
    (x.lower l (l+1) (Nat.lt_succ_self _) hl).le).mpr (x.aux l hl)
  have collapse := force _ left right e (w.step _ _ _ right)
  exact Nat.ne_of_lt (Nat.lt_succ_self _) (tail _ (Nat.le_add_right _ _) collapse)
def O18Middle {W : Type} (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ g : ℕ → Graph, (∀ n, ¬ T ⊴ (g n).G) → (∀ n, (g n).G.cliqueNum ≤ k) →
    O18Play g → ∃ h : ℕ, Nonempty (O18Words k h)
theorem ordinary18FromMiddle {W : Type} {T : SimpleGraph W} {k : ℕ}
    (middle : O18Middle T k) : Ordinary18 T k := by
  intro g free clique large
  change O18Goal g
  by_contra bad
  obtain ⟨h,⟨w⟩⟩ := middle g free clique (o18Tower large bad)
  exact o18Impossible w
theorem o18PlayTests {g : ℕ → Graph} (play : O18Play g)
    (colors : O18History g → Type) [∀ L, Fintype (colors L)]
    (tests : ∀ L n, (g n).V → colors L) :
    ∃ (t : O18Tower g) (L : ℕ → O18History g), L 0 = [] ∧ ∀ i,
      L (i+1) = (t.A i,t.b i) :: L i ∧
      ∃ a : colors (L (i+1)), ∀ n, ∀ x ∈ t.X (i+1) n, tests (L (i+1)) n x = a := by
  apply play (fun L X => ∃ a : colors L, ∀ n, ∀ x ∈ X n, tests L n x = a)
  intro L Y hY
  obtain ⟨a,r⟩ := o18Thin hY (tests L)
  exact ⟨fun n => {x | x ∈ Y n ∧ tests L n x = a},fun n _ h => h.1,r,a,fun _ _ h => h.2⟩
end GS
end Mod_Ordinary

section Mod_OrdinaryMore
namespace GS
open SimpleGraph
def O18Inc (P : List ℕ) := P.Pairwise (· < ·)
structure O18Alphabet (k h : ℕ) where
  V : Type
  G : SimpleGraph V
  clique : G.CliqueFree (k+1)
  v : List ℕ → V
  f : ℕ → V → V
  ext : ℕ → V → V
  distinct : ∀ i j P Q, O18Inc (i::P) → O18Inc (j::Q) → v (i::P) = v (j::Q) → i = j
  arrow : ∀ i P, O18Inc (i::P) → G.Adj (v P) (f i (v P))
  cons : ∀ i P, O18Inc (i::P) → f i (v P) = v (i::P)
  append : ∀ P e, O18Inc (P ++ [e]) → ext e (v P) = v (P ++ [e])
  ord : V → V → Prop
  ltNe : ∀ x y, ord x y → x ≠ y
  trans : ∀ x y z, ord x y → ord y z → ord x z
  compare : ∀ x y, x ≠ y → ord x y ∨ ord y x
  shiftOrd : ∀ P Q e, O18Inc (P ++ [e]) → O18Inc (Q ++ [e]) →
    ord (v P) (v Q) → ord (ext e (v P)) (ext e (v Q))
  shiftAdj : ∀ P Q e, O18Inc (P ++ [e]) → O18Inc (Q ++ [e]) →
    (G.Adj (v P) (v Q) ↔ G.Adj (ext e (v P)) (ext e (v Q)))
  b : ℕ → ℕ
  cap : ∀ i Q, O18Inc Q → (∀ j ∈ Q, i < j) →
    ∀ S : Finset V, (∀ x ∈ S, ∃ U, O18Inc (i::U) ∧ v (i::U) = x) →
      (∀ x ∈ S, G.Adj (v Q) x) → S.card ≤ b i
  forced : ∀ (i : ℕ → ℕ) (P : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ),
    (∀ l, l < h → i l < i (l+1)) →
    (∀ l, O18Inc (i l :: P l)) → (∀ l j, O18Inc (j :: W l j)) →
    (∀ l m, l < m → m ≤ h →
      (G.Adj (v (i m :: P m)) (v (i l :: P l)) ↔ m = l+1)) →
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      G.Adj (v (j :: W l j)) (v (i l :: P l)) →
      ∃ m, ∀ e, m ≤ e →
        f j (v (i (l+1) :: P (l+1))) = ext e (v (j :: W l j)) →
        v (j :: W l j) = ext e (v (j :: W l j))
structure O18Edge {k h : ℕ} (a : O18Alphabet k h) where
  U : List ℕ
  Q : List ℕ
  inc : O18Inc (0 :: U)
  incQ : O18Inc (0 :: Q)
  dis : U.Disjoint Q
  sibling : U = [] → ∃ q, Q = [q]
  reindex : ∀ σ : ℕ → ℕ, StrictMono σ →
    a.G.Adj (a.v (Q.map σ)) (a.v ((0 :: U).map σ))
  transfer : ∀ (i j x y z t : ℕ) (L R M N : List ℕ),
    L.length + 1 + R.length = U.length →
    L.length = M.length → R.length = N.length →
    x ≠ y → z ≠ t →
    O18Inc (i :: (L ++ x :: R)) → O18Inc (i :: (L ++ y :: R)) →
    O18Inc (j :: (M ++ z :: N)) → O18Inc (j :: (M ++ t :: N)) →
    a.v (i :: (L ++ x :: R)) = a.v (i :: (L ++ y :: R)) →
    a.v (j :: (M ++ z :: N)) = a.v (j :: (M ++ t :: N))
theorem o18IncMap {P : List ℕ} (hp : O18Inc P) {σ : ℕ → ℕ} (mono : StrictMono σ) :
    O18Inc (P.map σ) := by
  unfold O18Inc at *
  rw [List.pairwise_map]
  exact hp.imp (fun lt => mono lt)
theorem o18Prepend {i j : ℕ} {P : List ℕ} (lt : i < j) (h : O18Inc (j::P)) :
    O18Inc (i::j::P) := by
  apply List.pairwise_cons.mpr
  refine ⟨?_,h⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | tail
  · exact lt
  · exact lt.trans ((List.pairwise_cons.mp h).1 _ tail)
theorem o18Extend {P : List ℕ} (inc : O18Inc P) {e : ℕ} (big : ∀ x ∈ P, x < e) :
    O18Inc (P ++ [e]) := by
  exact List.pairwise_append.mpr ⟨inc,List.pairwise_singleton _ _,by simpa using big⟩
theorem o18Extension (P Q : List ℕ) (hp : O18Inc P) (hq : O18Inc Q) (n : ℕ) :
    ∃ e, n ≤ e ∧ O18Inc (P ++ [e]) ∧ O18Inc (Q ++ [e]) := by
  let M := (P ++ Q).toFinset.sup id
  have big (x : ℕ) (hx : x ∈ P ++ Q) : x < M + n + 1 :=
    Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := id) (List.mem_toFinset.mpr hx))
      (Nat.le_add_right _ _))
  exact ⟨M+n+1,by omega,o18Extend hp (fun x hx => big _ (List.mem_append_left _ hx)),
    o18Extend hq (fun x hx => big _ (List.mem_append_right _ hx))⟩
variable {k h : ℕ} {a : O18Alphabet k h}
theorem o18Nonsibling (E : O18Edge a) : 0 < E.U.length := by
  classical
  by_contra! bad
  have en := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bad)
  obtain ⟨q,hq⟩ := E.sibling en
  have qpos : 0 < q := (List.pairwise_cons.mp E.incQ).1 q (by simp [hq])
  let v := fun n => a.v [n*q]
  have inj : Function.Injective v := by
    intro i j he
    have eq : i*q = j*q := a.distinct _ _ _ _ (List.pairwise_singleton _ _)
      (List.pairwise_singleton _ _) he
    exact Nat.eq_of_mul_eq_mul_right qpos eq
  have edge (i j : ℕ) (ij : i < j) : a.G.Adj (v j) (v i) := by
    let σ := fun n => i*q + n*(j-i)
    have mono : StrictMono σ := fun x y lt =>
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt (by omega)) _
    have eq : σ q = j*q := by
      unfold σ
      rw [Nat.mul_comm q,← Nat.add_mul,Nat.add_sub_of_le ij.le]
    simpa [en,hq,eq,show σ 0 = i*q by simp [σ]] using E.reindex σ mono
  apply a.clique ((Finset.range (k+1)).image v)
  refine ⟨?_,by rw [Finset.card_image_of_injective _ inj,Finset.card_range]⟩
  intro x hx y hy ne
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg v e)) with lt | gt
  · exact (edge i j lt).symm
  · exact edge j i gt
theorem o18Collision (E : O18Edge a) (L R : List ℕ) (z : ℕ) (ez : E.U = L ++ z :: R) :
    ∃ (M N : List ℕ) (x y : ℕ), L.length = M.length ∧ R.length = N.length ∧
      x ≠ y ∧ O18Inc (0 :: (M ++ x :: N)) ∧ O18Inc (0 :: (M ++ y :: N)) ∧
      a.v (0 :: (M ++ x :: N)) = a.v (0 :: (M ++ y :: N)) := by
  classical
  have inc := E.inc
  rw [ez] at inc
  have zip := List.pairwise_append.mp (List.pairwise_cons.mp inc).2
  have pos : 0 < z := (List.pairwise_cons.mp inc).1 z (by simp)
  have zl : z ∉ L := fun hz => (Nat.lt_irrefl z) (zip.2.2 z hz z (by simp))
  have zr : z ∉ R := fun hz => (Nat.lt_irrefl z) ((List.pairwise_cons.mp zip.2.1).1 z hz)
  have zq : z ∉ E.Q := E.dis (show z ∈ E.U by simp [ez])
  let n := a.b 0 + 1
  let σ (p : Fin n) (x : ℕ) := x*n + if x = z then p.val else 0
  let ρ := fun x => x*n
  have mono (p : Fin n) : StrictMono (σ p) := by
    intro i j ij
    have := Nat.mul_le_mul_right n (show i+1 ≤ j from ij)
    rw [Nat.succ_mul] at this
    unfold σ
    split <;> split <;> omega
  have fixed (p : Fin n) (S : List ℕ) (hs : z ∉ S) : S.map (σ p) = S.map ρ :=
    List.map_congr_left fun x hx => by simp [σ,ρ,show x ≠ z from fun e => hs (e ▸ hx)]
  have zero (p : Fin n) : σ p 0 = 0 := by simp [σ,pos.ne]
  let P := fun p => (L.map ρ ++ σ p z :: R.map ρ)
  have eq (p : Fin n) : (0::E.U).map (σ p) = 0 :: P p := by
    simp only [P,ez,List.map_cons,List.map_append,zero,fixed p L zl,fixed p R zr]
  have good (p : Fin n) : O18Inc (0 :: P p) := eq p ▸ o18IncMap E.inc (mono p)
  let v := fun p => a.v (0 :: P p)
  have fail : ¬ Function.Injective v := by
    intro inj
    have hp : O18Inc (0 :: E.Q.map ρ) := by
      let p : Fin n := ⟨0,Nat.zero_lt_succ _⟩
      simpa only [List.map_cons,zero,fixed p E.Q zq] using o18IncMap E.incQ (mono p)
    have b := a.cap 0 _ (List.pairwise_cons.mp hp).2 (List.pairwise_cons.mp hp).1
      (Finset.univ.image v) (by
        intro x hx
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
        exact ⟨P p,good p,rfl⟩) (by
        intro x hx
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
        simpa only [eq,fixed p E.Q zq] using E.reindex (σ p) (mono p))
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at b
    exact Nat.not_succ_le_self _ b
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨p,q,he,ne⟩ := fail
  exact ⟨L.map ρ,R.map ρ,σ p z,σ q z,by simp,by simp,
    fun e => ne (Fin.ext (by simpa [σ] using e)),good p,good q,he⟩
theorem o18Change (E : O18Edge a) {i x y : ℕ} {L R : List ℕ}
    (size : L.length + 1 + R.length = E.U.length)
    (hx : O18Inc (i :: (L ++ x :: R))) (hy : O18Inc (i :: (L ++ y :: R))) :
    a.v (i :: (L ++ x :: R)) = a.v (i :: (L ++ y :: R)) := by
  by_cases same : x = y
  · rw [same]
  let P := E.U.take L.length
  let Q := E.U.drop L.length
  have eq : E.U = P ++ Q := (List.take_append_drop _ _).symm
  have len : P.length = L.length := by simp [P,Nat.min_eq_left (by omega : L.length ≤ E.U.length)]
  obtain ⟨z,R',hz⟩ := List.exists_cons_of_ne_nil (show Q ≠ [] from by
    intro h; rw [h,List.append_nil] at eq; have := congrArg List.length eq; omega)
  rw [hz] at eq
  have len' : R'.length = R.length := by
    have el := congrArg List.length eq
    rw [List.length_append,List.length_cons] at el
    omega
  obtain ⟨M,N,u,v,em,en,ne,hu,hv,h⟩ := o18Collision E P R' z eq
  exact E.transfer 0 i u v x y M N L R (by omega) (by omega) (by omega) ne same hu hv hx hy h
def O18Uniform (a : O18Alphabet k h) (t : ℕ) : Prop :=
  ∀ i P Q, P.length = t → Q.length = t → O18Inc (i::P) → O18Inc (i::Q) →
    a.v (i::P) = a.v (i::Q)
theorem o18Tighten (E : O18Edge a) (i : ℕ) (P L : List ℕ) (s : ℕ)
    (size : L.length + P.length = E.U.length)
    (inc : O18Inc (i :: (L ++ P)))
    (lower : ∀ x ∈ i :: L, x < s) (upper : ∀ x ∈ P, s ≤ x) :
    a.v (i :: (L ++ P)) = a.v (i :: (L ++ List.range' s P.length)) := by
  induction P generalizing L s with
  | nil => simp
  | cons x P ih =>
    have sx := upper x (by simp)
    have hp := (List.pairwise_append.mp (List.pairwise_cons.mp inc).2).2.1
    have hx := (List.pairwise_cons.mp hp).1
    have inc' : O18Inc (i :: (L ++ s :: P)) := by
      have fst := (List.pairwise_append.mp (show O18Inc ((i :: L) ++ x :: P) from inc)).1
      exact List.pairwise_append.mpr ⟨fst,List.pairwise_cons.mpr
        ⟨fun y hy => lt_of_le_of_lt sx (hx y hy),(List.pairwise_cons.mp hp).2⟩,by
          intro y hy z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact lower y hy
          · exact lt_trans (lower y hy) (lt_of_le_of_lt sx (hx z hz))⟩
    rw [o18Change E (y := s) (by rw [List.length_cons] at size; omega) inc inc']
    have step := ih (L ++ [s]) (s+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using size) (by simpa using inc') (by
      intro y hy
      change y ∈ (i::L) ++ [s] at hy
      rcases List.mem_append.mp hy with prev | last
      · exact Nat.lt_succ_of_lt (lower y prev)
      · simp at last; omega) (fun y hy => lt_of_le_of_lt sx (hx y hy))
    simpa [List.range'_succ] using step
theorem o18Base (E : O18Edge a) : O18Uniform a E.U.length := by
  intro i P Q hp hq inc inc'
  have go (S : List ℕ) (hs : S.length = E.U.length) (good : O18Inc (i::S)) :
      a.v (i::S) = a.v (i :: List.range' (i+1) E.U.length) := by
    rw [← hs]
    exact o18Tighten E i S [] (i+1) (by simp [hs]) good (by simp)
      (fun x hx => (List.pairwise_cons.mp good).1 x hx)
  exact (go P hp inc).trans (go Q hq inc').symm
theorem o18Range (i n : ℕ) : O18Inc (i :: List.range' (i+1) n) := by
  rw [← List.range'_succ]
  exact List.pairwise_lt_range'
theorem o18Lift {t : ℕ} (positive : 0 < t) (u : O18Uniform a t) :
    O18Uniform a (t+1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  intro i P Q lp lq gp gq
  obtain ⟨x,P,rfl⟩ := List.exists_cons_of_ne_nil (show P ≠ [] by intro ep; simp [ep] at lp)
  obtain ⟨y,Q,rfl⟩ := List.exists_cons_of_ne_nil (show Q ≠ [] by intro eq; simp [eq] at lq)
  let T := fun z => z :: List.range' (z+1) n
  have prep (z : ℕ) (hz : i < z) : O18Inc (i::T z) := o18Prepend hz (o18Range z n)
  have ix := (List.pairwise_cons.mp gp).1 x (by simp)
  have iy := (List.pairwise_cons.mp gq).1 y (by simp)
  obtain ⟨e,_,ex,ey⟩ := o18Extension _ _ (prep x ix) (prep y iy) 0
  have move (z : ℕ) (R : List ℕ) (lr : (z::R).length = (n+1)+1)
      (gr : O18Inc (i::z::R)) (he : O18Inc ((i::T z) ++ [e])) :
      a.v (i::z::R) = a.ext e (a.v (i::T z)) := by
    have rest : a.v (z::R) = a.v (T z ++ [e]) :=
      u z R _ (Nat.succ.inj lr) (by simp) (List.pairwise_cons.mp gr).2
        (List.pairwise_cons.mp he).2
    rw [a.append _ _ he]
    change a.v (i::z::R) = a.v (i::(T z ++ [e]))
    rw [← a.cons _ _ gr,← a.cons i (T z ++ [e]) he,rest]
  have middle := u i (T x) (T y) (by simp [T]) (by simp [T]) (prep x ix) (prep y iy)
  rw [move x P lp gp ex, move y Q lq gq ey,middle]
theorem o18All (E : O18Edge a) (t : ℕ) : O18Uniform a (E.U.length + t) := by
  induction t with
  | zero => exact o18Base E
  | succ t ih => exact o18Lift (t := E.U.length+t) (Nat.add_pos_left (o18Nonsibling E) _) ih
def o18Rep (E : O18Edge a) (i t : ℕ) := i :: List.range' (i+1) (E.U.length+t)
theorem o18Good (E : O18Edge a) (i t : ℕ) : O18Inc (o18Rep E i t) :=
  o18Range _ _
theorem o18First22 (E : O18Edge a) (i j t : ℕ) (lt : i < j) :
    a.f i (a.v (o18Rep E j t)) = a.v (o18Rep E i (t+1)) := by
  have good := o18Prepend lt (o18Good E j t)
  rw [a.cons i (o18Rep E j t) good]
  exact o18All E (t+1) i (o18Rep E j t) (List.range' (i+1) (E.U.length+(t+1))) (by simp [o18Rep,Nat.add_assoc]) (by simp)
    good (o18Good E i (t+1))
theorem o18Second22 (E : O18Edge a) (i t e : ℕ) (late : O18Inc (o18Rep E i t ++ [e])) :
    a.ext e (a.v (o18Rep E i t)) = a.v (o18Rep E i (t+1)) := by
  rw [a.append _ _ late]
  exact o18All E (t+1) i (List.range' (i+1) (E.U.length+t) ++ [e])
    (List.range' (i+1) (E.U.length+(t+1))) (by simp [Nat.add_assoc]) (by simp)
    late (o18Good E i (t+1))
theorem o18Reduce (E : O18Edge a) : Nonempty (O18Words k h) := by
  let c := fun i t => a.v (o18Rep E i t)
  refine ⟨{
    V := a.V
    G := a.G
    clique := a.clique
    c := c
    distinct := fun i j t u eq =>
      a.distinct i j _ _ (o18Good E i t) (o18Good E j u) eq
    f := a.f
    arrow := fun i j t lt => a.arrow _ _ (o18Prepend lt (o18Good E j t))
    step := o18First22 E
    shiftEq := ?_
    shiftAdj := ?_
    ord := a.ord
    ltNe := a.ltNe
    trans := a.trans
    compare := fun _ _ => a.compare _ _
    shiftOrd := ?_
    b := a.b
    cap := ?_
    forced := ?_ }⟩
  · intro i t u eq
    obtain ⟨e,_,et,eu⟩ := o18Extension _ _ (o18Good E i t) (o18Good E i u) 0
    unfold c at *
    rw [← o18Second22 E i t e et,← o18Second22 E i u e eu,eq]
  · intro i j t u
    obtain ⟨e,_,et,eu⟩ := o18Extension _ _ (o18Good E j t) (o18Good E i u) 0
    unfold c
    rw [← o18Second22 E j t e et,← o18Second22 E i u e eu]
    exact a.shiftAdj _ _ _ et eu
  · intro i t u cmp
    obtain ⟨e,_,et,eu⟩ := o18Extension _ _ (o18Good E i t) (o18Good E i u) 0
    unfold c
    rw [← o18Second22 E i t e et,← o18Second22 E i u e eu]
    exact a.shiftOrd _ _ _ et eu cmp
  · classical
    intro i j lt P inj adj
    have lower := (List.pairwise_cons.mp (o18Prepend lt (o18Good E j 0))).1
    rw [← Finset.card_image_of_injOn inj]
    apply a.cap i (o18Rep E j 0) (o18Good E j 0) lower
    · intro x hx
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨List.range' (i+1) (E.U.length+t),o18Good E i t,rfl⟩
    · intro x hx
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
      exact adj t ht
  · intro i t mono _ edges
    let P := fun l => List.range' (i l+1) (E.U.length+t l)
    let W := fun l j => List.range' (j+1) (E.U.length+t (l+1))
    obtain ⟨l,hl,force⟩ := a.forced i P W mono
      (fun l => o18Good E (i l) (t l)) (fun l j => o18Good E j (t (l+1))) edges
    refine ⟨l,hl,?_⟩
    intro j lo hi adj step
    obtain ⟨m,hm⟩ := force j lo hi adj
    obtain ⟨e,he,late,_⟩ := o18Extension _ _ (o18Good E j (t (l+1)))
      (o18Good E j (t (l+1))) m
    have ex := o18Second22 E j (t (l+1)) e late
    exact (hm e he (step.trans ex.symm)).trans ex
def O18RamseyStage {W : Type} (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ g : ℕ → Graph, (∀ n, ¬ T ⊴ (g n).G) → (∀ n, (g n).G.cliqueNum ≤ k) →
    O18Play g → ∃ h, ∃ a : O18Alphabet k h, Nonempty (O18Edge a)
theorem o18MiddleFromRamsey {W : Type} {T : SimpleGraph W} {k : ℕ}
    (stage : O18RamseyStage T k) : O18Middle T k := by
  intro g free clique play
  obtain ⟨h,a,⟨edge⟩⟩ := stage g free clique play
  exact ⟨h,o18Reduce edge⟩
theorem ordinary18FromRamsey {W : Type} {T : SimpleGraph W} {k : ℕ}
    (stage : O18RamseyStage T k) : Ordinary18 T k :=
  ordinary18FromMiddle (o18MiddleFromRamsey stage)
def O18Marked {V : Type} (R : V → V → Prop) (M : ℕ) : ℕ → V → Prop
  | 0, _ => True
  | t+1, v => M ≤ Set.ncard {u | R v u ∧ O18Marked R M t u}
theorem o18Mark {V : Type} [Finite V] (R : V → V → Prop) (M h : ℕ) :
    ∃ decode : Fin h → Fin M → V → V,
      ∀ p : ℕ → V, (∀ l, l < h → R (p l) (p (l+1))) → ¬ O18Marked R M h (p 0) →
        ∃ l : Fin h, ∃ c : Fin M, p (l.val+1) = decode l c (p l.val) := by
  classical
  let S := fun (l : Fin h) (v : V) =>
    {u | R v u ∧ O18Marked R M (h-(l.val+1)) u ∧ ¬ O18Marked R M (h-l.val) v}
  have bound (l : Fin h) (v : V) : Set.ncard (S l v) ≤ M := by
    by_cases hv : O18Marked R M (h-l.val) v
    · have empty : S l v = ∅ := Set.eq_empty_of_forall_notMem fun _ hu => hu.2.2 hv
      simp [empty]
    · rw [show h-l.val = (h-(l.val+1))+1 by omega,O18Marked] at hv
      have sub : S l v ⊆ {u | R v u ∧ O18Marked R M (h-(l.val+1)) u} :=
        fun _ hu => ⟨hu.1,hu.2.1⟩
      exact (Set.ncard_le_ncard sub).trans (le_of_not_ge hv)
  have code (l : Fin h) (v : V) :
      ∃ f : Fin M → V, ∀ u ∈ S l v, ∃ c, u = f c := by
    let := Fintype.ofFinite (S l v)
    have sz : Fintype.card (S l v) ≤ Fintype.card (Fin M) := by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact bound l v
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le sz
    let r := fun c => if h : ∃ u, f u = c then h.choose.val else v
    refine ⟨r,fun x hx => ⟨f ⟨x,hx⟩,?_⟩⟩
    unfold r
    split
    next h => exact (congrArg Subtype.val (f.injective h.choose_spec)).symm
    next h => exact (h ⟨⟨x,hx⟩,rfl⟩).elim
  choose D hd using code
  refine ⟨fun l c v => D l v c,?_⟩
  intro p path root
  let P := fun l => O18Marked R M (h-l) (p l)
  have ex : ∃ l ≤ h, P l := ⟨h,le_rfl,by simp [P,O18Marked]⟩
  let m := Nat.find ex
  obtain ⟨le,yes⟩ := Nat.find_spec ex
  have bound' : m ≤ h := le
  have yes' : P m := yes
  have pos : 0 < m := by
    by_contra! bad
    have eq : m = 0 := Nat.eq_zero_of_le_zero bad
    rw [eq] at yes'
    exact root yes'
  let l : Fin h := ⟨m-1,by omega⟩
  have next : l.val+1 = m := Nat.sub_add_cancel pos
  have no : ¬ P l.val := by
    intro prev
    have hm : m ≤ l.val := Nat.find_min' ex ⟨l.isLt.le,prev⟩
    omega
  exact ⟨l,hd l (p l.val) (p (l.val+1)) ⟨path _ l.isLt,by rw [next]; exact yes',no⟩⟩
end GS
end Mod_OrdinaryMore

section Mod_Ordered
namespace GS
open SimpleGraph
variable {W : Type} {T : SimpleGraph W} {a : ℕ}
abbrev A18Rows (f : ℕ → Frame T a) := ∀ n, Set (f n).g.V
abbrev A18Base (f : ℕ → Frame T a) (n : ℕ) : Graph := ⟨(f n).g.V,(f n).g.fin,(f n).H⟩
abbrev A18Rich {f : ℕ → Frame T a} (X : A18Rows f) := O18Rich (g := A18Base f) X
abbrev A18History (f : ℕ → Frame T a) := List (A18Rows f × ℕ)
def A18Goal (e : Bool) {f : ℕ → Frame T a} (X : A18Rows f) : Prop :=
  ∃ β : ℕ → ℕ, ∀ m, ∃ i, ∃ Y ⊆ X i, m < χ (f i).H Y ∧ (f i).sparse e Y β
structure A18Tower (e : Bool) {f : ℕ → Frame T a} (X : A18Rows f) where
  Y : ℕ → A18Rows f
  A : ℕ → A18Rows f
  b : ℕ → ℕ
  rich : ∀ i, A18Rich (f := f) (Y i)
  first : Y 0 = X
  nesting : Antitone Y
  inside : ∀ i, A i ≤ Y i
  layer : ∀ i n, ∀ x ∈ Y (i+1) n, x ∉ A i n ∧
    1 ≤ {y | y ∈ A i n ∧ (f n).dir e x y}.ncard ∧
    {y | y ∈ A i n ∧ (f n).dir e x y}.ncard ≤ b i
def A18Play (e : Bool) {f : ℕ → Frame T a} (X : A18Rows f) : Prop :=
  ∀ rule : A18History f → A18Rows f → Prop,
    (∀ L Y, A18Rich (f := f) Y → ∃ Z ≤ Y, A18Rich (f := f) Z ∧ rule L Z) →
    ∃ (t : A18Tower (f := f) e X) (L : ℕ → A18History f), L 0 = [] ∧
      ∀ i, L (i+1) = (t.A i,t.b i) :: L i ∧ rule (L (i+1)) (t.Y (i+1))
variable {e : Bool} {f : ℕ → Frame T a} {X : A18Rows f}
theorem a18Next (no : ¬ A18Goal (f := f) e X) (Y : A18Rows f) (sub : Y ≤ X)
    (hy : A18Rich (f := f) Y) :
    ∃ (b : ℕ) (A Z : A18Rows f), A ≤ Y ∧ Z ≤ Y ∧ A18Rich (f := f) Z ∧
      ∀ n, ∀ x ∈ Z n, x ∉ A n ∧ 1 ≤ {y | y ∈ A n ∧ (f n).dir e x y}.ncard ∧
        {y | y ∈ A n ∧ (f n).dir e x y}.ncard ≤ b := by
  classical
  let B := fun n (S : Set (f n).g.V) (t : ℕ) =>
    {x | x ∈ Y n ∧ x ∉ S ∧ 1 ≤ {y | y ∈ S ∧ (f n).dir e x y}.ncard ∧
      {y | y ∈ S ∧ (f n).dir e x y}.ncard ≤ t}
  have fail : ¬ ∀ t, ∃ b, ∀ n (S : Set (f n).g.V), S ⊆ Y n →
      χ (f n).H (B n S t) ≤ b := by
    intro h
    choose β bound using h
    apply no
    refine ⟨β,fun m => ?_⟩
    obtain ⟨n,hn⟩ := hy m
    exact ⟨n,Y n,sub n,hn,fun C hc t => bound t n C hc⟩
  push Not at fail
  obtain ⟨t,ht⟩ := fail
  have maxC (n : ℕ) : ∃ C ⊆ Y n, ∀ S ⊆ Y n, χ (f n).H (B n S t) ≤ χ (f n).H (B n C t) := by
    have fin : {S | S ⊆ Y n}.Finite := (Set.toFinite (Y n)).powerset
    obtain ⟨C,hC,hmax⟩ := fin.toFinset.exists_max_image (fun S => χ (f n).H (B n S t))
      ⟨∅,fin.mem_toFinset.mpr (Set.empty_subset _)⟩
    exact ⟨C,fin.mem_toFinset.mp hC,fun S hS => hmax S (fin.mem_toFinset.mpr hS)⟩
  choose A ha maj using maxC
  refine ⟨t,A,fun n => B n (A n) t,ha,fun n _ h => h.1,?_,fun _ _ h => h.2⟩
  intro m
  obtain ⟨n,C,hc,hn⟩ := ht m
  exact ⟨n,hn.trans_le (maj n C hc)⟩
theorem a18Tower (start : ∀ n, n < χ (f n).H (X n))
    (no : ¬ A18Goal (f := f) e X) : A18Play (f := f) e X := by
  classical
  intro rule thin
  let D := {Y : A18Rows f // Y ≤ X ∧ A18Rich (f := f) Y} × A18History f
  have step (J : D) :
      ∃ (K : D) (b : ℕ) (A : A18Rows f), A ≤ J.1.val ∧ K.1.val ≤ J.1.val ∧
        (K.2 = (A,b) :: J.2 ∧ rule K.2 K.1.val) ∧
        ∀ n, ∀ x ∈ K.1.val n, x ∉ A n ∧ 1 ≤ {y | y ∈ A n ∧ (f n).dir e x y}.ncard ∧
          {y | y ∈ A n ∧ (f n).dir e x y}.ncard ≤ b := by
    obtain ⟨b,A,Y,ha,hy,hY,h⟩ := a18Next no _ J.1.property.1 J.1.property.2
    obtain ⟨Z,hz,hZ,r⟩ := thin ((A,b)::J.2) Y hY
    exact ⟨(⟨Z,hz.trans (hy.trans J.1.property.1),hZ⟩,(A,b)::J.2),b,A,ha,hz.trans hy,
      ⟨rfl,r⟩,fun n x hx => h n x (hz n hx)⟩
  let base : D := (⟨X,le_rfl,fun n => ⟨n,start n⟩⟩,[])
  let Y : ℕ → D := Nat.rec base fun _ x => (step x).choose
  choose b A ha le r h using fun i => (step (Y i)).choose_spec
  exact ⟨⟨fun i => (Y i).1.val,A,b,fun i => (Y i).1.property.2,rfl,
    antitone_nat_of_succ_le le,ha,h⟩,fun i => (Y i).2,rfl,r⟩
theorem a18Tests (play : A18Play (f := f) e X)
    (colors : A18History f → Type) [∀ L, Fintype (colors L)]
    (tests : ∀ L n, (f n).g.V → colors L) :
    ∃ (t : A18Tower (f := f) e X) (L : ℕ → A18History f), L 0 = [] ∧ ∀ i,
      L (i+1) = (t.A i,t.b i) :: L i ∧
      ∃ c : colors (L (i+1)), ∀ n, ∀ x ∈ t.Y (i+1) n, tests (L (i+1)) n x = c := by
  apply play (fun L Y => ∃ c : colors L, ∀ n, ∀ x ∈ Y n, tests L n x = c)
  intro L Y hY
  obtain ⟨c,r⟩ := o18Thin (g := A18Base f) hY (tests L)
  exact ⟨fun n => {x | x ∈ Y n ∧ tests L n x = c},fun n _ h => h.1,r,c,fun _ _ h => h.2⟩
theorem a18Maps (t : A18Tower (f := f) e X) :
    ∃ F : ∀ (_ : ℕ) (n : ℕ), (f n).g.V → (f n).g.V,
      ∀ i n, ∀ x ∈ t.Y (i+1) n, F i n x ∈ t.A i n ∧ (f n).dir e x (F i n x) := by
  classical
  have ex (i n : ℕ) (x : (f n).g.V) : ∃ y : (f n).g.V,
      x ∈ t.Y (i+1) n → y ∈ t.A i n ∧ (f n).dir e x y := by
    by_cases hx : x ∈ t.Y (i+1) n
    · have pos := (t.layer i n x hx).2.1
      obtain ⟨y,ha,he⟩ := Set.nonempty_iff_ne_empty.mpr
        (show {y | y ∈ t.A i n ∧ (f n).dir e x y} ≠ ∅ by
          intro eq
          rw [eq, Set.ncard_empty] at pos
          omega)
      exact ⟨y,fun _ => ⟨ha,he⟩⟩
    · exact ⟨x,fun h => (hx h).elim⟩
  choose F hF using ex
  exact ⟨F,hF⟩
structure A18Alphabet (a h : ℕ) where
  V : Type
  ambient : SimpleGraph V
  clique : ambient.CliqueFree (a+1+1)
  R : V → V → Prop
  sub : ∀ x y, R x y → ambient.Adj x y
  v : List ℕ → V
  f : ℕ → V → V
  ext : ℕ → V → V
  distinct : ∀ i j P Q, O18Inc (i::P) → O18Inc (j::Q) → v (i::P) = v (j::Q) → i = j
  back : ∀ i U Q, O18Inc (i::U) → O18Inc Q → (∀ j ∈ Q, i < j) → ¬ R (v (i::U)) (v Q)
  arrow : ∀ i P, O18Inc (i::P) → R (v P) (f i (v P))
  cons : ∀ i P, O18Inc (i::P) → f i (v P) = v (i::P)
  append : ∀ P e, O18Inc (P ++ [e]) → ext e (v P) = v (P ++ [e])
  ord : V → V → Prop
  ltNe : ∀ x y, ord x y → x ≠ y
  trans : ∀ x y z, ord x y → ord y z → ord x z
  compare : ∀ x y, x ≠ y → ord x y ∨ ord y x
  shiftOrd : ∀ P Q e, O18Inc (P ++ [e]) → O18Inc (Q ++ [e]) →
    ord (v P) (v Q) → ord (ext e (v P)) (ext e (v Q))
  shift : ∀ P Q e, O18Inc (P ++ [e]) → O18Inc (Q ++ [e]) →
    (R (v P) (v Q) ↔ R (ext e (v P)) (ext e (v Q)))
  b : ℕ → ℕ
  cap : ∀ i Q, O18Inc Q → (∀ j ∈ Q, i < j) →
    ∀ S : Finset V, (∀ x ∈ S, ∃ U, O18Inc (i::U) ∧ v (i::U) = x) →
      (∀ x ∈ S, R (v Q) x) → S.card ≤ b i
  forced : ∀ (i : ℕ → ℕ) (P : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ),
    (∀ l, l < h → i l < i (l+1)) →
    (∀ l, O18Inc (i l :: P l)) → (∀ l j, O18Inc (j :: W l j)) →
    (∀ l, l < h → R (v (i (l+1) :: P (l+1))) (v (i l :: P l))) →
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      R (v (j :: W l j)) (v (i l :: P l)) →
      ∃ m, ∀ e, m ≤ e →
        f j (v (i (l+1) :: P (l+1))) = ext e (v (j :: W l j)) →
        v (j :: W l j) = ext e (v (j :: W l j))
variable {h : ℕ}
def a18G (p : A18Alphabet a h) : SimpleGraph p.V where
  Adj x y := p.R x y ∨ p.R y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x hx => (p.sub x x (hx.elim id id)).ne rfl⟩
theorem a18Sub (p : A18Alphabet a h) : a18G p ≤ p.ambient := by
  intro x y xy
  exact xy.elim (p.sub x y) (fun h => (p.sub y x h).symm)
theorem a18Later (p : A18Alphabet a h) {i j : ℕ} {U Q : List ℕ}
    (ij : i < j) (hi : O18Inc (i::U)) (hj : O18Inc (j::Q)) :
    (a18G p).Adj (p.v (j::Q)) (p.v (i::U)) ↔ p.R (p.v (j::Q)) (p.v (i::U)) :=
  ⟨fun e => e.resolve_right (p.back i U _ hi hj
    (List.pairwise_cons.mp (o18Prepend ij hj)).1), Or.inl⟩
def a18Common (p : A18Alphabet a h) : O18Alphabet (a+1) h where
  V := p.V
  G := a18G p
  clique := p.clique.anti (a18Sub p)
  v := p.v
  f := p.f
  ext := p.ext
  distinct := p.distinct
  arrow := fun i P hi => Or.inl (p.arrow i P hi)
  cons := p.cons
  append := p.append
  ord := p.ord
  ltNe := p.ltNe
  trans := p.trans
  compare := p.compare
  shiftOrd := p.shiftOrd
  shiftAdj := fun P Q e hp hq =>
    or_congr (p.shift P Q e hp hq) (p.shift Q P e hq hp)
  b := p.b
  cap := by
    intro i Q hi lt S layer adj
    apply p.cap i Q hi lt S layer
    intro x hx
    obtain ⟨U,hu,rfl⟩ := layer x hx
    exact (adj _ hx).resolve_right (p.back i U Q hu hi lt)
  forced := by
    intro i P J mono inc aux edges
    have chain (l : ℕ) (hl : l < h) :
        p.R (p.v (i (l+1)::P (l+1))) (p.v (i l::P l)) :=
      (a18Later p (mono _ hl) (inc l) (inc _)).mp ((edges l (l+1) (Nat.lt_succ_self _) hl).mpr rfl)
    obtain ⟨l,hl,collapse⟩ := p.forced i P J mono inc aux chain
    exact ⟨l,hl,fun j lt gt adj =>
      collapse j lt gt ((a18Later p lt (inc l) (aux l j)).mp adj)⟩
def A18RamseyStage (T : SimpleGraph W) (a : ℕ) : Prop :=
  ∀ (e : Bool) (f : ℕ → Frame T a) (X : A18Rows f),
    (∀ i, i < χ (f i).H (X i)) → A18Play (f := f) e X →
      ∃ h, ∃ p : A18Alphabet a h, Nonempty (O18Edge (a18Common p))
theorem arrow18FromRamsey (stage : A18RamseyStage T a) : Arrow18 T a := by
  intro e f X large
  change A18Goal (f := f) e X
  by_contra bad
  obtain ⟨h,p,⟨edge⟩⟩ := stage e f X large (a18Tower large bad)
  obtain ⟨words⟩ := o18Reduce edge
  exact o18Impossible words
end GS
end Mod_Ordered

section Mod_Limit
namespace GS
open SimpleGraph
namespace Limit
def Fits (P : List ℕ) (n : ℕ) := O18Inc P ∧ ∀ i ∈ P, i < n
structure Table (k h : ℕ) where
  g : ℕ → Graph
  val : ∀ n, List ℕ → (g n).V
  rank : ∀ n, (g n).V → ℕ
  mono : ∀ n, Function.Injective (rank n)
  clique : ∀ n, (g n).G.CliqueFree (k+1)
  b : ℕ → ℕ
  cap : ∀ n i Q, Fits (i::Q) n →
    ∀ S : Finset (g n).V, (∀ x ∈ S, ∃ U, Fits (i::U) n ∧ val n (i::U) = x) →
      (∀ x ∈ S, (g n).G.Adj (val n Q) x) → S.card ≤ b i
  sep : ∀ n i j P Q, Fits (i::P) n → Fits (j::Q) n → val n (i::P) = val n (j::Q) → i = j
  arrow : ∀ n i P, Fits (i::P) n → (g n).G.Adj (val n P) (val n (i::P))
  pre : ∀ n i P Q, Fits (i::P) n → Fits (i::Q) n → val n P = val n Q →
    val n (i::P) = val n (i::Q)
  agree : ∀ m n P Q, Fits P m → Fits Q m → m ≤ n →
    (rank m (val m P) < rank m (val m Q) ↔ rank n (val n P) < rank n (val n Q)) ∧
    ((g m).G.Adj (val m P) (val m Q) ↔ (g n).G.Adj (val n P) (val n Q))
  shift : ∀ n e P Q, Fits P e → Fits Q e → e < n →
    (rank n (val n P) < rank n (val n Q) ↔
      rank n (val n (P ++ [e])) < rank n (val n (Q ++ [e]))) ∧
    ((g n).G.Adj (val n P) (val n Q) ↔
      (g n).G.Adj (val n (P ++ [e])) (val n (Q ++ [e])))
  force : ∀ (i : ℕ → ℕ) (P : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ),
    (∀ l, l < h → i l < i (l+1)) →
    (∀ l, O18Inc (i l :: P l)) → (∀ l j, O18Inc (j :: W l j)) →
    (∃ N, ∀ n ≥ N, ∀ l m, l < m → m ≤ h →
      ((g n).G.Adj (val n (i m :: P m)) (val n (i l :: P l)) ↔ m = l+1)) →
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      (∃ N, ∀ n ≥ N, (g n).G.Adj (val n (j :: W l j)) (val n (i l :: P l))) →
      ∃ m, ∀ e, m ≤ e → ∀ n, e < n →
        val n (j :: i (l+1) :: P (l+1)) = val n ((j :: W l j) ++ [e]) →
        val n (j :: W l j) = val n ((j :: W l j) ++ [e])
end Limit
end GS
end Mod_Limit

section Mod_Batch
namespace GS.Batch
open SimpleGraph Limit
structure Ctx where
  g : ℕ → Graph
  R : ∀ n, (g n).V → (g n).V → Prop
  sub : ∀ n x y, R n x y → (g n).G.Adj x y
abbrev Rows (c : Ctx) := O18Rows c.g
abbrev Rich (c : Ctx) (Y : Rows c) := O18Rich (g := c.g) Y
variable (c : Ctx)
def Valid (m : ℕ) (A : ℕ → Rows c) (b : ℕ → ℕ) (Y : Rows c) :=
  ∀ i, i < m → ∀ n x, (x ∈ Y n ∨ ∃ j, i < j ∧ j < m ∧ x ∈ A j n) →
    x ∉ A i n ∧ 1 ≤ {y | y ∈ A i n ∧ c.R n x y}.ncard ∧
      {y | y ∈ A i n ∧ c.R n x y}.ncard ≤ b i
noncomputable def pick (S : Rows c) (n : ℕ) (x : (c.g n).V) : (c.g n).V := by
  classical
  exact if h : ∃ y ∈ S n, c.R n x y then h.choose else x
noncomputable def eval (A : ℕ → Rows c) (n : ℕ) : List ℕ → (c.g n).V → (c.g n).V
  | [], x => x
  | i::P, x => pick c (A i) n (eval A n P x)
def Force (h m : ℕ) (A : ℕ → Rows c) (Y : Rows c) :=
  ∀ (i : ℕ → ℕ) (P : ℕ → List ℕ),
    (∀ l, l < h → i l < i (l+1)) →
    (∀ l, l ≤ h → Fits (i l :: P l) m) →
    (∀ n, ∀ x ∈ Y n, ∀ l r, l < r → r ≤ h →
      (c.R n (eval c A n (i r :: P r) x) (eval c A n (i l :: P l) x) ↔ r = l+1)) →
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) → ∀ W, Fits (j::W) m →
      ∀ n, ∀ x ∈ Y n, ∀ y ∈ Y n,
        c.R n (eval c A n (j::W) x) (eval c A n (i l :: P l) x) →
        eval c A n (j :: i (l+1) :: P (l+1)) x = eval c A n (j::W) y →
        eval c A n (j::W) x = eval c A n (j::W) y
def Unique (m : ℕ) (A : ℕ → Rows c) (Y : Rows c) :=
  ∀ i j P Q, i < j → Fits (i::P) m → Fits (j::Q) m → ∀ n, ∀ x ∈ Y n, ∀ y ∈ Y n,
    c.R n (eval c A n (j::Q) x) (eval c A n (i::P) x) →
    c.R n (eval c A n (j::Q) y) (eval c A n (i::P) y) →
    eval c A n (j::Q) x = eval c A n (j::Q) y →
    eval c A n (i::P) x = eval c A n (i::P) y
def Stable (m : ℕ) (A : ℕ → Rows c) (Y : Rows c) :=
  ∀ P Q, Fits P m → Fits Q m → ∀ n, ∀ x ∈ Y n, ∀ n', ∀ y ∈ Y n',
    (c.R n (eval c A n P x) (eval c A n Q x) ↔ c.R n' (eval c A n' P y) (eval c A n' Q y))
def Partition (h : ℕ) := ∀ m A b Y, Valid c m A b Y → Rich c Y → Unique c m A Y → Stable c m A Y →
  ∃ Z ≤ Y, Rich c Z ∧ Force c h m A Z
variable {c} {m n : ℕ} {A : ℕ → Rows c} {Y : Rows c} {b : ℕ → ℕ}
theorem lands (valid : Valid c m A b Y) {i : ℕ} {P : List ℕ}
    (fit : Fits (i::P) m) {x : (c.g n).V} (hx : x ∈ Y n) :
    eval c A n (i::P) x ∈ A i n ∧ c.R n (eval c A n P x) (eval c A n (i::P) x) := by
  classical
  induction P generalizing i with
  | nil =>
    have h := (valid i (fit.2 i List.mem_cons_self) n x (Or.inl hx)).2.1
    obtain ⟨y,hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp h
    have ex : ∃ z ∈ A i n, c.R n x z := ⟨y,hy⟩
    change pick c (A i) n x ∈ A i n ∧ c.R n x (pick c (A i) n x)
    rw [pick,dif_pos ex]
    exact ex.choose_spec
  | cons j Q ih =>
    have ij := (List.pairwise_cons.mp fit.1).1 j List.mem_cons_self
    have fit' : Fits (j::Q) m :=
      ⟨(List.pairwise_cons.mp fit.1).2,fun t ht => fit.2 t (List.mem_cons_of_mem i ht)⟩
    have h := (valid i (fit.2 i List.mem_cons_self) n _
      (Or.inr ⟨j,ij,fit'.2 _ List.mem_cons_self,(ih fit').1⟩)).2.1
    obtain ⟨y,hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp h
    have ex : ∃ z ∈ A i n, c.R n (eval c A n (j::Q) x) z := ⟨y,hy⟩
    rw [eval,pick,dif_pos ex]
    exact ex.choose_spec
abbrev Word (m : ℕ) := {P : List ℕ // Fits P m}
instance wordFinite (m : ℕ) : Finite (Word m) := by
  let map := fun P : Word m => (⟨P.val.toFinset,show P.val.toFinset ⊆ Finset.range m from
    fun _ hx => Finset.mem_range.mpr (P.property.2 _ (List.mem_toFinset.mp hx))⟩ :
      {S : Finset ℕ // S ⊆ Finset.range m})
  have : Finite {S : Finset ℕ // S ⊆ Finset.range m} := by
    exact Finite.of_injective (fun (S : {S : Finset ℕ // S ⊆ Finset.range m}) =>
      (⟨S.val, Finset.mem_powerset.mpr S.property⟩ : (Finset.range m).powerset)) (fun _ _ e => Subtype.ext (Subtype.mk.inj e))
  apply Finite.of_injective map
  intro x y e
  have eq : x.val.toFinset = y.val.toFinset := congrArg Subtype.val e
  apply Subtype.ext
  exact List.SortedLT.eq_of_mem_iff (List.sortedLT_iff_pairwise.mpr x.property.1)
    (List.sortedLT_iff_pairwise.mpr y.property.1)
    (fun _ => by rw [← List.mem_toFinset,eq,List.mem_toFinset])
def ordinary (g : ℕ → Graph) : Ctx :=
  ⟨g,fun n => (g n).G.Adj,fun _ _ _ => id⟩
def arrow {W : Type} {T : SimpleGraph W} {k : ℕ} (e : Bool) (f : ℕ → Frame T k) : Ctx :=
  ⟨A18Base f,fun n => (f n).dir e,fun n _ _ r => ((f n).adj_iff_dir e _ _).mpr (Or.inl r)⟩
structure Tower (c : Ctx) (h : ℕ) where
  X : ℕ → Rows c
  A : ℕ → Rows c
  b : ℕ → ℕ
  nesting : Antitone X
  inside : ∀ i, A i ≤ X i
  valid : ∀ m, Valid c m A b (X m)
  stable : ∀ m, Stable c m A (X m)
  force : ∀ m, Force c h m A (X m)
  r : ℕ → ℕ
  x : ∀ m, (c.g (r m)).V
  mem : ∀ m, x m ∈ X m (r m)
variable {h : ℕ} (t : Tower c h)
noncomputable abbrev Tower.v (m : ℕ) (P : List ℕ) := eval c t.A (t.r m) P (t.x m)
def Tower.FinalForce :=
  ∀ (i : ℕ → ℕ) (P : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ),
    (∀ l, l < h → i l < i (l+1)) →
    (∀ l, O18Inc (i l :: P l)) → (∀ l j, O18Inc (j :: W l j)) →
    (∃ N, ∀ n ≥ N, ∀ l m, l < m → m ≤ h →
      (c.R (t.r n) (t.v n (i m :: P m)) (t.v n (i l :: P l)) ↔ m = l+1)) →
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      (∃ N, ∀ n ≥ N, c.R (t.r n) (t.v n (j :: W l j)) (t.v n (i l :: P l))) →
      ∃ m, ∀ e, m ≤ e → ∀ n, e < n →
        t.v n (j :: i (l+1) :: P (l+1)) = t.v n ((j :: W l j) ++ [e]) →
        t.v n (j :: W l j) = t.v n ((j :: W l j) ++ [e])
theorem eval_append (A : ℕ → Rows c) (n : ℕ) (P : List ℕ) (e : ℕ) (x : (c.g n).V) :
    eval c A n (P ++ [e]) x = eval c A n P (pick c (A e) n x) := by
  induction P with
  | nil => rfl
  | cons i P ih => simp only [List.cons_append,eval,ih]
end GS.Batch
end Mod_Batch

section Mod_Model
namespace GS.Limit
open SimpleGraph
noncomputable section
variable {k h : ℕ} (D : Table k h) {P Q : List ℕ} {m n : ℕ}
def size (P : List ℕ) := P.toFinset.sup (· + 1)
theorem fits (p : O18Inc P) (le : size P ≤ n) : Fits P n :=
  ⟨p,fun _ hi => (Finset.le_sup (f := (· + 1)) (List.mem_toFinset.mpr hi)).trans le⟩
theorem Fits.up (hp : Fits P m) (le : m ≤ n) : Fits P n :=
  ⟨hp.1,fun i hi => (hp.2 i hi).trans_le le⟩
theorem Fits.tail {i} (hp : Fits (i :: P) n) : Fits P n :=
  ⟨(List.pairwise_cons.mp hp.1).2,fun j hj => hp.2 j (by simp [hj])⟩
theorem Fits.append (hp : Fits P m) (lt : m < n) : Fits (P ++ [m]) n := by
  refine ⟨o18Extend hp.1 hp.2,?_⟩
  intro i hi
  rcases List.mem_append.mp hi with h|h
  · exact (hp.2 i h).trans lt
  · rwa [List.mem_singleton.mp h]
theorem initial {e : ℕ} (p : O18Inc (P ++ [e])) : Fits P e := by
  obtain ⟨a,_,b⟩ := List.pairwise_append.mp p
  exact ⟨a, fun i hi => b i hi e (by simp)⟩
def Aliases (P : List ℕ) : Set (List ℕ) :=
  {Q | O18Inc Q ∧ ∃ m, ∀ n ≥ m, D.val n P = D.val n Q}
def Carrier := Set.range (fun p : {P : List ℕ // O18Inc P} => Aliases D p.val)
abbrev V := ↥(Carrier D)
def rep (x : V D) : List ℕ := (Classical.choose x.property).val
theorem valid (x : V D) : O18Inc (rep D x) := (Classical.choose x.property).property
theorem actual (x : V D) : Aliases D (rep D x) = x.val := Classical.choose_spec x.property
open scoped Classical in
def value (P : List ℕ) : V D :=
  if p : O18Inc P then ⟨Aliases D P, ⟨⟨P,p⟩,rfl⟩⟩
  else ⟨Aliases D [],⟨⟨[],List.Pairwise.nil⟩,rfl⟩⟩
theorem val_eq (hp : O18Inc P) : (value D P).val = Aliases D P := by
  simp [value,hp]
theorem represent (x : V D) : value D (rep D x) = x :=
  Subtype.ext ((val_eq D (valid D x)).trans (actual D x))
theorem eq_eventual (hp : O18Inc P) (hq : O18Inc Q) :
    value D P = value D Q ↔ ∃ m, ∀ n ≥ m, D.val n P = D.val n Q := by
  rw [Subtype.ext_iff,val_eq D hp,val_eq D hq]
  constructor
  · intro h
    have mem : Q ∈ Aliases D Q := ⟨hq,0,fun _ _ => rfl⟩
    rw [← h] at mem
    exact mem.2
  · rintro ⟨m,hm⟩
    ext R
    constructor
    · rintro ⟨hr,t,ht⟩
      exact ⟨hr,max m t,fun n hn => (hm n (by omega)).symm.trans (ht n (by omega))⟩
    · rintro ⟨hr,t,ht⟩
      exact ⟨hr,max m t,fun n hn => (hm n (by omega)).trans (ht n (by omega))⟩
theorem rankEq {α : Type} {r : α → ℕ} {x y : α} (inj : Function.Injective r) :
    x = y ↔ ¬ r x < r y ∧ ¬ r y < r x :=
  ⟨fun e => by simp [e],fun a => inj (by omega)⟩
theorem eq_at (hp : Fits P n) (hq : Fits Q n) :
    value D P = value D Q ↔ D.val n P = D.val n Q := by
  have iff (m : ℕ) (le : n ≤ m) : D.val n P = D.val n Q ↔ D.val m P = D.val m Q := by
    rw [rankEq (D.mono n),rankEq (D.mono m),(D.agree n m _ _ hp hq le).1,
      (D.agree n m _ _ hq hp le).1]
  rw [eq_eventual D hp.1 hq.1]
  exact ⟨fun ⟨m,h⟩ => (iff (max n m) (le_max_left _ _)).mpr (h _ (le_max_right _ _)),
    fun h => ⟨n,fun m le => (iff m le).mp h⟩⟩
def Event (r : ∀ n, (D.g n).V → (D.g n).V → Prop) (x y : V D) :=
  ∃ m, ∀ n ≥ m, r n (D.val n (rep D x)) (D.val n (rep D y))
theorem readAt (r : ∀ n, (D.g n).V → (D.g n).V → Prop)
    (hp : Fits P n) (hq : Fits Q n)
    (stable : ∀ t ≥ n, r n (D.val n P) (D.val n Q) ↔ r t (D.val t P) (D.val t Q)) :
    Event D r (value D P) (value D Q) ↔ r n (D.val n P) (D.val n Q) := by
  have aux (Z) (hz : O18Inc Z) := (eq_eventual D (valid D (value D Z)) hz).mp (represent D _)
  obtain ⟨m,hm⟩ := aux _ hp.1
  obtain ⟨u,hu⟩ := aux _ hq.1
  constructor
  · rintro ⟨v,hv⟩
    let t := n+m+u+v
    apply (stable t (by dsimp [t]; omega)).mpr
    rw [← hm t (by dsimp [t]; omega),← hu t (by dsimp [t]; omega)]
    exact hv t (by dsimp [t]; omega)
  · intro h
    refine ⟨n+m+u,fun t ht => ?_⟩
    rw [hm t (by omega),hu t (by omega)]
    exact (stable t (by omega)).mp h
def G : SimpleGraph (V D) where
  Adj := Event D (fun n => (D.g n).G.Adj)
  symm := ⟨fun _ _ ⟨m,hm⟩ => ⟨m,fun n hn => (hm n hn).symm⟩⟩
  loopless := ⟨fun _ ⟨m,hm⟩ => (hm m le_rfl).ne rfl⟩
def Lt := Event D (fun n x y => D.rank n x < D.rank n y)
theorem adj_at (hp : Fits P n) (hq : Fits Q n) :
    (G D).Adj (value D P) (value D Q) ↔ (D.g n).G.Adj (D.val n P) (D.val n Q) :=
  readAt D _ hp hq (fun t ht => (D.agree n t _ _ hp hq ht).2)
theorem lt_at (hp : Fits P n) (hq : Fits Q n) :
    Lt D (value D P) (value D Q) ↔ D.rank n (D.val n P) < D.rank n (D.val n Q) :=
  readAt D _ hp hq (fun t ht => (D.agree n t _ _ hp hq ht).1)
def atRow (n : ℕ) (x : V D) := D.val n (rep D x)
theorem row_eq (x y : V D) (a : size (rep D x) ≤ n) (b : size (rep D y) ≤ n) :
    x = y ↔ atRow D n x = atRow D n y := by
  simpa only [represent, atRow] using eq_at D (fits (valid D x) a) (fits (valid D y) b)
theorem row_adj (x y : V D) (a : size (rep D x) ≤ n) (b : size (rep D y) ≤ n) :
    (G D).Adj x y ↔ (D.g n).G.Adj (atRow D n x) (atRow D n y) := by
  simpa only [represent, atRow] using adj_at D (fits (valid D x) a) (fits (valid D y) b)
theorem free : (G D).CliqueFree (k+1) := by
  classical
  intro S h
  let n := S.sup (size ∘ rep D)
  have sz (x) (hx : x ∈ S) : size (rep D x) ≤ n := Finset.le_sup (f := size ∘ rep D) hx
  have inj : Set.InjOn (atRow D n) (↑S : Set (V D)) :=
    fun x hx y hy => (row_eq D x y (sz x hx) (sz y hy)).mpr
  apply D.clique n (S.image (atRow D n))
  refine ⟨?_,(Finset.card_image_of_injOn inj).trans h.card_eq⟩
  intro z hz t ht ne
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
  exact (row_adj D x y (sz x hx) (sz y hy)).mp
    (h.isClique hx hy (fun he => ne (congrArg _ he)))
theorem bound (i : ℕ) (q : O18Inc Q) (later : ∀ j ∈ Q, i < j)
    (S : Finset (V D)) (layer : ∀ x ∈ S, ∃ U, O18Inc (i::U) ∧ value D (i::U) = x)
    (meet : ∀ x ∈ S, (G D).Adj (value D Q) x) : S.card ≤ D.b i := by
  classical
  choose! U inc val using layer
  let n := (S.sup (fun x => size (i::U x))) + size (i::Q)
  have fq := fits (show O18Inc (i::Q) from List.pairwise_cons.mpr ⟨later,q⟩)
    (Nat.le_add_left _ _ : size (i::Q) ≤ n)
  have sz (x) (hx : x ∈ S) : Fits (i::U x) n :=
    fits (inc x hx) ((Finset.le_sup (f := fun x => size (i::U x)) hx).trans (Nat.le_add_right _ _))
  let f := fun x => D.val n (i::U x)
  have inj : Set.InjOn f (↑S : Set (V D)) := by
    intro x hx y hy he
    exact (val _ hx).symm.trans (((eq_at D (sz x hx) (sz y hy)).mpr he).trans (val _ hy))
  rw [← Finset.card_image_of_injOn inj]
  apply D.cap n i Q fq
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨U z,sz z hz,rfl⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact (adj_at D fq.tail (sz z hz)).mp (by rw [val _ hz]; exact meet z hz)
open scoped Classical in
def act (r : List ℕ → List ℕ) (x : V D) :=
  if h : ∃ P, O18Inc (r P) ∧ value D P = x then value D (r h.choose) else x
theorem act_eq (r : List ℕ → List ℕ)
    (well : ∀ U Z, O18Inc (r U) → O18Inc (r Z) → value D U = value D Z →
      value D (r U) = value D (r Z))
    (p : O18Inc (r P)) : act D r (value D P) = value D (r P) := by
  have ex : ∃ Q, O18Inc (r Q) ∧ value D Q = value D P := ⟨P,p,rfl⟩
  unfold act
  rw [dif_pos ex]
  exact well _ _ ex.choose_spec.1 p ex.choose_spec.2
theorem cons {i} (p : O18Inc (i::P)) : act D (List.cons i) (value D P) = value D (i::P) := by
  refine act_eq D (List.cons i) ?_ p
  intro U Z a b eq
  let n := max (size (i::U)) (size (i::Z))
  have u : Fits (i::U) n := fits a (le_max_left _ _)
  have z : Fits (i::Z) n := fits b (le_max_right _ _)
  exact (eq_at D u z).mpr (D.pre _ _ _ _ u z ((eq_at D u.tail z.tail).mp eq))
theorem snoc {e} (p : O18Inc (P ++ [e])) :
    act D (· ++ [e]) (value D P) = value D (P ++ [e]) := by
  refine act_eq D (· ++ [e]) ?_ p
  intro U Z a b eq
  have lt := Nat.lt_succ_self e
  have u := initial a
  have z := initial b
  have eu := u.up lt.le
  have ez := z.up lt.le
  rw [eq_at D eu ez,rankEq (D.mono _)] at eq
  rw [eq_at D (u.append lt) (z.append lt),rankEq (D.mono _),
    ← (D.shift _ _ _ _ u z lt).1,← (D.shift _ _ _ _ z u lt).1]
  exact eq
theorem collapse (i : ℕ → ℕ) (P : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ)
    (step : ∀ l, l < h → i l < i (l+1))
    (p : ∀ l, O18Inc (i l :: P l)) (w : ∀ l j, O18Inc (j :: W l j))
    (path : ∀ l m, l < m → m ≤ h →
      ((G D).Adj (value D (i m :: P m)) (value D (i l :: P l)) ↔ m = l+1)) :
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      (G D).Adj (value D (j :: W l j)) (value D (i l :: P l)) →
      ∃ m, ∀ e, m ≤ e →
        act D (List.cons j) (value D (i (l+1) :: P (l+1))) =
          act D (· ++ [e]) (value D (j :: W l j)) →
        value D (j :: W l j) = act D (· ++ [e]) (value D (j :: W l j)) := by
  let N := (Finset.range (h+1)).sup (fun l => size (i l :: P l))
  have all (n) (hn : N ≤ n) (l) (hl : l ≤ h) : Fits (i l :: P l) n :=
    fits (p _) ((Finset.le_sup (f := fun l => size (i l :: P l))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans hn)
  obtain ⟨l,hl,c⟩ := D.force i P W step p w ⟨N,fun n hn l m lm mh =>
    (adj_at D (all _ hn m mh) (all _ hn l (by omega))).symm.trans (path _ _ lm mh)⟩
  refine ⟨l,hl,?_⟩
  intro j ij ji edge
  let A := j :: W l j
  let B := j :: i (l+1) :: P (l+1)
  have incB : O18Inc B := o18Prepend ji (p _)
  have incA : O18Inc A := w _ _
  obtain ⟨m,hm⟩ := c j ij ji ⟨N + size A,fun n hn =>
    (adj_at D (fits incA (by omega)) (all n (by omega) l hl.le)).mp edge⟩
  refine ⟨m + size A + size B,?_⟩
  intro e he
  have ta := fits incA (show size A ≤ e by omega)
  have tb := fits incB (show size B ≤ e+1 by omega)
  have te := ta.append (Nat.lt_succ_self e)
  rw [cons D incB,snoc D te.1]
  exact fun eq => (eq_at D (ta.up (Nat.le_succ _)) te).mpr
    (hm e (by omega) _ (Nat.lt_succ_self _) ((eq_at D tb te).mp eq))
def alphabet : O18Alphabet k h where
  V := V D
  G := G D
  clique := free D
  v := value D
  f := fun i => act D (List.cons i)
  ext := fun e => act D (· ++ [e])
  b := D.b
  distinct := by
    intro i j P Q a b eq
    have p := fits a (le_max_left _ (size (j::Q)))
    have q := fits b (le_max_right (size (i::P)) _)
    exact D.sep _ _ _ _ _ p q ((eq_at D p q).mp eq)
  arrow := by
    intro i P a
    have p := fits a le_rfl
    rw [cons D a, adj_at D p.tail p]
    exact D.arrow _ _ _ p
  cons := fun _ _ hp => cons D hp
  append := fun _ _ hp => snoc D hp
  ord := Lt D
  ltNe := by
    rintro x _ ⟨m,h⟩ rfl
    exact (h m le_rfl).ne rfl
  trans := by
    rintro x y z ⟨m,u⟩ ⟨n,v⟩
    exact ⟨m+n,fun t ht => (u t (by omega)).trans (v t (by omega))⟩
  compare := by
    intro x y ne
    have a := fits (valid D x) (le_max_left _ (size (rep D y)))
    have b := fits (valid D y) (le_max_right (size (rep D x)) _)
    rw [← represent D x,← represent D y,lt_at D a b,lt_at D b a]
    rw [← represent D x,← represent D y,ne_eq,eq_at D a b,rankEq (D.mono _)] at ne
    exact or_iff_not_imp_left.mpr (fun h => by_contra fun hn => ne ⟨h,hn⟩)
  shiftOrd := by
    intro P Q e hp hq
    have p := initial hp
    have q := initial hq
    have lt := Nat.lt_succ_self e
    rw [snoc D hp,snoc D hq,lt_at D (p.up lt.le) (q.up lt.le),
      lt_at D (p.append lt) (q.append lt)]
    exact (D.shift _ _ _ _ p q lt).1.mp
  shiftAdj := by
    intro P Q e hp hq
    have p := initial hp
    have q := initial hq
    have lt := Nat.lt_succ_self e
    rw [snoc D hp,snoc D hq,adj_at D (p.up lt.le) (q.up lt.le),
      adj_at D (p.append lt) (q.append lt)]
    exact (D.shift _ _ _ _ p q lt).2
  cap := fun _ _ => bound D _
  forced := collapse D
end
end GS.Limit
end Mod_Model

section Mod_Stages
namespace GS.Batch
open SimpleGraph Limit
variable {c : Ctx} {m n h : ℕ} {A : ℕ → Rows c} {Y : Rows c} {b : ℕ → ℕ}
noncomputable def rank (c : Ctx) (n : ℕ) : (c.g n).V → ℕ :=
  letI := Fintype.ofFinite (c.g n).V
  fun x => ((Fintype.equivFin _ ) x).val
theorem rank_injective (c : Ctx) (n : ℕ) : Function.Injective (rank c n) := by
  let := Fintype.ofFinite (c.g n).V
  exact fun _ _ e => (Fintype.equivFin _).injective (Fin.ext e)
def Ordered (c : Ctx) (m : ℕ) (A : ℕ → Rows c) (Y : Rows c) : Prop :=
  ∀ P Q, Fits P m → Fits Q m → ∀ n, ∀ x ∈ Y n, ∀ n', ∀ y ∈ Y n',
    (rank c n (eval c A n P x) < rank c n (eval c A n Q x) ↔
      rank c n' (eval c A n' P y) < rank c n' (eval c A n' Q y))
def Tower.Sorted (t : Tower c h) := ∀ m, Ordered c m t.A (t.X m)
end GS.Batch
end Mod_Stages

section Mod_FinalForce
namespace GS.Batch
open Limit
theorem finalForce {c : Ctx} {h : ℕ} (t : Tower c h) : t.FinalForce := by
  rintro i P W inc hp hw ⟨N,path⟩
  let a := fun l => size (i l :: P l)
  let b := fun l j => size (j :: W l j)
  let r := fun l => (Finset.range (i (l+1))).sup (b l)
  let s := Finset.range (h+1)
  let M := N + s.sup a + s.sup r
  have le : N ≤ M := by unfold M; omega
  have p (l) (hl : l ≤ h) : Fits (i l :: P l) M := by
    have : a l ≤ s.sup a := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
    exact fits (hp l) (this.trans (by unfold M; omega))
  have w (l) (hl : l < h) (j) (hj : j < i (l+1)) : Fits (j :: W l j) M := by
    have u : b l j ≤ r l := Finset.le_sup (f := b l) (Finset.mem_range.mpr hj)
    have v : r l ≤ s.sup r := Finset.le_sup (Finset.mem_range.mpr (by omega : l < h+1))
    exact fits (hw l j) ((u.trans v).trans (by unfold M; omega))
  have hover (n) (hn : M ≤ n) : t.x n ∈ t.X M (t.r n) := t.nesting hn _ (t.mem n)
  obtain ⟨l,hl,step⟩ := t.force M i P inc p (by
    intro n x hx l u lu uh
    exact (t.stable M _ _ (p u uh) (p l (by omega)) n x hx _ _ (t.mem M)).trans
      (path M le l u lu uh))
  refine ⟨l,hl,?_⟩
  rintro j lt hi ⟨D,hd⟩
  have tw := w l hl j hi
  refine ⟨M,?_⟩
  intro e he n hn eq
  have hx := hover n (he.trans hn.le)
  have fit : Fits [e] n := ⟨List.pairwise_singleton _ _,by simpa⟩
  have mem := (lands (t.valid n) fit (t.mem n)).1
  have hy : pick c (t.A e) (t.r n) (t.x n) ∈ t.X M (t.r n) :=
    t.nesting he _ (t.inside e _ mem)
  have meet := (t.stable M _ _ tw (p l hl.le) _ _ (hover (M+D) (by omega)) _ _ hx).mp
    (hd (M+D) (by omega))
  unfold Tower.v at eq ⊢
  rw [eval_append] at eq ⊢
  exact step j lt hi _ tw _ _ hx _ hy meet eq
end GS.Batch
end Mod_FinalForce

section Mod_Infinite
namespace GS
namespace IndexRamsey
variable {C : Type} [Finite C]
def Fixed (c : List ℕ → C) (k : ℕ) (S : Set ℕ) (a : C) : Prop :=
  ∀ L : List ℕ, L.length = k → O18Inc L → (∀ x ∈ L, x ∈ S) → c L = a
abbrev Res := {S : Set ℕ // S.Infinite}
theorem one (k : ℕ) (S : Set ℕ) (hs : S.Infinite) (c : List ℕ → C) :
    ∃ T ⊆ S, T.Infinite ∧ ∃ a, Fixed c k T a := by
  classical
  induction k generalizing S c with
  | zero =>
    refine ⟨S,Set.Subset.rfl,hs,c [],?_⟩
    intro L len _ _
    rw [List.length_eq_zero_iff.mp len]
  | succ k ih =>
    have step (A : Res) : ∃ (i : ℕ) (B : Res) (a : C), i ∈ A.val ∧ B.val ⊆ A.val ∧
        (∀ j ∈ B.val, i < j) ∧ Fixed (fun L => c (i::L)) k B.val a := by
      obtain ⟨i,hi⟩ := A.property.nonempty
      obtain ⟨T,sub,inf,a,ha⟩ := ih _ (A.property.sdiff (Set.finite_le_nat i))
        (fun L => c (i::L))
      exact ⟨i,⟨T,inf⟩,a,hi,fun _ hj => (sub hj).1,
        fun j hj => lt_of_not_ge (sub hj).2,ha⟩
    choose first next col ok using step
    let seq : ℕ → Res := Nat.rec ⟨S,hs⟩ (fun _ A => next A)
    have nested : Antitone (fun n => (seq n).val) :=
      antitone_nat_of_succ_le fun n => (ok (seq n)).2.1
    let f := fun n => first (seq n)
    have mem (n) : f n ∈ (seq n).val := (ok (seq n)).1
    have later {i j : ℕ} (lt : i < j) : f j ∈ (next (seq i)).val :=
      nested (show i+1 ≤ j from lt) (mem j)
    have mono : StrictMono f := fun i j ij => (ok (seq i)).2.2.1 _ (later ij)
    obtain ⟨b,hb⟩ := Finite.exists_infinite_fiber (fun n : ℕ => col (seq n))
    let B := {n | col (seq n) = b}
    have inf : B.Infinite := Set.infinite_coe_iff.mp hb
    refine ⟨f '' B,?_,inf.image mono.injective.injOn,b,?_⟩
    · rintro _ ⟨n,_,rfl⟩
      exact nested (Nat.zero_le n) (mem n)
    · rintro (_|⟨x,L⟩) len inc inL
      · simp at len
      obtain ⟨n,hn,rfl⟩ := inL x List.mem_cons_self
      obtain ⟨gt,rest⟩ := List.pairwise_cons.mp inc
      refine ((ok (seq n)).2.2.2 L (by simpa using len) rest ?_).trans hn
      intro y hy
      obtain ⟨j,_,rfl⟩ := inL y (List.mem_cons_of_mem _ hy)
      exact later (mono.lt_iff_lt.mp (gt (f j) hy))
theorem upto (n : ℕ) (S : Set ℕ) (hs : S.Infinite) (c : List ℕ → C) :
    ∃ T ⊆ S, T.Infinite ∧ ∀ k ≤ n, ∃ a, Fixed c k T a := by
  induction n generalizing S with
  | zero =>
    obtain ⟨T,sub,inf,a,ha⟩ := one 0 S hs c
    refine ⟨T,sub,inf,fun k hk => ?_⟩
    rw [Nat.eq_zero_of_le_zero hk]
    exact ⟨a,ha⟩
  | succ n ih =>
    obtain ⟨A,sub,inf,a,ha⟩ := one (n+1) S hs c
    obtain ⟨T,ts,ht,ok⟩ := ih A inf
    refine ⟨T,ts.trans sub,ht,?_⟩
    intro k hk
    rcases hk.eq_or_lt with rfl|lt
    · exact ⟨a,fun L len inc h => ha L len inc (fun x hx => ts (h x hx))⟩
    · exact ok k (by omega)
end IndexRamsey
theorem infiniteAll {C : Type} [Finite C] (n : ℕ) (c : List ℕ → C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ (P Q : List ℕ), O18Inc P → O18Inc Q →
      P.length = Q.length → P.length ≤ n → c (P.map σ) = c (Q.map σ) := by
  obtain ⟨T,_,inf,ok⟩ := IndexRamsey.upto n Set.univ Set.infinite_univ c
  have large (m : ℕ) : ∃ j > m, j ∈ T := by
    obtain ⟨j,hj,lt⟩ := (inf.sdiff (Set.finite_le_nat m)).nonempty
    exact ⟨j,lt_of_not_ge lt,hj⟩
  obtain ⟨σ,mono,mem⟩ := Nat.exists_strictMono_subsequence large
  have inT (P : List ℕ) : ∀ x ∈ P.map σ, x ∈ T := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact mem y
  refine ⟨σ,mono,?_⟩
  intro P Q p q len le
  obtain ⟨a,ha⟩ := ok P.length le
  exact (ha _ (by simp) (o18IncMap p mono) (inT P)).trans
    (ha _ (by simp [len]) (o18IncMap q mono) (inT Q)).symm
end GS
end Mod_Infinite

section Mod_Unwanted
namespace GS
open SimpleGraph
variable {k h : ℕ}
def O18Pair (a : O18Alphabet k h) : Prop :=
  ∃ (i : ℕ) (U Q : List ℕ), O18Inc (i::U) ∧ O18Inc (i::Q) ∧ U.Disjoint Q ∧
    (U = [] → ∃ q, Q = [q]) ∧ U.length ≤ h ∧ Q.length ≤ h ∧
    a.G.Adj (a.v Q) (a.v (i::U))
namespace Unwanted
variable (a : O18Alphabet k h) {σ : ℕ → ℕ}
noncomputable def restrict (mono : StrictMono σ) : O18Alphabet k h where
  V := a.V
  G := a.G
  clique := a.clique
  v := fun P => a.v (P.map σ)
  f := a.f ∘ σ
  ext := a.ext ∘ σ
  distinct := fun i j P Q hp hq e =>
    mono.injective (a.distinct _ _ _ _ (o18IncMap hp mono) (o18IncMap hq mono) e)
  arrow := fun i P hp => a.arrow _ _ (o18IncMap hp mono)
  cons := fun i P hp => a.cons _ _ (o18IncMap hp mono)
  append := fun P e hp => a.append _ _ (by simpa using o18IncMap hp mono) |>.trans
    (congrArg a.v (by simp))
  ord := a.ord
  ltNe := a.ltNe
  trans := a.trans
  compare := a.compare
  shiftOrd := fun P Q e hp hq => a.shiftOrd _ _ _
    (by simpa using o18IncMap hp mono) (by simpa using o18IncMap hq mono)
  shiftAdj := fun P Q e hp hq => a.shiftAdj _ _ _
    (by simpa using o18IncMap hp mono) (by simpa using o18IncMap hq mono)
  b := a.b ∘ σ
  cap := by
    intro i Q iq lo S layer adj
    refine a.cap (σ i) (Q.map σ) (o18IncMap iq mono) ?_ S ?_ adj
    · intro j hj
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hj
      exact mono (lo _ hr)
    · intro x hx
      obtain ⟨U,inc,eq⟩ := layer x hx
      exact ⟨U.map σ,o18IncMap inc mono,eq⟩
  forced := by
    classical
    intro i P W inc ip iw edges
    let D := fun l j => if hj : ∃ r, σ r = j then (W l hj.choose).map σ else []
    have onD (l j) : D l (σ j) = (W l j).map σ := by
      have ex : ∃ r, σ r = σ j := ⟨j,rfl⟩
      simp only [D,dif_pos ex,mono.injective ex.choose_spec]
    have id (l j) : O18Inc (j :: D l j) := by
      unfold D
      split
      next hj =>
        have hi := o18IncMap (iw l hj.choose) mono
        rw [List.map_cons,hj.choose_spec] at hi
        exact hi
      next => exact List.pairwise_singleton _ _
    obtain ⟨l,hl,force⟩ := a.forced (σ ∘ i) (fun l => (P l).map σ) D
      (fun l h => mono (inc l h)) (fun l => o18IncMap (ip l) mono) id edges
    refine ⟨l,hl,?_⟩
    intro j lo hi rel
    have res := force (σ j) (mono lo) (mono hi)
    rw [onD] at res
    obtain ⟨m,hm⟩ := res rel
    exact ⟨m,fun e he => hm (σ e) (he.trans (mono.id_le e))⟩
abbrev Palette (n : ℕ) := (Addr n n → Addr n n → Prop) × (Fin n → Prop)
def read {n : ℕ} (A : Addr n n) (P : List ℕ) : List ℕ :=
  A.val.map fun i => P[i.val]?.getD 0
def color (n : ℕ) (P : List ℕ) : Palette n :=
  (fun A B => a.G.Adj (a.v (read A P)) (a.v (read B P)),
   fun i => a.v (P.eraseIdx i.val) = a.v (P.eraseIdx (i.val+1)))
def Stable (σ : ℕ → ℕ) (n : ℕ) :=
  ∀ (P Q : List ℕ), O18Inc P → O18Inc Q → P.length = Q.length → P.length ≤ n →
    color a n (P.map σ) = color a n (Q.map σ)
variable {n : ℕ}
theorem indexMask (L P : List ℕ) (sub : ∀ x ∈ P, x ∈ L) (hl : L.length ≤ n)
    (hp : P.length ≤ n) :
    ∃ A : Addr n n, ∀ ρ : ℕ → ℕ, read A (L.map ρ) = P.map ρ := by
  let A := P.pmap (fun x (hx : x ∈ L) => (⟨L.idxOf x,
    (List.idxOf_lt_length_iff.mpr hx).trans_le hl⟩ : Fin n)) sub
  refine ⟨⟨A,by simpa [A]⟩,?_⟩
  intro ρ
  unfold read
  change A.map _ = P.map ρ
  unfold A
  rw [List.map_pmap]
  rw [← List.pmap_eq_map (f:=ρ) sub]
  apply List.pmap_congr_left
  intro x _ hx _
  simp only [List.getElem?_map,List.getElem?_idxOf hx]
  rfl
variable {a} {mono : StrictMono σ}
theorem orderedAdj (stable : Stable a σ n) (P Q : List ℕ) (len : P.length + Q.length ≤ n)
    (τ : ℕ → ℕ) (inc : StrictMono τ) :
    (a.G.Adj (a.v (P.map σ)) (a.v (Q.map σ)) ↔
      a.G.Adj (a.v ((P.map τ).map σ)) (a.v ((Q.map τ).map σ))) := by
  let L := (P ++ Q).toFinset.sort (· ≤ ·)
  have hl : L.length ≤ n := by
    rw [show L = _ from rfl,Finset.length_sort]
    exact (List.toFinset_card_le _).trans (by simpa using len)
  have il : O18Inc L := (P ++ Q).toFinset.sortedLT_sort.pairwise
  obtain ⟨A,ha⟩ := indexMask L P (by simp only [L,Finset.mem_sort,List.mem_toFinset]; exact fun _ h => List.mem_append_left _ h) hl (by omega)
  obtain ⟨B,hb⟩ := indexMask L Q (by simp only [L,Finset.mem_sort,List.mem_toFinset]; exact fun _ h => List.mem_append_right _ h) hl (by omega)
  have eq := stable L (L.map τ) il (o18IncMap il inc) (by simp) hl
  have test := congrFun (congrFun (congrArg Prod.fst eq) A) B
  simp only [color,List.map_map,ha,hb] at test
  simpa only [List.map_map] using (iff_of_eq test)
theorem doubleInc {D R : List ℕ} {x y : ℕ}
    (hx : O18Inc (D ++ x::R)) (hy : O18Inc (D ++ y::R)) (lt : x < y) :
    O18Inc (D ++ x::y::R) := by
  obtain ⟨a,_,b⟩ := List.pairwise_append.mp hx
  obtain ⟨_,c,d⟩ := List.pairwise_append.mp hy
  apply List.pairwise_append.mpr
  refine ⟨a,List.pairwise_cons.mpr ⟨?_,c⟩,?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact lt
    · exact lt.trans ((List.pairwise_cons.mp c).1 z hz)
  · intro z hz w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact b z hz _ List.mem_cons_self
    · exact d z hz _ hw
theorem eraseZero (D R : List ℕ) (x y : ℕ) :
    (D ++ x::y::R).eraseIdx D.length = D ++ y::R := by
  rw [List.eraseIdx_append_of_length_le le_rfl,Nat.sub_self]
  rfl
theorem eraseOne (D R : List ℕ) (x y : ℕ) :
    (D ++ x::y::R).eraseIdx (D.length+1) = D ++ x::R := by
  rw [List.eraseIdx_append_of_length_le (Nat.le_succ _),show D.length.succ-D.length = 1 by omega]
  rfl
theorem slot (a : O18Alphabet k h) (σ : ℕ → ℕ) (D R : List ℕ) (x y : ℕ)
    (hx : O18Inc (D ++ x::R)) (hy : O18Inc (D ++ y::R)) (ne : x ≠ y)
    (len : D.length + (R.length + 2) ≤ n) :
    ∃ P : List ℕ, O18Inc P ∧ P.length = D.length + (R.length+2) ∧
      ((a.v ((D ++ x::R).map σ) = a.v ((D ++ y::R).map σ)) ↔
        (color a n (P.map σ)).2 ⟨D.length,by omega⟩) := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · refine ⟨_,doubleInc hx hy lt,by simp,?_⟩
    simp only [color,List.eraseIdx_map,eraseZero,eraseOne]
    exact eq_comm
  · refine ⟨_,doubleInc hy hx gt,by simp,?_⟩
    simp only [color,List.eraseIdx_map,eraseZero,eraseOne]
theorem transfer (stable : Stable a σ n) {i j x y z t : ℕ} {L R M N : List ℕ}
    (len : L.length + R.length + 3 ≤ n) (hl : L.length = M.length)
    (hr : R.length = N.length) (xy : x ≠ y) (zt : z ≠ t)
    (hx : O18Inc (i :: (L ++ x :: R))) (hy : O18Inc (i :: (L ++ y :: R)))
    (hz : O18Inc (j :: (M ++ z :: N))) (ht : O18Inc (j :: (M ++ t :: N))) :
    a.v ((i :: (L ++ x :: R)).map σ) = a.v ((i :: (L ++ y :: R)).map σ) →
    a.v ((j :: (M ++ z :: N)).map σ) = a.v ((j :: (M ++ t :: N)).map σ) := by
  obtain ⟨P,ip,hp,ep⟩ := slot (n := n) a σ (i::L) R x y hx hy xy
    (by simp only [List.length_cons]; omega)
  obtain ⟨Q,iq,hq,eq⟩ := slot (n := n) a σ (j::M) N z t hz ht zt
    (by simp only [List.length_cons]; omega)
  have ht := stable P Q ip iq (by simp only [List.length_cons] at hp hq; omega)
    (by simp only [List.length_cons] at hp; omega)
  rw [ht] at ep
  simp only [List.length_cons,hl] at ep eq
  exact fun h => eq.mpr (ep.mp h)
theorem lower {i : ℕ} {U : List ℕ} (inc : O18Inc (i::U)) :
    O18Inc (0 :: U.map (· - i)) ∧ (U.map (· - i)).map (· + i) = U := by
  have lo := (List.pairwise_cons.mp inc).1
  constructor
  · have good : O18Inc ((i::U).map (· - i)) := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ inc
      intro x y hx _ xy
      have : i ≤ x := (List.mem_cons.mp hx).elim (fun e => e.ge) (fun h => (lo _ h).le)
      omega
    simpa using good
  · rw [List.map_map]
    exact List.map_congr_left (g := id) (fun x h => Nat.sub_add_cancel (lo x h).le)
      |>.trans (List.map_id _)
theorem edge (mono : StrictMono σ) (stable : Stable a σ (h+h+3))
    (pair : O18Pair (restrict a mono)) : Nonempty (O18Edge (restrict a mono)) := by
  obtain ⟨i,U,Q,iu,iq,dis,sib,lu,lq,adj⟩ := pair
  obtain ⟨u,eu⟩ := lower iu
  obtain ⟨q,eq⟩ := lower iq
  let P := U.map (· - i)
  let V := Q.map (· - i)
  have up : (0::P).map (· + i) = i::U := by simp [P,eu]
  have plen : P.length = U.length := List.length_map _
  have vlen : V.length = Q.length := List.length_map _
  refine ⟨⟨P,V,u,q,?_,?_,?_,?_⟩⟩
  · intro x hx hy
    exact dis (a:=x+i) (eu ▸ List.mem_map_of_mem (f:=(·+i)) hx)
      (eq ▸ List.mem_map_of_mem (f:=(·+i)) hy)
  · intro e
    obtain ⟨j,ej⟩ := sib (List.length_eq_zero_iff.mp (by rw [← plen,e]; rfl))
    exact ⟨j-i,by simp [V,ej]⟩
  · intro τ inc
    have len : V.length + (0::P).length ≤ h+h+3 := by rw [List.length_cons]; omega
    apply (orderedAdj stable V (0::P) len τ inc).mp
    apply (orderedAdj stable V (0::P) len (·+i) (fun x y lt => Nat.add_lt_add_right lt _)).mpr
    rw [up,show V.map (· + i) = Q from eq]
    exact adj
  · intro i j x y z t L R M N sz l r xy zt hx hy hz ht
    exact transfer stable (by omega) l r xy zt hx hy hz ht
theorem ramsey (a : O18Alphabet k h)
    (tree : ∀ (σ : ℕ → ℕ) (mono : StrictMono σ), O18Pair (restrict a mono)) :
    ∃ b : O18Alphabet k h, Nonempty (O18Edge b) := by
  obtain ⟨σ,mono,stable⟩ := infiniteAll (h+h+3) (color a (h+h+3))
  exact ⟨_,edge mono stable (tree σ mono)⟩
end Unwanted
end GS
end Mod_Unwanted

section Mod_Profiles
namespace GS
open SimpleGraph
namespace Degree
theorem paint {V : Type} [Finite V] (G : SimpleGraph V) (R : V → V → Prop)
    (orient : ∀ x y, G.Adj x y → R x y ∨ R y x)
    (rank : V → ℕ) (up : ∀ x y, R x y → rank x < rank y)
    (n : ℕ) (S : Set V) (deg : ∀ x ∈ S, {y | y ∈ S ∧ R x y}.ncard ≤ n) :
    χ G S ≤ n+1 := by
  classical
  rw [chi_le]
  suffices ∀ A : Finset V, ↑A ⊆ S → Paint G A (n+1) by
    simpa using this (Set.toFinite S).toFinset (by simp)
  intro A
  induction A using Finset.strongInductionOn
  rename_i A ih
  intro sub
  by_cases he : A.Nonempty
  · obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image A rank he
    obtain ⟨f,hf,pf⟩ := ih (A.erase x) (Finset.erase_ssubset hx)
      (fun _ hy => sub (Finset.mem_of_mem_erase hy))
    let B := ((A.erase x).filter (G.Adj x)).image f
    have small : B.card ≤ n := by
      refine Finset.card_image_le.trans ?_
      rw [← Set.ncard_coe_finset]
      apply le_trans _ (deg x (sub hx))
      refine Set.ncard_le_ncard ?_
      intro y hy
      obtain ⟨hm,e⟩ := Finset.mem_filter.mp hy
      have ha := Finset.mem_of_mem_erase hm
      exact ⟨sub ha,(orient x y e).resolve_right (fun r => (hmin y ha).not_gt (up _ _ r))⟩
    obtain ⟨c,hc,hb⟩ : ∃ c ∈ Finset.range (n+1), c ∉ B := by
      by_contra! hn
      have := Finset.card_le_card (show Finset.range (n+1) ⊆ B from fun u hu => hn u hu)
      rw [Finset.card_range] at this
      omega
    have avoid (y : V) (hy : y ∈ A) (e : G.Adj x y) : c ≠ f y :=
      fun eq => hb (eq.symm ▸ Finset.mem_image_of_mem f
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨e.ne.symm,hy⟩,e⟩))
    refine ⟨fun y => if y = x then c else f y,?_,?_⟩
    · intro y hy
      dsimp only
      split
      · exact Finset.mem_range.mp hc
      · exact hf y (Finset.mem_erase.mpr ⟨‹_›,hy⟩)
    · intro y hy z hz e
      dsimp only
      split <;> split
      · exact (e.ne (by subst_vars; rfl)).elim
      · subst y; exact avoid z hz e
      · subst z; exact (avoid y hy e.symm).symm
      · exact pf y (Finset.mem_erase.mpr ⟨‹_›,hy⟩) z (Finset.mem_erase.mpr ⟨‹_›,hz⟩) e
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact ⟨fun _ => 0,by simp,by simp⟩
end Degree
namespace Profiles
variable {V : Type} [Finite V]
def Out (R : V → V → Prop) (A : Set V) : Set V := {y | ∃ x ∈ A, R x y}
def Lift (R : V → V → Prop) (l : ℕ) (A B : Set V) :=
  ∀ x ∈ A, l ≤ {y | y ∈ B ∧ R x y ∧ ∀ z ∈ A, R z y → z = x}.ncard
theorem improve (R : V → V → Prop) (l : ℕ) (C E : Set V) :
    ∃ A ⊆ C, Lift R l A E ∧
      ∀ x ∈ C, {y | y ∈ E \ Out R A ∧ R x y}.ncard ≤ l := by
  classical
  let score := fun A : Set V => ((E ∩ Out R A).ncard : ℤ) - l*A.ncard
  have ne : {A | A ⊆ C}.Nonempty := ⟨∅,Set.empty_subset _⟩
  obtain ⟨A,ha,hmax⟩ := Set.Finite.exists_maximalFor score {A | A ⊆ C} (Set.toFinite _) ne
  change A ⊆ C at ha
  have best (B : Set V) (sub : B ⊆ C) : score B ≤ score A :=
    le_of_not_gt fun h => h.not_ge (hmax sub h.le)
  refine ⟨A,ha,?_,?_⟩
  · intro x hx
    let D := {y | y ∈ E ∧ R x y ∧ ∀ z ∈ A, R z y → z = x}
    have inc : E ∩ Out R A ⊆ (E ∩ Out R (A \ {x})) ∪ D := by
      rintro y ⟨hy,z,hz,e⟩
      apply or_iff_not_imp_left.mpr
      intro h
      have uniq (w) (hw : w ∈ A) (he : R w y) : w = x :=
        by_contra fun ne => h ⟨hy,w,⟨hw,ne⟩,he⟩
      exact ⟨hy,uniq z hz e ▸ e,uniq⟩
    have n := (Set.ncard_le_ncard inc).trans (Set.ncard_union_le _ _)
    have opt := best (A \ {x}) (Set.sdiff_subset.trans ha)
    have eq : (A \ {x}).ncard + 1 = A.ncard := by
      rw [← Set.ncard_insert_of_notMem (show x ∉ A \ {x} by simp),Set.insert_sdiff_singleton,Set.insert_eq_of_mem hx]
    unfold score at opt
    rw [← eq, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at opt
    change l ≤ D.ncard
    omega
  · intro x hx
    let D := {y | y ∈ E \ Out R A ∧ R x y}
    have inc : (E ∩ Out R A) ∪ D ⊆ E ∩ Out R (insert x A) := by
      rintro y (⟨hy,z,hz,e⟩|⟨⟨hy,_⟩,e⟩)
      · exact ⟨hy,z,Or.inr hz,e⟩
      · exact ⟨hy,x,Or.inl rfl,e⟩
    have dis : Disjoint (E ∩ Out R A) D := Set.disjoint_left.mpr fun _ a b => b.1.2 a.2
    have n := Set.ncard_le_ncard inc
    rw [Set.ncard_union_eq dis] at n
    have opt := best (insert x A) (Set.insert_subset hx ha)
    have cost := Nat.mul_le_mul_left l (Set.ncard_insert_le x A)
    rw [Nat.mul_succ] at cost
    unfold score at opt
    change D.ncard ≤ l
    omega
def Height (R : V → V → Prop) (l : ℕ) (A : Set V) : ℕ → Prop
  | 0 => True
  | n+1 => ∃ B, Lift R l A B ∧ Height R l B n
theorem height_sub {R : V → V → Prop} {l : ℕ} {A B : Set V} (sub : A ⊆ B) {n : ℕ}
    (h : Height R l B n) : Height R l A n := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨D,d,hd⟩ := h
    refine ⟨D,?_,hd⟩
    intro x hx
    refine (d x (sub hx)).trans (Set.ncard_le_ncard ?_)
    rintro y ⟨hy,e,p⟩
    exact ⟨hy,e,fun v hv => p v (sub hv)⟩
variable {W : Type} {T : SimpleGraph W} {a : ℕ}
abbrev Family (T : SimpleGraph W) (a : ℕ) := ∀ f : Frame T a, Set f.g.V → Prop
structure Large (P : Family T a) : Prop where
  many : ∀ n, ∃ f Y, P f Y ∧ n < χ f.H Y
  her : ∀ f Y, P f Y → ∀ Z ⊆ Y, P f Z
def Tall (f : Frame T a) (l : ℕ) (p : Bool → ℕ) (A : Set f.g.V) : Prop :=
  ∀ e, Height (f.dir e) l A (p e)
theorem tall_sub {f : Frame T a} {l : ℕ} {p : Bool → ℕ} {A B : Set f.g.V}
    (h : Tall f l p B) (s : A ⊆ B) : Tall f l p A :=
  fun e => height_sub s (h e)
def Control (P : Family T a) (l : ℕ) (p : Bool → ℕ) (e : Bool) : Prop :=
  ∀ m, ∃ n, ∀ f Y, P f Y → n < χ f.H Y →
    ∃ A ⊆ Y, Tall f l p A ∧ m < χ f.H (Y ∩ Out (f.dir e) A)
def Limited (P : Family T a) (l : ℕ) (p : Bool → ℕ) (e : Bool) (b : ℕ) : Prop :=
  ∀ f Y, P f Y → ∀ A ⊆ Y, Tall f l p A → χ f.H (Y ∩ Out (f.dir e) A) ≤ b
theorem low_sub {P : Family T a} {l : ℕ} {p : Bool → ℕ} {e : Bool} (large : Large P)
    (h : ¬ Control P l p e) :
    ∃ Q : Family T a, Q ≤ P ∧ Large Q ∧ ∃ b, Limited Q l p e b := by
  classical
  unfold Control at h
  push Not at h
  obtain ⟨b,hb⟩ := h
  let Q : Family T a := fun f Y => P f Y ∧ ∀ A ⊆ Y, Tall f l p A →
    χ f.H (Y ∩ Out (f.dir e) A) ≤ b
  refine ⟨Q,fun _ _ h => h.1,⟨?_,?_⟩,b,fun _ _ h => h.2⟩
  · intro n
    obtain ⟨f,Y,hy,big,h⟩ := hb n
    exact ⟨f,Y,⟨hy,h⟩,big⟩
  · intro f Y h Z sub
    exact ⟨large.her f Y h.1 Z sub,fun A ha ht =>
      (chi_mono _ (Set.inter_subset_inter sub (Set.Subset.refl _))).trans
      (h.2 A (ha.trans sub) ht)⟩
def raiseAt (p : Bool → ℕ) (e b : Bool) := if b = e then p b + 1 else p b
theorem starting (P : Family T a) (l : ℕ) : Control P l (fun _ => 0) true := by
  intro m
  refine ⟨m+1,?_⟩
  intro f Y _ h
  let A := Y ∩ Out (f.dir true) Y
  have low : χ f.H (Y \ A) ≤ 1 := by
    refine (chi_le _ _ _).mpr ⟨fun _ => 0,fun _ _ => Nat.zero_lt_one,?_⟩
    intro u hu v hv e
    rcases (f.adj_iff_dir true u v).mp e with e|e
    · exact (hv.2 ⟨hv.1,u,hu.1,e⟩).elim
    · exact (hu.2 ⟨hu.1,v,hv.1,e⟩).elim
  refine ⟨Y,Set.Subset.refl _,fun _ => trivial,?_⟩
  have sub : Y ⊆ A ∪ (Y \ A) := fun _ hy => or_iff_not_imp_left.mpr fun h => ⟨hy,h⟩
  exact lt_of_not_ge fun le =>
    h.not_ge ((chi_mono _ sub).trans ((chi_union _ _ _).trans (Nat.add_le_add le low)))
def Short (T : SimpleGraph W) (a l h : ℕ) :=
  ∀ (f : Frame T a) e A n, (A : Set f.g.V).Nonempty → Height (f.dir e) l A n → n < h
theorem maximal {P : Family T a} {l h : ℕ} (large : Large P) (short : Short T a l h) :
    ∃ (Q : Family T a) (p : Bool → ℕ) (e : Bool) (b : ℕ), Q ≤ P ∧ Large Q ∧ Control Q l p e ∧
      ∀ u v, Limited Q l (raiseAt p u) v b := by
  classical
  let can := fun n : ℕ => ∃ (Q : Family T a) (p : Bool → ℕ) (e : Bool), Q ≤ P ∧ Large Q ∧
    Control Q l p e ∧ p true + p false = n
  have bounded (n) (hn : can n) : n < h+h := by
    obtain ⟨Q,p,e,_,big,ctrl,rfl⟩ := hn
    obtain ⟨t,ht⟩ := ctrl 0
    obtain ⟨f,Y,hy,sz⟩ := big.many t
    obtain ⟨A,_,tall,gt⟩ := ht f Y hy sz
    have ne : A.Nonempty := by
      by_contra! emp
      simp [emp,Out,chi_zero] at gt
    exact Nat.add_lt_add (short f true A _ ne (tall true)) (short f false A _ ne (tall false))
  have ex : ∃ n, can n ∧ ¬ can (n+1) := by
    by_contra! fail
    have all (n : ℕ) : can n := Nat.rec
      (show can 0 from ⟨P,_,_,le_rfl,large,starting P l,rfl⟩) fail n
    exact Nat.lt_irrefl _ (bounded _ (all (h+h)))
  obtain ⟨n,⟨Q,p,e,sub,big,c,rfl⟩,no⟩ := ex
  have lower (R : Family T a) (s : R ≤ Q) (r : Large R) (u v : Bool) :
      ∃ D : Family T a, D ≤ R ∧ Large D ∧ ∃ b, Limited D l (raiseAt p u) v b := by
    apply low_sub r
    intro h
    apply no
    exact ⟨R,_,_,s.trans sub,r,h,by cases u <;> simp [raiseAt] <;> omega⟩
  have both (R : Family T a) (s : R ≤ Q) (r : Large R) (u : Bool) :
      ∃ D : Family T a, D ≤ R ∧ Large D ∧ ∃ b, ∀ v, Limited D l (raiseAt p u) v b := by
    obtain ⟨A,sa,la,b,fb⟩ := lower R s r u true
    obtain ⟨D,sd,ld,t,ft⟩ := lower A (sa.trans s) la u false
    refine ⟨D,sd.trans sa,ld,max b t,?_⟩
    intro v f Y hy B hb tall
    cases v
    · exact le_max_of_le_right (ft _ _ hy _ hb tall)
    · exact le_max_of_le_left (fb _ _ (sd _ _ hy) _ hb tall)
  obtain ⟨A,sa,la,b,fb⟩ := both Q le_rfl big true
  obtain ⟨D,sd,ld,t,ft⟩ := both A sa la false
  refine ⟨D,p,e,max b t,sd.trans (sa.trans sub),ld,?_,?_⟩
  · intro m
    obtain ⟨n,hn⟩ := c m
    exact ⟨n,fun f Y hy => hn f Y (sa _ _ (sd _ _ hy))⟩
  · intro u v f Y hy B hb tall
    cases u
    · exact le_max_of_le_right (ft v _ _ hy _ hb tall)
    · exact le_max_of_le_left (fb v _ _ (sd _ _ hy) _ hb tall)
variable {P : Family T a} {l b : ℕ} {p : Bool → ℕ} {e : Bool} {f : Frame T a}
    {Y : Set f.g.V}
theorem raised {C E R : Set f.g.V} (hc : Tall f l p C) (he : Tall f l p E)
    (hr : R ⊆ C) (lift : Lift (f.dir e) l R E) : Tall f l (raiseAt p e) R := by
  intro u
  by_cases eu : u = e
  · subst u
    rw [raiseAt, if_pos rfl]
    exact ⟨E,lift,he _⟩
  · rw [raiseAt, if_neg eu]
    exact height_sub hr (hc _)
theorem select (lim : ∀ u v, Limited P l (raiseAt p u) v b) (py : P f Y) (e : Bool)
    {C E : Set f.g.V} (sc : C ⊆ Y) (hc : Tall f l p C) (he : Tall f l p E) :
    ∃ R ⊆ C, χ f.H (Y ∩ Out f.H.Adj R) ≤ b+b ∧
      ∀ x ∈ C, {y | y ∈ E \ Out (f.dir e) R ∧ f.dir e x y}.ncard ≤ l := by
  obtain ⟨R,sr,priv,deg⟩ := improve (f.dir e) l C E
  refine ⟨R,sr,?_,deg⟩
  have h (v) := lim e v f Y py R (sr.trans sc) (raised hc he sr priv)
  refine le_trans (chi_mono _ ?_) ((chi_union _ _ _).trans (Nat.add_le_add (h e) (h (!e))))
  rintro y ⟨hy,x,hx,adj⟩
  rcases (f.adj_iff_dir e _ _).mp adj with r|r
  · exact Or.inl ⟨hy,x,hx,r⟩
  · exact Or.inr ⟨hy,x,hx,(f.dir_symm e _ _).mpr r⟩
theorem small (lim : ∀ u v, Limited P l (raiseAt p u) v b) (py : P f Y)
    {C : Set f.g.V} (sc : C ⊆ Y) (hc : Tall f l p C) :
    χ f.H C ≤ b+b+(l+1) := by
  obtain ⟨R,sr,cost,deg⟩ := select lim py true sc hc hc
  let A := C \ Out (f.dir true) R
  have sm : χ f.H A ≤ l+1 := by
    refine Degree.paint f.H (f.dir true) (fun x y => (f.adj_iff_dir true x y).mp) f.γ ?_ l A (fun x hx => deg _ hx.1)
    intro x y r
    exact (f.rule.mp (by simpa [Frame.dir] using r : f.D x y)).2.1
  refine le_trans (chi_mono _ ?_) ((chi_union _ _ _).trans (Nat.add_le_add cost sm))
  intro y hy
  apply or_iff_not_imp_left.mpr
  rintro hn
  refine ⟨hy,?_⟩
  rintro ⟨x,hx,r⟩
  exact hn ⟨sc hy,x,hx,(f.adj_iff_dir true _ _).mpr (Or.inl r)⟩
theorem sparse_sub {β} (hy : ∀ u, f.sparse u Y β) {Z : Set f.g.V} (sz : Z ⊆ Y) :
    ∀ u, f.sparse u Z β := by
  intro u C sc t
  refine le_trans (chi_mono _ ?_) (hy u C (sc.trans sz) t)
  exact fun _ h => ⟨sz h.1,h.2⟩
theorem bound_family {β : ℕ → ℕ}
    (fail : ¬ ∃ n, ∀ f : Frame T a, ∀ Y, (∀ e, f.sparse e Y β) → χ f.H Y ≤ n) :
    Large (T := T) (a := a) (fun f Y => ∀ e, f.sparse e Y β) := by
  push Not at fail
  exact ⟨fail, fun _ _ hy _ h => sparse_sub hy h⟩
def Test (f : Frame T a) (e : Bool) (g : ℕ → ℕ → f.g.V → f.g.V)
    (i j k r : ℕ) (x : f.g.V) := f.dir e (g j k (g k r x)) (g i r x)
structure Layers (f : Frame T a) (e : Bool) (l m n : ℕ) where
  A : ℕ → Set f.g.V
  g : ℕ → ℕ → f.g.V → f.g.V
  R : ℕ → ℕ → Set f.g.V
  hit : ℕ → ℕ → Bool
  exists_pt : ∀ i, i < n → (A i).Nonempty
  apart : ∀ i j, i < j → j < n → Disjoint (A i) (A j)
  enough : ∀ i j, i < j → j < n → ∀ y ∈ A j, m ≤ {x | x ∈ A i ∧ f.dir e x y}.ncard
  sub : ∀ i j, i < j → j < n → R i j ⊆ A i
  avoid : ∀ i j k, i < j → j < k → k < n → ∀ x ∈ R i j, ∀ y ∈ A k, ¬ f.H.Adj x y
  covered : ∀ i j, i < j → j < n → hit i j = true → ∀ x ∈ A j,
    g i j x ∈ R i j ∧ f.dir e (g i j x) x
  uncovered : ∀ i j, i < j → j < n → hit i j = false →
    ∀ x ∈ A i, {y | y ∈ A j ∧ f.dir e x y}.ncard ≤ l
  stable : ∀ i j k r, i < j → j < k → k < r → r < n → ∀ x ∈ A r, ∀ y ∈ A r,
    Test f e g i j k r x ↔ Test f e g i j k r y
structure Future {m n} (z : Layers f e l m n) (Y Z : Set f.g.V) (p : Bool → ℕ) : Prop where
  sub : Z ⊆ Y
  old : ∀ i, i < n → z.A i ⊆ Y
  tall : ∀ i, i < n → Tall f l p (z.A i)
  apart : ∀ i, i < n → Disjoint (z.A i) Z
  enough : ∀ i, i < n → ∀ y ∈ Z, m ≤ {x | x ∈ z.A i ∧ f.dir e x y}.ncard
  avoid : ∀ i j, i < j → j < n → ∀ x ∈ z.R i j, ∀ y ∈ Z, ¬ f.H.Adj x y
variable {m n : ℕ}
structure Next (z : Layers f e l m n) (Z : Set f.g.V) (p : Bool → ℕ) (t : ℕ) where
  C : Set f.g.V
  U : Set f.g.V
  R : ℕ → Set f.g.V
  g : ℕ → f.g.V → f.g.V
  hit : ℕ → Bool
  inZ : C ⊆ Z
  ne : C.Nonempty
  tall : Tall f l p C
  subZ : U ⊆ Z
  big : t < χ f.H U
  apart : Disjoint C U
  enough : ∀ y ∈ U, m ≤ {x | x ∈ C ∧ f.dir e x y}.ncard
  sub : ∀ i, i < n → R i ⊆ z.A i
  avoid : ∀ i, i < n → ∀ x ∈ R i, ∀ y ∈ U, ¬ f.H.Adj x y
  covered : ∀ i, i < n → hit i = true → ∀ x ∈ C, g i x ∈ R i ∧ f.dir e (g i x) x
  uncovered : ∀ i, i < n → hit i = false → ∀ x ∈ z.A i, {y | y ∈ C ∧ f.dir e x y}.ncard ≤ l
  stable : ∀ i j k, i < j → j < k → k < n → ∀ x ∈ C, ∀ y ∈ C,
    f.dir e (z.g j k (g k x)) (g i x) ↔ f.dir e (z.g j k (g k y)) (g i y)
abbrev Palette (n : ℕ) := (Fin n → Bool) × (Fin n → Fin n → Fin n → Bool)
theorem cell {K : Type} [Fintype K] (D : f.g.V → f.g.V → Prop)
    (c : f.g.V → K) (Z A : Set f.g.V) (u : ℕ)
    (big : Fintype.card K * u < χ f.H (Z ∩ Out D A)) :
    ∃ k, u < χ f.H (Z ∩ Out D {x | x ∈ A ∧ c x = k}) := by
  classical
  by_contra! h
  apply big.not_ge
  have le := chi_cover f.H Finset.univ (fun k => Z ∩ Out D {x | x ∈ A ∧ c x = k})
    u (fun k _ => h k)
  rw [Finset.card_univ] at le
  refine (chi_mono _ ?_).trans le
  rintro y ⟨hy,x,hx,r⟩
  exact ⟨c x,Finset.mem_univ _,hy,x,⟨hx,rfl⟩,r⟩
theorem grow {β : ℕ → ℕ}
    (inc : P ≤ fun f Y => ∀ u, f.sparse u Y β)
    (large : Large P) (lim : ∀ u v, Limited P l (raiseAt p u) v b)
    (ctrl : Control P l p e) (m n t : ℕ) :
    ∃ q, ∀ (f : Frame T a) (Y Z : Set f.g.V), P f Y → q < χ f.H Z →
      ∀ z : Layers f e l m n, Future z Y Z p → Nonempty (Next z Z p t) := by
  classical
  let u := b+b+(l+1)+n*(b+b)+β m+t
  obtain ⟨q,hq⟩ := ctrl (Fintype.card (Palette n)*u)
  refine ⟨q,?_⟩
  intro f Y Z py big z hz
  obtain ⟨A,az,ta,ma⟩ := hq f Z (large.her f Y py Z hz.sub) big
  have ex (i : ℕ) : ∃ R ⊆ z.A i, χ f.H (Y ∩ Out f.H.Adj R) ≤ b+b ∧
      (i < n → ∀ x ∈ z.A i, {y | y ∈ A \ Out (f.dir e) R ∧ f.dir e x y}.ncard ≤ l) := by
    by_cases h : i < n
    · obtain ⟨R,sub,cost,deg⟩ := select lim py e (hz.old i h) (hz.tall i h) ta
      exact ⟨R,sub,cost,fun _ => deg⟩
    · exact ⟨∅,Set.empty_subset _,by simp [Out,chi_zero],fun hh => (h hh).elim⟩
  choose R sub cost deg using ex
  let G := fun i x => if h : x ∈ Out (f.dir e) (R i) then Classical.choose h else x
  let c : f.g.V → Palette n := fun x =>
    (fun i => decide (x ∈ Out (f.dir e) (R i.val)),
      fun i j k => decide (f.dir e (z.g j.val k.val (G k.val x)) (G i.val x)))
  obtain ⟨v,hv⟩ := cell (f.dir e) c Z A u ma
  let C := {x | x ∈ A ∧ c x = v}
  let B := {y | ∃ i ∈ Finset.range n, y ∈ Y ∩ Out f.H.Adj (R i)}
  let D := Z ∩ Out (f.dir e) C
  let E := {y | y ∈ Y ∧ y ∉ C ∧ 1 ≤ {x | x ∈ C ∧ f.dir (!e) y x}.ncard ∧
    {x | x ∈ C ∧ f.dir (!e) y x}.ncard ≤ m}
  let U := D \ ((A ∪ B) ∪ E)
  have sc : C ⊆ A := fun _ h => h.1
  have cc := small lim py (az.trans hz.sub) ta
  have cb : χ f.H B ≤ n*(b+b) := by
    simpa only [Finset.card_range] using chi_cover f.H (Finset.range n)
      (fun i => Y ∩ Out f.H.Adj (R i)) (b+b) (fun i _ => cost i)
  have ce : χ f.H E ≤ β m := inc f Y py (!e) C (sc.trans (az.trans hz.sub)) m
  have mode (i : Fin n) (x) (hx : x ∈ C) : decide (x ∈ Out (f.dir e) (R i.val)) = v.1 i :=
    congrArg (fun w : Palette n => w.1 i) hx.2
  let hit := fun i => if h : i < n then v.1 ⟨i,h⟩ else false
  refine ⟨⟨C,U,R,G,hit,sc.trans az,?_,tall_sub ta sc,fun _ hy => hy.1.1,?_,?_,?_,
    fun i _ => sub i,?_,?_,?_,?_⟩⟩
  · by_contra! h
    change u < χ f.H (Z ∩ Out (f.dir e) C) at hv
    simp [h,Out,chi_zero] at hv
  · by_contra! h
    have cov : D ⊆ ((A ∪ B) ∪ E) ∪ U := fun _ hd => or_iff_not_imp_left.mpr fun hn => ⟨hd,hn⟩
    have cut := fun S T s t (i : χ f.H S ≤ s) (j : χ f.H T ≤ t) =>
      (chi_union _ _ _).trans (Nat.add_le_add i j)
    exact hv.not_ge ((chi_mono _ cov).trans
      (cut _ _ _ _ (cut _ _ _ _ (cut _ _ _ _ cc cb) ce) h))
  · exact Set.disjoint_left.mpr fun x hx hu => hu.2 (Or.inl (Or.inl (sc hx)))
  · rintro y ⟨⟨hy,x,hx,r⟩,hn⟩
    rw [show {x | x ∈ C ∧ f.dir e x y} = {x | x ∈ C ∧ f.dir (!e) y x}
      by ext; simp [Frame.dir_symm]]
    by_contra! low
    refine hn (Or.inr ⟨hz.sub hy,fun h => hn (Or.inl (Or.inl (sc h))),?_,low.le⟩)
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,hx,(f.dir_symm e _ _).mpr r⟩
  · intro i hi x hx y hy h
    exact hy.2 (Or.inl (Or.inr ⟨i,Finset.mem_range.mpr hi,hz.sub hy.1.1,x,hx,h⟩))
  · intro i hi h x hx
    have mem := of_decide_eq_true ((mode ⟨i,hi⟩ x hx).trans (by simpa [hit,hi] using h))
    dsimp [G]
    rw [dif_pos mem]
    exact Classical.choose_spec mem
  · intro i hi h x hx
    refine le_trans (Set.ncard_le_ncard ?_) (deg i hi x hx)
    rintro y ⟨hy,r⟩
    refine ⟨⟨sc hy,?_⟩,r⟩
    exact of_decide_eq_false ((mode ⟨i,hi⟩ y hy).trans (by simpa [hit,hi] using h))
  · intro i j k ij jk kn x hx y hy
    have eq := congrArg (fun w : Palette n =>
      w.2 ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,kn⟩) (hx.2.trans hy.2.symm)
    exact decide_eq_decide.mp eq
theorem advance {t : ℕ} {Z : Set f.g.V} {z : Layers f e l m n} (hz : Future z Y Z p)
    (d : Next z Z p t) : ∃ w : Layers f e l m (n+1), Future w Y d.U p := by
  classical
  let A := fun i => if i = n then d.C else z.A i
  let R := fun i j => if j = n then d.R i else z.R i j
  let g := fun i j => if j = n then d.g i else z.g i j
  let hit := fun i j => if j = n then d.hit i else z.hit i j
  suffices ∃ w : Layers f e l m (n+1), w.A = A ∧ w.R = R by
    obtain ⟨w,ha,hr⟩ := this
    refine ⟨w,d.subZ.trans hz.sub,?_,?_,?_,?_,?_⟩
    · intro i hi
      rw [ha]
      by_cases h : i = n
      · simpa [A,h] using d.inZ.trans hz.sub
      · simpa [A,h] using hz.old i (by omega)
    · intro i hi
      rw [ha]
      by_cases h : i = n
      · simpa [A,h] using d.tall
      · simpa [A,h] using hz.tall i (by omega)
    · intro i hi
      rw [ha]
      by_cases h : i = n
      · simpa [A,h] using d.apart
      · simpa [A,h] using (hz.apart i (by omega)).mono_right d.subZ
    · intro i hi y hy
      rw [ha]
      by_cases h : i = n
      · simpa [A,h] using d.enough y hy
      · simpa [A,h] using hz.enough i (by omega) y (d.subZ hy)
    · intro i j ij jn x hx y hy
      rw [hr] at hx
      by_cases h : j = n
      · exact d.avoid i (by omega) x (by simpa [R,h] using hx) y hy
      · exact hz.avoid i j ij (by omega) x (by simpa [R,h] using hx) y (d.subZ hy)
  refine ⟨⟨A,g,R,hit,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · intro i hi
    by_cases h : i = n
    · simpa [A,h] using d.ne
    · simpa [A,h] using z.exists_pt i (by omega)
  · intro i j ij jn
    have hi : i ≠ n := by omega
    by_cases h : j = n
    · simpa [A,h,hi] using (hz.apart i (by omega)).mono_right d.inZ
    · simpa [A,h,hi] using z.apart i j ij (by omega)
  · intro i j ij jn y hy
    have hi : i ≠ n := by omega
    by_cases h : j = n
    · simpa [A,hi] using hz.enough i (by omega) y (d.inZ (by simpa [A,h] using hy))
    · simpa [A,hi] using z.enough i j ij (by omega) y (by simpa [A,h] using hy)
  · intro i j ij jn
    have hi : i ≠ n := by omega
    by_cases h : j = n
    · simpa [A,R,h,hi] using d.sub i (by omega)
    · simpa [A,R,h,hi] using z.sub i j ij (by omega)
  · intro i j k ij jk kn x hx y hy
    have hj : j ≠ n := by omega
    have hr : x ∈ z.R i j := by simpa [R,hj] using hx
    by_cases h : k = n
    · exact hz.avoid i j ij (by omega) x hr y (d.inZ (by simpa [A,h] using hy))
    · exact z.avoid i j k ij jk (by omega) x hr y (by simpa [A,h] using hy)
  · intro i j ij jn
    by_cases h : j = n
    · simpa [A,g,R,hit,h] using d.covered i (by omega)
    · simpa [A,g,R,hit,h] using z.covered i j ij (by omega)
  · intro i j ij jn
    have hi : i ≠ n := by omega
    by_cases h : j = n
    · simpa [A,hit,h,hi] using d.uncovered i (by omega)
    · simpa [A,hit,h,hi] using z.uncovered i j ij (by omega)
  · intro i j k r ij jk kr rn
    have hk : k ≠ n := by omega
    by_cases h : r = n
    · simpa [Test,A,g,h,hk] using d.stable i j k ij jk (by omega)
    · simpa [Test,A,g,h,hk] using z.stable i j k r ij jk kr (by omega)
theorem build {β : ℕ → ℕ}
    (inc : P ≤ fun f Y => ∀ u, f.sparse u Y β)
    (large : Large P) (lim : ∀ u v, Limited P l (raiseAt p u) v b)
    (ctrl : Control P l p e) (m n t : ℕ) :
    ∃ (f : Frame T a) (Y Z : Set f.g.V) (z : Layers f e l m n),
      P f Y ∧ t < χ f.H Z ∧ Future z Y Z p := by
  induction n generalizing t with
  | zero =>
    obtain ⟨f,Y,py,big⟩ := large.many t
    let z : Layers f e l m 0 := ⟨fun _ => ∅,fun _ _ => id,fun _ _ => ∅,fun _ _ => false,
      by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩
    exact ⟨f,Y,Y,z,py,big,Set.Subset.refl _,by simp,by simp,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := grow inc large lim ctrl m n t
    obtain ⟨f,Y,Z,z,py,big,hz⟩ := ih q
    obtain ⟨d⟩ := hq f Y Z py big z hz
    obtain ⟨w,hw⟩ := advance hz d
    exact ⟨f,Y,d.U,w,py,d.big,hw⟩
end Profiles
end GS
end Mod_Profiles

section Mod_Thinning
namespace GS
open SimpleGraph
namespace Thinning
section Ramsey
variable {X C : Type} [LinearOrder X]
def inside (S : Finset X) (L : List X) : Prop :=
  L.Pairwise (· < ·) ∧ ∀ x ∈ L, x ∈ S
theorem inside_subset {S T : Finset X} {L : List X} (h : inside S L)
    (sub : S ⊆ T) : inside T L := ⟨h.1,fun x hx => sub (h.2 x hx)⟩
def hom (k : ℕ) (S : Finset X) (c : List X → C) : Prop :=
  ∃ a, ∀ L : List X, L.length = k → inside S L → c L = a
def Arrow (C : Type) (k n m : ℕ) : Prop :=
  ∀ {X : Type} [LinearOrder X] (S : Finset X), m ≤ S.card →
    ∀ c : List X → C, ∃ T ⊆ S, n ≤ T.card ∧ hom k T c
theorem leastStep (k : ℕ) (ih : ∀ n, ∃ m, Arrow C k n m) (n : ℕ) :
    ∃ m, ∀ {X : Type} [LinearOrder X] (S : Finset X), m ≤ S.card →
      ∀ c : List X → C, ∃ T ⊆ S, n ≤ T.card ∧
        ∀ x : X, ∃ a : C, x ∈ T → ∀ L : List X, L.length = k → inside T L →
          (∀ y ∈ L, x < y) → c (x::L) = a := by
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
    have lt : ∀ y ∈ T, x < y := fun y hy => S.min'_lt_of_mem_erase_min' ne (us (tu hy))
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
theorem finiteRamsey [Fintype C] (k n : ℕ) : ∃ m, Arrow C k n m := by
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
    have pigeon : ∃ a, n ≤ (B a).card := by
      by_contra! small
      have cov : T ⊆ Finset.univ.biUnion B :=
        fun x hx => Finset.mem_biUnion.mpr ⟨g x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
      have le : T.card ≤ Fintype.card C*n :=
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
    ∃ m, ∀ {X : Type} [LinearOrder X] (S : Finset X), m ≤ S.card →
      ∀ c : List X → C, ∃ T ⊆ S, n ≤ T.card ∧ ∀ j ≤ k, hom j T c := by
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
  f : List (Fin d) → Fin N
  mem : ∀ a : List (Fin d), a.length ≤ h → f a ∈ S
  lt : ∀ a b : List (Fin d), a.length ≤ h → b.length ≤ h → a < b → f a < f b
variable {d h N : ℕ} {S : Finset (Fin N)}
theorem labelling (d h : ℕ) (size : Nat.card (Addr d h) ≤ S.card) :
    Nonempty (Lab d h N S) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  let A := (Finset.univ : Finset (Addr d h)).image Subtype.val
  have card : A.card = Nat.card (Addr d h) := by
    unfold A
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
      Nat.card_eq_fintype_card]
  obtain ⟨T,sub,eq⟩ := Finset.exists_subset_card_eq (card.le.trans size)
  let g := ((A.orderIsoOfFin rfl).symm.trans (T.orderIsoOfFin eq))
  have mem (a : List (Fin d)) (ha : a.length ≤ h) : a ∈ A :=
    Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,rfl⟩
  let f := fun a : List (Fin d) =>
    (g (if ha : a.length ≤ h then ⟨a,mem _ ha⟩ else ⟨[],mem [] (Nat.zero_le _)⟩)).val
  refine ⟨⟨f,fun a _ => sub (g _).property,?_⟩⟩
  intro a b ha hb ab
  unfold f
  rw [dif_pos ha,dif_pos hb]
  exact g.strictMono (show (⟨a,mem _ ha⟩ : A) < ⟨b,mem _ hb⟩ from ab)
namespace Lab
variable (L : Lab d h N S)
def down (s : List (Fin d)) : List (Fin d) → List (Fin N)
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
    ∃ y u, t = y :: u ∧ ∃ v, x = L.f (s ++ y :: v) ∧ v.length ≤ u.length := by
  induction t generalizing s with
  | nil => simp [down] at hx
  | cons y u ih =>
    refine ⟨y,u,rfl,?_⟩
    rw [down] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨[],rfl,Nat.zero_le _⟩
    obtain ⟨a,b,rfl,v,rfl,hv⟩ := ih hx
    exact ⟨a::v,by simp,by simpa using hv⟩
theorem inside_down (s t : List (Fin d)) (ht : s.length + t.length ≤ h) :
    inside S (L.down s t) := by
  induction t generalizing s with
  | nil => simp [inside,down]
  | cons a t ih =>
    rw [List.length_cons] at ht
    have ha : (s ++ [a]).length ≤ h := by simp; omega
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
    (ht : (s ++ a::t).length ≤ h) (hu : (s ++ b::u).length ≤ h) :
    ∀ x ∈ L.down s (a::t), ∀ y ∈ L.down s (b::u), x < y := by
  intro x hx y hy
  obtain ⟨a',t',e,v,rfl,hv⟩ := L.member hx
  obtain ⟨b',u',e',w,rfl,hw⟩ := L.member hy
  cases e
  cases e'
  apply L.lt _ _ (by simp at ht ⊢;omega) (by simp at hu ⊢;omega)
  exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (List.Lex.rel ab) s)
theorem monoDown (s a b : List (Fin d))
    (ha : s.length + a.length ≤ h) (hb : s.length + b.length ≤ h)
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
    (ha : s.length + a.length ≤ h) (hb : s.length + b.length ≤ h)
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
theorem child (x y : Addr d h) : (∃ i, (L.image x).val = i :: (L.image y).val) ↔
    (∃ j, x.val = j :: y.val) := by
  constructor
  · rintro ⟨i,e⟩
    rcases x with ⟨_ | ⟨a,t⟩,h⟩
    · simp [image,down] at e
    · change (L.down [] (a::t).reverse).reverse = i :: (L.image y).val at e
      rw [List.reverse_cons,L.join] at e
      simp only [down,List.reverse_append,List.reverse_singleton,List.singleton_append] at e
      have ht : t.length ≤ _ := Nat.le_of_succ_le h
      have he : L.image ⟨t,ht⟩ = L.image y := Subtype.ext (List.cons.inj e).2
      exact ⟨a,congrArg (fun z : Addr d _ => a :: z.val) (L.image_inj he)⟩
  · rintro ⟨a,he⟩
    refine ⟨L.f (y.val.reverse ++ [a]),?_⟩
    simp [image,he,L.join,down]
def embedding : Full d h ↪g Full N h :=
  ⟨⟨L.image,L.image_inj⟩,fun {x y} => or_congr (L.child x y) (L.child y x)⟩
end Lab
def Before (a b : List (Fin d)) : Prop :=
  a = [] ∨ b = [] ∨ ∃ i j A B, a = i::A ∧ b = j::B ∧ i < j
def Pattern (s a b : List (Fin d)) (x y : Addr d h) : Prop :=
  x.val.reverse = s ++ a ∧ y.val.reverse = s ++ b ∧ Before a b
namespace Lab
variable (L : Lab d h N S)
def triple (s a b : List (Fin d)) := (L.down [] s ++ L.down s a) ++ L.down s b
theorem sorted {s a b : List (Fin d)} {x y : Addr d h} (p : Pattern s a b x y) :
    inside S (L.triple s a b) := by
  obtain ⟨ex,ey,ord⟩ := p
  have ha : (s ++ a).length ≤ h := by rw [← ex,List.length_reverse]; exact x.property
  have hb : (s ++ b).length ≤ h := by rw [← ey,List.length_reverse]; exact y.property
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
  if hl : L.length ≤ h then ⟨L.reverse,by simpa using hl⟩ else ⟨[],Nat.zero_le _⟩
variable {C : Type}
def read (c : Addr N h → Addr N h → C) (L : List (Fin N)) (r t : ℕ) : C × C :=
  let x := address h (L.take (r+t))
  let y := address h (L.take r ++ L.drop (r+t))
  (c x y,c y x)
theorem read_block (c : Addr N h → Addr N h → C) (S A B : List (Fin N)) :
    read c ((S ++ A) ++ B) S.length A.length =
      (c (address h (S ++ A)) (address h (S ++ B)),
       c (address h (S ++ B)) (address h (S ++ A))) := by
  have eq : ((S ++ A) ++ B).take S.length = S := by
    rw [List.append_assoc,List.take_left]
  unfold read
  rw [eq,← List.length_append,List.take_left,List.drop_left]
theorem Lab.decode (L : Lab d h N S) (c : Addr N h → Addr N h → C)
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
def Regular (c : Addr N h → Addr N h → C) (f : Full d h ↪g Full N h) : Prop :=
  ∀ {x y u v : Addr d h} {s a b t A B : List (Fin d)},
    Pattern s a b x y → Pattern t A B u v →
    s.length = t.length → a.length = A.length → b.length = B.length →
    (c (f x) (f y),c (f y) (f x)) = (c (f u) (f v),c (f v) (f u))
theorem pairs (C : Type) [Finite C] (d h : ℕ) :
    ∃ M, ∀ N ≥ M, ∀ c : Addr N h → Addr N h → C,
      ∃ f : Full d h ↪g Full N h, (∀ x, (f x).val.length = x.val.length) ∧
        (∀ x y : Addr d h, x.val.reverse < y.val.reverse →
          (f x).val.reverse < (f y).val.reverse) ∧ Regular c f := by
  classical
  let := Fintype.ofFinite C
  obtain ⟨M,hM⟩ := allLengths (C := Fin (h+1) → Fin (h+1) → C × C)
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
    have hx : s.length + a.length ≤ h := by
      rw [← List.length_append,← p.1,List.length_reverse]
      exact x.property
    have hy : s.length + b.length ≤ h := by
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
end Mod_Thinning

section Mod_Canonical
namespace GS
open SimpleGraph Thinning
variable {W : Type} {T : SimpleGraph W} {a d h : ℕ}
def tag (f : Frame T a) (x y : f.g.V) : Prop × Prop × Prop × Prop × Prop :=
  (x = y, f.g.G.Adj x y, f.γ x < f.γ y, f.γ x = f.γ y, f.D x y)
abbrev TreeHomogeneous (f : Frame T a) (p : Addr d h → f.g.V) : Prop :=
  ∀ {x y u v : Addr d h} {s a b t A B : List (Fin d)},
    Pattern s a b x y → Pattern t A B u v →
    s.length = t.length → a.length = A.length → b.length = B.length →
    (tag f (p x) (p y),tag f (p y) (p x)) = (tag f (p u) (p v),tag f (p v) (p u))
namespace Canonical
variable {f : Frame T a} {p : Addr d h → f.g.V} {e : Bool}
theorem tests {x y u v : f.g.V} (eq : tag f x y = tag f u v) :
    (x = y ↔ u = v) ∧ (f.g.G.Adj x y ↔ f.g.G.Adj u v) ∧
    (f.γ x < f.γ y ↔ f.γ u < f.γ v) ∧ (f.γ x = f.γ y ↔ f.γ u = f.γ v) ∧
    (f.D x y ↔ f.D u v) := by
  simpa only [tag,Prod.mk.injEq,eq_iff_iff] using eq
theorem split (l m : List (Fin d)) :
    ∃ s u v, l = s ++ u ∧ m = s ++ v ∧ (u = [] ∨ v = [] ∨
      ∃ i j L M, u = i::L ∧ v = j::M ∧ i ≠ j) := by
  induction l generalizing m with
  | nil => exact ⟨[],[],m,rfl,rfl,Or.inl rfl⟩
  | cons i l ih =>
    cases m with
    | nil => exact ⟨[],i::l,[],rfl,rfl,Or.inr (Or.inl rfl)⟩
    | cons j m =>
      by_cases h : i = j
      · subst j
        obtain ⟨s,u,v,rfl,rfl,hs⟩ := ih m
        exact ⟨i::s,u,v,rfl,rfl,hs⟩
      · exact ⟨[],i::l,j::m,rfl,rfl,Or.inr (Or.inr ⟨i,j,l,m,rfl,rfl,h⟩)⟩
def ray (h : ℕ) (s : List (Fin d)) (i : Fin d) (n : ℕ) : Addr d h :=
  address h (s ++ List.replicate n i)
theorem word {s : List (Fin d)} {n : ℕ} (i : Fin d) (hn : s.length + n ≤ h) :
    (ray h s i n).val.reverse = s ++ List.replicate n i := by
  rw [ray,address,dif_pos (by simpa using hn)]
  exact List.reverse_reverse _
theorem level {s : List (Fin d)} {n : ℕ} (i : Fin d) (hn : s.length + n ≤ h) :
    (ray h s i n).val.length = s.length + n := by
  rw [← List.length_reverse,word i hn,List.length_append,List.length_replicate]
theorem child {s : List (Fin d)} {n : ℕ} (i : Fin d) (hn : s.length + (n+1) ≤ h) :
    (ray h s i (n+1)).val = i :: (ray h s i n).val := by
  apply List.reverse_inj.mp
  rw [word i hn,List.reverse_cons,word i (show s.length + n ≤ h by omega),
    List.replicate_succ',List.append_assoc]
theorem separate {s : List (Fin d)} {n : ℕ} (hn : s.length + (n+1) ≤ h) :
    Function.Injective (fun i => ray h s i (n+1)) := by
  intro i j he
  have a := congrArg Subtype.val he
  change (ray h s i (n+1)).val = (ray h s j (n+1)).val at a
  rw [child i hn,child j hn] at a
  exact (List.cons.inj a).1
theorem pat {s : List (Fin d)} {m n : ℕ} {i j : Fin d} (lt : i < j)
    (hm : s.length + (m+1) ≤ h) (hn : s.length + (n+1) ≤ h) :
    Pattern s (List.replicate (m+1) i) (List.replicate (n+1) j)
      (ray h s i (m+1)) (ray h s j (n+1)) :=
  ⟨word _ hm,word _ hn,Or.inr (Or.inr ⟨i,j,_,_,List.replicate_succ,
    List.replicate_succ,lt⟩)⟩
theorem cloneBoth (reg : TreeHomogeneous f p) {s L M : List (Fin d)} {i j : Fin d}
    {x y : Addr d h} (hx : x.val.reverse = s ++ i::L)
    (hy : y.val.reverse = s ++ j::M) (ne : i ≠ j) :
    ∃ t : Fin d, ∀ u : Fin d, u ≠ t →
      tag f (p x) (p y) =
        tag f (p (ray h s u (L.length+1))) (p (ray h s t (M.length+1))) ∧
      tag f (p y) (p x) =
        tag f (p (ray h s t (M.length+1))) (p (ray h s u (L.length+1))) := by
  have hm : s.length + (L.length+1) ≤ h := by
    simpa [hx] using (show x.val.reverse.length ≤ h by simpa using x.property)
  have hn : s.length + (M.length+1) ≤ h := by
    simpa [hy] using (show y.val.reverse.length ≤ h by simpa using y.property)
  rcases lt_or_gt_of_ne ne with ij|ij
  · let t : Fin d := ⟨d-1,by omega⟩
    refine ⟨t,fun u ut => ?_⟩
    have lt : u < t := by have ht : t.val = d-1 := rfl; omega
    have orig : Pattern s (i::L) (j::M) x y := ⟨hx,hy,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,ij⟩)⟩
    have hh := reg orig (pat lt hm hn) rfl (by simp) (by simp)
    exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  · let t : Fin d := ⟨0,by omega⟩
    refine ⟨t,fun u ut => ?_⟩
    have lt : t < u := by have ht : t.val = 0 := rfl; omega
    have orig : Pattern s (j::M) (i::L) y x := ⟨hy,hx,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,ij⟩)⟩
    have hh := reg orig (pat lt hn hm) rfl (by simp) (by simp)
    exact ⟨congrArg Prod.snd hh,congrArg Prod.fst hh⟩
theorem clone (reg : TreeHomogeneous f p) {s L M : List (Fin d)} {i j : Fin d}
    {x y : Addr d h} (hx : x.val.reverse = s ++ i::L)
    (hy : y.val.reverse = s ++ j::M) (ne : i ≠ j) :
    ∃ t : Fin d, ∀ u : Fin d, u ≠ t →
      tag f (p x) (p y) =
        tag f (p (ray h s u (L.length+1))) (p (ray h s t (M.length+1))) := by
  obtain ⟨t,ht⟩ := cloneBoth reg hx hy ne
  exact ⟨t,fun u hu => (ht u hu).1⟩
theorem colors (reg : TreeHomogeneous f p) {s : List (Fin d)} {n : ℕ}
    (hn : s.length + (n+1) ≤ h) (i j : Fin d) (ne : i ≠ j)
    (eq : f.γ (p (ray h s i (n+1))) = f.γ (p (ray h s j (n+1)))) (u v : Fin d) :
    f.γ (p (ray h s u (n+1))) = f.γ (p (ray h s v (n+1))) := by
  let F := fun i => f.γ (p (ray h s i (n+1)))
  have ordered : ∃ i j, i < j ∧ F i = F j := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,j,h,eq⟩
    · exact ⟨j,i,h,eq.symm⟩
  obtain ⟨a,b,ab,hab⟩ := ordered
  have use (u v) (uv : u < v) : F u = F v :=
    (tests (congrArg Prod.fst
      (reg (pat ab hn hn) (pat uv hn hn) rfl (by simp) (by simp)))).2.2.2.1.mp hab
  rcases lt_trichotomy u v with uv|rfl|vu
  · exact use u v uv
  · rfl
  · exact (use v u vu).symm
theorem chainEdge (Z : ℕ → f.g.V) {H : ℕ}
    (step : ∀ i, i < H → f.dir e (Z i) (Z (i+1))) {m n : ℕ}
    (hm : m ≤ H) (hn : n ≤ H) (z : f.g.V) (col : f.γ z = f.γ (Z m)) :
    (z = Z n → m = n) ∧
    (f.g.G.Adj z (Z n) → f.γ z < f.γ (Z n) →
      f.D z (Z n) ∧ ((e = true ∧ m+1 = n) ∨ (e = false ∧ n+1 = m))) := by
  cases e with
  | true =>
    have st (i : ℕ) (hi : i < H) : f.D (Z i) (Z (i+1)) := step i hi
    have mono : ∀ i j, i < j → j ≤ H → f.γ (Z i) < f.γ (Z j) := by
      intro i j ij
      induction j, ij using Nat.le_induction with
      | base => exact fun hi => (f.rule.mp (st i hi)).2.1
      | succ j _ ih => exact fun hj => (ih (by omega)).trans (f.rule.mp (st j hj)).2.1
    refine ⟨fun eq => ?_, fun adj lt => ?_⟩
    · rw [eq] at col
      rcases lt_trichotomy m n with lt|eq|gt
      · exact ((mono m n lt hn).ne col.symm).elim
      · exact eq
      · exact ((mono n m gt hm).ne col).elim
    · have mn : m < n := by
        rw [col] at lt
        rcases lt_trichotomy m n with l|rfl|g
        · exact l
        · exact (lt.ne rfl).elim
        · exact (lt.asymm (mono n m g hm)).elim
      have eq : m+1 = n := by
        by_contra he
        have hb := f.rule.mp (st (n-1) (by omega))
        rw [show n-1+1 = n by omega] at hb
        have lower := hb.2.2 z adj lt
        rw [col] at lower
        exact lower.not_gt (mono _ _ (by omega) (by omega))
      have hb := f.rule.mp (st m (by omega))
      rw [eq] at hb
      exact ⟨f.rule.mpr ⟨adj,lt,by rw [col]; exact hb.2.2⟩,Or.inl ⟨rfl,eq⟩⟩
  | false =>
    have st (i : ℕ) (hi : i < H) : f.D (Z (i+1)) (Z i) := step i hi
    have mono : ∀ i j, i < j → j ≤ H → f.γ (Z j) < f.γ (Z i) := by
      intro i j ij
      induction j, ij using Nat.le_induction with
      | base => exact fun hi => (f.rule.mp (st i hi)).2.1
      | succ j _ ih => exact fun hj => (f.rule.mp (st j hj)).2.1.trans (ih (by omega))
    refine ⟨fun eq => ?_, fun adj lt => ?_⟩
    · rw [eq] at col
      rcases lt_trichotomy m n with lt|eq|gt
      · exact ((mono m n lt hn).ne col).elim
      · exact eq
      · exact ((mono n m gt hm).ne col.symm).elim
    · have nm : n < m := by
        rw [col] at lt
        rcases lt_trichotomy n m with l|rfl|g
        · exact l
        · exact (lt.ne rfl).elim
        · exact (lt.asymm (mono m n g hn)).elim
      have hb := f.rule.mp (st n (by omega))
      have eq : n+1 = m := by
        by_contra he
        have lower := hb.2.2 z adj lt
        rw [col] at lower
        exact lower.not_gt (mono _ _ (by omega) (by omega))
      rw [eq] at hb
      exact ⟨f.rule.mpr ⟨adj,lt,by rw [col]; exact hb.2.2⟩,Or.inr ⟨rfl,eq⟩⟩
theorem modelPair (ha : a+1 < d) (hd : 2 < d)
    (same : ∀ x y, x.val.length = y.val.length → p x = p y → x = y)
    (reg : TreeHomogeneous f p) (x y : Addr d h)
    (rel : p x = p y ∨ (f.g.G.Adj (p x) (p y) ∧ f.γ (p x) < f.γ (p y))) :
    ∃ (s : List (Fin d)) (i : Fin d) (m n : ℕ) (z : f.g.V),
      x.val.length = s.length + m ∧ y.val.length = s.length + n ∧
      tag f (p x) (p y) = tag f z (p (ray h s i n)) ∧
      f.γ z = f.γ (p (ray h s i m)) := by
  classical
  obtain ⟨s,L,M,hx,hy,hs⟩ := split x.val.reverse y.val.reverse
  have lx : x.val.length = s.length + L.length := by
    rw [← List.length_reverse,hx,List.length_append]
  have ly : y.val.length = s.length + M.length := by
    rw [← List.length_reverse,hy,List.length_append]
  have hm : s.length + L.length ≤ h := lx ▸ x.property
  have hn : s.length + M.length ≤ h := ly ▸ y.property
  rcases hs with hnil|hs
  · let t : Fin d := ⟨0,by omega⟩
    have bt : Before (List.replicate L.length t) (List.replicate M.length t) :=
      Or.inl (by simp [hnil])
    have orig : Pattern s L M x y := ⟨hx,hy,Or.inl hnil⟩
    exact ⟨s,t,L.length,M.length,p (ray h s t L.length),lx,ly,
      congrArg Prod.fst (reg orig ⟨word _ hm,word _ hn,bt⟩ rfl (by simp) (by simp)),rfl⟩
  rcases hs with hnil|⟨i,j,U,V,rfl,rfl,ij⟩
  · let t : Fin d := ⟨0,by omega⟩
    have bt : Before (List.replicate L.length t) (List.replicate M.length t) :=
      Or.inr (Or.inl (by simp [hnil]))
    have orig : Pattern s L M x y := ⟨hx,hy,Or.inr (Or.inl hnil)⟩
    exact ⟨s,t,L.length,M.length,p (ray h s t L.length),lx,ly,
      congrArg Prod.fst (reg orig ⟨word _ hm,word _ hn,bt⟩ rfl (by simp) (by simp)),rfl⟩
  · obtain ⟨t,ht⟩ := clone reg hx hy ij
    let S := Finset.univ.erase t
    have card : S.card = d-1 := by simp [S]
    let X := fun u => ray h s u (U.length+1)
    let Y := p (ray h s t (V.length+1))
    simp only [List.length_cons] at hm hn lx ly
    have use (u) (hu : u ∈ S) := ht u (Finset.mem_erase.mp hu).1
    rcases rel with eq|⟨adj,lt⟩
    · obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
      have coll : p (X u) = p (X v) :=
        ((tests (use u hu)).1.mp eq).trans ((tests (use v hv)).1.mp eq).symm
      exact (uv (separate hm (same (X u) (X v) ((level u hm).trans
        (level v hm).symm) coll))).elim
    · have low (u) (hu : u ∈ S) : f.γ (p (X u)) ∈ f.smaller Y :=
        ⟨p (X u),((tests (use u hu)).2.1.mp adj).symm,rfl,
          (tests (use u hu)).2.2.1.mp lt⟩
      have small : (f.smaller Y).ncard < (S : Set (Fin d)).ncard := by
        rw [Set.ncard_coe_finset,card]
        exact lt_of_le_of_lt (f.lower Y) (by omega)
      obtain ⟨u,hu,v,_,ne,eq⟩ := Set.exists_ne_map_eq_of_ncard_lt_of_maps_to small
        (f := fun u => f.γ (p (X u))) low (f.finite_smaller Y)
      exact ⟨s,t,U.length+1,V.length+1,p (X u),lx,ly,use u hu,
        colors reg hm u v ne eq u t⟩
theorem onRay (step : ∀ x y, (∃ i, y.val = i :: x.val) → f.dir e (p x) (p y))
    (s : List (Fin d)) (i : Fin d) (m n : ℕ) (z : f.g.V)
    (hm : s.length + m ≤ h) (hn : s.length + n ≤ h)
    (col : f.γ z = f.γ (p (ray h s i m))) :
    (z = p (ray h s i n) → m = n) ∧
    (f.g.G.Adj z (p (ray h s i n)) → f.γ z < f.γ (p (ray h s i n)) →
      f.D z (p (ray h s i n)) ∧
      ((e = true ∧ m+1 = n) ∨ (e = false ∧ n+1 = m))) :=
  chainEdge (fun k => p (ray h s i k)) (H := h-s.length)
    (fun k hk => step _ _ ⟨i,child _ (by omega)⟩) (by omega) (by omega) z col
end Canonical
open Canonical
theorem classify (f : Frame T a) (e : Bool) (p : Addr d h → f.g.V)
    (ha : a+1 < d) (hd : 2 < d)
    (step : ∀ x y, (∃ i, y.val = i :: x.val) → f.dir e (p x) (p y))
    (same : ∀ x y, x.val.length = y.val.length → p x = p y → x = y)
    (reg : TreeHomogeneous f p) :
    Function.Injective p ∧ ∀ x y, f.g.G.Adj (p x) (p y) →
      (x.val.length+1 = y.val.length ∧ f.dir e (p x) (p y)) ∨
      (y.val.length+1 = x.val.length ∧ f.dir e (p y) (p x)) := by
  have bx (x : Addr d h) : x.val.length ≤ h := x.property
  constructor
  · intro x y he
    obtain ⟨s,i,m,n,z,lx,ly,t,c⟩ := modelPair ha hd same reg x y (Or.inl he)
    have mn := (onRay step s i m n z (lx ▸ bx x) (ly ▸ bx y) c).1 ((tests t).1.mp he)
    exact same x y (by omega) he
  · have forward (x y : Addr d h) (adj : f.g.G.Adj (p x) (p y))
        (lt : f.γ (p x) < f.γ (p y)) :
        (x.val.length+1 = y.val.length ∧ f.dir e (p x) (p y)) ∨
        (y.val.length+1 = x.val.length ∧ f.dir e (p y) (p x)) := by
      obtain ⟨s,i,m,n,z,lx,ly,t,c⟩ := modelPair ha hd same reg x y (Or.inr ⟨adj,lt⟩)
      have tr := tests t
      obtain ⟨arrow,he⟩ := (onRay step s i m n z (lx ▸ bx x) (ly ▸ bx y) c).2
        (tr.2.1.mp adj) (tr.2.2.1.mp lt)
      have D := tr.2.2.2.2.mpr arrow
      rcases he with ⟨rfl,eq⟩|⟨rfl,eq⟩
      · exact Or.inl ⟨by omega,D⟩
      · exact Or.inr ⟨by omega,D⟩
    intro x y adj
    rcases lt_or_gt_of_ne (f.proper _ _ adj) with lt|lt
    · exact forward x y adj lt
    · exact (forward y x adj.symm lt).symm
end GS
end Mod_Canonical

section Mod_Short
namespace GS
open SimpleGraph Profiles
namespace HeightProof
variable {V : Type} [Finite V] {R : V → V → Prop} {l n h : ℕ} {A : Set V}
omit [Finite V] in
theorem layers (H : Height R l A n) :
    ∃ S : ℕ → Set V, S 0 = A ∧ ∀ k < n, Lift R l (S k) (S (k+1)) := by
  induction n generalizing A with
  | zero => exact ⟨fun _ => A,rfl,fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | succ n ih =>
    obtain ⟨B,step,ht⟩ := H
    obtain ⟨S,rfl,hS⟩ := ih ht
    refine ⟨fun k => Nat.casesOn k A S, rfl, ?_⟩
    rintro (_|k) hk
    · exact step
    · exact hS k (Nat.lt_of_succ_lt_succ hk)
theorem children (S : ℕ → Set V) (hs : ∀ k < h, Lift R l (S k) (S (k+1))) :
    ∃ c : ℕ → V → Fin l → V, ∀ k < h, ∀ x ∈ S k,
      Function.Injective (c k x) ∧ ∀ i, c k x i ∈ S (k+1) ∧ R x (c k x i) ∧
        ∀ z ∈ S k, R z (c k x i) → z = x := by
  classical
  have one (k : ℕ) (x : V) : ∃ f : Fin l → V, k < h → x ∈ S k →
      Function.Injective f ∧ ∀ i, f i ∈ S (k+1) ∧ R x (f i) ∧
        ∀ z ∈ S k, R z (f i) → z = x := by
    by_cases he : k < h ∧ x ∈ S k
    · let B := {y | y ∈ S (k+1) ∧ R x y ∧ ∀ z ∈ S k, R z y → z = x}
      let := Fintype.ofFinite B
      have b : l ≤ Fintype.card B := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact hs k he.1 x he.2
      let g := (Fin.castLEEmb b).trans (Fintype.equivFin B).symm.toEmbedding
      exact ⟨fun i => (g i).val,fun _ _ =>
        ⟨Subtype.val_injective.comp g.injective,fun i => (g i).property⟩⟩
    · exact ⟨fun _ => x,fun hk hx => (he ⟨hk,hx⟩).elim⟩
  choose c hc using one
  exact ⟨c,fun k hk x hx => hc k x hk hx⟩
def loc (c : ℕ → V → Fin l → V) (r : V) : List (Fin l) → V
  | [] => r
  | i::u => c u.length (loc c r u) i
theorem rooted (hh : h ≤ n) (ha : A.Nonempty) (H : Height R l A n) :
    ∃ p : Addr l h → V,
      (∀ x y, x.val.length = y.val.length → p x = p y → x = y) ∧
      ∀ x y, x.val.length + 1 = y.val.length →
        (R (p x) (p y) ↔ ∃ i, y.val = i :: x.val) := by
  obtain ⟨S,rfl,hS⟩ := layers H
  obtain ⟨r,hr⟩ := ha
  obtain ⟨c,hc⟩ := children S hS
  let p := loc c r
  have mem (u : List (Fin l)) (hu : u.length ≤ n) : p u ∈ S u.length := by
    induction u with
    | nil => exact hr
    | cons i u ih =>
      have lt : u.length < n := hu
      exact ((hc _ lt _ (ih lt.le)).2 i).1
  have inj (u v : List (Fin l)) (hu : u.length ≤ n) (eq : u.length = v.length)
      (pe : p u = p v) : u = v := by
    induction u generalizing v with
    | nil => cases v <;> simp_all only [List.length_nil,List.length_cons,Nat.zero_ne_add_one]
    | cons i u ih =>
      cases v with
      | nil => simp at eq
      | cons j v =>
        simp only [List.length_cons,Nat.succ.injEq] at eq
        have lt : u.length < n := hu
        have lt' : v.length < n := eq ▸ lt
        have h1 := hc _ lt _ (mem u lt.le)
        have h2 := hc _ lt' _ (mem v lt'.le)
        have r1 : R (p u) (p (i::u)) := (h1.2 i).2.1
        rw [pe] at r1
        have ev := (h2.2 j).2.2 _ (eq ▸ mem u lt.le) r1
        obtain rfl := ih v lt.le eq ev
        exact congrArg (· :: u) (h1.1 pe)
  refine ⟨fun x => p x.val,fun x y eq pe => Subtype.ext (inj _ _ (x.property.trans hh) eq pe),?_⟩
  rintro ⟨u,hu⟩ ⟨_|⟨i,v⟩,hv⟩ eq
  · simp at eq
  · simp only [List.length_cons,Nat.succ.injEq] at eq
    have lt : v.length < n := hv.trans hh
    have hi := (hc _ lt _ (mem v lt.le)).2 i
    constructor
    · intro a
      have ev := hi.2.2 (p u) (eq ▸ mem u (hu.trans hh)) a
      obtain rfl := inj u v (hu.trans hh) eq ev
      exact ⟨i,rfl⟩
    · rintro ⟨j,ej⟩
      obtain ⟨rfl,rfl⟩ := List.cons.inj ej
      exact hi.2.1
theorem extend {d b h : ℕ} (le : d ≤ b) : Full d h ⊴ Full b h := by
  let g := Fin.castLEEmb le
  let p : Addr d h → Addr b h := fun x => ⟨x.val.map g,by simpa using x.property⟩
  have inj := List.map_injective_iff.mpr g.injective
  have iff (x y : Addr d h) : (∃ j, (p x).val = j :: (p y).val) ↔ ∃ i, x.val = i :: y.val := by
    constructor
    · rintro ⟨j,e⟩
      obtain ⟨i,u,hx,_,hu⟩ := List.map_eq_cons_iff.mp (show x.val.map g = j :: y.val.map g from e)
      exact ⟨i,by rw [hx,inj hu]⟩
    · rintro ⟨i,e⟩
      exact ⟨g i,by simp [p,e]⟩
  refine ⟨⟨⟨p,fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))⟩,?_⟩⟩
  intro x y
  exact or_congr (iff x y) (iff y x)
omit [Finite V] in
theorem inherited {d : ℕ} (q : Full d h ↪g Full l h)
    (level : ∀ x, (q x).val.length = x.val.length)
    (p : Addr l h → V)
    (priv : ∀ x y, x.val.length+1 = y.val.length → (R (p x) (p y) ↔ ∃ i, y.val = i :: x.val)) :
    ∀ x y, x.val.length+1 = y.val.length → (R (p (q x)) (p (q y)) ↔ ∃ i, y.val = i :: x.val) := by
  intro x y depth
  have direction {b : ℕ} (u v : Addr b h) (eq : u.val.length + 1 = v.val.length) :
      (Full b h).Adj u v ↔ ∃ i, v.val = i :: u.val := by
    refine ⟨fun e => e.resolve_left ?_,Or.inr⟩
    rintro ⟨i,he⟩
    rw [he,List.length_cons] at eq
    omega
  have dep : (q x).val.length + 1 = (q y).val.length := by rw [level,level,depth]
  rw [priv _ _ dep,← direction _ _ dep,← direction _ _ depth]
  exact q.map_rel_iff
end HeightProof
variable {W : Type} {T : SimpleGraph W} {d h : ℕ}
theorem short_of_full (sub : T ⊴ Full d h) (a : ℕ) :
    ∃ l, Profiles.Short T a l h := by
  let b := d+a+3
  obtain ⟨l,hl⟩ := Thinning.pairs (Prop × Prop × Prop × Prop × Prop) b h
  refine ⟨l,?_⟩
  intro f e A n ne ht
  by_contra! le
  obtain ⟨p,inj,priv⟩ := HeightProof.rooted le ne ht
  obtain ⟨q,level,_,reg⟩ := hl l le_rfl (fun x y => tag f (p x) (p y))
  let t : Addr b h → f.g.V := p ∘ q
  have edge : ∀ x y, x.val.length+1=y.val.length →
      (f.dir e (t x) (t y) ↔ ∃ i, y.val = i :: x.val) :=
    HeightProof.inherited q level p priv
  have step (x y : Addr b h) (ch : ∃ i, y.val = i :: x.val) : f.dir e (t x) (t y) := by
    obtain ⟨i,eq⟩ := ch
    exact (edge _ _ (by rw [eq,List.length_cons])).2 ⟨i,eq⟩
  have same (x y : Addr b h) (lev : x.val.length=y.val.length) (eq : t x = t y) : x = y :=
    q.injective (inj _ _ (by rw [level,level,lev]) eq)
  obtain ⟨it,cl⟩ := classify f e t (by unfold b; omega) (by unfold b; omega) step same reg
  have forward (x y : Addr b h) (ch : ∃ i, y.val = i :: x.val) : f.g.G.Adj (t x) (t y) := by
    have r := step x y ch
    cases e
    · exact (f.rule.mp r).1.symm
    · exact (f.rule.mp r).1
  apply f.free
  apply sub.trans
  apply (HeightProof.extend (h := h) (show d ≤ b by unfold b; omega)).trans
  refine ⟨⟨⟨t,it⟩,?_⟩⟩
  intro x y
  constructor
  · intro r
    rcases cl x y r with ⟨dep,u⟩|⟨dep,u⟩
    · exact Or.inr ((edge _ _ dep).mp u)
    · exact Or.inl ((edge _ _ dep).mp u)
  · rintro (r|r)
    · exact (forward _ _ r).symm
    · exact forward _ _ r
theorem short [Finite W] (ht : T.IsTree) (a : ℕ) :
    ∃ l h, Profiles.Short T a l h := by
  let := Fintype.ofFinite W
  obtain ⟨l,h⟩ := short_of_full (universal ht (Fintype.equivFin W).toEmbedding) a
  exact ⟨l,Fintype.card W,h⟩
end GS
end Mod_Short

section Mod_AlphabetTree
namespace GS
open SimpleGraph
namespace AlphabetTree
variable {d h k : ℕ}
theorem breadth (d h : ℕ) :
    ∃ t : Addr d h → ℕ, Function.Injective t ∧
      ∀ x y, x.val.length < y.val.length → t y < t x := by
  classical
  let := Fintype.ofFinite (Addr d h)
  let N := Fintype.card (Addr d h)
  let idx := Fintype.equivFin (Addr d h)
  let t := fun x : Addr d h => (h - x.val.length) * N + (idx x).val
  have ord (x y : Addr d h) (dep : x.val.length < y.val.length) : t y < t x := by
    have inx := x.property
    have iny := y.property
    have high := Nat.mul_le_mul_right N (show h-y.val.length+1 ≤ h-x.val.length by omega)
    have low : (idx y).val < N := (idx y).isLt
    rw [Nat.succ_mul] at high
    unfold t
    omega
  refine ⟨t,?_,ord⟩
  intro x y eq
  rcases lt_trichotomy x.val.length y.val.length with lt|len|gt
  · exact ((ord x y lt).ne eq.symm).elim
  · unfold t at eq
    rw [len] at eq
    exact idx.injective (Fin.ext (Nat.add_left_cancel eq))
  · exact ((ord y x gt).ne eq).elim
structure Lab (d h : ℕ) where
  t : Addr d h → ℕ
  inj : Function.Injective t
  ord : ∀ x y, x.val.length < y.val.length → t y < t x
  P : Addr d h → List ℕ
  nil : ∀ x, x.val = [] → P x = []
  cons : ∀ x y, (∃ i, x.val = i :: y.val) → P x = t x :: P y
theorem existsLab (d h : ℕ) : Nonempty (Lab d h) := by
  obtain ⟨t,inj,ord⟩ := breadth d h
  let path : (L : List (Fin d)) → L.length ≤ h → List ℕ :=
    List.rec (motive := fun L : List (Fin d) => L.length ≤ h → List ℕ)
      (fun _ => []) (fun i _ p hL => t ⟨i::_,hL⟩ :: p (by simp at hL;omega))
  refine ⟨t,inj,ord,fun x => path x.val x.property,?_,?_⟩
  · rintro ⟨L,hL⟩ h
    change L = [] at h
    subst L
    rfl
  · rintro ⟨L,hL⟩ ⟨K,hK⟩ ⟨i,hi⟩
    change L = i::K at hi
    subst L
    rfl
theorem cut (P Q : List ℕ)
    (coh : ∀ i L U M V, P = L ++ i::U → Q = M ++ i::V → U = V) :
    ∃ U V S, P = U ++ S ∧ Q = V ++ S ∧ U.Disjoint V := by
  induction P with
  | nil => exact ⟨[],Q,[],rfl,by simp,by simp⟩
  | cons i P ih =>
    by_cases mem : i ∈ Q
    · obtain ⟨V,S,eq⟩ := List.append_of_mem mem
      have ps := coh i [] P V S rfl eq
      exact ⟨[],V,i::S,by simp [ps],eq,by simp⟩
    obtain ⟨U,V,S,pu,qv,dis⟩ := ih (fun j L A M B h1 h2 =>
      coh j (i::L) A M B (by simp [h1]) h2)
    exact ⟨i::U,V,S,by simp [pu],qv,List.disjoint_cons_left.mpr
      ⟨fun hi => mem (qv.symm ▸ List.mem_append_left S hi),dis⟩⟩
theorem undo (a : O18Alphabet k h) (P Q S : List ℕ)
    (ip : O18Inc (P ++ S)) (iq : O18Inc (Q ++ S)) :
    a.G.Adj (a.v (Q ++ S)) (a.v (P ++ S)) ↔ a.G.Adj (a.v Q) (a.v P) := by
  induction S using List.reverseRecOn with
  | nil => simp
  | append_singleton S e ih =>
    rw [← List.append_assoc] at ip iq
    rw [← List.append_assoc,← List.append_assoc,← a.append _ _ iq,← a.append _ _ ip,
      ← a.shiftAdj _ _ _ iq ip]
    exact ih (List.pairwise_append.mp ip).1 (List.pairwise_append.mp iq).1
namespace Lab
variable (L : Lab d h)
theorem length (x : Addr d h) : (L.P x).length = x.val.length := by
  rcases x with ⟨u,hu⟩
  induction u with
  | nil => rw [L.nil _ rfl]; rfl
  | cons i u ih =>
    let y : Addr d h := ⟨u, by simp at hu;omega⟩
    rw [L.cons _ y ⟨i,rfl⟩,List.length_cons,ih y.property]
    rfl
theorem head (x : Addr d h) : L.P x = [] ∨ ∃ y : Addr d h,
    (∃ i, x.val = i :: y.val) ∧ L.P x = L.t x :: L.P y := by
  rcases x with ⟨_|⟨i,u⟩,hu⟩
  · exact Or.inl (L.nil _ rfl)
  let y : Addr d h := ⟨u, by simp at hu;omega⟩
  exact Or.inr ⟨y,⟨i,rfl⟩,L.cons _ y ⟨i,rfl⟩⟩
theorem prop (x : Addr d h) :
    O18Inc (L.P x) ∧ ∀ i ∈ L.P x, L.t x ≤ i := by
  rcases x with ⟨u,hu⟩
  induction u with
  | nil => rw [L.nil _ rfl]; simp [O18Inc]
  | cons i u ih =>
    let x : Addr d h := ⟨i::u,hu⟩
    let y : Addr d h := ⟨u, by simp at hu;omega⟩
    have lt := L.ord y x (Nat.lt_succ_self _)
    have lower (j) (hj : j ∈ L.P y) : L.t x < j := lt.trans_le ((ih y.property).2 j hj)
    rw [L.cons _ y ⟨i,rfl⟩]
    refine ⟨List.pairwise_cons.mpr ⟨lower,(ih y.property).1⟩,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · exact le_rfl
    · exact (lower j mem).le
theorem hit (x : Addr d h) (i : ℕ) (U V : List ℕ) (he : L.P x = U ++ i :: V) :
    ∃ y : Addr d h, L.t y = i ∧ L.P y = i :: V := by
  induction U generalizing x with
  | nil =>
    rcases L.head x with nil|⟨y,_,hy⟩
    · simp [nil] at he
    exact ⟨x,(List.cons.inj (hy.symm.trans he)).1,he⟩
  | cons j U ih =>
    rcases L.head x with nil|⟨y,_,hy⟩
    · simp [nil] at he
    exact ih y (List.cons.inj (hy.symm.trans he)).2
theorem strip (x y : Addr d h) :
    ∃ U V S, L.P x = U ++ S ∧ L.P y = V ++ S ∧ U.Disjoint V := by
  apply cut
  intro i A U B V px py
  obtain ⟨u,hu,eu⟩ := L.hit _ _ _ _ px
  obtain ⟨v,hv,ev⟩ := L.hit _ _ _ _ py
  obtain rfl := L.inj (hu.trans hv.symm)
  exact (List.cons.inj (eu.symm.trans ev)).2
theorem limit : ∃ N : ℕ, ∀ x, ∀ i ∈ L.P x, i < N := by
  classical
  let := Fintype.ofFinite (Addr d h)
  refine ⟨Finset.univ.sup L.t + 1,?_⟩
  intro x i hi
  obtain ⟨U,V,eq⟩ := List.append_of_mem hi
  obtain ⟨y,rfl,_⟩ := L.hit _ _ _ _ eq
  exact Nat.lt_succ_of_le (Finset.le_sup (f := L.t) (Finset.mem_univ y))
theorem distinct (a : O18Alphabet k h) :
    Function.Injective (fun x => a.v (L.P x)) := by
  intro x y eq
  change a.v (L.P x) = a.v (L.P y) at eq
  have ip := (L.prop x).1
  have iq := (L.prop y).1
  have border (i : ℕ) (P : List ℕ) (inc : O18Inc (i::P)) :
      a.v [] ≠ a.v (i::P) := by
    intro eq
    obtain ⟨e,he,hp,hq⟩ := o18Extension [] (i::P) (List.Pairwise.nil) inc (i+1)
    have same : a.v [e] = a.v (i::(P ++ [e])) := by
      change a.v ([] ++ [e]) = a.v ((i::P) ++ [e])
      rw [← a.append _ _ hp,← a.append _ _ hq,eq]
    have ie := a.distinct e i [] _ hp hq same
    omega
  rcases L.head x with ex|⟨u,_,ex⟩ <;> rcases L.head y with ey|⟨v,_,ey⟩ <;>
    rw [ex,ey] at eq
  · have nx := L.length x
    have ny := L.length y
    rw [ex] at nx
    rw [ey] at ny
    exact Subtype.ext ((List.length_eq_zero_iff.mp nx.symm).trans
      (List.length_eq_zero_iff.mp ny.symm).symm)
  · rw [ey] at iq
    exact (border _ _ iq eq).elim
  · rw [ex] at ip
    exact (border _ _ ip eq.symm).elim
  · rw [ex] at ip
    rw [ey] at iq
    exact L.inj (a.distinct _ _ _ _ ip iq eq)
theorem sorted {x y : Addr d h} (xy : L.t x < L.t y) :
    ∃ U, L.P x = L.t x :: U ∧ O18Inc (L.t x :: L.P y) := by
  have len : y.val.length ≤ x.val.length := le_of_not_gt fun lt => xy.asymm (L.ord x y lt)
  rcases L.head x with nil|⟨u,_,head⟩
  · have eq := L.length x
    rw [nil,List.length_nil] at eq
    have he : x = y := Subtype.ext ((List.length_eq_zero_iff.mp eq.symm).trans
      (List.length_eq_zero_iff.mp (by omega : y.val.length = 0)).symm)
    exact (xy.ne (congrArg L.t he)).elim
  exact ⟨_,head,List.pairwise_cons.mpr
    ⟨fun i hi => xy.trans_le ((L.prop y).2 i hi),(L.prop y).1⟩⟩
theorem adjacent (a : O18Alphabet k h) {x y : Addr d h} (ch : ∃ i, x.val = i :: y.val) :
    a.G.Adj (a.v (L.P y)) (a.v (L.P x)) := by
  have inc := (L.prop x).1
  rw [L.cons x y ch] at inc ⊢
  rw [← a.cons _ _ inc]
  exact a.arrow _ _ inc
end Lab
abbrev Unwanted (a : O18Alphabet k h) : Prop :=
  ∃ i U Q, O18Inc (i::U) ∧ O18Inc (i::Q) ∧ U.Disjoint Q ∧
    (U=[] → ∃ q, Q=[q]) ∧ U.length ≤ h ∧ Q.length ≤ h ∧ a.G.Adj (a.v Q) (a.v (i::U))
namespace Lab
variable (L : Lab d h)
theorem parent (a : O18Alphabet k h) (none : ¬ Unwanted a) {x y : Addr d h}
    (xy : L.t x < L.t y) (adj : a.G.Adj (a.v (L.P y)) (a.v (L.P x))) :
    ∃ i, x.val = i :: y.val := by
  by_contra fail
  apply none
  have len : y.val.length ≤ x.val.length := le_of_not_gt fun lt => xy.asymm (L.ord x y lt)
  have strict : ∀ i, L.P x ≠ i :: L.P y := by
    intro i eq
    rcases L.head x with nil|⟨z,ch,head⟩
    · simp [nil] at eq
    have yz : z = y := L.distinct a (congrArg a.v (List.cons.inj (head.symm.trans eq)).2)
    exact fail (yz ▸ ch)
  obtain ⟨P,Q,S,px,py,dis⟩ := L.strip x y
  have lp := L.length x
  have lq := L.length y
  rw [px,List.length_append] at lp
  rw [py,List.length_append] at lq
  have ip := (L.prop x).1
  have iq := (L.prop y).1
  rw [px] at ip adj
  rw [py] at iq adj
  have ed := (undo a P Q S ip iq).mp adj
  cases P with
  | nil =>
    rw [List.length_nil] at lp
    have eq := List.length_eq_zero_iff.mp (by omega : Q.length = 0)
    exact (ed.ne (congrArg a.v eq)).elim
  | cons i U =>
    rw [List.length_cons] at lp
    have ix : i = L.t x := by
      obtain ⟨_,head,_⟩ := L.sorted xy
      exact (List.cons.inj (px.symm.trans head)).1
    have less (j : ℕ) (hj : j ∈ Q) : i < j := by
      rw [ix]
      exact xy.trans_le ((L.prop y).2 j (py.symm ▸ List.mem_append_left S hj))
    have bx := x.property
    have by' := y.property
    refine ⟨i,U,Q,(List.pairwise_append.mp ip).1,List.pairwise_cons.mpr
      ⟨less,(List.pairwise_append.mp iq).1⟩,(List.disjoint_cons_left.mp dis).2,
      ?_,by omega,by omega,ed⟩
    intro en
    rw [en,List.length_nil] at lp
    apply List.length_eq_one_iff.mp
    have pos : Q ≠ [] := by
      intro eq
      apply strict i
      simp [px,py,en,eq]
    have := List.length_pos_of_ne_nil pos
    omega
theorem full (a : O18Alphabet k h) (none : ¬ Unwanted a) :
    ∀ x y, a.G.Adj (a.v (L.P x)) (a.v (L.P y)) ↔ (Full d h).Adj x y := by
  intro x y
  constructor
  · intro adj
    rcases lt_trichotomy (L.t x) (L.t y) with lt|eq|gt
    · exact Or.inl (L.parent a none lt adj.symm)
    · exact (adj.ne (congrArg (fun v => a.v (L.P v)) (L.inj eq))).elim
    · exact Or.inr (L.parent a none gt adj)
  · rintro (ch|ch)
    · exact (L.adjacent a ch).symm
    · exact L.adjacent a ch
end Lab
end AlphabetTree
open AlphabetTree
theorem o18Tree {d h k : ℕ} (a : O18Alphabet k h) (free : ¬ Full d h ⊴ a.G) :
    Unwanted a := by
  by_contra none
  obtain ⟨L⟩ := existsLab d h
  apply free
  exact ⟨⟨⟨fun x => a.v (L.P x),L.distinct a⟩,L.full a none _ _⟩⟩
namespace AlphabetTree
variable {d h k N : ℕ} {V : Type}
theorem Lab.real (L : Lab d h) (a : O18Alphabet k h) (none : ¬ Unwanted a)
    (limit : ∀ x, ∀ i ∈ L.P x, i < N) (v : List ℕ → V) (R : V → V → Prop)
    (eq : ∀ P Q, O18Inc P → O18Inc Q → (∀ i ∈ P, i < N) → (∀ i ∈ Q, i < N) →
      (v P = v Q ↔ a.v P = a.v Q))
    (adj : ∀ i U Q, O18Inc (i::U) → O18Inc (i::Q) →
      (∀ j ∈ i::U, j < N) → (∀ j ∈ Q, j < N) →
      (R (v Q) (v (i::U)) ↔ a.G.Adj (a.v Q) (a.v (i::U)))) :
    Function.Injective (fun x => v (L.P x)) ∧
    ∀ x y, L.t x < L.t y → (R (v (L.P y)) (v (L.P x)) ↔ (Full d h).Adj y x) := by
  refine ⟨fun x y he => L.distinct a ((eq _ _ (L.prop x).1 (L.prop y).1
    (limit x) (limit y)).mp he),?_⟩
  intro x y lt
  obtain ⟨U,hx,inc⟩ := L.sorted lt
  rw [← L.full a none,hx]
  exact adj _ _ _ (hx ▸ (L.prop x).1) inc (hx ▸ limit x) (limit y)
end AlphabetTree
theorem o18RealTree {W : Type} {T : SimpleGraph W} {d h k : ℕ}
    (embed : T ⊴ Full d h) (a : O18Alphabet k h)
    (realize : ∀ N, ∃ (g : Graph) (v : List ℕ → g.V), (¬ T ⊴ g.G) ∧
      (∀ P Q, O18Inc P → O18Inc Q → (∀ i ∈ P, i < N) → (∀ i ∈ Q, i < N) →
        (v P = v Q ↔ a.v P = a.v Q)) ∧
      ∀ i U Q, O18Inc (i::U) → O18Inc (i::Q) →
        (∀ j ∈ i::U, j < N) → (∀ j ∈ Q, j < N) →
        (g.G.Adj (v Q) (v (i::U)) ↔ a.G.Adj (a.v Q) (a.v (i::U)))) :
    Unwanted a := by
  by_contra none
  obtain ⟨L⟩ := existsLab d h
  obtain ⟨N,limit⟩ := L.limit
  obtain ⟨g,v,free,eq,adj⟩ := realize N
  obtain ⟨inj,rel⟩ := L.real a none limit v g.G.Adj eq adj
  apply free
  apply embed.trans
  refine ⟨⟨⟨fun x => v (L.P x),inj⟩,?_⟩⟩
  intro x y
  change g.G.Adj (v (L.P x)) (v (L.P y)) ↔ _
  rcases lt_trichotomy (L.t x) (L.t y) with lt|same|gt
  · rw [adj_comm,rel x y lt,adj_comm]
  · obtain rfl := L.inj same
    simp
  · exact rel y x gt
theorem a18Tree {W : Type} {T : SimpleGraph W} {d h k : ℕ}
    (embed : T ⊴ Full d h) (a : O18Alphabet (k+1) h)
    (realize : ∀ N, ∃ (f : Frame T k) (e : Bool) (g : List ℕ → f.g.V),
      (∀ P Q, O18Inc P → O18Inc Q → (∀ i ∈ P, i < N) → (∀ i ∈ Q, i < N) →
        (g P = g Q ↔ a.v P = a.v Q)) ∧
      ∀ i U Q, O18Inc (i::U) → O18Inc (i::Q) →
        (∀ j ∈ i::U, j < N) → (∀ j ∈ Q, j < N) →
        (f.dir e (g Q) (g (i::U)) ↔ a.G.Adj (a.v Q) (a.v (i::U)))) :
    Unwanted a := by
  by_contra none
  let b := d+k+3
  obtain ⟨m,thin⟩ := Thinning.pairs (Prop × Prop × Prop × Prop × Prop) b h
  obtain ⟨L⟩ := existsLab m h
  obtain ⟨N,limit⟩ := L.limit
  obtain ⟨f,e,g,eq,adj⟩ := realize N
  obtain ⟨inj,rel⟩ := L.real a none limit g (f.dir e) eq adj
  let p := fun x => g (L.P x)
  have priv (x y : Addr m h) (dep : x.val.length+1 = y.val.length) :
      f.dir e (p x) (p y) ↔ ∃ i, y.val = i :: x.val := by
    change f.dir e (g (L.P x)) (g (L.P y)) ↔ _
    rw [rel y x (L.ord x y (by omega))]
    refine ⟨fun xy => xy.resolve_left ?_,Or.inr⟩
    rintro ⟨i,hi⟩
    rw [hi,List.length_cons] at dep
    omega
  obtain ⟨q,depth,_,reg⟩ := thin m le_rfl (fun x y => tag f (p x) (p y))
  let t := p ∘ q
  have edge : ∀ x y, x.val.length+1 = y.val.length →
      (f.dir e (t x) (t y) ↔ ∃ i, y.val = i :: x.val) :=
    HeightProof.inherited q depth p priv
  have step (x y : Addr b h) (ch : ∃ i, y.val = i :: x.val) : f.dir e (t x) (t y) := by
    obtain ⟨i,hi⟩ := ch
    exact (edge _ _ (by rw [hi,List.length_cons])).mpr ⟨i,hi⟩
  have ti : Function.Injective t := inj.comp q.injective
  obtain ⟨_,classification⟩ := classify f e t (by unfold b;omega) (by unfold b;omega)
    step (fun _ _ _ he => ti he) reg
  have forward (x y : Addr b h) (ch : ∃ i, y.val = i :: x.val) : f.g.G.Adj (t x) (t y) :=
    f.arrowSub ((f.adj_iff_dir e _ _).mpr (Or.inl (step x y ch)))
  apply f.free
  apply embed.trans
  apply (HeightProof.extend (h := h) (show d ≤ b by unfold b;omega)).trans
  refine ⟨⟨⟨t,ti⟩,?_⟩⟩
  intro x y
  constructor
  · intro xy
    rcases classification x y xy with ⟨dep,u⟩|⟨dep,u⟩
    · exact Or.inr ((edge _ _ dep).mp u)
    · exact Or.inl ((edge _ _ dep).mp u)
  · rintro (ch|ch)
    · exact (forward _ _ ch).symm
    · exact forward _ _ ch
end GS
end Mod_AlphabetTree

section Mod_Realized
namespace GS
open SimpleGraph
variable {W : Type} {T : SimpleGraph W} {k d h : ℕ}
def A18Realization (T : SimpleGraph W) (a : O18Alphabet (k+1) h) : Prop :=
  ∀ N : ℕ, ∃ (f : Frame T k) (e : Bool) (g : List ℕ → f.g.V),
    (∀ P Q, O18Inc P → O18Inc Q → (∀ i ∈ P, i < N) → (∀ i ∈ Q, i < N) →
      (g P = g Q ↔ a.v P = a.v Q)) ∧
    ∀ i U Q, O18Inc (i::U) → O18Inc (i::Q) →
      (∀ j ∈ i::U, j < N) → (∀ j ∈ Q, j < N) →
      (f.dir e (g Q) (g (i::U)) ↔ a.G.Adj (a.v Q) (a.v (i::U)))
theorem A18Realization.restrict {a : O18Alphabet (k+1) h} (real : A18Realization T a)
    {σ : ℕ → ℕ} (mono : StrictMono σ) : A18Realization T (Unwanted.restrict a mono) := by
  intro N
  obtain ⟨f,e,g,eq,dir⟩ := real (σ N)
  have lower (P : List ℕ) (lo : ∀ i ∈ P, i < N) : ∀ i ∈ P.map σ, i < σ N := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact mono (lo _ hj)
  refine ⟨f,e,fun P => g (P.map σ),?_,?_⟩
  · exact fun P Q ip iq lp lq =>
      eq _ _ (o18IncMap ip mono) (o18IncMap iq mono) (lower P lp) (lower Q lq)
  · exact fun i U Q iu iq lu lq =>
      dir (σ i) (U.map σ) (Q.map σ) (o18IncMap iu mono) (o18IncMap iq mono)
        (lower _ lu) (lower _ lq)
def O18Realization (T : SimpleGraph W) (a : O18Alphabet k h) : Prop :=
  ∀ N : ℕ, ∃ (g : Graph) (v : List ℕ → g.V), (¬ T ⊴ g.G) ∧
    (∀ P Q, O18Inc P → O18Inc Q → (∀ i ∈ P, i < N) → (∀ i ∈ Q, i < N) →
      (v P = v Q ↔ a.v P = a.v Q)) ∧
    ∀ i U Q, O18Inc (i::U) → O18Inc (i::Q) →
      (∀ j ∈ i::U, j < N) → (∀ j ∈ Q, j < N) →
      (g.G.Adj (v Q) (v (i::U)) ↔ a.G.Adj (a.v Q) (a.v (i::U)))
theorem O18Realization.restrict {a : O18Alphabet k h} (real : O18Realization T a)
    {σ : ℕ → ℕ} (mono : StrictMono σ) : O18Realization T (Unwanted.restrict a mono) := by
  intro N
  obtain ⟨g,v,free,eq,dir⟩ := real (σ N)
  have lower (P : List ℕ) (lo : ∀ i ∈ P, i < N) : ∀ i ∈ P.map σ, i < σ N := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact mono (lo _ hj)
  refine ⟨g,fun P => v (P.map σ),free,?_,?_⟩
  · exact fun P Q ip iq lp lq =>
      eq _ _ (o18IncMap ip mono) (o18IncMap iq mono) (lower P lp) (lower Q lq)
  · exact fun i U Q iu iq lu lq =>
      dir (σ i) (U.map σ) (Q.map σ) (o18IncMap iu mono) (o18IncMap iq mono)
        (lower _ lu) (lower _ lq)
def O18Realized (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ g : ℕ → Graph, (∀ n, ¬ T ⊴ (g n).G) → (∀ n, (g n).G.cliqueNum ≤ k) →
    O18Play g → ∃ (d h : ℕ) (a : O18Alphabet k h), T ⊴ Full d h ∧ O18Realization T a
def A18Realized (T : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ (e : Bool) (f : ℕ → Frame T k) (X : A18Rows f),
    (∀ i, i < χ (f i).H (X i)) → A18Play (f := f) e X →
      ∃ (d h : ℕ) (a : O18Alphabet (k+1) h), T ⊴ Full d h ∧ A18Realization T a
theorem o18StageRealized (stage : O18Realized T k) : O18RamseyStage T k := by
  intro g free clique play
  obtain ⟨d,h,a,sub,r⟩ := stage g free clique play
  exact ⟨h,Unwanted.ramsey a (fun _ mono => o18RealTree sub _ (r.restrict mono))⟩
theorem ordinaryRealized (stage : O18Realized T k) : Ordinary18 T k :=
  ordinary18FromRamsey (o18StageRealized stage)
theorem arrowRealized (stage : A18Realized T k) : Arrow18 T k := by
  intro e f X large
  change A18Goal (f := f) e X
  by_contra bad
  obtain ⟨d,h,a,sub,r⟩ := stage e f X large (a18Tower large bad)
  obtain ⟨_,⟨edge⟩⟩ := Unwanted.ramsey a (fun _ mono => a18Tree sub _ (r.restrict mono))
  obtain ⟨words⟩ := o18Reduce edge
  exact o18Impossible words
end GS
end Mod_Realized

section Mod_Convert
namespace GS.Batch
open SimpleGraph Limit
noncomputable section
open scoped Classical
variable {c : Ctx} {k h m n i j : ℕ} {P Q : List ℕ}
namespace Tower
variable (t : Tower c h)
def level (n : ℕ) (x : (c.g (t.r n)).V) :=
  if p : ∃ i, i < n ∧ x ∈ t.A i (t.r n) then p.choose else n
theorem level_of_mem {x : (c.g (t.r n)).V} (lo : i < n) (hx : x ∈ t.A i (t.r n)) :
    t.level n x = i := by
  have ne : ∃ i, i < n ∧ x ∈ t.A i (t.r n) := ⟨_,lo,hx⟩
  rw [level,dif_pos ne]
  obtain ⟨le,mem⟩ := ne.choose_spec
  rcases lt_trichotomy ne.choose i with a|e|b
  · exact ((t.valid n _ le _ x (Or.inr ⟨_,a,lo,hx⟩)).1 mem).elim
  · exact e
  · exact ((t.valid n _ lo _ x (Or.inr ⟨_,b,le,mem⟩)).1 hx).elim
theorem root (n : ℕ) : t.level n (t.x n) = n := by
  unfold level
  split
  next p =>
    obtain ⟨i,lo,mem⟩ := p
    exact ((t.valid n _ lo _ _ (Or.inl (t.mem n))).1 mem).elim
  next => rfl
theorem head_level {x : (c.g (t.r n)).V} (hx : x ∈ t.X m (t.r n)) (le : m ≤ n)
    (p : Fits P m) :
    t.level n (eval c t.A (t.r n) P x) = P.headD (t.level n x) := by
  cases P with
  | nil => rfl
  | cons i P =>
    exact t.level_of_mem ((p.2 _ List.mem_cons_self).trans_le le)
      (lands (t.valid m) p hx).1
theorem val_level (p : Fits P n) : t.level n (t.v n P) = P.headD n :=
  (t.head_level (t.mem n) le_rfl p).trans (congrArg P.headD (t.root n))
theorem before (p : Fits (i::P) n) : i < t.level n (t.v n P) := by
  rw [t.val_level p.tail]
  cases P with
  | nil => exact p.2 _ List.mem_cons_self
  | cons j P => exact (List.pairwise_cons.mp p.1).1 j List.mem_cons_self
def graph (n : ℕ) : SimpleGraph (c.g (t.r n)).V where
  Adj x y := (t.level n y < t.level n x ∧ c.R (t.r n) x y) ∨
    (t.level n x < t.level n y ∧ c.R (t.r n) y x)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => (h.elim id id).1.false⟩
theorem sub (n) : t.graph n ≤ (c.g (t.r n)).G := by
  intro x y adj
  rcases adj with ⟨_,h⟩|⟨_,h⟩
  · exact c.sub _ _ _ h
  · exact (c.sub _ _ _ h).symm
theorem clique (cl : ∀ n, (c.g n).G.cliqueNum ≤ k) (n) :
    (t.graph n).CliqueFree (k+1) := by
  intro s hs
  apply (clique_iff _ _).mp (cl (t.r n)) s
  exact ⟨fun _ ha _ hb ne => t.sub n (hs.isClique ha hb ne),hs.card_eq⟩
theorem down (a : Fits (i::P) n) (b : Fits (i::Q) n) :
    (t.graph n).Adj (t.v n Q) (t.v n (i::P)) ↔ c.R (t.r n) (t.v n Q) (t.v n (i::P)) := by
  have lt : t.level n (t.v n (i::P)) < t.level n (t.v n Q) := by
    rw [t.val_level a,List.headD_cons]
    exact t.before b
  exact ⟨fun x => (x.resolve_right (fun r => lt.asymm r.1)).2,fun x => Or.inl ⟨lt,x⟩⟩
theorem cap (fit : Fits (i::Q) n)
    (S : Finset (c.g (t.r n)).V) (layer : ∀ x ∈ S, ∃ U, Fits (i::U) n ∧ t.v n (i::U) = x)
    (adj : ∀ x ∈ S, (t.graph n).Adj (t.v n Q) x) : S.card ≤ t.b i := by
  have small : {y | y ∈ t.A i (t.r n) ∧ c.R (t.r n) (t.v n Q) y}.ncard ≤ t.b i := by
    apply (t.valid n i (fit.2 i List.mem_cons_self) _ (t.v n Q) ?_).2.2
    cases Q with
    | nil => exact Or.inl (t.mem n)
    | cons j Q =>
      exact Or.inr ⟨j,(List.pairwise_cons.mp fit.1).1 j List.mem_cons_self,
        fit.tail.2 j List.mem_cons_self,(lands (t.valid n) fit.tail (t.mem n)).1⟩
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard ?_).trans small
  intro x hx
  obtain ⟨U,hu,rfl⟩ := layer x hx
  exact ⟨(lands (t.valid n) hu (t.mem n)).1,(t.down hu fit).mp (adj _ hx)⟩
theorem heads {u : ℕ} (p : Fits P m) (q : Fits Q m) (le : m ≤ u) :
    P.headD m < Q.headD m ↔ P.headD u < Q.headD u := by
  cases P <;> cases Q
  · simp
  · rename_i j _
    have lo := q.2 j List.mem_cons_self
    simp [not_lt_of_ge lo.le,not_lt_of_ge (lo.le.trans le)]
  · rename_i i _
    have lo := p.2 i List.mem_cons_self
    simp [lo,lo.trans_le le]
  · rfl
theorem read (s : t.Sorted) {x : (c.g (t.r n)).V} (hx : x ∈ t.X m (t.r n))
    (late : m ≤ t.level n x) (le : m ≤ n) (p : Fits P m) (q : Fits Q m) :
    (rank c (t.r m) (t.v m P) < rank c (t.r m) (t.v m Q) ↔
      rank c (t.r n) (eval c t.A (t.r n) P x) < rank c (t.r n) (eval c t.A (t.r n) Q x)) ∧
    ((t.graph m).Adj (t.v m P) (t.v m Q) ↔
      (t.graph n).Adj (eval c t.A (t.r n) P x) (eval c t.A (t.r n) Q x)) := by
  refine ⟨s m _ _ p q _ _ (t.mem m) _ _ hx,?_⟩
  simp only [graph,t.val_level p,t.val_level q,t.head_level hx le p,t.head_level hx le q]
  exact or_congr (and_congr (heads q p late) (t.stable m _ _ p q _ _ (t.mem m) _ _ hx))
    (and_congr (heads p q late) (t.stable m _ _ q p _ _ (t.mem m) _ _ hx))
theorem agree (s : t.Sorted) (p : Fits P m) (q : Fits Q m) (le : m ≤ n) :
    (rank c (t.r m) (t.v m P) < rank c (t.r m) (t.v m Q) ↔
      rank c (t.r n) (t.v n P) < rank c (t.r n) (t.v n Q)) ∧
    ((t.graph m).Adj (t.v m P) (t.v m Q) ↔ (t.graph n).Adj (t.v n P) (t.v n Q)) :=
  t.read s (t.nesting le _ (t.mem n)) (by rwa [t.root]) le p q
theorem shift (s : t.Sorted) (p : Fits P m) (q : Fits Q m) (lt : m < n) :
    (rank c (t.r n) (t.v n P) < rank c (t.r n) (t.v n Q) ↔
      rank c (t.r n) (t.v n (P ++ [m])) < rank c (t.r n) (t.v n (Q ++ [m]))) ∧
    ((t.graph n).Adj (t.v n P) (t.v n Q) ↔
      (t.graph n).Adj (t.v n (P ++ [m])) (t.v n (Q ++ [m]))) := by
  have a := t.agree s p q lt.le
  have fit : Fits [m] n := ⟨List.pairwise_singleton _ _,by simpa⟩
  have mem := (lands (t.valid n) fit (t.mem n)).1
  have b := t.read s (t.inside m _ mem) (t.level_of_mem lt mem).ge lt.le p q
  unfold v
  rw [eval_append,eval_append]
  exact ⟨a.1.symm.trans b.1,a.2.symm.trans b.2⟩
theorem pathDown (a : Fits (j::P) n) (b : Fits (i::Q) n) (ij : i < j) :
    (t.graph n).Adj (t.v n (j::P)) (t.v n (i::Q)) ↔
    c.R (t.r n) (t.v n (j::P)) (t.v n (i::Q)) :=
  t.down b ⟨o18Prepend ij a.1,fun k hk => by
    rcases List.mem_cons.mp hk with rfl|tail
    · exact b.2 k List.mem_cons_self
    · exact a.2 k tail⟩
theorem forceGraph (i : ℕ → ℕ) (P : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ)
    (inc : ∀ l, l < h → i l < i (l+1))
    (p : ∀ l, O18Inc (i l :: P l)) (w : ∀ l j, O18Inc (j :: W l j))
    (edge : ∃ N, ∀ n ≥ N, ∀ l m, l < m → m ≤ h →
      ((t.graph n).Adj (t.v n (i m :: P m)) (t.v n (i l :: P l)) ↔ m = l+1)) :
    ∃ l, l < h ∧ ∀ j, i l < j → j < i (l+1) →
      (∃ N, ∀ n ≥ N, (t.graph n).Adj (t.v n (j :: W l j)) (t.v n (i l :: P l))) →
      ∃ m, ∀ e, m ≤ e → ∀ n, e < n →
        t.v n (j :: i (l+1) :: P (l+1)) = t.v n ((j :: W l j) ++ [e]) →
        t.v n (j :: W l j) = t.v n ((j :: W l j) ++ [e]) := by
  have lt (l m : ℕ) (lm : l < m) : m ≤ h → i l < i m := by
    induction m, lm using Nat.le_induction with
    | base => exact inc l
    | succ m _ ih => exact fun mh => (ih (by omega)).trans (inc _ mh)
  obtain ⟨N,path⟩ := edge
  let u := fun l => size (i l :: P l)
  let L := (Finset.range (h+1)).sup u
  have fit (l) (hl : l ≤ h) (n) (hn : L ≤ n) : Fits (i l :: P l) n :=
    fits (p _) ((Finset.le_sup (f := u) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans hn)
  obtain ⟨l,hl,result⟩ := finalForce t i P W inc p w ⟨L+N,fun n hn l m lm mh =>
    (t.pathDown (fit m mh n (by omega)) (fit l (by omega) n (by omega))
      (lt _ _ lm mh)).symm.trans (path n (by omega) l m lm mh)⟩
  refine ⟨l,hl,?_⟩
  rintro j ij ji ⟨r,edge⟩
  exact result j ij ji ⟨r+L+size (j :: W l j),fun n hn =>
    (t.pathDown (fits (w l j) (by omega)) (fit l hl.le n (by omega)) ij).mp
      (edge n (by omega))⟩
def table (s : t.Sorted) (cl : ∀ n, (c.g n).G.cliqueNum ≤ k) : Table k h where
  g n := ⟨(c.g (t.r n)).V,(c.g (t.r n)).fin,t.graph n⟩
  val := t.v
  rank n := Batch.rank c (t.r n)
  mono n := rank_injective _ _
  clique := t.clique cl
  b := t.b
  cap := fun _ _ _ fit S => t.cap fit S
  sep := by
    intro n i j P Q p q eq
    have e := congrArg (t.level n) eq
    simpa only [t.val_level p,t.val_level q,List.headD_cons] using e
  arrow := fun n i P ip =>
    (t.down ip ip).mpr (lands (t.valid n) ip (t.mem n)).2
  pre := by
    intro n i P Q _ _ eq
    exact congrArg (pick c (t.A i) (t.r n)) eq
  agree := fun _ _ _ _ p q le => t.agree s p q le
  shift := fun _ _ _ _ p q lt => t.shift s p q lt
  force := t.forceGraph
theorem realize (s : t.Sorted) (cl : ∀ n, (c.g n).G.cliqueNum ≤ k) (n : ℕ) :
    let a := alphabet (t.table s cl)
    (∀ P Q, O18Inc P → O18Inc Q → (∀ i ∈ P, i < n) → (∀ i ∈ Q, i < n) →
      (t.v n P = t.v n Q ↔ a.v P = a.v Q)) ∧
    ∀ i U Q, O18Inc (i::U) → O18Inc (i::Q) →
      (∀ j ∈ i::U, j < n) → (∀ j ∈ Q, j < n) →
      (c.R (t.r n) (t.v n Q) (t.v n (i::U)) ↔ a.G.Adj (a.v Q) (a.v (i::U))) := by
  let D := t.table s cl
  refine ⟨fun P Q ip iq lp lq => (eq_at D (P := P) (Q := Q) (n := n) ⟨ip,lp⟩ ⟨iq,lq⟩).symm,?_⟩
  intro i U Q iu iq lu lq
  have u : Fits (i::U) n := ⟨iu,lu⟩
  have q : Fits (i::Q) n := by
    refine ⟨iq,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact lu _ List.mem_cons_self
    · exact lq _ hj
  exact ((adj_at D q.tail u).trans (t.down u q)).symm
end Tower
variable {W : Type} {T : SimpleGraph W}
theorem ordLimit (g : ℕ → Graph) (free : ∀ n, ¬ T ⊴ (g n).G)
    (clique : ∀ n, (g n).G.cliqueNum ≤ k) (t : Tower (ordinary g) h) (s : t.Sorted) :
    ∃ a : O18Alphabet k h, O18Realization T a :=
  ⟨alphabet (t.table s clique),fun n =>
    ⟨g (t.r n),t.v n,free _,t.realize s clique n⟩⟩
theorem arrLimit (e : Bool) (f : ℕ → Frame T k) (t : Tower (arrow e f) h) (s : t.Sorted) :
    ∃ a : O18Alphabet (k+1) h, A18Realization T a := by
  have cl : ∀ n, ((arrow e f).g n).G.cliqueNum ≤ k+1 := fun n => (f n).hClique
  exact ⟨alphabet (t.table s cl),fun n =>
    ⟨f (t.r n),e,t.v n,t.realize s cl n⟩⟩
end
end GS.Batch
end Mod_Convert

section Mod_Play
namespace GS.Batch
open SimpleGraph Limit
variable {c : Ctx} {m n h : ℕ} {A : ℕ → Rows c} {Y : Rows c} {b : ℕ → ℕ}
theorem code {V : Type} [Finite V] (S : Set V) (b : ℕ) :
    ∃ f : V → Fin (b+1), S.ncard ≤ b → Set.InjOn f S := by
  classical
  by_cases sz : S.ncard ≤ b
  · let := Fintype.ofFinite S
    have card : Fintype.card S ≤ Fintype.card (Fin (b+1)) := by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Fintype.card_fin]
      omega
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le card
    refine ⟨fun x => if hx : x ∈ S then g ⟨x,hx⟩ else 0,?_⟩
    intro _ x hx y hy e
    simp only [dif_pos hx,dif_pos hy] at e
    exact congrArg Subtype.val (g.injective e)
  · exact ⟨fun _ => 0,fun h => (sz h).elim⟩
abbrev Colors (m : ℕ) (b : ℕ → ℕ) :=
  Word m → Word m → Prop × Prop × ((i : Fin m) → Fin (b i+1))
theorem thin (valid : Valid c m A b Y) (rich : Rich c Y) :
    ∃ Z ≤ Y, Rich c Z ∧ Unique c m A Z ∧ Stable c m A Z ∧ Ordered c m A Z := by
  classical
  let := Fintype.ofFinite (Colors m b)
  choose γ inj using fun (i : Fin m) (n : ℕ) (x : (c.g n).V) =>
    code {y | y ∈ A i n ∧ c.R n x y} (b i)
  let color (n : ℕ) (x : (c.g n).V) : Colors m b := fun P Q =>
    let u := eval c A n P.val x
    let v := eval c A n Q.val x
    (c.R n u v,rank c n u < rank c n v,fun i => γ i n u v)
  obtain ⟨α,large⟩ := o18Thin (g := c.g) rich color
  let Z := fun n => {x | x ∈ Y n ∧ color n x = α}
  have eq (n) (x) (hx : x ∈ Z n) (r) (y) (hy : y ∈ Z r) (P Q : Word m) :
      color n x P Q = color r y P Q := by rw [hx.2,hy.2]
  refine ⟨Z,fun _ _ hx => hx.1,large,?_,?_,?_⟩
  · intro i j P Q ij ip jq n x hx y hy rx ry e
    let I : Fin m := ⟨i,ip.2 i List.mem_cons_self⟩
    have cap := (valid i I.isLt n _ (Or.inr
      ⟨j,ij,jq.2 _ List.mem_cons_self,(lands valid jq hx.1).1⟩)).2.2
    have hue := congrFun (congrArg (fun x => x.2.2) (eq n x hx n y hy
      ⟨j::Q,jq⟩ ⟨i::P,ip⟩)) I
    dsimp only [color] at hue
    rw [← e] at hue ry
    exact inj I n _ cap ⟨(lands valid ip hx.1).1,rx⟩ ⟨(lands valid ip hy.1).1,ry⟩ hue
  · intro P Q hp hq n x hx r y hy
    exact iff_of_eq (congrArg Prod.fst (eq n x hx r y hy ⟨P,hp⟩ ⟨Q,hq⟩))
  · intro P Q hp hq n x hx r y hy
    exact iff_of_eq (congrArg (fun x => x.2.1) (eq n x hx r y hy ⟨P,hp⟩ ⟨Q,hq⟩))
def Good (c : Ctx) (h m : ℕ) (A : ℕ → Rows c) (Y : Rows c) :=
  Stable c m A Y ∧ Ordered c m A Y ∧ Force c h m A Y
theorem stage (hp : Partition c h) (m : ℕ) (A : ℕ → Rows c) (b : ℕ → ℕ)
    (Y : Rows c) (rich : Rich c Y) :
    ∃ Z ≤ Y, Rich c Z ∧ (Valid c m A b Z → Good c h m A Z) := by
  by_cases yes : Valid c m A b Y
  · obtain ⟨U,su,ru,uniq,st,ord⟩ := thin yes rich
    have vu : Valid c m A b U :=
      fun i hi n x hx => yes i hi n x (hx.imp_left (fun h => su n h))
    obtain ⟨Z,sz,rz,force⟩ := hp m A b U vu ru uniq st
    exact ⟨Z,sz.trans su,rz,fun _ =>
      ⟨fun _ _ a b n x hx r y hy => st _ _ a b n x (sz n hx) r y (sz r hy),
        fun _ _ a b n x hx r y hy => ord _ _ a b n x (sz n hx) r y (sz r hy),force⟩⟩
  · exact ⟨Y,le_rfl,rich,fun h => (yes h).elim⟩
theorem eval_congr {B : ℕ → Rows c} (eq : ∀ i, i < m → A i = B i)
    {P : List ℕ} (hp : Fits P m) (n) (x : (c.g n).V) :
    eval c A n P x = eval c B n P x := by
  induction P with
  | nil => rfl
  | cons i P ih => rw [eval,eval,eq i (hp.2 i List.mem_cons_self),ih hp.tail]
theorem Good.replace {B : ℕ → Rows c} (g : Good c h m A Y)
    (eq : ∀ i, i < m → B i = A i) : Good c h m B Y := by
  refine ⟨?_,?_,?_⟩
  · intro P Q hp hq n x hx r y hy
    simp only [eval_congr eq hp,eval_congr eq hq]
    exact g.1 _ _ hp hq _ _ hx _ _ hy
  · intro P Q hp hq n x hx r y hy
    simp only [eval_congr eq hp,eval_congr eq hq]
    exact g.2.1 _ _ hp hq _ _ hx _ _ hy
  · intro i P inc fit path
    obtain ⟨l,hl,force⟩ := g.2.2 i P inc fit (by
      intro n x hx j r jr rh
      simpa only [eval_congr eq (fit r rh),eval_congr eq (fit j (jr.le.trans rh))] using
        path n x hx j r jr rh)
    refine ⟨l,hl,?_⟩
    intro j lo hi W hw n x hx y hy
    have pj : Fits (j :: i (l+1) :: P (l+1)) m :=
      ⟨o18Prepend hi (fit (l+1) hl).1,fun t ht => (List.mem_cons.mp ht).elim
        (fun e => e ▸ hw.2 _ List.mem_cons_self) ((fit (l+1) hl).2 _)⟩
    simp only [eval_congr eq hw,eval_congr eq (fit l hl.le),eval_congr eq pj]
    exact force j lo hi W hw n x hx y hy
abbrev History (c : Ctx) := List (Rows c × ℕ)
def Rule (c : Ctx) (h : ℕ) (L : History c) (Y : Rows c) : Prop :=
  ∀ A b, (∀ i, i < L.length → L.reverse[i]? = some (A i,b i)) →
    Valid c L.length A b Y → Good c h L.length A Y
theorem ruleThin (hp : Partition c h) (L : History c) (Y : Rows c) (rich : Rich c Y) :
    ∃ Z ≤ Y, Rich c Z ∧ Rule c h L Z := by
  let data := fun i : ℕ => L.reverse[i]?.getD (Y,0)
  let A := fun i => (data i).1
  let b := fun i => (data i).2
  obtain ⟨Z,sz,rz,g⟩ := stage hp L.length A b Y rich
  refine ⟨Z,sz,rz,?_⟩
  intro B d record valid
  have e1 (i) (hi : i < L.length) : B i = A i := by simp [A,data,record i hi]
  have e2 (i) (hi : i < L.length) : d i = b i := by simp [b,data,record i hi]
  have v : Valid c L.length A b Z := by
    intro i hi n x hx
    rw [← e1 i hi,← e2 i hi]
    apply valid i hi n x
    rcases hx with z|⟨j,ij,hj,a⟩
    · exact Or.inl z
    · exact Or.inr ⟨j,ij,hj,by rw [e1 j hj]; exact a⟩
  exact (g v).replace e1
def Play (c : Ctx) (h : ℕ) :=
  ∃ (X A : ℕ → Rows c) (b : ℕ → ℕ) (L : ℕ → History c),
    (∀ i, Rich c (X i)) ∧ Antitone X ∧ (∀ i, A i ≤ X i) ∧
    (∀ i n, ∀ x ∈ X (i+1) n, x ∉ A i n ∧ 1 ≤ {y | y ∈ A i n ∧ c.R n x y}.ncard ∧
      {y | y ∈ A i n ∧ c.R n x y}.ncard ≤ b i) ∧
    L 0 = [] ∧ ∀ i, L (i+1) = (A i,b i) :: L i ∧ Rule c h (L (i+1)) (X (i+1))
theorem play (p : Play c h) : ∃ t : Tower c h, t.Sorted := by
  obtain ⟨X,A,b,L,rich,nest,sub,layer,start,step⟩ := p
  have valid (m) : Valid c m A b (X m) := by
    intro i hi n x hx
    apply layer
    rcases hx with hx|⟨j,ij,_,hx⟩
    · exact nest hi n hx
    · exact nest ij n (sub j n hx)
  have recd (m) : (L m).length = m ∧ ∀ i, i < m → (L m).reverse[i]? = some (A i,b i) := by
    induction m with
    | zero => simp [start]
    | succ m ih =>
      rw [(step m).1,List.length_cons,ih.1,List.reverse_cons]
      refine ⟨rfl,?_⟩
      intro i hi
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with e|lt
      · subst i
        rw [List.getElem?_append_right (by simp [ih.1])]
        simp [ih.1]
      · rw [List.getElem?_append_left (by simp [ih.1,lt])]
        exact ih.2 i lt
  have good (m) : Good c h m A (X m) := by
    cases m with
    | zero =>
      have empty (P : List ℕ) (hp : Fits P 0) : P = [] := by
        cases P with
        | nil => rfl
        | cons i P => exact (Nat.not_lt_zero _ (hp.2 i List.mem_cons_self)).elim
      refine ⟨?_,?_,?_⟩
      · intro P Q hp hq n x _ r y _
        rw [empty P hp,empty Q hq]
        exact iff_of_false (fun e => (c.sub _ _ _ e).ne rfl) (fun e => (c.sub _ _ _ e).ne rfl)
      · intro P Q hp hq n x _ r y _
        rw [empty P hp,empty Q hq]
        simp
      · intro i P _ fit
        exact (List.cons_ne_nil _ _ (empty _ (fit 0 (Nat.zero_le h)))).elim
    | succ m =>
      have hh := (step m).2 A b
      rw [(recd (m+1)).1] at hh
      exact hh (recd _).2 (valid _)
  have one (m : ℕ) : ∃ n, (X m n).Nonempty := by
    obtain ⟨n,hn⟩ := rich m 0
    exact ⟨n,Set.nonempty_iff_ne_empty.mpr fun eq => by simp [eq,chi_zero] at hn⟩
  choose r x hx using one
  exact ⟨⟨X,A,b,nest,sub,valid,fun m => (good m).1,fun m => (good m).2.2,r,x,hx⟩,
    fun m => (good m).2.1⟩
theorem ordPlay (g : ℕ → Graph) (p : O18Play g) (hp : Partition (ordinary g) h) :
    ∃ t : Tower (ordinary g) h, t.Sorted := by
  obtain ⟨t,L,s,step⟩ := p _ (ruleThin hp)
  exact play ⟨t.X,t.A,t.b,L,t.rich,t.nesting,t.inside,t.layer,s,step⟩
theorem arrPlay {W : Type} {T : SimpleGraph W} {k : ℕ} (e : Bool) (f : ℕ → Frame T k)
    (X : A18Rows f) (p : A18Play (f := f) e X) (hp : Partition (arrow e f) h) :
    ∃ t : Tower (arrow e f) h, t.Sorted := by
  obtain ⟨t,L,s,step⟩ := p _ (ruleThin hp)
  exact play ⟨t.Y,t.A,t.b,L,t.rich,t.nesting,t.inside,t.layer,s,step⟩
end GS.Batch
end Mod_Play

section Mod_Forest
namespace GS
open SimpleGraph Thinning
structure Forest {V : Type} (R D : V → V → Prop)
    (S : ℕ → Set V) (b h : ℕ) : Prop where
  apart : ∀ i j, i < j → j ≤ h → Disjoint (S i) (S j)
  next : ∀ i, i < h → ∀ x ∈ S i, ∀ y, R x y → y ∈ S (i+1)
  parent : ∀ x y z, R x z → R y z → x = y
  step : ∀ x y, R x y → D y x
  cap : ∀ i j, i < j → j ≤ h → ∀ y ∈ S j, {x | x ∈ S i ∧ D y x}.ncard ≤ b
  induced : ∀ p : ℕ → V, p 0 ∈ S 0 → (∀ i, i < h → R (p i) (p (i+1))) →
    ∀ i j, i < j → j ≤ h → D (p j) (p i) → i+1 = j
namespace Forest
variable {V : Type} {G : SimpleGraph V} {R D : V → V → Prop} {S : ℕ → Set V}
    {b h m n k : ℕ}
abbrev Child (x y : Addr n h) := ∃ i, y.val = i :: x.val
structure Tree (R : V → V → Prop) (S : ℕ → Set V) (n h : ℕ) where
  p : Addr n h → V
  inj : Function.Injective p
  mem : ∀ x, p x ∈ S x.val.length
  step : ∀ x y, Child x y → R (p x) (p y)
theorem unfoldMarks [Finite V] (F : Forest R D S b h)
    {x : V} (hx : x ∈ S 0) (mark : O18Marked R m h x) :
    Nonempty (Tree R S m h) := by
  let A := fun i => {y | y ∈ S i ∧ O18Marked R m (h-i) y}
  have lifts : ∀ i < h, Profiles.Lift R m (A i) (A (i+1)) := by
    intro i hi y hy
    have hy' : O18Marked R m (h-i) y := hy.2
    rw [show h-i = (h-(i+1))+1 by omega,O18Marked] at hy'
    apply hy'.trans
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro z ⟨edge,hd⟩
    exact ⟨⟨F.next _ hi _ hy.1 _ edge,hd⟩,edge,fun u _ hu => F.parent _ _ _ hu edge⟩
  obtain ⟨c,hc⟩ := HeightProof.children A lifts
  let p := HeightProof.loc c x
  have mem (u : List (Fin m)) (hu : u.length ≤ h) : p u ∈ A u.length := by
    induction u with
    | nil => exact ⟨hx,mark⟩
    | cons i u ih =>
      have lt : u.length < h := hu
      exact ((hc _ lt _ (ih lt.le)).2 i).1
  have edge (i : Fin m) (u : List (Fin m)) (hu : u.length < h) : R (p u) (p (i::u)) :=
    ((hc _ hu _ (mem u hu.le)).2 i).2.1
  have same (u v : List (Fin m)) (hu : u.length ≤ h) (eq : u.length = v.length)
      (pe : p u = p v) : u = v := by
    induction u generalizing v with
    | nil => exact (List.length_eq_zero_iff.mp eq.symm).symm
    | cons i u ih =>
      cases v with
      | nil => simp at eq
      | cons j v =>
        simp only [List.length_cons,Nat.succ.injEq] at eq
        have lt : u.length < h := hu
        have r := edge i u lt
        rw [pe] at r
        obtain rfl := ih v lt.le eq (F.parent _ _ _ r (edge j v (eq ▸ lt)))
        exact congrArg (· :: u) ((hc _ lt _ (mem u lt.le)).1 pe)
  refine ⟨⟨fun x => p x.val,?_,fun x => (mem _ x.property).1,?_⟩⟩
  · rintro ⟨u,hu⟩ ⟨v,hv⟩ (pe : p u = p v)
    apply Subtype.ext
    apply same u v hu _ pe
    have hv' : p u ∈ S v.length := pe.symm ▸ (mem v hv).1
    rcases lt_trichotomy u.length v.length with l|e|g
    · exact False.elim (Set.disjoint_left.mp (F.apart _ _ l hv) (mem u hu).1 hv')
    · exact e
    · exact False.elim (Set.disjoint_left.mp (F.apart _ _ g hu) hv' (mem u hu).1)
  · rintro ⟨u,hu⟩ ⟨v,hv⟩ ⟨i,e⟩
    change v = i :: u at e
    subst v
    exact edge i u hv
def Tree.thin (t : Tree R S m h) (q : Full n h ↪g Full m h)
    (level : ∀ x, (q x).val.length = x.val.length) : Tree R S n h where
  p := t.p ∘ q
  inj := t.inj.comp q.injective
  mem x := (level x) ▸ t.mem (q x)
  step x y ch := by
    have adj : (Full m h).Adj (q x) (q y) := q.map_rel_iff.mpr (Or.inr ch)
    apply t.step
    refine adj.resolve_left ?_
    rintro ⟨i,eq⟩
    obtain ⟨j,hj⟩ := ch
    have dep := congrArg List.length eq
    rw [List.length_cons,level,level,hj,List.length_cons] at dep
    omega
theorem comparable (F : Forest R D S b h) (t : Tree R S n h)
    (pos : 0 < n) {x y : Addr n h} {B : List (Fin n)}
    (pref : y.val.reverse = x.val.reverse ++ B) (lt : x.val.length < y.val.length)
    (adj : D (t.p y) (t.p x)) : Child x y := by
  let L := y.val.reverse ++ List.replicate h (⟨0,pos⟩ : Fin n)
  have size : h ≤ L.length := by simp [L]
  let a : ℕ → Addr n h := fun i => address h (L.take i)
  have word (i : ℕ) (hi : i ≤ h) : (a i).val = (L.take i).reverse := by
    change (address h (L.take i)).val = _
    rw [address,dif_pos (List.length_take_le _ _ |>.trans hi)]
  have inc (i) (hi : i < h) : Child (a i) (a (i+1)) := by
    have hi' : i < L.length := hi.trans_le size
    refine ⟨L[i],?_⟩
    rw [word _ hi,word _ hi.le,List.take_add_one,List.getElem?_eq_getElem hi']
    simp
  have root : t.p (a 0) ∈ S 0 := by
    have r := t.mem (a 0)
    rwa [word _ (Nat.zero_le _),List.take_zero,List.reverse_nil,List.length_nil] at r
  have px : a x.val.length = x := by
    apply Subtype.ext
    rw [word _ x.property]
    unfold L
    rw [pref,List.append_assoc,← List.length_reverse (as := x.val),
      List.take_left,List.reverse_reverse]
  have py : a y.val.length = y := by
    apply Subtype.ext
    rw [word _ y.property]
    unfold L
    rw [← List.length_reverse (as := y.val),List.take_left,List.reverse_reverse]
  have len := F.induced (fun i => t.p (a i)) root (fun i hi => t.step _ _ (inc i hi))
    _ _ lt y.property (by simpa only [px,py] using adj)
  have e := inc x.val.length (lt.trans_le y.property)
  rwa [px,len,py] at e
abbrev Stable (t : Tree R S n h) (D : V → V → Prop) : Prop :=
  ∀ {x y u v : Addr n h} {s a b w A B : List (Fin n)},
    Pattern s a b x y → Pattern w A B u v →
    s.length = w.length → a.length = A.length → b.length = B.length →
    (D (t.p x) (t.p y) ↔ D (t.p u) (t.p v)) ∧
    (D (t.p y) (t.p x) ↔ D (t.p v) (t.p u))
open Canonical
theorem forbidFork [Finite V] (F : Forest R D S b h) (t : Tree R S n h)
    (big : b+1 < n) (stable : Stable t D)
    {x y : Addr n h} {s L M : List (Fin n)} {i j : Fin n}
    (hx : x.val.reverse = s ++ i::L) (hy : y.val.reverse = s ++ j::M)
    (ij : i ≠ j) (lt : x.val.length < y.val.length) (ed : D (t.p y) (t.p x)) : False := by
  let X := fun u => t.p (ray h s u (L.length+1))
  let Y := fun v => t.p (ray h s v (M.length+1))
  have lx : x.val.length = s.length + (L.length+1) := by
    rw [← List.length_reverse,hx,List.length_append,List.length_cons]
  have ly : y.val.length = s.length + (M.length+1) := by
    rw [← List.length_reverse,hy,List.length_append,List.length_cons]
  have hm : s.length + (L.length+1) ≤ h := lx ▸ x.property
  have hn : s.length + (M.length+1) ≤ h := ly ▸ y.property
  have ex : ∃ v, ∀ u, u ≠ v → D (Y v) (X u) := by
    rcases lt_or_gt_of_ne ij with l|g
    · let v : Fin n := ⟨n-1,by omega⟩
      have last : v.val = n-1 := rfl
      have hxy : Pattern s (i::L) (j::M) x y :=
        ⟨hx,hy,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,l⟩)⟩
      refine ⟨v,fun u uv => ?_⟩
      exact (stable hxy (pat (show u < v by omega) hm hn) rfl (by simp) (by simp)).2.mp ed
    · let v : Fin n := ⟨0,by omega⟩
      have first : v.val = 0 := rfl
      have hxy : Pattern s (j::M) (i::L) y x :=
        ⟨hy,hx,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,g⟩)⟩
      refine ⟨v,fun u uv => ?_⟩
      exact (stable hxy (pat (show v < u by omega) hn hm) rfl (by simp) (by simp)).1.mp ed
  obtain ⟨v,hv⟩ := ex
  have inY : Y v ∈ S y.val.length := by
    simpa only [level v hn,ly,Y] using t.mem (ray h s v (M.length+1))
  have inX (u) : X u ∈ S x.val.length := by
    simpa only [level u hm,lx,X] using t.mem (ray h s u (L.length+1))
  let A := Finset.univ.erase v
  have sub : X '' (A : Set (Fin n)) ⊆ {z | z ∈ S x.val.length ∧ D (Y v) z} := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨inX _,hv _ (Finset.mem_erase.mp hu).1⟩
  have cap := (Set.ncard_le_ncard sub).trans (F.cap _ _ lt y.property _ inY)
  have inj : Function.Injective X := t.inj.comp (separate hm)
  rw [Set.ncard_image_of_injective _ inj,Set.ncard_coe_finset,
    show A.card = n-1 by simp [A]] at cap
  omega
theorem levelFree (t : Tree R S n h) (stable : Stable t G.Adj)
    (clique : G.CliqueFree n) {x y : Addr n h}
    (same : x.val.length = y.val.length) (ed : G.Adj (t.p x) (t.p y)) : False := by
  obtain ⟨s,L,M,hx,hy,hs⟩ := Canonical.split x.val.reverse y.val.reverse
  have len : L.length = M.length := by
    have dep : x.val.reverse.length = y.val.reverse.length := by simpa using same
    rw [hx,hy,List.length_append,List.length_append] at dep
    omega
  have neq : x.val.reverse ≠ y.val.reverse :=
    fun e => ed.ne (congrArg t.p (Subtype.ext (List.reverse_inj.mp e)))
  rcases hs with rfl|rfl|⟨i,j,A,B,rfl,rfl,ne⟩
  · exact neq (by rw [hx,hy,List.length_eq_zero_iff.mp len.symm])
  · exact neq (by rw [hx,hy,List.length_eq_zero_iff.mp len])
  have hm : s.length + (A.length+1) ≤ h := by
    simpa [hx] using (show x.val.reverse.length ≤ h by simpa using x.property)
  let X := fun i => t.p (ray h s i (A.length+1))
  have inj : Function.Injective X := t.inj.comp (separate hm)
  have pair (u v : Fin n) (uv : u < v) : G.Adj (X u) (X v) := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · have pq : Pattern s (i::A) (j::B) x y :=
        ⟨hx,hy,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,lt⟩)⟩
      exact (stable pq (pat uv hm hm) rfl (by simp) (by simpa using len.symm)).1.mp ed
    · have pq : Pattern s (j::B) (i::A) y x :=
        ⟨hy,hx,Or.inr (Or.inr ⟨_,_,_,_,rfl,rfl,gt⟩)⟩
      exact (stable pq (pat uv hm hm) rfl (by simpa using len.symm) (by simp)).1.mp ed.symm
  classical
  apply clique (Finset.univ.image X)
  refine ⟨?_,by rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]⟩
  intro u hu v hv ne
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
  rcases lt_or_gt_of_ne (show i ≠ j from fun eq => ne (congrArg X eq)) with lt|gt
  · exact pair i j lt
  · exact (pair j i gt).symm
theorem inducedTree [Finite V] (F : Forest R D S b h) (t : Tree R S n h)
    (big : b+1 < n) (stable : Stable t D) (under : ∀ x y, D x y → G.Adj x y)
    (orient : ∀ x y, G.Adj (t.p x) (t.p y) →
      (x.val.length < y.val.length ∧ D (t.p y) (t.p x)) ∨
      (y.val.length < x.val.length ∧ D (t.p x) (t.p y))) : Full n h ⊴ G := by
  have directed (x y : Addr n h) (lt : x.val.length < y.val.length)
      (ed : D (t.p y) (t.p x)) : Child x y := by
    obtain ⟨s,L,M,hx,hy,hs⟩ := Canonical.split x.val.reverse y.val.reverse
    rcases hs with rfl|rfl|⟨i,j,A,B,rfl,rfl,ne⟩
    · rw [List.append_nil] at hx
      exact comparable F t (by omega) (hy.trans (by rw [hx])) lt ed
    · have dep : x.val.reverse.length < y.val.reverse.length := by simpa using lt
      rw [hx,hy,List.length_append,List.append_nil] at dep
      omega
    · exact False.elim (forbidFork F t big stable hx hy ne lt ed)
  refine ⟨⟨⟨t.p,t.inj⟩,?_⟩⟩
  intro x y
  constructor
  · intro adj
    rcases orient x y adj with ⟨lt,e⟩|⟨lt,e⟩
    · exact Or.inr (directed _ _ lt e)
    · exact Or.inl (directed _ _ lt e)
  · rintro (ch|ch)
    · exact under _ _ (F.step _ _ (t.step _ _ ch))
    · exact (under _ _ (F.step _ _ (t.step _ _ ch))).symm
end Forest
open Forest
variable {W : Type} {T : SimpleGraph W} {d h : ℕ}
theorem o18Forest (sub : T ⊴ Full d h) (k b : ℕ) :
    ∃ M, ∀ {V : Type} [Finite V] (G : SimpleGraph V) (R : V → V → Prop) (S : ℕ → Set V),
      G.CliqueFree (k+1) → ¬ T ⊴ G → Forest R G.Adj S b h →
      ∀ x ∈ S 0, ¬ O18Marked R M h x := by
  let n := d + k + b + 2
  obtain ⟨m,hm⟩ := Thinning.pairs Prop n h
  refine ⟨m,?_⟩
  intro V _ G R S clique free F x hx mark
  obtain ⟨u⟩ := unfoldMarks F hx mark
  obtain ⟨q,level,_,hom⟩ := hm m le_rfl (fun x y => G.Adj (u.p x) (u.p y))
  let t := u.thin q level
  have stable : Stable t G.Adj := by
    intro x y v w a b c d e f P Q eq1 eq2 eq3
    have z := Prod.mk.inj (hom P Q eq1 eq2 eq3)
    exact ⟨Iff.of_eq z.1,Iff.of_eq z.2⟩
  apply free
  apply (sub.trans (HeightProof.extend (show d ≤ n by unfold n; omega))).trans
  refine inducedTree F t (by unfold n; omega) stable (fun _ _ e => e) ?_
  intro x y ed
  rcases lt_trichotomy x.val.length y.val.length with lt|eq|gt
  · exact Or.inl ⟨lt,ed.symm⟩
  · have large : k+1 ≤ n := by unfold n; omega
    exact (levelFree t stable (CliqueFree.mono large clique) eq ed).elim
  · exact Or.inr ⟨gt,ed⟩
theorem a18Forest (sub : T ⊴ Full d h) (a b : ℕ) :
    ∃ M, ∀ (f : Frame T a) (e : Bool) (R : f.g.V → f.g.V → Prop) (S : ℕ → Set f.g.V),
      Forest R (f.dir e) S b h → ∀ x ∈ S 0, ¬ O18Marked R M h x := by
  let n := d + a + b + 3
  obtain ⟨m,hm⟩ := Thinning.pairs (Prop × Prop × Prop × Prop × Prop) n h
  refine ⟨m,?_⟩
  intro f e R S F x hx mark
  obtain ⟨u⟩ := unfoldMarks F hx mark
  obtain ⟨q,level,_,hom⟩ := hm m le_rfl (fun x y => tag f (u.p x) (u.p y))
  let t := u.thin q level
  have reg : TreeHomogeneous f t.p := hom
  have stable : Stable t (f.dir e) := by
    intro x y v w a b c d i j P Q eq1 eq2 eq3
    have z := Prod.mk.inj (reg P Q eq1 eq2 eq3)
    have l := (Canonical.tests z.1).2.2.2.2
    have r := (Canonical.tests z.2).2.2.2.2
    cases e
    · exact ⟨r,l⟩
    · exact ⟨l,r⟩
  have st (x y : Addr n h) (ch : Child x y) : f.dir (!e) (t.p x) (t.p y) :=
    (f.dir_symm _ _ _).mpr (F.step _ _ (t.step x y ch))
  obtain ⟨_,cl⟩ := classify f (!e) t.p (by unfold n; omega) (by unfold n; omega) st
    (fun _ _ _ eq => t.inj eq) reg
  apply f.free
  apply (sub.trans (HeightProof.extend (show d ≤ n by unfold n; omega))).trans
  refine inducedTree F t (by unfold n; omega) stable
    (fun x y r => f.arrowSub ((f.adj_iff_dir e x y).mpr (Or.inl r))) ?_
  intro x y ed
  rcases cl x y ed with ⟨dep,dir⟩|⟨dep,dir⟩
  · exact Or.inl ⟨by omega,(f.dir_symm _ _ _).mp dir⟩
  · exact Or.inr ⟨by omega,(f.dir_symm _ _ _).mp dir⟩
end GS
end Mod_Forest

section Mod_Reject
namespace GS.Batch
open SimpleGraph
def Reject (c : Ctx) (h : ℕ) :=
  ∀ b, ∃ M, ∀ n (R : (c.g n).V → (c.g n).V → Prop) (S : ℕ → Set (c.g n).V),
    Forest R (c.R n) S b h → ∀ x ∈ S 0, ¬ O18Marked R M h x
variable {W : Type} {T : SimpleGraph W} {k d h : ℕ}
theorem o18Reject (sub : T ⊴ Full d h) (g : ℕ → Graph)
    (free : ∀ n, ¬ T ⊴ (g n).G) (clique : ∀ n, (g n).G.cliqueNum ≤ k) :
    Reject (ordinary g) h := by
  intro b
  obtain ⟨m,hm⟩ := o18Forest sub k b
  exact ⟨m,fun n R S => hm (g n).G R S ((clique_iff _ _).mp (clique n)) (free n)⟩
theorem a18Reject (sub : T ⊴ Full d h) (e : Bool) (f : ℕ → Frame T k) :
    Reject (arrow e f) h := by
  intro b
  obtain ⟨m,hm⟩ := a18Forest sub k b
  exact ⟨m,fun n R S => hm (f n) e R S⟩
end GS.Batch
end Mod_Reject

section Mod_Tricolor
namespace GS
theorem tricolor {V : Type} [Finite V] (f : V → V) :
    ∃ c : V → Fin 3, ∀ x, x ≠ f x → c x ≠ c (f x) := by
  classical
  let := Fintype.ofFinite V
  suffices ∀ S : Finset V, ∃ c : V → Fin 3,
      ∀ x ∈ S, f x ∈ S → x ≠ f x → c x ≠ c (f x) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hn : S.Nonempty
  case neg => exact ⟨fun _ => 0,by simp [Finset.not_nonempty_iff_eq_empty.mp hn]⟩
  have small : ∃ x ∈ S, (S.filter (fun y => f y = x)).card ≤ 1 := by
    by_contra! big
    have sub : S ⊆ S.image f := by
      intro x hx
      obtain ⟨y,hy⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt (big _ hx))
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mp hy⟩
    have inj := Finset.card_image_iff.mp (le_antisymm Finset.card_image_le (Finset.card_le_card sub))
    obtain ⟨x,hx⟩ := hn
    obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (big x hx)
    obtain ⟨hu,eu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hv,ev⟩ := Finset.mem_filter.mp hv
    exact ne (inj hu hv (eu.trans ev.symm))
  obtain ⟨x,hx,h⟩ := small
  obtain ⟨c,hc⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
  let bad := insert (c (f x)) ((S.filter (fun y => f y = x)).image c)
  have bd : bad.card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans h))
  obtain ⟨b,hb⟩ : ∃ b, b ∉ bad := by
    by_contra! all
    have := Finset.card_le_card (show Finset.univ ⊆ bad from fun i _ => all i)
    simp at this
    omega
  refine ⟨fun i => if i = x then b else c i,?_⟩
  intro i hi hfi ne
  dsimp only
  split <;> split
  · exact (ne (by subst_vars; simp_all)).elim
  · subst i
    exact fun eq => hb (Finset.mem_insert.mpr (Or.inl eq))
  · rename_i hix he
    exact fun eq => hb (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩,eq⟩)))
  · exact hc i (Finset.mem_erase.mpr ⟨‹_›,hi⟩) (Finset.mem_erase.mpr ⟨‹_›,hfi⟩) ne
end GS
end Mod_Tricolor

section Mod_Forced
namespace GS.Batch
open SimpleGraph Limit
variable {c : Ctx} {m h : ℕ} {A : ℕ → Rows c} {b : ℕ → ℕ} {X Y Z : Rows c}
structure Chain (c : Ctx) (m h : ℕ) (A : ℕ → Rows c) (Y : Rows c) where
  i : ℕ → ℕ
  P : ℕ → List ℕ
  out : ∀ l, h < l → i l = 0 ∧ P l = []
  mono : ∀ l, l < h → i l < i (l+1)
  fit : ∀ l, l ≤ h → Fits (i l :: P l) m
  path : ∀ n, ∀ x ∈ Y n, ∀ l r, l < r → r ≤ h →
    (c.R n (eval c A n (i r :: P r) x) (eval c A n (i l :: P l) x) ↔ r = l+1)
namespace Chain
variable (p : Chain c m h A Y)
instance finite : Finite (Chain c m h A Y) := by
  let q := fun (p : Chain c m h A Y) (l : Fin (h+1)) =>
    (⟨p.i l :: p.P l,p.fit l (Nat.le_of_lt_succ l.isLt)⟩ : Word m)
  apply Finite.of_injective q
  intro p r e
  have same (l : ℕ) : p.i l = r.i l ∧ p.P l = r.P l := by
    by_cases le : l ≤ h
    · exact List.cons.inj (congrArg Subtype.val (congrFun e ⟨l,Nat.lt_succ_of_le le⟩))
    · rw [(p.out l (by omega)).1,(r.out l (by omega)).1,(p.out l (by omega)).2,
        (r.out l (by omega)).2]
      exact ⟨rfl,rfl⟩
  have ii : p.i = r.i := funext fun l => (same l).1
  have pp : p.P = r.P := funext fun l => (same l).2
  cases p
  cases r
  congr
theorem lt {i j} (ij : i < j) (jh : j ≤ h) : p.i i < p.i j := by
  induction j,ij using Nat.le_induction with
  | base => exact p.mono _ jh
  | succ j _ ih => exact (ih (by omega)).trans (p.mono j jh)
theorem small {i} (ih : i ≤ h) : p.i i < m := (p.fit i ih).2 _ List.mem_cons_self
noncomputable abbrev val (n l : ℕ) (x : (c.g n).V) := eval c A n (p.i l :: p.P l) x
def S (n l : ℕ) := A (p.i l) n
def R (n : ℕ) (u v : (c.g n).V) :=
  ∃ l, l < h ∧ ∃ x ∈ Y n, u = p.val n l x ∧ v = p.val n (l+1) x
variable (valid : Valid c m A b Y) (uniq : Unique c m A Y)
include valid
theorem mem (n : ℕ) (x : (c.g n).V) (hx : x ∈ Y n) (l : ℕ) (hl : l ≤ h) :
    p.val n l x ∈ p.S n l := (lands valid (p.fit _ hl) hx).1
theorem apart (n i j : ℕ) (ij : i < j) (jh : j ≤ h) :
    Disjoint (p.S n i) (p.S n j) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  exact (valid _ (p.small (ij.le.trans jh)) n x
    (Or.inr ⟨p.i j,p.lt ij jh,p.small jh,hy⟩)).1 hx
theorem same (n i j : ℕ) (ih : i ≤ h) (jh : j ≤ h) (x : (c.g n).V)
    (hx : x ∈ p.S n i) (hy : x ∈ p.S n j) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (Set.disjoint_left.mp (p.apart valid n _ _ lt jh) hx hy).elim
  · exact eq
  · exact (Set.disjoint_left.mp (p.apart valid n _ _ gt ih) hy hx).elim
include uniq
theorem parent (n : ℕ) (u v z : (c.g n).V) (uz : p.R n u z) (vz : p.R n v z) : u = v := by
  obtain ⟨l,hl,x,hx,rfl,rfl⟩ := uz
  obtain ⟨r,hr,y,hy,rfl,eq⟩ := vz
  have le := p.mem valid n x hx (l+1) hl
  have re := p.mem valid n y hy (r+1) hr
  have el := p.same valid n _ _ hl hr _ le (eq.symm ▸ re)
  obtain rfl := Nat.succ.inj el
  exact uniq _ _ _ _ (p.mono _ hl) (p.fit _ hl.le) (p.fit _ hl) n x hx y hy
    ((p.path n x hx _ _ (Nat.lt_succ_self _) hl).mpr rfl)
    ((p.path n y hy _ _ (Nat.lt_succ_self _) hl).mpr rfl) eq
theorem forest (n : ℕ) :
    Forest (p.R n) (c.R n) (p.S n) ((Finset.range m).sup b) h := by
  have next (l : ℕ) (hl : l < h) (u : (c.g n).V) (hu : u ∈ p.S n l) (v : (c.g n).V)
      (e : p.R n u v) : v ∈ p.S n (l+1) := by
    obtain ⟨j,hj,x,hx,rfl,rfl⟩ := e
    obtain rfl := p.same valid n _ _ hl.le hj.le _ hu (p.mem valid n x hx _ hj.le)
    exact p.mem valid n x hx _ hj
  refine ⟨p.apart valid n,next,p.parent valid uniq n,?_,?_,?_⟩
  · rintro _ _ ⟨l,hl,x,hx,rfl,rfl⟩
    exact (p.path n x hx l _ (Nat.lt_succ_self l) hl).mpr rfl
  · intro i j lt jh y hy
    exact (valid _ (p.small (lt.le.trans jh)) n _ (Or.inr ⟨p.i j,p.lt lt jh,
      p.small jh,hy⟩)).2.2.trans (Finset.le_sup (f := b)
        (Finset.mem_range.mpr (p.small (lt.le.trans jh))))
  · intro f start step i j ij jh adj
    have memf (k : ℕ) (hk : k ≤ h) : f k ∈ p.S n k := by
      induction k with
      | zero => exact start
      | succ k ih => exact next k hk _ (ih (by omega)) _ (step k hk)
    have jj : j-1+1 = j := by omega
    obtain ⟨r,hr,x,hx,_,eq⟩ := step (j-1) (by omega)
    rw [jj] at eq
    have rg : j = r+1 := p.same valid n j _ jh hr _ (memf j jh)
      (eq.symm ▸ p.mem valid n x hx _ hr)
    rw [← rg] at eq
    have back (k : ℕ) (hk : k ≤ j) : f k = p.val n k x := by
      induction hk using Nat.decreasingInduction with
      | self => exact eq
      | of_succ k hk ih =>
        apply p.parent valid uniq n _ _ _ (step k (by omega))
        exact ⟨k,by omega,x,hx,rfl,ih⟩
    rw [back i ij.le,eq] at adj
    exact ((p.path _ _ hx i j ij jh).mp adj).symm
end Chain
theorem richPoint (rich : Rich c X) : ∃ n, ∃ x, x ∈ X n := by
  obtain ⟨n,h⟩ := rich 0
  refine ⟨n,Set.nonempty_iff_ne_empty.mpr ?_⟩
  intro eq
  rw [eq,chi_zero] at h
  exact (Nat.lt_irrefl _) h
namespace Chain
variable (p : Chain c m h A Y)
theorem decode (valid : Valid c m A b Y) (uniq : Unique c m A Y) (reject : Reject c h)
    (sub : X ≤ Y) (rich : Rich c X) :
    ∃ Z ≤ X, Rich c Z ∧ ∃ l, l < h ∧ ∃ F : ∀ n, (c.g n).V → (c.g n).V,
      ∀ n, ∀ x ∈ Z n, p.val n (l+1) x = F n (p.val n l x) := by
  classical
  obtain ⟨M,bad⟩ := reject ((Finset.range m).sup b)
  choose f hf using fun n => o18Mark (p.R n) M h
  have code (n : ℕ) (x : (c.g n).V) (hx : x ∈ X n) :
      ∃ q : Fin h × Fin M, p.val n (q.1.val+1) x = f n q.1 q.2 (p.val n q.1.val x) := by
    have hy := sub n hx
    obtain ⟨l,j,eq⟩ := hf n (fun i => p.val n i x) (fun i hi => ⟨i,hi,x,hy,rfl,rfl⟩)
      (bad n _ _ (p.forest valid uniq n) _ (p.mem valid _ _ hy _ (Nat.zero_le _)))
    exact ⟨(l,j),eq⟩
  let col := fun n (x : (c.g n).V) =>
    if hx : x ∈ X n then some (code n x hx).choose else none
  obtain ⟨q,r⟩ := o18Thin rich col
  let Z : Rows c := fun n => {x | x ∈ X n ∧ col n x = q}
  have same (n : ℕ) (x : (c.g n).V) (hx : x ∈ Z n) :
      some (code n x hx.1).choose = q := by simpa only [col,dif_pos hx.1] using hx.2
  obtain ⟨n,x,hx⟩ := richPoint (c := c) (X := Z) r
  let t := (code n x hx.1).choose
  refine ⟨Z,fun _ _ h => h.1,r,t.1.val,t.1.isLt,fun n => f n t.1 t.2,?_⟩
  intro k y hy
  have eq : (code k y hy.1).choose = t := Option.some.inj ((same _ _ hy).trans (same _ _ hx).symm)
  have spec := (code k y hy.1).choose_spec
  rw [eq] at spec
  exact spec
def Resolved (Z : Rows c) : Prop :=
  ∃ l, l < h ∧ ∀ j, p.i l < j → j < p.i (l+1) → ∀ W, Fits (j::W) m →
    ∀ n, ∀ x ∈ Z n, ∀ y ∈ Z n,
      c.R n (eval c A n (j::W) x) (p.val n l x) →
      eval c A n (j :: p.i (l+1) :: p.P (l+1)) x = eval c A n (j::W) y →
      eval c A n (j::W) x = eval c A n (j::W) y
theorem restrict (sol : p.Resolved X) (sub : Z ≤ X) : p.Resolved Z := by
  obtain ⟨l,hl,good⟩ := sol
  exact ⟨l,hl,fun j ij jk W fit n x hx y hy =>
    good j ij jk W fit n x (sub n hx) y (sub n hy)⟩
theorem partialMap (uniq : Unique c m A Y) (sub : X ≤ Y) {l : ℕ} (hl : l < h)
    (F : ∀ n, (c.g n).V → (c.g n).V)
    (dec : ∀ n, ∀ x ∈ X n, p.val n (l+1) x = F n (p.val n l x))
    (n : ℕ) (w : Word m) :
    ∃ f : (c.g n).V → (c.g n).V,
      ∀ j W, w.val = j::W → p.i l < j → ∀ x ∈ X n,
        c.R n (eval c A n (j::W) x) (p.val n l x) →
        f (eval c A n (j::W) x) = eval c A n (j :: p.i (l+1) :: p.P (l+1)) x := by
  classical
  let U := fun z => ∃ y ∈ X n, c.R n (eval c A n w.val y) (p.val n l y) ∧
    eval c A n w.val y = z
  let f := fun z => if hy : U z then pick c (A (w.val.headD 0)) n
      (F n (p.val n l hy.choose)) else z
  refine ⟨f,?_⟩
  intro j W ew lt x hx r
  have present : U (eval c A n (j::W) x) := ⟨x,hx,by rwa [ew],by rw [ew]⟩
  let y := present.choose
  obtain ⟨hy,ry,ey⟩ : y ∈ X n ∧ c.R n (eval c A n w.val y) (p.val n l y) ∧
      eval c A n w.val y = eval c A n (j::W) x := present.choose_spec
  rw [ew] at ry ey
  have fit : Fits (j::W) m := ew ▸ w.property
  have parent : p.val n l y = p.val n l x := uniq _ _ _ _ lt (p.fit l hl.le) fit n _ (sub n hy) _ (sub n hx) ry r ey
  unfold f
  rw [dif_pos present,parent,← dec n x hx,ew]
  rfl
theorem resolve (valid : Valid c m A b Y) (uniq : Unique c m A Y) (reject : Reject c h)
    (sub : X ≤ Y) (rich : Rich c X) :
    ∃ Z ≤ X, Rich c Z ∧ p.Resolved Z := by
  classical
  obtain ⟨U,ux,ru,l,hl,F,dec⟩ := p.decode valid uniq reject sub rich
  choose f hf using p.partialMap uniq (ux.trans sub) hl F dec
  choose col separate using fun n w => tricolor (f n w)
  let := Fintype.ofFinite (Word m)
  let colors := fun n (x : (c.g n).V) (w : Word m) => col n w (eval c A n w.val x)
  obtain ⟨tag,rz⟩ := o18Thin ru colors
  let Z : Rows c := fun n => {x | x ∈ U n ∧ colors n x = tag}
  refine ⟨Z,fun n _ hz => ux n hz.1,rz,l,hl,?_⟩
  intro j lt _ W fit n x hx y hy r eq
  let w : Word m := ⟨j::W,fit⟩
  have move := (hf n w j W rfl lt x hx.1 r).trans eq
  have same : col n w (eval c A n (j::W) x) = col n w (eval c A n (j::W) y) :=
    congrFun (hx.2.trans hy.2.symm) w
  rw [← move] at same ⊢
  exact by_contra fun ne => separate n w _ ne same
end Chain
theorem partition (reject : Reject c h) : Partition c h := by
  classical
  intro m A b Y valid rich uniq stable
  let := Fintype.ofFinite (Chain c m h A Y)
  have solve (S : Finset (Chain c m h A Y)) :
      ∃ Z ≤ Y, Rich c Z ∧ ∀ p ∈ S, p.Resolved Z := by
    induction S using Finset.induction_on with
    | empty => exact ⟨Y,le_rfl,rich,by simp⟩
    | @insert p S _ ih =>
      obtain ⟨U,uy,ru,all⟩ := ih
      obtain ⟨Z,zu,rz,good⟩ := p.resolve valid uniq reject uy ru
      refine ⟨Z,zu.trans uy,rz,?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl|mem
      · exact good
      · exact q.restrict (all q mem) zu
  obtain ⟨Z,zy,rz,done⟩ := solve Finset.univ
  refine ⟨Z,zy,rz,?_⟩
  intro i P mono fit path
  obtain ⟨k,z,hz⟩ := richPoint (c := c) (X := Z) rz
  have orig (n : ℕ) (x : (c.g n).V) (hx : x ∈ Y n) (l r : ℕ) (lt : l < r) (rh : r ≤ h) :
      c.R n (eval c A n (i r :: P r) x) (eval c A n (i l :: P l) x) ↔ r = l+1 :=
    (stable _ _ (fit _ rh) (fit _ (lt.le.trans rh)) n x hx k z (zy _ hz)).trans
      (path k z hz _ _ lt rh)
  let p : Chain c m h A Y :=
    ⟨fun l => if l ≤ h then i l else 0,fun l => if l ≤ h then P l else [],
      fun l hl => by simp [not_le.mpr hl],
      fun l hl => by simpa only [if_pos hl.le,if_pos (show l+1 ≤ h from hl)] using mono l hl,
      fun l hl => by simpa only [if_pos hl] using fit l hl,
      fun n x hx l r lt rh => by
        simpa only [if_pos rh,if_pos (lt.le.trans rh)] using orig n x hx l r lt rh⟩
  obtain ⟨l,hl,good⟩ := done p (Finset.mem_univ p)
  refine ⟨l,hl,?_⟩
  simpa only [p,Chain.val,if_pos hl.le,if_pos (show l+1 ≤ h from hl)] using good
end GS.Batch
end Mod_Forced

section Mod_Branch
namespace GS
open SimpleGraph
theorem branch {V : Type} {G : SimpleGraph V} {b d h : ℕ} (size : d < b)
    (p : Addr b (h+1) → V) (inj : Function.Injective p) (t : Bool)
    (adj : ∀ x y, G.Adj (p x) (p y) ↔
      (∃ i, y.val = i :: x.val) ∨ (∃ i, x.val = i :: y.val) ∨
      (t = true ∧ ∃ (i j k : Fin b) (s : List (Fin b)),
        i < j ∧ x.val = i :: s ∧ y.val = k :: j :: s) ∨
      (t = true ∧ ∃ (i j k : Fin b) (s : List (Fin b)),
        i < j ∧ y.val = i :: s ∧ x.val = k :: j :: s)) :
    Full d h ⊴ G := by
  let z : Fin b := ⟨0,by omega⟩
  let g : Fin d → Fin b := fun i => ⟨i.val+1,by omega⟩
  have gpos (i) : z < g i := Nat.succ_pos _
  have gi : Function.Injective g := fun _ _ e =>
    Fin.ext (Nat.succ.inj (congrArg Fin.val e))
  have mi := List.map_injective_iff.mpr gi
  let q := fun (t : Bool) (u : List (Fin d)) => if t then z :: u.map g else u.map g
  have qi : Function.Injective (q t) := by
    intro x y eq
    apply mi
    cases t <;> simpa [q] using eq
  have qc (u : List (Fin d)) (hu : u.length ≤ h) : (q t u).length ≤ h+1 := by
    cases t <;> simp [q] <;> omega
  have recover (x y : List (Fin d)) (j : Fin b) (he : y.map g = j :: x.map g) :
      ∃ i, y = i :: x := by
    obtain ⟨i,u,hy,_,hu⟩ := List.map_eq_cons_iff.mp he
    exact ⟨i,by rw [hy,mi hu]⟩
  have step (x y : List (Fin d)) :
      (∃ j, q t y = j :: q t x) ∨
      (t = true ∧ ∃ (i j k : Fin b) (s : List (Fin b)),
        i < j ∧ q t x = i :: s ∧ q t y = k :: j :: s) ↔
      ∃ i, y = i :: x := by
    cases t with
    | false =>
      refine ⟨?_,?_⟩
      · rintro (⟨j,e⟩|⟨e,_⟩)
        · exact recover x y j e
        · contradiction
      · rintro ⟨i,rfl⟩
        exact Or.inl ⟨g i,rfl⟩
    | true =>
      refine ⟨?_,?_⟩
      · rintro (⟨j,e⟩|⟨_,i,j,k,s,_,ex,ey⟩)
        · have bad : y.map g = z :: x.map g := (List.cons.inj e).2
          obtain ⟨i,_,_,hz,_⟩ := List.map_eq_cons_iff.mp bad
          exact False.elim ((gpos i).ne' hz)
        · have hx : x.map g = s := (List.cons.inj ex).2
          have hy : y.map g = j :: s := (List.cons.inj ey).2
          exact recover x y j (hx.symm ▸ hy)
      · rintro ⟨i,rfl⟩
        exact Or.inr ⟨rfl,z,g i,z,x.map g,gpos i,rfl,rfl⟩
  let r : Addr d h → Addr b (h+1) := fun x => ⟨q t x.val,qc _ x.property⟩
  refine ⟨⟨⟨p ∘ r,fun _ _ e => Subtype.ext (qi (congrArg Subtype.val (inj e)))⟩,?_⟩⟩
  intro x y
  change G.Adj (p (r x)) (p (r y)) ↔ _
  rw [adj]
  refine Iff.trans ?_ (or_congr (step y.val x.val) (step x.val y.val))
  constructor
  · rintro (a | b | c | d)
    · exact Or.inr (Or.inl a)
    · exact Or.inl (Or.inl b)
    · exact Or.inr (Or.inr c)
    · exact Or.inl (Or.inr d)
  · rintro ((b|d)|(a|c))
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (Or.inr d))
    · exact Or.inl a
    · exact Or.inr (Or.inr (Or.inl c))
end GS
end Mod_Branch

section Mod_Post
namespace GS
theorem postLex {d : ℕ} {A B : List (Fin d)} (len : A.length = B.length)
    (lt : A < B) (U V : List ℕ) :
    A.map Fin.val ++ U < B.map Fin.val ++ V := by
  have lex := (List.lt_iff_lex_lt _ _).mp lt
  clear lt
  apply (List.lt_iff_lex_lt _ _).mpr
  induction lex with
  | nil => simp at len
  | rel ab =>
    simp only [List.map_cons,List.cons_append]
    exact List.Lex.rel ab
  | cons _ ih =>
    simp only [List.map_cons,List.cons_append]
    exact List.Lex.cons (ih (by simpa using len))
theorem postorder (d h : ℕ) :
    ∃ n, ∃ t : Addr d h → ℕ, (∀ x, t x < n) ∧
    (∀ x y, (∃ i, x.val = i :: y.val) → t x < t y) ∧
    (∀ x y, x.val.length = y.val.length → x.val.reverse < y.val.reverse → t x < t y) ∧
    (∀ x y u v : Addr d h, (∃ i, x.val = i :: u.val) → (∃ j, y.val = j :: v.val) →
      u.val.length = v.val.length → t x < t y → t y < t u → u = v) ∧
    (∀ x y u, (∃ i, x.val = i :: u.val) → y.val.length = u.val.length → t y < t u → t y < t x) ∧
    (∀ x y u v : Addr d h, (∃ i, x.val = i :: u.val) → (∃ j, u.val = j :: v.val) →
      y.val.length = v.val.length → t y < t v → t y < t x) ∧
    (∀ x y, t x = t y → x = y) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  let code := fun x : Addr d h => x.val.reverse.map Fin.val ++ [d]
  let earlier := fun x => Finset.univ.filter (fun y => code y < code x)
  let t := fun x => (earlier x).card
  have mem (x y : Addr d h) : x ∈ earlier y ↔ code x < code y := by simp [earlier]
  have lt (x y : Addr d h) (hxy : code x < code y) : t x < t y := by
    apply Finset.card_lt_card
    exact ⟨fun z hz => (mem _ _).mpr (((mem _ _).mp hz).trans hxy),
      fun sub => (lt_irrefl (code x)) ((mem x x).mp (sub ((mem _ _).mpr hxy)))⟩
  have early (x y : Addr d h) (len : x.val.length = y.val.length) (xy : t x < t y)
      (V : List ℕ) : code x < y.val.reverse.map Fin.val ++ V := by
    have eqLen : x.val.reverse.length = y.val.reverse.length := by simpa using len
    rcases lt_trichotomy x.val.reverse y.val.reverse with cmp|cmp|cmp
    · exact postLex eqLen cmp _ _
    · have eq : x = y := Subtype.ext (List.reverse_injective cmp)
      subst y
      exact False.elim (xy.ne rfl)
    · exact False.elim (xy.not_gt (lt y x (postLex eqLen.symm cmp _ _)))
  refine ⟨Fintype.card (Addr d h) + 1,t,fun x =>
    Nat.lt_succ_of_le (Finset.card_le_univ (earlier x)),?_,?_,?_,?_,?_,?_⟩
  · rintro x y ⟨i,hi⟩
    apply lt
    simp only [code,hi,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append]
    exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (List.Lex.rel i.isLt) _)
  · intro x y len cmp
    exact lt x y (postLex (by simpa using len) cmp _ _)
  · rintro x y u v ⟨i,hi⟩ ⟨j,hj⟩ len xy yu
    have eqLen : u.val.reverse.length = v.val.reverse.length := by simpa using len
    rcases lt_trichotomy u.val.reverse v.val.reverse with uv|uv|uv
    · exfalso
      apply yu.not_gt
      apply lt
      simp only [code,hj,List.reverse_cons,List.map_append,List.append_assoc]
      exact postLex eqLen uv _ _
    · exact Subtype.ext (List.reverse_injective uv)
    · exfalso
      apply xy.not_gt
      apply lt
      simp only [code,hi,hj,List.reverse_cons,List.map_append,List.append_assoc]
      exact postLex eqLen.symm uv _ _
  · rintro x y u ⟨i,hi⟩ len yu
    apply lt
    simp only [code,hi,List.reverse_cons,List.map_append,List.append_assoc]
    exact early y u len yu _
  · rintro x y u v ⟨i,hi⟩ ⟨j,hj⟩ len yv
    apply lt
    simp only [code,hi,hj,List.reverse_cons,List.map_append,List.append_assoc]
    exact early y v len yv _
  · intro x y e
    rcases lt_trichotomy (code x) (code y) with cmp|cmp|cmp
    · exact False.elim ((lt _ _ cmp).ne e)
    · apply Subtype.ext
      apply List.reverse_injective
      exact (List.map_injective_iff.mpr Fin.val_injective) (List.append_cancel_right cmp)
    · exact False.elim ((lt _ _ cmp).ne e.symm)
end GS
end Mod_Post

section Mod_Uniform
namespace GS.Profiles
open SimpleGraph Thinning
variable {W : Type} {T : SimpleGraph W} {a : ℕ} {f : Frame T a}
    {e : Bool} {l m n : ℕ}
def Uniform (z : Layers f e l m n) (cov test : Bool) : Prop :=
  (∀ i j, i < j → j < n → z.hit i j = cov) ∧
  ∀ i j k r, i < j → j < k → k < r → r < n → ∀ x ∈ z.A r, (Test f e z.g i j k r x ↔ test = true)
theorem restrict {N : ℕ} (z : Layers f e l m N) (q : ℕ → ℕ) (ord : StrictMono q)
    (sub : ∀ i, i < n → q i < N) :
    ∃ w : Layers f e l m n, w.A = z.A ∘ q ∧ w.g = (fun i j => z.g (q i) (q j)) ∧
      w.hit = (fun i j => z.hit (q i) (q j)) :=
  ⟨⟨z.A ∘ q,fun i j => z.g (q i) (q j),fun i j => z.R (q i) (q j),fun i j => z.hit (q i) (q j),
    fun i h => z.exists_pt _ (sub i h),
    fun _ j ij jn => z.apart _ _ (ord ij) (sub j jn),
    fun _ j ij jn => z.enough _ _ (ord ij) (sub j jn),
    fun _ j ij jn => z.sub _ _ (ord ij) (sub j jn),
    fun _ _ k ij jk kn => z.avoid _ _ _ (ord ij) (ord jk) (sub k kn),
    fun _ j ij jn => z.covered _ _ (ord ij) (sub j jn),
    fun _ j ij jn => z.uncovered _ _ (ord ij) (sub j jn),
    fun _ _ _ r ij jk kr rn => z.stable _ _ _ _ (ord ij) (ord jk) (ord kr) (sub r rn)⟩,
    rfl,rfl,rfl⟩
theorem enumerate (S : Finset ℕ) (hn : n ≤ S.card) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ i, i < n → q i ∈ S := by
  let f := S.orderEmbOfFin (rfl : S.card = S.card)
  let q := fun i => if h : i < S.card then f ⟨i,h⟩ else S.sup id + i + 1
  have mem (i : ℕ) (h : i < S.card) : q i ∈ S := by
    simp [q,h,f]
  refine ⟨q,strictMono_nat_of_lt_succ ?_,fun i hi => mem i (hi.trans_le hn)⟩
  intro i
  by_cases h : i+1 < S.card
  · have hi : i < S.card := by omega
    simp only [q,dif_pos h,dif_pos hi]
    exact f.strictMono (by simp)
  by_cases hi : i < S.card
  · have b : q i ≤ S.sup id := Finset.le_sup (f := id) (mem i hi)
    rw [show q (i+1) = S.sup id + (i+1) + 1 from dif_neg h]
    omega
  simp [q,h,hi]
theorem homogeneous (n : ℕ) : ∃ N, ∀ {f : Frame T a} {e l m},
    Layers f e l m N → ∃ w : Layers f e l m n, ∃ c t, Uniform w c t := by
  classical
  obtain ⟨N,hN⟩ := allLengths (C := Bool) 4 n
  refine ⟨N,?_⟩
  intro f e l m z
  let color : List ℕ → Bool
    | [i,j] => z.hit i j
    | [i,j,k,r] => decide (∀ x ∈ z.A r, Test f e z.g i j k r x)
    | _ => false
  obtain ⟨S,sub,num,h⟩ := hN (Finset.range N) (by simp) color
  obtain ⟨q,ord,mem⟩ := enumerate S num
  have small (i) (hi : i < n) := Finset.mem_range.mp (sub (mem i hi))
  obtain ⟨w,ha,hg,hh⟩ := restrict z q ord small
  obtain ⟨c,hc⟩ := h 2 (by decide)
  obtain ⟨t,ht⟩ := h 4 (by decide)
  refine ⟨w,c,t,?_,?_⟩
  · intro i j ij jn
    rw [hh]
    exact hc [q i,q j] rfl ⟨by simp [ord ij],by simp [mem i (ij.trans jn),mem j jn]⟩
  · intro i j k r ij jk kr rn x hx
    have h4 := ht [q i,q j,q k,q r] rfl ⟨by
      simp [ord ij,ord jk,ord kr,ord (ij.trans jk),ord (jk.trans kr),ord (ij.trans (jk.trans kr))],
      by simp [mem i (by omega),mem j (by omega),mem k (by omega),mem r rn]⟩
    rw [ha] at hx
    rw [← h4,hg]
    simp only [color, decide_eq_true_eq]
    exact ⟨fun a y hy => (z.stable _ _ _ _ (ord ij) (ord jk) (ord kr) (small r rn) x hx y hy).mp a,
      fun a => a x hx⟩
def NoLayers (T : SimpleGraph W) (a : ℕ) (cov : Bool) : Prop :=
  ∀ l, ∃ m n, ∀ (f : Frame T a) e (w : Layers f e l m n) t, ¬ Uniform w cov t
theorem profile (short : ∃ l h, Short T a l h) (no : ∀ c, NoLayers T a c) :
    ProfileBound T a := by
  intro β
  by_contra fail
  obtain ⟨l,h,sh⟩ := short
  obtain ⟨P,p,e,b,inc,large,ctrl,lim⟩ := maximal (bound_family fail) sh
  obtain ⟨m₁,n₁,h₁⟩ := no true l
  obtain ⟨m₂,n₂,h₂⟩ := no false l
  obtain ⟨N,hN⟩ := homogeneous (T := T) (a := a) (max n₁ n₂)
  obtain ⟨f,Y,Z,z,_,_,_⟩ := build inc large lim ctrl (max m₁ m₂) N 0
  obtain ⟨w,c,t,hu⟩ := hN z
  have down {m n} (hm : m ≤ max m₁ m₂) (hn : n ≤ max n₁ n₂) :
      ∃ v : Layers f e l m n, Uniform v c t := by
    refine ⟨⟨w.A,w.g,w.R,w.hit,fun i hi => w.exists_pt i (hi.trans_le hn),
      fun i j ij jn => w.apart i j ij (jn.trans_le hn),
      fun i j ij jn x hx => hm.trans (w.enough i j ij (jn.trans_le hn) x hx),
      fun i j ij jn => w.sub i j ij (jn.trans_le hn),
      fun i j k ij jk kn => w.avoid i j k ij jk (kn.trans_le hn),
      fun i j ij jn => w.covered i j ij (jn.trans_le hn),
      fun i j ij jn => w.uncovered i j ij (jn.trans_le hn),
      fun i j k r ij jk kr rn => w.stable i j k r ij jk kr (rn.trans_le hn)⟩,
      fun i j ij jn => hu.1 i j ij (jn.trans_le hn),
      fun i j k r ij jk kr rn => hu.2 i j k r ij jk kr (rn.trans_le hn)⟩
  cases c
  · obtain ⟨v,hv⟩ := down (le_max_right _ _) (le_max_right _ _)
    exact h₂ f e v t hv
  · obtain ⟨v,hv⟩ := down (le_max_left _ _) (le_max_left _ _)
    exact h₁ f e v t hv
end GS.Profiles
end Mod_Uniform

section Mod_Place
namespace GS
theorem place {W : Type} {T : SimpleGraph W} (a l d h : ℕ) :
    ∃ n, ∀ (f : Frame T a) e (w : Profiles.Layers f e l 0 n) c, Profiles.Uniform w true c →
    ∃ (t : Addr d h → ℕ) (p : Addr d h → f.g.V), (∀ x, t x < n) ∧
    (∀ x y, (∃ i, x.val = i :: y.val) → t x < t y) ∧
    (∀ x y, x.val.length = y.val.length → x.val.reverse < y.val.reverse → t x < t y) ∧
    (∀ x y u v : Addr d h, (∃ i, x.val = i :: u.val) → (∃ j, y.val = j :: v.val) →
      u.val.length = v.val.length → t x < t y → t y < t u → u = v) ∧
    (∀ x y u, (∃ i, x.val = i :: u.val) → y.val.length = u.val.length → t y < t u → t y < t x) ∧
    (∀ x y u v : Addr d h, (∃ i, x.val = i :: u.val) → (∃ j, u.val = j :: v.val) →
      y.val.length = v.val.length → t y < t v → t y < t x) ∧
    (∀ x y, t x = t y → x = y) ∧
    (∀ x, p x ∈ w.A (t x)) ∧
    (∀ x y, (∃ i, x.val = i :: y.val) → p x = w.g (t x) (t y) (p y)) ∧
    TreeHomogeneous f p := by
  classical
  obtain ⟨M,thin⟩ := Thinning.pairs (Prop × Prop × Prop × Prop × Prop) d h
  obtain ⟨n,t,bounded,child,lex,interval,early1,early2,inj⟩ := postorder M h
  refine ⟨n,?_⟩
  intro f e w c hc
  let root : Addr M h := ⟨[],by simp⟩
  obtain ⟨z,hz⟩ := w.exists_pt _ (bounded root)
  let assign : (L : List (Fin M)) → L.length ≤ h → f.g.V :=
    List.rec (motive := fun L : List (Fin M) => L.length ≤ h → f.g.V)
      (fun _ => z) (fun i L p hL =>
        w.g (t ⟨i::L,hL⟩) (t ⟨L,by simp at hL;omega⟩) (p (by simp at hL;omega)))
  let p : Addr M h → f.g.V := fun x => assign x.val x.property
  have cons : ∀ x y : Addr M h, (∃ i, x.val = i :: y.val) → p x = w.g (t x) (t y) (p y) := by
    rintro ⟨L,hL⟩ ⟨K,hK⟩ ⟨i,hi⟩
    change L = i::K at hi
    subst L
    rfl
  have mem (x : Addr M h) : p x ∈ w.A (t x) := by
    rcases x with ⟨L,hL⟩
    induction L with
    | nil => exact hz
    | cons i L ih =>
      let x : Addr M h := ⟨i::L,hL⟩
      let y : Addr M h := ⟨L,by simp at hL;omega⟩
      have xy := child x y ⟨i,rfl⟩
      change p x ∈ w.A (t x)
      rw [cons x y ⟨i,rfl⟩]
      exact w.sub _ _ xy (bounded y) (w.covered _ _ xy (bounded y)
        (hc.1 _ _ xy (bounded y)) (p y) (ih y.property)).1
  obtain ⟨q,depth,ord,reg⟩ := thin M le_rfl (fun x y => tag f (p x) (p y))
  have pull (x y : Addr d h) (xy : ∃ i, x.val = i :: y.val) :
      ∃ i, (q x).val = i :: (q y).val := by
    have adj : (Full M h).Adj (q x) (q y) := q.map_rel_iff.mpr (Or.inl xy)
    rcases adj with ok | ⟨j,bad⟩
    · exact ok
    obtain ⟨i,hi⟩ := xy
    have len := congrArg List.length bad
    rw [List.length_cons,depth,depth,hi,List.length_cons] at len
    omega
  have same (x y : Addr d h) (eq : x.val.length = y.val.length) :
      (q x).val.length = (q y).val.length := by rw [depth,depth,eq]
  exact ⟨fun x => t (q x), fun x => p (q x),
    fun x => bounded (q x),
    fun x y xy => child _ _ (pull x y xy),
    fun x y len xy => lex _ _ (same x y len) (ord x y xy),
    fun x y u v xu yv len xy yu => q.injective
      (interval _ _ _ _ (pull x u xu) (pull y v yv) (same u v len) xy yu),
    fun x y u xu len yu => early1 _ _ _ (pull x u xu) (same y u len) yu,
    fun x y u v xu uv len yv => early2 _ _ _ _ (pull x u xu) (pull u v uv) (same y v len) yv,
    fun _ _ eq => q.injective (inj _ _ eq),
    fun x => mem (q x),
    fun x y xy => cons _ _ (pull x y xy),
    reg⟩
end GS
end Mod_Place

section Mod_Uncovered
namespace GS
open SimpleGraph Profiles
namespace Uncovered
variable {W : Type} {T : SimpleGraph W} {a l m d h : ℕ} {f : Frame T a}
    {e : Bool} {p : Addr d h → f.g.V}
abbrev Child {b : ℕ} (x y : Addr b h) := ∃ i, y.val = i :: x.val
theorem chooseTree (z : Layers f e l m (h+1)) :
    ∃ p : Addr m h → f.g.V, (∀ x, p x ∈ z.A (h-x.val.length)) ∧
      (∀ x y, Child x y → f.dir e (p y) (p x)) ∧
      ∀ x y u, Child x y → Child x u → p y = p u → y = u := by
  classical
  have one (k : ℕ) (x : f.g.V) : ∃ c : Fin m → f.g.V, k < h → x ∈ z.A (h-k) →
      Function.Injective c ∧ ∀ i, c i ∈ z.A (h-(k+1)) ∧ f.dir e (c i) x := by
    by_cases he : k < h ∧ x ∈ z.A (h-k)
    · let B := {y | y ∈ z.A (h-(k+1)) ∧ f.dir e y x}
      let := Fintype.ofFinite B
      have b : m ≤ Fintype.card B := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        exact z.enough (h-(k+1)) (h-k) (by omega) (by omega) x he.2
      let g := (Fin.castLEEmb b).trans (Fintype.equivFin B).symm.toEmbedding
      exact ⟨fun i => (g i).val,fun _ _ =>
        ⟨Subtype.val_injective.comp g.injective,fun i => (g i).property⟩⟩
    · exact ⟨fun _ => x,fun hk hx => (he ⟨hk,hx⟩).elim⟩
  choose c hc using one
  obtain ⟨r,hr⟩ := z.exists_pt h (Nat.lt_succ_self _)
  let p := HeightProof.loc c r
  have mem (u : List (Fin m)) (hu : u.length ≤ h) : p u ∈ z.A (h-u.length) := by
    induction u with
    | nil => exact hr
    | cons i u ih =>
      have lt : u.length < h := hu
      exact ((hc _ _ lt (ih lt.le)).2 i).1
  refine ⟨fun x => p x.val,fun x => mem _ x.property,?_,?_⟩
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ ⟨i,hi⟩
    change y = i :: x at hi
    subst y
    exact ((hc _ _ hy (mem _ hx)).2 i).2
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ ⟨u,hu⟩ ⟨i,hi⟩ ⟨j,hj⟩ pe
    change y = i :: x at hi
    change u = j :: x at hj
    subst y u
    exact Subtype.ext (congrArg (· :: x) ((hc _ _ hy (mem _ hx)).1 pe))
theorem mapsChild (q : Full d h ↪g Full m h)
    (level : ∀ x, (q x).val.length = x.val.length)
    {x y : Addr d h} (ch : Child x y) : Child (q x) (q y) := by
  have adj : (Full m h).Adj (q x) (q y) := q.map_rel_iff.mpr (Or.inr ch)
  refine adj.resolve_left ?_
  rintro ⟨i,eq⟩
  obtain ⟨j,hj⟩ := ch
  have dep := congrArg List.length eq
  rw [List.length_cons,level,level,hj,List.length_cons] at dep
  omega
abbrev Same (p : Addr d h → f.g.V) (k : ℕ) := ∀ x y : Addr d h,
  x.val.length = k → y.val.length = k → p x = p y → x = y
open Canonical
theorem uniqueParent (z : Layers f e l m (h+1)) {t} (hu : Uniform z false t)
    (big : l+1 < d)
    (mem : ∀ x, p x ∈ z.A (h-x.val.length))
    (reg : TreeHomogeneous f p) {x y : Addr d h}
    (dep : x.val.length+1 = y.val.length) (same : Same p x.val.length)
    (arr : f.dir e (p y) (p x)) : Child x y := by
  obtain ⟨s,U,V,hx,hy,r⟩ := Canonical.split x.val.reverse y.val.reverse
  have lx : x.val.length = s.length + U.length := by
    rw [← List.length_reverse,hx,List.length_append]
  have ly : y.val.length = s.length + V.length := by
    rw [← List.length_reverse,hy,List.length_append]
  rcases r with rfl|rfl|⟨i,j,L,M,rfl,rfl,ne⟩
  · rw [List.append_nil] at hx
    have : V.length = 1 := by rw [List.length_nil] at lx; omega
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp this
    exact ⟨i,List.reverse_inj.mp (by rw [List.reverse_cons,hx,hy])⟩
  · rw [List.length_nil] at ly
    omega
  rw [List.length_cons] at lx ly
  obtain ⟨t,ht⟩ := cloneBoth reg hx hy ne
  let A := fun i => ray h s i (L.length+1)
  let B := ray h s t (M.length+1)
  have dl : s.length + (L.length+1) ≤ h := lx ▸ x.property
  have dm : s.length + (M.length+1) ≤ h := ly ▸ y.property
  have ha (i : Fin d) : (A i).val.length = x.val.length := (level _ dl).trans lx.symm
  have hb : B.val.length = y.val.length := (level _ dm).trans ly.symm
  have inj : Function.Injective (p ∘ A) := by
    intro i j eq
    exact separate dl (same _ _ (ha i) (ha j) eq)
  let I := h - y.val.length
  let J := h - x.val.length
  have ij : I < J := by have := y.property; unfold I J; omega
  have jn : J < h+1 := by unfold J; omega
  have eB : p B ∈ z.A I := by rw [show I = h - B.val.length by rw [hb]]; exact mem _
  have ub := z.uncovered I J ij jn (hu.1 I J ij jn) _ eB
  let S := (Set.univ : Set (Fin d)) \ {t}
  have inc : (p ∘ A) '' S ⊆ {y | y ∈ z.A J ∧ f.dir e (p B) y} := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨?_,?_⟩
    · simpa only [ha,J,Function.comp_apply] using mem (A u)
    · have hp := ht u hu.2
      cases e
      · exact (tests hp.1).2.2.2.2.mp arr
      · exact (tests hp.2).2.2.2.2.mp arr
  have bound := (Set.ncard_le_ncard inc).trans ub
  rw [Set.ncard_image_of_injective _ inj] at bound
  have cs := Set.ncard_insert_le t S
  rw [show insert t S = Set.univ from Set.insert_sdiff_singleton.trans
    (Set.insert_eq_of_mem (Set.mem_univ t)),Set.ncard_univ,Nat.card_fin] at cs
  omega
theorem sameLevel (z : Layers f e l m (h+1)) {t} (hu : Uniform z false t)
    (big : l+1 < d) (mem : ∀ x, p x ∈ z.A (h-x.val.length)) (reg : TreeHomogeneous f p)
    (step : ∀ x y, Child x y → f.dir e (p y) (p x))
    (sib : ∀ x y u, Child x y → Child x u → p y = p u → y = u) (k : ℕ) : Same p k := by
  induction k with
  | zero =>
    intro x y hx hy _
    exact Subtype.ext ((List.length_eq_zero_iff.mp hx).trans (List.length_eq_zero_iff.mp hy).symm)
  | succ k ih =>
    rintro ⟨_|⟨i,x⟩,hx⟩ ⟨_|⟨j,y⟩,hy⟩ dx dy eq <;>
      simp only [List.length_nil,List.length_cons,Nat.zero_ne_add_one,Nat.succ.injEq] at dx dy
    let a : Addr d h := ⟨x,(Nat.le_succ _).trans hx⟩
    let u : Addr d h := ⟨i::x,hx⟩
    let v : Addr d h := ⟨j::y,hy⟩
    have e1 : f.dir e (p u) (p a) := step _ _ ⟨i,rfl⟩
    change p u = p v at eq
    rw [eq] at e1
    have dep : a.val.length+1 = v.val.length := by simp [a,v,dx,dy]
    have sa : Same p a.val.length := by simpa [a,dx] using ih
    have e2 := uniqueParent z hu big mem reg dep sa e1
    exact sib a u v ⟨i,rfl⟩ e2 eq
end Uncovered
open Uncovered
theorem uncovered {W : Type} [Finite W] {T : SimpleGraph W}
    (ht : T.IsTree) (a : ℕ) : Profiles.NoLayers T a false := by
  intro l
  let := Fintype.ofFinite W
  let h := Fintype.card W
  let d := h + l + a + 3
  have sub : T ⊴ Full d h :=
    universal ht ((Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb (by unfold d h; omega)))
  obtain ⟨m,hm⟩ := Thinning.pairs (Prop × Prop × Prop × Prop × Prop) d h
  refine ⟨m,h+1,?_⟩
  intro f e z t hu
  obtain ⟨r,mem,step,sib⟩ := chooseTree z
  obtain ⟨q,level,_,reg⟩ := hm m le_rfl (fun x y => tag f (r x) (r y))
  let p := r ∘ q
  have mp (x : Addr d h) : p x ∈ z.A (h - x.val.length) := by
    simpa only [level,p,Function.comp_apply] using mem (q x)
  have sp (x y) (ch : Child x y) : f.dir e (p y) (p x) := step _ _ (mapsChild q level ch)
  have si (x y u) (cy : Child x y) (cu : Child x u) (eq : p y = p u) : y = u :=
    q.injective (sib _ _ _ (mapsChild q level cy) (mapsChild q level cu) eq)
  have big : l+1 < d := by unfold d; omega
  have same := sameLevel z hu big mp reg sp si
  obtain ⟨inj,cl⟩ := classify f (!e) p (by unfold d; omega) (by unfold d; omega)
    (fun _ _ ch => (f.dir_symm _ _ _).mpr (sp _ _ ch))
    (fun x y dep => same _ x y dep rfl) reg
  have par (x y : Addr d h) (dep : x.val.length+1 = y.val.length)
      (arr : f.dir (!e) (p x) (p y)) : Child x y :=
    uniqueParent z hu big mp reg dep (same _) ((f.dir_symm _ _ _).mp arr)
  have adj (x y) (ch : Child x y) : f.g.G.Adj (p y) (p x) :=
    f.arrowSub ((f.adj_iff_dir e _ _).mpr (Or.inl (sp _ _ ch)))
  apply f.free
  apply sub.trans
  refine ⟨⟨⟨p,inj⟩,?_⟩⟩
  intro x y
  constructor
  · intro r
    rcases cl x y r with ⟨dep,u⟩|⟨dep,u⟩
    · exact Or.inr (par _ _ dep u)
    · exact Or.inl (par _ _ dep u)
  · rintro (r|r)
    · exact adj _ _ r
    · exact (adj _ _ r).symm
end GS
end Mod_Uncovered

section Mod_Covered
namespace GS
open SimpleGraph Profiles
namespace Post
variable {b h : ℕ}
theorem parent (x : Addr b h) (hx : 0 < x.val.length) :
    ∃ (u : Addr b h) (i : Fin b), x.val = i :: u.val := by
  rcases x with ⟨_ | ⟨i,s⟩,hs⟩
  · simp at hx
  · exact ⟨⟨s,Nat.le_of_succ_le hs⟩,i,rfl⟩
theorem sibling {x y u : Addr b h} {i j : Fin b}
    (a : x.val = i :: u.val) (c : y.val = j :: u.val) (lt : i < j) :
    x.val.reverse < y.val.reverse := by
  rw [a,c,List.reverse_cons,List.reverse_cons]
  generalize u.val.reverse = v
  induction v with
  | nil => exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.rel lt)
  | cons z v ih => simpa using ih
def extra (c : Bool) (x y : Addr b h) : Prop :=
  c = true ∧ ∃ (i j k : Fin b) (s : List (Fin b)),
    i < j ∧ x.val = i :: s ∧ y.val = k :: j :: s
end Post
theorem covered [Finite W] {T : SimpleGraph W} (ht : T.IsTree) (a : ℕ) :
    NoLayers T a true := by
  classical
  let := Fintype.ofFinite W
  intro l
  let h := Fintype.card W
  let b := h+a+3
  obtain ⟨n,hn⟩ := place (T := T) a l b (h+1)
  refine ⟨0,n,?_⟩
  intro f e w c uni
  obtain ⟨t,p,bound,lt,lex,interval,earlier,earlier2,it,mem,eq,hom⟩ := hn f e w c uni
  have pick (x y) (ch : ∃ i, x.val = i :: y.val) :
      p x ∈ w.R (t x) (t y) ∧ f.dir e (p x) (p y) := by
    rw [eq x y ch]
    exact w.covered _ _ (lt x y ch) (bound y) (uni.1 _ _ (lt x y ch) (bound y)) _ (mem y)
  have hide (x y z) (ch : ∃ i, x.val = i :: y.val) (gt : t y < t z) :
      ¬ f.H.Adj (p x) (p z) :=
    w.avoid _ _ _ (lt x y ch) gt (bound z) _ (pick x y ch).1 _ (mem z)
  have inj : Function.Injective p := by
    intro x y hxy
    rcases lt_trichotomy (t x) (t y) with d|d|d
    · exact (Set.disjoint_left.mp (w.apart _ _ d (bound y)) (mem x) (hxy.symm ▸ mem y)).elim
    · exact it x y d
    · exact (Set.disjoint_left.mp (w.apart _ _ d (bound x)) (mem y) (hxy ▸ mem x)).elim
  have step (x y) (ch : ∃ i, y.val = i :: x.val) : f.dir (!e) (p x) (p y) :=
    (f.dir_symm e _ _).mpr (pick y x ch).2
  obtain ⟨_,cl⟩ := classify f (!e) p (by dsimp [b]; omega) (by dsimp [b]; omega)
    step (fun _ _ _ h => inj h) hom
  have check (x y v u : Addr b (h+1)) (cx : ∃ i, x.val = i :: u.val) (cy : ∃ i, y.val = i :: v.val)
      (cv : ∃ i, v.val = i :: u.val) (xv : t x < t v) :
      f.dir e (p y) (p x) ↔ c = true := by
    have len : x.val.length = v.val.length := by
      obtain ⟨i,hi⟩ := cx
      obtain ⟨j,hj⟩ := cv
      rw [hi,hj,List.length_cons,List.length_cons]
    have cmp := uni.2 _ _ _ _ (earlier y x v cy len xv) (lt y v cy)
      (lt v u cv) (bound u) _ (mem u)
    unfold Test at cmp
    rwa [← eq v u cv,← eq y v cy,← eq x u cx] at cmp
  have forward (x y : Addr b (h+1)) (dep : x.val.length + 1 = y.val.length)
      (edge : f.dir (!e) (p x) (p y)) :
      (∃ i, y.val = i :: x.val) ∨ Post.extra c x y := by
    obtain ⟨v,k,yk⟩ := Post.parent y (by omega)
    rw [yk,List.length_cons,Nat.succ.injEq] at dep
    have cy : ∃ i, y.val = i :: v.val := ⟨k,yk⟩
    have adj := (f.adj_iff_dir (!e) _ _).mpr (Or.inl edge)
    rcases lt_trichotomy (t x) (t v) with xv|xv|xv
    · have pos : 0 < x.val.length := by
        by_contra! zero
        have ex := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero zero)
        have ev := List.length_eq_zero_iff.mp (show v.val.length = 0 by omega)
        have : x = v := Subtype.ext (ex.trans ev.symm)
        exact xv.ne (congrArg t this)
      obtain ⟨u,i,xi⟩ := Post.parent x pos
      obtain ⟨z,j,vj⟩ := Post.parent v (by omega)
      have cx : ∃ i, x.val = i :: u.val := ⟨i,xi⟩
      have cv : ∃ j, v.val = j :: z.val := ⟨j,vj⟩
      have len : u.val.length = z.val.length := by
        simpa [xi,vj] using dep
      have eqp : u = z := by
        rcases lt_trichotomy (t v) (t u) with vu|vu|vu
        · exact interval _ _ _ _ cx cv len xv vu
        · have : v = u := it _ _ vu
          rw [← this,vj,List.length_cons] at len
          omega
        · exact (hide x u y cx (earlier2 y u v z cy cv len (vu.trans (lt v z cv))) adj).elim
      subst z
      have ij : i < j := by
        rcases lt_trichotomy i j with h|h|h
        · exact h
        · subst i
          exact (xv.ne (congrArg t (Subtype.ext (xi.trans vj.symm)))).elim
        · exact (xv.not_ge (lex v x dep.symm (Post.sibling vj xi h)).le).elim
      exact Or.inr ⟨(check x y v u cx cy cv xv).mp ((f.dir_symm e _ _).mp edge),
        i,j,k,u.val,ij,xi,by rw [yk,vj]⟩
    · exact Or.inl (by rw [it x v xv]; exact cy)
    · exact (hide _ _ _ cy xv adj.symm).elim
  have back (x y : Addr b (h+1)) (edge : (∃ i, y.val = i :: x.val) ∨ Post.extra c x y) :
      f.g.G.Adj (p x) (p y) := by
    apply f.arrowSub
    apply (f.adj_iff_dir e _ _).mpr
    apply Or.inr
    rcases edge with ch | ⟨hc,i,j,k,s,ij,xi,yk⟩
    · exact (pick y x ch).2
    have sv : (j::s).length ≤ h+1 := by
      have hy := y.property
      rw [yk] at hy
      exact Nat.le_of_succ_le hy
    let u : Addr b (h+1) := ⟨s,Nat.le_of_succ_le sv⟩
    let v : Addr b (h+1) := ⟨j::s,sv⟩
    have xv := lex x v (by simp [v,xi]) (Post.sibling (u := u) xi rfl ij)
    exact (check x y v u ⟨i,xi⟩ ⟨k,yk⟩ ⟨j,rfl⟩ xv).mpr hc
  apply f.free
  apply (universal ht (Fintype.equivFin W).toEmbedding).trans
  apply branch (show h < b by dsimp [b]; omega) p inj c
  intro x y
  constructor
  · intro adj
    rcases cl x y adj with ⟨d,r⟩|⟨d,r⟩
    · exact (forward x y d r).imp_right fun e => Or.inr (Or.inl e)
    · exact Or.inr ((forward y x d r).imp_right Or.inr)
  · rintro (ch|ch|ex|ex)
    · exact back x y (Or.inl ch)
    · exact (back y x (Or.inl ch)).symm
    · exact back x y (Or.inr ex)
    · exact (back y x (Or.inr ex)).symm
theorem profiles [Finite W] {T : SimpleGraph W} (ht : T.IsTree) (a : ℕ) : ProfileBound T a :=
  profile (short ht a) (fun c => by cases c; exact uncovered ht a; exact covered ht a)
end GS
end Mod_Covered

end GSProofLocal

theorem OMA.solution : OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R3.H1 := by
  classical
  constructor
  · intro W _ T ht k hk V hfin G hfree hcl hncol
    let _ := Fintype.ofFinite W
    let gs : ℕ → GSProofLocal.GS.Graph := fun n => ⟨V n, hfin n, G n⟩
    have hsub := GSProofLocal.GS.universal ht (Fintype.equivFin W).toEmbedding
    have hord : GSProofLocal.GS.Ordinary18 T k := by
      apply GSProofLocal.GS.ordinaryRealized
      intro g free clique play
      obtain ⟨t, s⟩ := GSProofLocal.GS.Batch.ordPlay g play
        (GSProofLocal.GS.Batch.partition (GSProofLocal.GS.Batch.o18Reject hsub g free clique))
      obtain ⟨a, ha⟩ := GSProofLocal.GS.Batch.ordLimit g free clique t s
      exact ⟨_, _, a, hsub, ha⟩
    have hchi : ∀ n, n < GSProofLocal.GS.χ (gs n).G Set.univ := fun n =>
      lt_of_not_ge fun h => hncol n ((GSProofLocal.GS.chi_univ (G n) n).mp h)
    obtain ⟨β, hβ⟩ := hord gs hfree hcl hchi
    refine ⟨β, fun m => ?_⟩
    obtain ⟨n, S, hm, hsp⟩ := hβ m
    refine ⟨n, S, ?_, ?_⟩
    · intro hcol
      have hle : GSProofLocal.GS.χ (G n) S ≤ m :=
        (GSProofLocal.GS.chi_le (G n) S m).mpr ((GSProofLocal.GS.paint_iff (G n) S m).mpr hcol)
      exact hm.not_ge hle
    · intro C t hCS
      let U : Set S := {x : S | x.1 ∈ C}
      have hsub_sp := hsp U t
      have hcol : (((G n).induce S).induce {x : S | x ∉ U ∧
          1 ≤ (U ∩ ((G n).induce S).neighborSet x).ncard ∧
          (U ∩ ((G n).induce S).neighborSet x).ncard ≤ t}).Colorable (β t) :=
        (GSProofLocal.GS.paint_iff ((G n).induce S) _ (β t)).mp
          ((GSProofLocal.GS.chi_le ((G n).induce S) _ (β t)).mp hsub_sp)
      obtain ⟨col⟩ := hcol
      refine ⟨⟨fun x => col ⟨⟨x.1, x.2.1⟩, ?_⟩, ?_⟩⟩
      · have heq : Subtype.val '' (U ∩ ((G n).induce S).neighborSet ⟨x.1, x.2.1⟩) =
            C ∩ (G n).neighborSet x.1 := by
          ext y
          constructor
          · rintro ⟨z, ⟨hzU, hza⟩, rfl⟩; exact ⟨hzU, hza⟩
          · rintro ⟨hyC, hya⟩; exact ⟨⟨y, hCS hyC⟩, ⟨hyC, hya⟩, rfl⟩
        have hcard : (U ∩ ((G n).induce S).neighborSet ⟨x.1, x.2.1⟩).ncard =
            (C ∩ (G n).neighborSet x.1).ncard := by
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective, heq]
        exact ⟨x.2.2.1, by rw [hcard]; exact x.2.2.2.1, by rw [hcard]; exact x.2.2.2.2⟩
      · intro a b hab
        exact col.valid hab
  · intro W _ T ht r b
    let _ := Fintype.ofFinite W
    have hsub := GSProofLocal.GS.universal ht (Fintype.equivFin W).toEmbedding
    have harr : ∀ k : ℕ, 0 < k → GSProofLocal.GS.Arrow18 T k := fun k _ => by
      apply GSProofLocal.GS.arrowRealized
      intro e f X _ play
      obtain ⟨t, s⟩ := GSProofLocal.GS.Batch.arrPlay e f X play
        (GSProofLocal.GS.Batch.partition (GSProofLocal.GS.Batch.a18Reject hsub e f))
      obtain ⟨a, ha⟩ := GSProofLocal.GS.Batch.arrLimit e f t s
      exact ⟨_, _, a, hsub, ha⟩
    have ht17 : GSProofLocal.GS.Ordered17 T :=
      GSProofLocal.GS.ordered17 harr (fun k _ => GSProofLocal.GS.profiles ht k)
    have hlb : GSProofLocal.GS.ListBound T := GSProofLocal.GS.lemma3 ht ht17
    obtain ⟨c, hc⟩ := hlb r b
    refine ⟨c, fun {V A} _ G L hfree hw htr hhit => hc G L hfree hw ?_ hhit⟩
    intro a
    exact (GSProofLocal.GS.chi_le G _ b).mpr ((GSProofLocal.GS.paint_iff G _ b).mpr (htr a))
