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

section Mod_Bipartite
namespace GS
open SimpleGraph
open scoped Classical
noncomputable section
structure BipHost where
  g : Graph
  side : g.V → Bool
  split : ∀ {x y}, g.G.Adj x y → side x ≠ side y
  mass : Bool → Set g.V → ℕ
  empty : ∀ d, mass d ∅ = 0
  mono : ∀ d, Monotone (mass d)
  subadd : ∀ d X Y, mass d (X ∪ Y) ≤ mass d X + mass d Y
abbrev BipHost.V (p : BipHost) := p.g.V
abbrev BipHost.Edges (p : BipHost) := Set (p.V × p.V)
def BipHost.all (p : BipHost) : p.Edges := {z | p.g.G.Adj z.1 z.2}
def BipHost.limited (p : BipHost) (a : ℕ) :=
  ∀ d x, p.mass d {y | p.side y = d ∧ p.g.G.Adj x y} ≤ a
def BipHost.meets (p : BipHost) (F : p.Edges) (r : ℕ) :=
  ∃ (A : Type) (L : p.V → Finset A), (∀ x, (L x).card ≤ r) ∧
    (∀ a, ∃ d, p.mass d {x | p.side x = d ∧ a ∈ L x} ≤ r) ∧
    (∀ z ∈ F, ¬ Disjoint (L z.1) (L z.2))
variable {p : BipHost}
theorem meetsExists (p : BipHost) (F : p.Edges) : ∃ n, p.meets F n := by
  refine ⟨p.mass true Set.univ + 1,Unit,fun _ => {()},by simp,?_,?_⟩
  · exact fun _ => ⟨true,(p.mono true (Set.subset_univ _)).trans (Nat.le_succ _)⟩
  · exact fun z _ => Finset.not_disjoint_iff.mpr ⟨(),by simp,by simp⟩
noncomputable def BipHost.η (p : BipHost) (F : p.Edges) : ℕ := Nat.find (meetsExists p F)
theorem eta_le (p : BipHost) (F : p.Edges) (n : ℕ) :
    p.η F ≤ n ↔ p.meets F n := by
  constructor
  · intro h
    obtain ⟨A,L,hw,ht,he⟩ := Nat.find_spec (meetsExists p F)
    refine ⟨A,L,fun x => (hw x).trans h,?_,he⟩
    intro a
    obtain ⟨d,hd⟩ := ht a
    exact ⟨d,hd.trans h⟩
  · exact Nat.find_min' (meetsExists p F)
theorem eta_empty (p : BipHost) : p.η ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (eta_le _ _ _).mpr ⟨Empty,fun _ => ∅,by simp,by simp,by simp⟩
theorem eta_mono {F P : p.Edges} (sub : F ⊆ P) : p.η F ≤ p.η P := by
  obtain ⟨A,L,hw,ht,he⟩ := (eta_le p P _).mp le_rfl
  exact (eta_le p F _).mpr ⟨A,L,hw,ht,fun z hz => he z (sub hz)⟩
theorem eta_subadd (p : BipHost) (F P : p.Edges) : p.η (F ∪ P) ≤ p.η F + p.η P := by
  obtain ⟨A,L,hw,ht,he⟩ := (eta_le p F _).mp le_rfl
  obtain ⟨B,R,hw',ht',he'⟩ := (eta_le p P _).mp le_rfl
  let J := fun x => ((L x).map (Function.Embedding.inl (β := B))) ∪
    ((R x).map Function.Embedding.inr)
  refine (eta_le p _ _).mpr ⟨A ⊕ B,J,?_,?_,?_⟩
  · intro x
    exact (Finset.card_union_le _ _).trans (by simpa using Nat.add_le_add (hw x) (hw' x))
  · rintro (a | b)
    · obtain ⟨d,hd⟩ := ht a
      exact ⟨d,by simpa [J,GS.inlValue,GS.inrValue] using (
        hd.trans (Nat.le_add_right _ (p.η P)))⟩
    · obtain ⟨d,hd⟩ := ht' b
      exact ⟨d,by simpa [J,GS.inlValue,GS.inrValue] using (
        hd.trans (Nat.le_add_left _ (p.η F)))⟩
  · rintro z (hz|hz)
    · obtain ⟨a,hx,hy⟩ := Finset.not_disjoint_iff.mp (he z hz)
      exact Finset.not_disjoint_iff.mpr ⟨.inl a,by simp [J,hx],
        by simp [J,hy]⟩
    · obtain ⟨a,hx,hy⟩ := Finset.not_disjoint_iff.mp (he' z hz)
      exact Finset.not_disjoint_iff.mpr ⟨.inr a,by simp [J,hx],
        by simp [J,hy]⟩
def BipHost.touch (p : BipHost) (F : p.Edges) (Z : Set p.V) :=
  {z | z ∈ F ∧ (z.1 ∈ Z ∨ z.2 ∈ Z)}
def BipHost.μ (p : BipHost) (F : p.Edges) (Z : Set p.V) := p.η (p.touch F Z)
theorem mu_mono {F P : p.Edges} {Z U : Set p.V} (sub : F ⊆ P) (h : Z ⊆ U) :
    p.μ F Z ≤ p.μ P U :=
  eta_mono fun _ hz => ⟨sub hz.1,hz.2.imp (@h _) (@h _)⟩
theorem mu_empty (p : BipHost) (F : p.Edges) : p.μ F ∅ = 0 := by
  simp [BipHost.μ,BipHost.touch,eta_empty]
theorem mu_subadd (p : BipHost) (F : p.Edges) (Z U : Set p.V) :
    p.μ F (Z ∪ U) ≤ p.μ F Z + p.μ F U := by
  refine le_trans (eta_mono ?_) (eta_subadd p (p.touch F Z) (p.touch F U))
  rintro z ⟨hz,(a|a)|(a|a)⟩
  · exact Or.inl ⟨hz,.inl a⟩
  · exact Or.inr ⟨hz,.inl a⟩
  · exact Or.inl ⟨hz,.inr a⟩
  · exact Or.inr ⟨hz,.inr a⟩
theorem mu_point (p : BipHost) {F : p.Edges} (sub : F ⊆ p.all) {a : ℕ}
    (h : p.limited a) (x : p.V) : p.μ F {x} ≤ a+1 := by
  let L := fun y : p.V => if y = x ∨ p.g.G.Adj x y then ({()} : Finset Unit) else ∅
  refine (eta_le _ _ _).mpr ⟨Unit,L,?_,?_,?_⟩
  · intro y; unfold L; split <;> simp
  · intro u
    refine ⟨!p.side x,le_trans (p.mono _ ?_) ((h (!p.side x) x).trans (Nat.le_succ a))⟩
    rintro y ⟨hy,hmem⟩
    refine ⟨hy,?_⟩
    by_contra hn
    have ne : y ≠ x := by rintro rfl; simp at hy
    simp [L,hn,ne] at hmem
  · rintro ⟨u,v⟩ ⟨hz,ht⟩
    have e : p.g.G.Adj u v := sub hz
    change u = x ∨ v = x at ht
    apply Finset.not_disjoint_iff.mpr
    rcases ht with rfl|rfl
    · exact ⟨(),by simp [L],by simp [L,e]⟩
    · exact ⟨(),by simp [L,e.symm],by simp [L]⟩
theorem boolMatch {a b c : Bool} (h : a ≠ b) (k : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all
theorem eta_composition {F P : p.Edges} (sub : P ⊆ F) (gr : F ⊆ p.all) {A : Type}
    (s : ℕ) (R : p.V → Finset A) (w : ∀ x, (R x).card ≤ s)
    (small : ∀ a, ∃ d, p.μ F {x | p.side x = d ∧ a ∈ R x} ≤ s)
    (hit : ∀ z ∈ P, ¬ Disjoint (R z.1) (R z.2)) : p.η P ≤ s*s := by
  choose d hd using small
  let Z := fun a => {x | p.side x = d a ∧ a ∈ R x}
  choose B J width trace cross using fun a => (eta_le p (p.touch F (Z a)) s).mp (hd a)
  let inc := fun a => (⟨Sigma.mk a,fun _ _ h => by simpa using h⟩ : B a ↪ Sigma B)
  let L := fun x => (R x).biUnion fun a => (J a x).map (inc a)
  refine (eta_le p _ _).mpr ⟨Sigma B,L,?_,?_,?_⟩
  · intro x
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_card_nsmul _ _ s (fun a _ => by simpa using width a x)).trans
    exact Nat.mul_le_mul_right s (w x)
  · rintro ⟨a,b⟩
    obtain ⟨c,hc⟩ := trace a b
    refine ⟨c,le_trans (p.mono _ ?_) (hc.trans (Nat.le_mul_self s))⟩
    rintro x ⟨hx,hmem⟩
    obtain ⟨a',ha,he⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨b',hb,eq⟩ := Finset.mem_map.mp he
    change Sigma.mk a' b' = Sigma.mk a b at eq
    cases eq
    exact ⟨hx,hb⟩
  · intro z hz
    obtain ⟨a,hx,hy⟩ := Finset.not_disjoint_iff.mp (hit z hz)
    have ht : z ∈ p.touch F (Z a) := by
      refine ⟨sub hz,?_⟩
      by_cases h : p.side z.1 = d a
      · exact Or.inl ⟨h,hx⟩
      · have ne := p.split (show p.g.G.Adj z.1 z.2 from gr (sub hz))
        exact Or.inr ⟨boolMatch ne h,hy⟩
    obtain ⟨b,h1,h2⟩ := Finset.not_disjoint_iff.mp (cross a z ht)
    exact Finset.not_disjoint_iff.mpr ⟨inc a b,
      Finset.mem_biUnion.mpr ⟨a,hx,Finset.mem_map_of_mem _ h1⟩,
      Finset.mem_biUnion.mpr ⟨a,hy,Finset.mem_map_of_mem _ h2⟩⟩
structure Stage (p : BipHost) where
  F : p.Edges
  sub : F ⊆ p.all
  A : Type
  J : p.V → Finset A
def Stage.ends (j : Stage p) : Set p.V :=
  {x | ∃ z ∈ j.F, z.1 = x ∨ z.2 = x}
def Stage.ok (j : Stage p) (s : ℕ) :=
  (∀ x, (j.J x).card ≤ s) ∧ (∀ a, p.μ j.F {x | a ∈ j.J x} ≤ s) ∧
  ∀ x ∈ j.ends, (j.J x).Nonempty
def Stage.thin (j : Stage p) : Stage p :=
  {j with F := {z | z ∈ j.F ∧ Disjoint (j.J z.1) (j.J z.2)}, sub := fun _ h => j.sub h.1}
theorem thin_ok {j : Stage p} {s : ℕ} (h : j.ok s) : j.thin.ok s := by
  refine ⟨h.1,fun a => (mu_mono (F := j.thin.F) (fun _ hz => hz.1) (Set.Subset.refl _)).trans (h.2.1 a),?_⟩
  rintro x ⟨z,hz,he⟩
  exact h.2.2 x ⟨z,hz.1,he⟩
theorem thin_cost {j : Stage p} {s : ℕ} (h : j.ok s) :
    p.η j.F ≤ p.η j.thin.F + s*s := by
  let P := {z | z ∈ j.F ∧ ¬ Disjoint (j.J z.1) (j.J z.2)}
  have hP : p.η P ≤ s*s := eta_composition (P := P) (fun _ hz => hz.1) j.sub s j.J h.1
    (fun a => ⟨true,(mu_mono (Z := {x | p.side x = true ∧ a ∈ j.J x}) (Set.Subset.refl _) (fun _ hx => hx.2)).trans (h.2.1 a)⟩)
    (fun _ hz => hz.2)
  have sub : j.F ⊆ j.thin.F ∪ P := fun z hz =>
    (em (Disjoint (j.J z.1) (j.J z.2))).imp (fun e => ⟨hz,e⟩) (fun e => ⟨hz,e⟩)
  exact (eta_mono sub).trans ((eta_subadd p _ _).trans (Nat.add_le_add_left hP _))
def Stage.copy {W : Type} (j : Stage p) (T : SimpleGraph W) (c : W → Bool) :=
  ∃ f : T ↪g p.g.G, (∀ x, f x ∈ j.ends ∧ p.side (f x) = c x) ∧
    ∀ x y, x ≠ y → Disjoint (j.J (f x)) (j.J (f y))
structure AddBack (d : Bool) (j k : Stage p) : Prop where
  subset : k.ends ⊆ j.ends
  old : ∀ x ∈ k.ends, ∀ y ∈ k.ends, Disjoint (k.J x) (k.J y) → Disjoint (j.J x) (j.J y)
  lift : ∀ x ∈ k.ends, p.side x = d →
    ∃ u ∈ j.ends, u ∉ k.ends ∧ p.g.G.Adj u x ∧ Disjoint (j.J u) (j.J x) ∧
      ∀ y ∈ k.ends, Disjoint (k.J x) (k.J y) →
        ¬ p.g.G.Adj u y ∧ Disjoint (j.J u) (j.J y)
theorem addLeaf {j k : Stage p} {W : Type} {T : SimpleGraph W} {c : W → Bool}
    (v w : W) (e : T.Adj v w) (uniq : ∀ y, T.Adj v y → y = w)
    (cw : c v ≠ c w) (step : AddBack (c w) j k)
    (copy : k.copy (T.induce {v}ᶜ) (fun x => c x.val)) :
    j.copy T c := by
  obtain ⟨f,hf,pf⟩ := copy
  let a : ({v}ᶜ : Set W) := ⟨w,e.ne.symm⟩
  obtain ⟨u,hu,hout,ea,da,miss⟩ := step.lift (f a) (hf a).1 (hf a).2
  have su : p.side u = c v := by
    have hne := p.split ea
    have he : p.side (f a) = c w := (hf a).2
    exact boolMatch (he ▸ hne : p.side u ≠ c w).symm cw.symm
  let g := fun x => if hx : x = v then u else f ⟨x,hx⟩
  have gv : g v = u := by simp [g]
  have gx (x : W) (hx : x ≠ v) : g x = f ⟨x,hx⟩ := by simp [g,hx]
  have main (y : W) (hy : y ≠ v) :
      (p.g.G.Adj u (g y) ↔ T.Adj v y) ∧ Disjoint (j.J u) (j.J (g y)) := by
    rw [gx y hy]
    by_cases h : y = w
    · subst y; exact ⟨iff_of_true ea e,da⟩
    · let b : ({v}ᶜ : Set W) := ⟨y,hy⟩
      have ne : a ≠ b := fun eq => h (congrArg Subtype.val eq.symm)
      obtain ⟨m,d⟩ := miss (f b) (hf b).1 (pf a b ne)
      exact ⟨iff_of_false m (fun h' => h (uniq _ h')),d⟩
  have inj : Function.Injective g := by
    intro x y eq
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact hx.trans hy.symm
    · rw [hx,gv,gx y hy] at eq
      exact (hout (eq.symm ▸ (hf ⟨y,hy⟩).1)).elim
    · rw [hy,gv,gx x hx] at eq
      exact (hout (eq ▸ (hf ⟨x,hx⟩).1)).elim
    · rw [gx x hx,gx y hy] at eq
      exact congrArg Subtype.val (f.injective eq)
  have emb : ∀ {x y}, p.g.G.Adj (g x) (g y) ↔ T.Adj x y := by
    intro x y
    by_cases hx : x = v <;> by_cases hy : y = v
    · simp [hx,hy]
    · rw [hx,gv]; exact (main y hy).1
    · rw [hy,gv,adj_comm, T.adj_comm]
      exact (main x hx).1
    · rw [gx x hx,gx y hy]
      exact f.map_rel_iff
  refine ⟨⟨⟨g,inj⟩,emb⟩,?_,?_⟩
  · intro x
    change g x ∈ j.ends ∧ p.side (g x) = c x
    by_cases h : x = v
    · rw [h,gv]; exact ⟨hu,su⟩
    · rw [gx x h]
      exact ⟨step.subset (hf _).1,(hf _).2⟩
  · intro x y ne
    change Disjoint (j.J (g x)) (j.J (g y))
    by_cases hx : x = v
    · subst x; rw [gv]; exact (main y ne.symm).2
    by_cases hy : y = v
    · subst y; rw [gv]; exact (main x ne).2.symm
    rw [gx x hx,gx y hy]
    exact step.old _ (hf _).1 _ (hf _).1 (pf _ _ fun eq => ne (congrArg Subtype.val eq))
def Backwards (allowed : BipHost → Prop) :=
  ∀ d s, ∀ (g : ℕ → BipHost) (f : ∀ i, Stage (g i)), (∀ i, allowed (g i)) →
    (∀ i, (f i).ok s) → (∀ i, i < (g i).η (f i).F) →
    ∃ r, ∀ n, ∃ i, ∃ k : Stage (g i), k.ok r ∧ n < (g i).η k.F ∧ AddBack d (f i) k
theorem stagePoint (j : Stage p) (h : 0 < p.η j.F) (d : Bool) :
    ∃ x ∈ j.ends, p.side x = d := by
  obtain ⟨z,hz⟩ : j.F.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro e; rw [e,eta_empty] at h; omega)
  by_cases e : p.side z.1 = d
  · exact ⟨z.1,⟨z,hz,Or.inl rfl⟩,e⟩
  · exact ⟨z.2,⟨z,hz,Or.inr rfl⟩,boolMatch
      (p.split (show p.g.G.Adj z.1 z.2 from j.sub hz)) e⟩
theorem runBackwards {allowed : BipHost → Prop} (back : Backwards allowed)
    (n : ℕ) {W : Type} [Fintype W] (hn : Fintype.card W ≤ n) (T : SimpleGraph W)
    (ht : T.IsTree) (c : W → Bool) (proper : ∀ x y, T.Adj x y → c x ≠ c y)
    (s : ℕ) : ∃ m, ∀ p, allowed p → ∀ j : Stage p, j.ok s → m < p.η j.F → j.copy T c := by
  induction n generalizing W s with
  | zero =>
    have := ht.connected.nonempty
    have := Fintype.card_pos (α := W)
    omega
  | succ n ih =>
    cases subsingleton_or_nontrivial W with
    | inl h =>
      obtain ⟨w⟩ := ht.connected.nonempty
      refine ⟨0,?_⟩
      intro p _ j _ hη
      obtain ⟨u,hu,du⟩ := stagePoint j hη (c w)
      refine ⟨⟨⟨fun _ => u,fun {x y} _ => h.elim x y⟩,?_⟩,?_,?_⟩
      · intro x y
        rw [h.elim x y]
        exact iff_of_false (p.g.G.loopless.irrefl _) (T.loopless.irrefl _)
      · intro x; rw [h.elim x w]; exact ⟨hu,du⟩
      · exact fun x y ne => (ne (h.elim x y)).elim
    | inr h =>
      obtain ⟨v,hv⟩ := ht.exists_vert_degree_one_of_nontrivial
      obtain ⟨w,e,hw⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
      have ht' : (T.induce {v}ᶜ).IsTree :=
        ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hv,ht.isAcyclic.induce _⟩
      have small : Fintype.card ({v}ᶜ : Set W) ≤ n := by
        rw [Fintype.card_compl_set]
        have : 0 < Fintype.card ({v} : Set W) := Fintype.card_pos_iff.mpr ⟨⟨v,rfl⟩⟩
        omega
      by_contra! fail
      choose g hg f ok big no using fail
      obtain ⟨r,hr⟩ := back (c w) s g f hg ok big
      obtain ⟨t,hts⟩ := ih small _ ht' (fun x => c x.val) (fun x y => proper x y) r
      obtain ⟨i,k,hk,kg,step⟩ := hr t
      exact no i (addLeaf v w e hw (proper v w e) step (hts _ (hg i) k hk kg))
def BipFamily {W : Type} (T : SimpleGraph W) (a : ℕ) (p : BipHost) :=
  (¬ T ⊴ p.g.G) ∧ p.limited a
def BipartiteLists {W : Type} (T : SimpleGraph W) (a : ℕ) : Prop :=
  ∃ b, ∀ p, BipFamily T a p → p.meets p.all b
theorem theorem9_of_backwards {W : Type} [Finite W] {T : SimpleGraph W} (ht : T.IsTree)
    (a : ℕ) (back : Backwards (BipFamily T a)) : BipartiteLists T a := by
  let _ := Fintype.ofFinite W
  let c := fun x => decide (ht.coloringTwo x = 0)
  have proper : ∀ x y, T.Adj x y → c x ≠ c y := by
    intro x y e
    have hne := ht.coloringTwo.valid e
    unfold c
    simp only [ne_eq,decide_eq_decide]
    omega
  obtain ⟨m,hm⟩ := runBackwards back _ le_rfl T ht c proper (a+1)
  refine ⟨m,?_⟩
  intro p hp
  apply (eta_le _ _ _).mp
  by_contra! h
  let j : Stage p := ⟨p.all,Set.Subset.refl _,p.V,fun x => {x}⟩
  have hj : j.ok (a+1) := by
    refine ⟨by simp [j],?_,by simp [j]⟩
    intro x
    have eq : {y | x ∈ j.J y} = ({x} : Set p.V) := by ext; simp [j,eq_comm]
    rw [eq]
    exact mu_point _ j.sub hp.2 x
  obtain ⟨f,_⟩ := hm p hp j hj h
  exact hp.1 ⟨f⟩
structure Capture {p : BipHost} (j : Stage p) (d : Bool) (t : ℕ) where
  P : p.Edges
  sub : P ⊆ j.F
  u : p.V → p.V
  B : Type
  I : p.V → Finset B
  width : ∀ x, (I x).card ≤ t
  trace : ∀ b, p.μ P {x | b ∈ I x} ≤ t
  lift : ∀ x, (∃ z ∈ P, z.1 = x ∨ z.2 = x) → p.side x = d →
    u x ∈ j.ends ∧ (¬∃ z ∈ P, z.1 = u x ∨ z.2 = u x) ∧ p.g.G.Adj (u x) x ∧
    Disjoint (j.J (u x)) (j.J x) ∧
    ∀ y, (∃ z ∈ P, z.1 = y ∨ z.2 = y) → p.side y = d →
      Disjoint (I x) (I y) → ¬ p.g.G.Adj (u x) y
variable {j : Stage p} {d : Bool} {t : ℕ} (c : Capture j d t)
def targets (p : BipHost) (d : Bool) (U : Set p.V) := {x | p.side x = d ∧ x ∈ U}
def Capture.cost (c : Capture j d t) (U : Set p.V) := p.μ c.P (targets p d U)
def Stage.bad (j : Stage p) (Q : Finset j.A) := {x | ∃ a ∈ Q, a ∈ j.J x}
theorem badCost {s : ℕ} (ok : j.ok s) (Q : Finset j.A) :
    p.μ j.F (j.bad Q) ≤ Q.card * s := by
  induction Q using Finset.induction_on with
  | empty => simp [Stage.bad,mu_empty]
  | @insert a Q ha ih =>
    rw [Finset.card_insert_of_notMem ha,Nat.succ_mul]
    have sub : j.bad (insert a Q) ⊆ j.bad Q ∪ {x | a ∈ j.J x} := by
      rintro x ⟨b,hb,hx⟩
      rcases Finset.mem_insert.mp hb with rfl | hm
      · exact Or.inr hx
      · exact Or.inl ⟨b,hm,hx⟩
    exact (mu_mono (Set.Subset.refl _) sub).trans ((mu_subadd _ _ _ _).trans
      (Nat.add_le_add ih (ok.2.1 a)))
def Capture.kept (c : Capture j d t) (U : Set p.V) (Q : Finset j.A) : p.Edges :=
  p.touch c.P (targets p d U) \ p.touch j.F (j.bad Q)
theorem keptCost {s : ℕ} (ok : j.ok s) (U : Set p.V) (Q : Finset j.A) :
    c.cost U ≤ p.η (c.kept U Q) + Q.card * s := by
  have sub : p.touch c.P (targets p d U) ⊆ c.kept U Q ∪ p.touch j.F (j.bad Q) :=
    fun _ h => or_iff_not_imp_right.mpr fun h' => ⟨h,h'⟩
  exact (eta_mono sub).trans ((eta_subadd p _ _).trans
    (Nat.add_le_add le_rfl (badCost ok Q)))
def Capture.pass (c : Capture j d t) (U : Set p.V) (Q : Finset j.A) (x : p.V) :=
  if x ∈ targets p d U then j.J (c.u x) \ Q else ∅
def Capture.next (c : Capture j d t) (U : Set p.V) (Q : Finset j.A) : Stage p where
  F := c.kept U Q
  sub := fun _ hz => j.sub (c.sub hz.1.1)
  A := j.A ⊕ c.B
  J x := ((j.J x ∪ c.pass U Q x).map Function.Embedding.inl) ∪
    (c.I x).map Function.Embedding.inr
theorem next_inl (U : Set p.V) (Q : Finset j.A) (x : p.V) (a : j.A) :
    Sum.inl a ∈ (c.next U Q).J x ↔ a ∈ j.J x ∨ a ∈ c.pass U Q x := by
  change Sum.inl a ∈ (((j.J x ∪ c.pass U Q x).map Function.Embedding.inl) ∪ (c.I x).map Function.Embedding.inr : Finset (j.A ⊕ c.B)) ↔ _
  simp
theorem next_inr (U : Set p.V) (Q : Finset j.A) (x : p.V) (b : c.B) :
    Sum.inr b ∈ (c.next U Q).J x ↔ b ∈ c.I x := by
  change Sum.inr b ∈ (((j.J x ∪ c.pass U Q x).map Function.Embedding.inl) ∪ (c.I x).map Function.Embedding.inr : Finset (j.A ⊕ c.B)) ↔ _
  simp
theorem nextEnd (U : Set p.V) (Q : Finset j.A) (x : p.V) (hx : x ∈ (c.next U Q).ends) :
    (∃ z ∈ c.P, z.1 = x ∨ z.2 = x) ∧ x ∈ j.ends ∧ x ∉ j.bad Q ∧ (p.side x = d → x ∈ U) := by
  obtain ⟨z,hz,eq⟩ := hx
  have hj := c.sub hz.1.1
  refine ⟨⟨z,hz.1.1,eq⟩,⟨z,hj,eq⟩,?_,?_⟩
  · intro hb
    apply hz.2
    refine ⟨hj,?_⟩
    rcases eq with rfl|rfl
    · exact Or.inl hb
    · exact Or.inr hb
  · have hh := p.split (show p.g.G.Adj z.1 z.2 from j.sub hj)
    rcases eq with rfl | rfl <;> intro h <;> rcases hz.1.2 with h1 | h2
    · exact h1.2
    · exact (hh (h.trans h2.1.symm)).elim
    · exact (hh (h1.1.trans h.symm)).elim
    · exact h2.2
theorem nextOk (U : Set p.V) (Q : Finset j.A) {s b : ℕ} (ok : j.ok s)
    (rem : ∀ a ∉ Q, c.cost {x | x ∈ U ∧ a ∈ j.J (c.u x)} ≤ b) :
    (c.next U Q).ok (s+s+t+b) := by
  have sub : (c.next U Q).F ⊆ c.P := fun _ h => h.1.1
  refine ⟨?_,?_,?_⟩
  · intro x
    have h : (c.pass U Q x).card ≤ s := by
      unfold Capture.pass
      split
      · exact (Finset.card_le_card Finset.sdiff_subset).trans (ok.1 _)
      · simp
    change (((j.J x ∪ c.pass U Q x).map Function.Embedding.inl) ∪ (c.I x).map Function.Embedding.inr : Finset (j.A ⊕ c.B)).card ≤ _
    apply (Finset.card_union_le _ _).trans
    rw [Finset.card_map,Finset.card_map]
    have := c.width x
    have := (Finset.card_union_le _ _).trans (Nat.add_le_add (ok.1 x) h)
    omega
  · rintro (a|i)
    · have hp : p.μ c.P {x | a ∈ c.pass U Q x} ≤ b := by
        by_cases ha : a ∈ Q
        · have emp : {x | a ∈ c.pass U Q x} = ∅ := by
            ext x; by_cases hh : x ∈ targets p d U <;> simp [Capture.pass,ha,hh]
          rw [emp,mu_empty]; omega
        apply le_trans _ (rem a ha)
        apply mu_mono (Set.Subset.refl _)
        intro x hx
        change a ∈ c.pass U Q x at hx
        unfold Capture.pass at hx
        split at hx
        · rename_i hy; exact ⟨hy.1,hy.2,(Finset.mem_sdiff.mp hx).1⟩
        · simp at hx
      have low := mu_subadd p c.P {x | a ∈ j.J x} {x | a ∈ c.pass U Q x}
      refine le_trans (mu_mono sub (fun x hx => (next_inl c U Q x a).mp hx)) (low.trans ?_)
      have old := (mu_mono c.sub (Set.Subset.refl _)).trans (ok.2.1 a)
      omega
    · exact (mu_mono sub (fun x hx => (next_inr c U Q x i).mp hx)).trans
        ((c.trace i).trans (by omega))
  · intro x hx
    obtain ⟨a,ha⟩ := ok.2.2 x (nextEnd c U Q x hx).2.1
    exact ⟨.inl a,(next_inl c U Q x a).mpr (.inl ha)⟩
theorem transferStep (U : Set p.V) (Q : Finset j.A) : AddBack d j (c.next U Q) := by
  refine ⟨fun x hx => (nextEnd c U Q x hx).2.1,?_,?_⟩
  · intro x _ y _ dis
    exact Finset.disjoint_left.mpr fun a ha hb => Finset.disjoint_left.mp dis
      ((next_inl c U Q x a).mpr (Or.inl ha)) ((next_inl c U Q y a).mpr (Or.inl hb))
  · intro x hx hxd
    obtain ⟨hux,hout,adj,old,miss⟩ := c.lift x (nextEnd c U Q x hx).1 hxd
    refine ⟨c.u x,hux,fun hn => hout (nextEnd c U Q _ hn).1,adj,old,?_⟩
    intro y hy dis
    constructor
    · intro e
      have ey := boolMatch (p.split adj) (p.split e)
      refine miss y (nextEnd c U Q y hy).1 (ey.symm.trans hxd) ?_ e
      exact Finset.disjoint_left.mpr fun b ha hb => Finset.disjoint_left.mp dis
        ((next_inr c U Q x b).mpr ha) ((next_inr c U Q y b).mpr hb)
    · apply Finset.disjoint_left.mpr
      intro a ha hb
      have nq : a ∉ Q := fun h => (nextEnd c U Q y hy).2.2.1 ⟨a,h,hb⟩
      have tgt : x ∈ targets p d U := ⟨hxd,(nextEnd c U Q x hx).2.2.2 hxd⟩
      have mem : a ∈ c.pass U Q x := by
        rw [Capture.pass,if_pos tgt]; exact Finset.mem_sdiff.mpr ⟨ha,nq⟩
      exact Finset.disjoint_left.mp dis ((next_inl c U Q x a).mpr (Or.inr mem))
        ((next_inl c U Q y a).mpr (Or.inl hb))
def CaptureSelection (allowed : BipHost → Prop) :=
  ∀ (d : Bool) (s : ℕ) (g : ℕ → BipHost) (f : ∀ i, Stage (g i)),
    (∀ i, allowed (g i)) → (∀ i, (f i).ok s) →
    (∀ i z, z ∈ (f i).F → Disjoint ((f i).J z.1) ((f i).J z.2)) →
    (∀ i, i < (g i).η (f i).F) → ∃ t, ∀ n, ∃ i, ∃ c : Capture (f i) d t,
      n < (g i).η c.P
theorem costAll : c.cost Set.univ = p.η c.P := by
  have eq : p.touch c.P (targets p d Set.univ) = c.P := by
    ext z
    refine ⟨fun h => h.1,fun hz => ⟨hz,?_⟩⟩
    by_cases hd : p.side z.1 = d
    · exact Or.inl ⟨hd,trivial⟩
    exact Or.inr ⟨boolMatch (p.split (show p.g.G.Adj z.1 z.2 from j.sub (c.sub hz))) hd,trivial⟩
  rw [Capture.cost,BipHost.μ,eq]
theorem undoThin {k : Stage p} (a : AddBack d j.thin k) : AddBack d j k := by
  have sub : j.thin.ends ⊆ j.ends := by
    rintro x ⟨z,hz,e⟩
    exact ⟨z,hz.1,e⟩
  refine ⟨a.subset.trans sub,a.old,?_⟩
  intro x hx hxd
  obtain ⟨u,hu,h⟩ := a.lift x hx hxd
  exact ⟨u,sub hu,h⟩
theorem ok_mono {k : Stage p} {a b : ℕ} (h : k.ok a) (ab : a ≤ b) : k.ok b :=
  ⟨fun x => (h.1 x).trans ab,fun i => (h.2.1 i).trans ab,h.2.2⟩
theorem backwardsOfCapture {allowed : BipHost → Prop} (sel : CaptureSelection allowed) :
    Backwards allowed := by
  intro side s g f hg ok size
  have size' (i : ℕ) : i < (g (i+s*s)).η (f (i+s*s)).thin.F := by
    have h := thin_cost (ok (i+s*s))
    have := size (i+s*s)
    omega
  obtain ⟨t,ht⟩ := sel side s (fun i => g (i+s*s)) (fun i => (f (i+s*s)).thin)
    (fun i => hg _) (fun i => thin_ok (ok _)) (fun _ _ hz => hz.2) size'
  choose ix pick hp using ht
  let i := fun n => ix n + s*s
  have large (m : ℕ) : ∃ q, m < (pick q).cost Set.univ :=
    ⟨m,by rw [costAll]; exact hp m⟩
  have zero (q : ℕ) : (pick q).cost ∅ = 0 := by simp [Capture.cost,targets,mu_empty]
  obtain ⟨b,hb⟩ := eraseCommon (fun q x => (f (i q)).J ((pick q).u x))
    (fun q => (pick q).cost) zero s (fun q x => (ok (i q)).1 _) large
  refine ⟨s+s+t+b,?_⟩
  intro n
  obtain ⟨q,U,Q,hU,com,rem⟩ := hb (n+s*s)
  have ne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro e; rw [e,zero] at hU; omega)
  obtain ⟨x,hx⟩ := ne
  have card := (Finset.card_le_card (com x hx)).trans ((ok (i q)).1 _)
  have loss := (keptCost (pick q) (thin_ok (ok (i q))) U Q).trans
    (Nat.add_le_add le_rfl (Nat.mul_le_mul_right s card))
  refine ⟨i q,(pick q).next U Q,nextOk (pick q) U Q (thin_ok (ok (i q))) rem,?_,
    undoThin (transferStep (pick q) U Q)⟩
  exact Nat.lt_of_add_lt_add_right (hU.trans_le loss)
theorem theorem9_of_capture {W : Type} [Finite W] {T : SimpleGraph W}
    (ht : T.IsTree) (a : ℕ) (sel : CaptureSelection (BipFamily T a)) :
    BipartiteLists T a := theorem9_of_backwards ht a (backwardsOfCapture sel)
end
end GS
end Mod_Bipartite

section Mod_Sampling
namespace GS
open SimpleGraph
namespace Sampling
variable {W V : Type} {T : SimpleGraph W} {G : SimpleGraph V}
def Near (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ G.Adj x y
theorem near_indep {C : Finset V} (hc : G.IsIndepSet C) {x y : V}
    (hx : x ∈ C) (hy : y ∈ C) (h : Near G x y) : x = y := by
  rcases h with h | h
  · exact h
  · exact ((G.isIndepSet_iff.mp hc) hx hy h.ne h).elim
def Realizes (G : SimpleGraph V) (A C : Finset V) : Prop :=
  ∀ D : Finset V, D ⊆ C → ∃ x ∈ A, ∀ y ∈ C, Near G x y ↔ y ∈ D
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
  let D := fun w => C.filter fun y => y = z ∨ y = q w ∨ ∃ u, y = p u ∧ T.Adj w u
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
  · rw [G.adj_comm, adj, T.adj_comm]
  · exact adj _ _
  · exact iff_of_false (fun h => (G.isIndepSet_iff.mp ha) (rm _) (rm _) h.ne h)
      (fun h => c.valid h (by omega))
noncomputable def mass (C : Finset V) (π : V → ℕ) (S : Set V) : ℕ := by
  classical
  exact ∑ x ∈ C.filter (· ∈ S), π x
def region (G : SimpleGraph V) (P Q : Finset V) : Set V :=
  {x | (∀ v ∈ P, Near G v x) ∧ (∀ v ∈ Q, ¬ Near G v x)}
def Sampler (G : SimpleGraph V) (C : Finset V) (w : Set V → ℕ) (N n l : ℕ) : Prop :=
  ∃ π : V → ℕ, 0 < mass C π Set.univ ∧
    (∀ (P Q : Finset V), P.card + Q.card ≤ N+1 →
      mass C π Set.univ ≤ n * mass C π (region G P Q) →
      w C < (2*l)*w ((C : Set V) ∩ region G P Q)) ∧
    ∃ D : Finset V, D.card ≤ l ∧ ∀ v : V,
      mass C π Set.univ ≤ n * mass C π {x | Near G v x} → ∃ x ∈ D, Near G v x
noncomputable def trace (G : SimpleGraph V) (X : Finset V) (v : V) : Finset V := by
  classical
  exact X.filter (Near G v)
def sauer (m D : ℕ) := ∑ i ∈ Finset.range D, m.choose i
def dimBound (k N : ℕ) := (k+(N+N)).choose k
def growth (k N m : ℕ) := (k+sauer m (dimBound k N)).choose k
theorem independentTraces [Fintype W] [Finite V] [DecidableEq V] (ht : T.IsTree)
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum ≤ k)
    (X A : Finset V) (ha : G.IsIndepSet A) :
    (A.image (trace G X)).card ≤ sauer X.card (dimBound k (Fintype.card W)) := by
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
    rw [← he, Finset.mem_inter, trace, Finset.mem_filter]
    simp [hx,hy]
  have occ : B.shatterer ⊆ (Finset.range D).biUnion (fun i => X.powersetCard i) := by
    intro S hs
    have sh := Finset.mem_shatterer.mp hs
    obtain ⟨U,hu,hsub⟩ := sh.exists_superset
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_biUnion.mpr ⟨S.card,Finset.mem_range.mpr (small S sh),
      Finset.mem_powersetCard.mpr ⟨hsub.trans (Finset.filter_subset _ _),rfl⟩⟩
  exact B.card_le_card_shatterer.trans ((Finset.card_le_card occ).trans
    (Finset.card_biUnion_le.trans (by simp [sauer,D])))
theorem reps {α β : Type} [DecidableEq β] (X : Finset α) (f : α → β) :
    ∃ S ⊆ X, S.card = (X.image f).card ∧ Set.InjOn f S := by
  classical
  let R := X.image f
  have pr (b : R) : ∃ a ∈ X, f a = b := Finset.mem_image.mp b.property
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
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum ≤ k) (X A : Finset V) :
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
theorem mass_expand (C : Finset V) (f : V → ℕ) (S : Set V) [DecidablePred (· ∈ S)] :
    mass C f S = ∑ x ∈ C, if x ∈ S then f x else 0 := by
  classical
  unfold mass
  convert Finset.sum_filter (s:=C) (fun x => x ∈ S) f using 1
  congr 2
theorem total (C : Finset V) (f : V → ℕ) :
    mass C f Set.univ = ∑ x ∈ C, f x := by
  classical
  simp [mass]
theorem lowerPow (a t : ℕ) : (a+t) * a^t ≤ a * (a+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,pow_succ,← Nat.mul_assoc a]
    refine le_trans ?_ (Nat.mul_le_mul_right (a+1) ih)
    rw [← Nat.mul_assoc, mul_right_comm _ (a^t) a, mul_right_comm _ (a^t) (a+1)]
    apply Nat.mul_le_mul_right
    rw [← Nat.add_assoc,Nat.add_mul,one_mul,Nat.mul_add,mul_one]
    omega
theorem contraction {n : ℕ} (hn : 0 < n) (j : ℕ) :
    2^j * (2*n-1)^(2*n*j) ≤ (2*n)^(2*n*j) := by
  have h := lowerPow (2*n-1) (2*n)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*n)] at h
  have b : 2 * (2*n-1)^(2*n) ≤ (2*n)^(2*n) := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < 2*n - 1)
    rw [← Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) h
  rw [pow_mul _ (2*n) j,pow_mul _ (2*n) j,← mul_pow]
  exact Nat.pow_le_pow_left b j
theorem game (C : Finset V) (hc : C.Nonempty) (F : Finset A) (R : A → Set V)
    {n : ℕ} (hn : 0 < n)
    (hit : ∀ π : V → ℕ, 0 < mass C π Set.univ →
      ∃ a ∈ F, mass C π Set.univ ≤ n * mass C π (R a)) :
    ∃ f : A → ℕ, 0 < mass F f Set.univ ∧
      ∀ x ∈ C, mass F f Set.univ ≤ (4*n)*mass F f {a | x ∈ R a} := by
  classical
  let H := fun (f : A → ℕ) x => mass F f {a | x ∈ R a}
  let W := fun t (f : A → ℕ) x => 2^(t-H f x)
  have rounds (t : ℕ) : ∃ f : A → ℕ, mass F f Set.univ = t ∧
      n^t * mass C (W t f) Set.univ ≤ (2*n-1)^t * C.card := by
    induction t with
    | zero =>
      refine ⟨fun _ => 0, by simp [mass],?_⟩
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
        rw [total,total,mass_expand,← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro x hx
        have hle : H f x ≤ t := by
          rw [← hs,total]
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have h' : H g x = H f x + if x ∈ R a then 1 else 0 := update _
        unfold W
        rw [h']
        by_cases ha' : x ∈ R a
        · simp [ha',two_mul]
        · simp [ha',show t+1-H f x = (t-H f x)+1 by omega,pow_succ,mul_comm]
      have le : n * mass C (W (t+1) g) Set.univ ≤ (2*n-1) * mass C (W t f) Set.univ := by
        have e := congrArg (n * ·) eq
        rw [Nat.mul_add, ← Nat.mul_assoc,n.mul_comm 2] at e
        rw [Nat.sub_mul,one_mul]
        omega
      rw [pow_succ,pow_succ,Nat.mul_assoc,mul_right_comm (_^_) _ _]
      exact le_trans (Nat.mul_le_mul_left _ le) (by
        rw [mul_left_comm, mul_comm (2*n-1)]
        exact Nat.mul_le_mul_right _ hw)
  let j := 2*C.card
  let t := 2*n*j
  obtain ⟨f,hs,hw⟩ := rounds t
  have pc := Finset.card_pos.mpr hc
  refine ⟨f,by rw [hs]; unfold t j; exact Nat.mul_pos (by omega) (by omega),?_⟩
  intro x hx
  rw [hs]
  change t ≤ 4*n * H f x
  suffices C.card ≤ H f x by
    rw [show t = 4*n*C.card by unfold t j; ac_rfl]
    exact Nat.mul_le_mul_left _ this
  by_contra! lt
  have ws : W t f x ≤ mass C (W t f) Set.univ := by
    rw [total]
    exact Finset.single_le_sum (f := W t f) (fun y _ => Nat.zero_le _) hx
  have le : 2^j * W t f x ≤ 2^t * C.card := by
    apply le_of_mul_le_mul_left _ (Nat.pow_pos hn : 0 < n^t)
    rw [mul_left_comm,← Nat.mul_assoc (n^t),← mul_pow,n.mul_comm 2]
    refine le_trans (Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left _ ws).trans hw)) ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (contraction hn j)
  have pl : C.card < 2^C.card := Nat.lt_two_pow_self
  have bad := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left pl (by exact Nat.pow_pos (by decide) : 0 < 2^t))
    (show 2^t * 2^C.card ≤ 2^j * W t f x by
      unfold W
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold j; omega))
  exact bad.not_ge le
end Weights
def NetBound (k N m l : ℕ) : Prop :=
  ∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] (A : Finset X) (B : Finset Y)
    (r : Y → X → Prop) [∀ y, DecidablePred (r y)],
    (∀ S ⊆ A, (B.image (fun y => S.filter (r y))).card < growth k N ((N+1)*S.card)) →
    ∀ f : X → ℕ, 0 < mass A f Set.univ →
    ∃ D ⊆ A, D.card ≤ l ∧ ∀ y ∈ B, mass A f Set.univ ≤ m * mass A f {x | r y x} →
      ∃ x ∈ D, r y x
def EpsilonNet : Prop := ∀ k N m : ℕ, 0 < m → ∃ l : ℕ, 0 < l ∧ NetBound k N m l
theorem growth_mono (k N : ℕ) : Monotone (growth k N) := by
  intro a b h
  exact Nat.choose_le_choose k (Nat.add_le_add_left (Finset.sum_le_sum
    fun i _ => Nat.choose_le_choose i h) k)
abbrev Tests (V : Type) := Finset V × Finset V
def dual (G : SimpleGraph V) (x : V) (i : Tests V) := x ∈ region G i.1 i.2
theorem dualTrace [Fintype W] [Finite V] [DecidableEq V] (ht : T.IsTree)
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum ≤ k)
    (C : Finset V) (S : Finset (Tests V))
    (size : ∀ i ∈ S, i.1.card + i.2.card ≤ Fintype.card W+1)
    [∀ x, DecidablePred (dual G x)] :
    (C.image (fun y => S.filter (dual G y))).card <
      growth k (Fintype.card W) ((Fintype.card W+1)*S.card) := by
  classical
  let X := S.biUnion fun i => i.1 ∪ i.2
  have small : X.card ≤ (Fintype.card W + 1) * S.card := by
    apply Finset.card_biUnion_le.trans
    rw [mul_comm]
    simpa using Finset.sum_le_card_nsmul S (fun i => (i.1 ∪ i.2).card)
      (Fintype.card W+1) (fun i hi => (Finset.card_union_le _ _).trans (size i hi))
  obtain ⟨A,sub,hc,inj⟩ := reps C fun y => S.filter (dual G y)
  have hi : Set.InjOn (trace G X) A := by
    intro x hx y hy eq
    apply inj hx hy
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun h => ?_
    have test (v) (hv : v ∈ i.1 ∨ v ∈ i.2) : Near G v x ↔ Near G v y := by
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
    (free : ¬ T ⊴ G) {k : ℕ} (hk : G.cliqueNum ≤ k)
    (A X : Finset V) [∀ v, DecidablePred (Near G v)] :
    (A.image (fun v => X.filter (Near G v))).card <
      growth k (Fintype.card W) ((Fintype.card W+1)*X.card) := by
  have eq : (fun v => X.filter (Near G v)) = trace G X := by
    funext v
    unfold trace
    congr
  rw [eq]
  exact lt_of_lt_of_le (traceBound ht free hk X A)
    (growth_mono _ _ (by rw [Nat.succ_mul]; exact Nat.le_add_left _ _))
theorem cover_cost {I : Type} (C : Finset V) (D : Finset I) (R : I → Set V)
    (w : Set V → ℕ) (zero : w ∅ = 0) (mono : Monotone w)
    (sub : ∀ S T, w (S ∪ T) ≤ w S + w T)
    (cover : ∀ x ∈ C, ∃ i ∈ D, x ∈ R i) :
    w C ≤ ∑ i ∈ D, w ((C : Set V) ∩ R i) := by
  classical
  let U := fun (S : Finset I) => {x | x ∈ C ∧ ∃ i ∈ S, x ∈ R i}
  have le (S : Finset I) : w (U S) ≤ ∑ i ∈ S, w ((C : Set V) ∩ R i) := by
    induction S using Finset.induction_on with
    | empty => simp [U,zero]
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      refine (mono (show U (insert i S) ⊆ ((C : Set V) ∩ R i) ∪ U S from ?_)).trans
        ((sub _ _).trans (Nat.add_le_add_left ih _))
      rintro x ⟨hx,j,hj,h⟩
      rcases Finset.mem_insert.mp hj with rfl|h'
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,j,h',h⟩
  exact (mono (show (C : Set V) ⊆ U D from fun x h => ⟨h,cover x h⟩)).trans (le D)
theorem lemma19 [Fintype W] (ht : T.IsTree) (k n : ℕ) (hn : 0 < n)
    (net : EpsilonNet) :
    ∃ l : ℕ, 0 < l ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V), ¬ T ⊴ G →
      G.cliqueNum ≤ k → ∀ (C : Finset V) (w : Set V → ℕ),
      w ∅ = 0 → Monotone w → (∀ S U, w (S ∪ U) ≤ w S + w U) →
      0 < w C → Sampler G C w (Fintype.card W) n l := by
  classical
  obtain ⟨l,hl,hit⟩ := net k (Fintype.card W) (4*n) (by omega)
  refine ⟨l,hl,?_⟩
  intro V _ G free hk C w zero mono sub pos
  let := Fintype.ofFinite V
  let small := fun i : Tests V =>
    i.1.card + i.2.card ≤ Fintype.card W + 1 ∧
      2*l*w ((C : Set V) ∩ region G i.1 i.2) ≤ w C
  let F := Finset.univ.filter small
  let R := fun i : Tests V => region G i.1 i.2
  have witness : ∃ π : V → ℕ, 0 < mass C π Set.univ ∧
      ∀ i ∈ F, n * mass C π (R i) < mass C π Set.univ := by
    by_contra! fail
    have nonempty : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      rintro rfl
      simp [zero] at pos)
    obtain ⟨f,hf,hfreq⟩ := game C nonempty F R hn fail
    obtain ⟨D,hD,hd,hmeet⟩ := hit F C (dual G)
      (fun S hS => dualTrace ht free hk C S
        (fun i hi => (Finset.mem_filter.mp (hS hi)).2.1)) f hf
    have cost := cover_cost C D R w zero mono sub (fun x hx => hmeet x hx (hfreq x hx))
    have upper : 2*l*w C ≤ l*w C := by
      apply (Nat.mul_le_mul_left (2*l) cost).trans
      rw [Finset.mul_sum]
      have le : ∀ i ∈ D, 2*l*w ((C : Set V) ∩ R i) ≤ w C :=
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
      (Nat.mul_le_mul_right _ (by omega : n ≤ 4*n)))⟩
namespace Net
variable {X Y : Type}
def wt (A : Finset X) (f : X → ℕ) (p : X → ℕ) := ∑ x ∈ A, f x * p x
def avg (A : Finset X) (f : X → ℕ) : ℕ → (List X → List X → ℕ) → ℕ
  | 0, p => p [] []
  | l+1, p => wt A f fun x => wt A f fun y => avg A f l fun u v => p (x::u) (y::v)
def flip : List X → List X → (List X → List X → ℕ) → ℕ
  | x::u, y::v, p =>
    flip u v (fun i j => p (x::i) (y::j)) + flip u v (fun i j => p (y::i) (x::j))
  | _, _, p => p [] []
variable (A : Finset X) (f : X → ℕ)
theorem wt_add (p q : X → ℕ) :
    wt A f (fun x => p x + q x) = wt A f p + wt A f q := by
  simp [wt,mul_add,Finset.sum_add_distrib]
theorem wt_mul (p : X → ℕ) (b : ℕ) :
    wt A f (fun x => b * p x) = b * wt A f p := by
  unfold wt
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by dsimp; ac_rfl
theorem wt_const (b : ℕ) : wt A f (fun _ => b) = mass A f Set.univ * b := by
  rw [total,Finset.sum_mul]; rfl
theorem wt_mono (p q : X → ℕ) (hp : ∀ x ∈ A, p x ≤ q x) :
    wt A f p ≤ wt A f q :=
  Finset.sum_le_sum fun x hx => Nat.mul_le_mul_left _ (hp x hx)
theorem wt_comm (p : X → X → ℕ) :
    wt A f (fun x => wt A f (p x)) = wt A f (fun y => wt A f fun x => p x y) := by
  unfold wt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl
theorem avg_wt (l : ℕ) (p : X → List X → List X → ℕ) :
    avg A f l (fun u v => wt A f fun x => p x u v) =
      wt A f (fun x => avg A f l (p x)) := by
  induction l generalizing p with
  | zero => rfl
  | succ l ih =>
    simp only [avg,ih]
    rw [wt_comm A f (fun x y => wt A f fun z => avg A f l fun u v => p x (y::u) (z::v))]
    apply congrArg (wt A f)
    funext y
    exact wt_comm _ _ _
theorem avg_add (l : ℕ) (p q : List X → List X → ℕ) :
    avg A f l (fun u v => p u v + q u v) = avg A f l p + avg A f l q := by
  induction l generalizing p q with
  | zero => rfl
  | succ l ih => simp only [avg,ih,wt_add]
theorem exchange (l : ℕ) (p : List X → List X → ℕ) :
    avg A f l (fun u v => flip u v p) = 2^l * avg A f l p := by
  induction l generalizing p with
  | zero => simp [avg,flip]
  | succ l ih =>
    simp only [avg,flip,avg_add,ih,wt_add,wt_mul]
    let q := fun x y => avg A f l fun u v => p (x::u) (y::v)
    rw [← wt_comm A f q,pow_succ,mul_assoc, two_mul,Nat.mul_add]
theorem avg_le (l b : ℕ) (p : List X → List X → ℕ)
    (h : ∀ u v, List.length u = l → List.length v = l →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → p u v ≤ b) :
    avg A f l p ≤ (mass A f Set.univ)^(2*l) * b := by
  induction l generalizing p with
  | zero => simpa [avg] using h [] [] rfl rfl (by simp) (by simp)
  | succ l ih =>
    rw [avg, Nat.mul_succ, pow_add,pow_two, mul_comm (_^_),mul_assoc,mul_assoc,
      ← wt_const, ← wt_const]
    apply wt_mono
    intro x hx
    apply wt_mono
    intro y hy
    apply ih
    exact fun u v hu hv au av => h _ _ (by simp [hu]) (by simp [hv]) (by simp [hx]; exact au)
      (by simp [hy]; exact av)
def reward (r : X → Prop) [DecidablePred r] : List X → ℕ
  | [] => 1
  | x::u => (if r x then 2 else 1) * reward r u
theorem wt_reward (r : X → Prop) [DecidablePred r] (v : List X) :
    wt A f (fun y => reward r (y::v)) =
    (mass A f Set.univ + mass A f {y | r y}) * reward r v := by
  rw [total,mass_expand,← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : r y <;> simp [reward,h,mul_add,add_mul,two_mul]
theorem avg_low {m l : ℕ} (p : List X → List X → ℕ) (a b : ℕ)
    (rules : Y → X → Prop) [∀ y, DecidablePred (rules y)]
    (h : ∀ u : List X, u.length = l → (∀ x ∈ u, x ∈ A) →
      ∃ y, mass A f Set.univ ≤ m * mass A f {x | rules y x} ∧
      ∀ v, a * reward (rules y) v ≤ b * p u v) :
    (m+1)^l * (mass A f Set.univ)^(2*l) * a ≤ m^l * b * avg A f l p := by
  induction l generalizing p a b with
  | zero =>
    obtain ⟨y,_,le⟩ := h [] rfl (by simp)
    simpa [avg,reward] using le []
  | succ l ih =>
    let W := mass A f Set.univ
    let p' := fun x u v => wt A f fun y => p (x::u) (y::v)
    have bound (x : X) (hx : x ∈ A) :
        (m+1)^l * W^(2*l) * ((m+1)*W*a) ≤ m^l*(m*b)*avg A f l (p' x) := by
      apply ih
      intro u hu au
      obtain ⟨y,hy,le⟩ := h (x::u) (by simp [hu]) (by simp [hx]; exact au)
      refine ⟨y,hy,?_⟩
      intro v
      have ineq := wt_mono A f _ _ (fun z _ => le (z::v))
      rw [wt_mul, wt_mul, wt_reward] at ineq
      have small : (m+1)*W ≤ m*(W+mass A f {x | rules y x}) := by
        rw [Nat.add_mul,Nat.mul_add,one_mul]
        exact Nat.add_le_add_left hy _
      rw [Nat.mul_assoc m b]
      apply le_trans _ (Nat.mul_le_mul_left m ineq)
      apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right a small))
      exact le_of_eq (by unfold W; ac_rfl)
    have all := wt_mono A f _ _ bound
    rw [wt_const,wt_mul] at all
    have en : avg A f (l+1) p = wt A f (fun x => avg A f l (p' x)) := by
      simp only [p',avg,avg_wt]
    rw [en,pow_succ,Nat.mul_succ 2 l,pow_add _ (2*l) 2,pow_two,pow_succ m]
    unfold W at all
    apply le_trans _ (all.trans (le_of_eq (by ac_rfl)))
    exact le_of_eq (by ac_rfl)
theorem flip_sum (u v : List X) (D : Finset Y) (p : Y → List X → List X → ℕ) :
    flip u v (fun i j => ∑ y ∈ D, p y i j) = ∑ y ∈ D, flip u v (p y) := by
  induction u generalizing v p with
  | nil => simp [flip]
  | cons x u ih =>
    cases v <;> simp only [flip,ih,Finset.sum_add_distrib]
theorem flip_mul (u v : List X) (a : ℕ) (p : List X → List X → ℕ) :
    flip u v (fun i j => a * p i j) = a * flip u v p := by
  induction u generalizing v p with
  | nil => simp [flip]
  | cons x u ih =>
    cases v <;> simp only [flip,ih,mul_add]
variable [DecidableEq X]
def score (S : Finset X) (i j : List X) : ℕ :=
  if ∀ x ∈ i, x ∉ S then reward (· ∈ S) j else 0
theorem score_step (S : Finset X) (x y : X) (i j : List X) :
    score S (x::i) (y::j) =
      (if x ∈ S then 0 else if y ∈ S then 2 else 1) * score S i j := by
  unfold score
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
    by_cases h : ∀ a ∈ i, a ∉ S <;> simp [reward,hx,hy,h]
theorem flip_score (S : Finset X) (u v : List X) (len : v.length = u.length) :
    flip u v (score S) ≤ 2^u.length := by
  induction u generalizing v with
  | nil => simp [flip,score,reward]
  | cons x u ih =>
    cases v with
    | nil => simp at len
    | cons y v =>
      simp only [flip,score_step,flip_mul,List.length_cons,pow_succ]
      have := ih v (by simpa using len)
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx,hy] <;> omega
omit [DecidableEq X] in
theorem flip_mono (S : Finset X) (u v : List X) (same : u.length = v.length)
    (hu : ∀ x ∈ u, x ∈ S) (hv : ∀ x ∈ v, x ∈ S)
    (p q : List X → List X → ℕ)
    (h : ∀ i j : List X, i.length = u.length → (∀ x ∈ i, x ∈ S) →
      (∀ x ∈ j, x ∈ S) → p i j ≤ q i j) : flip u v p ≤ flip u v q := by
  induction u generalizing v p q with
  | nil => exact h [] [] rfl (by simp) (by simp)
  | cons x u ih =>
    cases v with
    | nil => simp at same
    | cons y v =>
      simp only [List.forall_mem_cons] at hu hv
      rw [flip,flip]
      apply Nat.add_le_add
      · exact ih v (by simpa using same) hu.2 hv.2 _ _ fun i j hi si sj => h _ _ (by simp [hi])
          (List.forall_mem_cons.mpr ⟨hu.1,si⟩) (List.forall_mem_cons.mpr ⟨hv.1,sj⟩)
      · exact ih v (by simpa using same) hu.2 hv.2 _ _ fun i j hi si sj => h _ _ (by simp [hi])
          (List.forall_mem_cons.mpr ⟨hv.1,si⟩) (List.forall_mem_cons.mpr ⟨hu.1,sj⟩)
theorem reward_restrict (S : Finset X) (r : X → Prop) [DecidablePred r]
    (j : List X) (hj : ∀ x ∈ j, x ∈ S) :
    reward r j = reward (· ∈ S.filter r) j := by
  induction j with
  | nil => rfl
  | cons x j ih =>
    rw [reward,reward,ih (List.forall_mem_cons.mp hj).2]
    simp [Finset.mem_filter,(List.forall_mem_cons.mp hj).1]
theorem flip_bound [DecidableEq Y] (B : Finset Y) (r : Y → X → Prop)
    [∀ y, DecidablePred (r y)] (k N l : ℕ)
    (tr : ∀ S ⊆ A, (B.image (fun y => S.filter (r y))).card < growth k N ((N+1)*S.card))
    (p : List X → List X → ℕ)
    (miss : ∀ i : List X, i.length = l → (∀ x ∈ i, x ∈ A) →
      ∃ y ∈ B, (∀ x ∈ i, ¬ r y x) ∧ ∀ j, p i j = reward (r y) j)
    (u v : List X) (hu : u.length = l) (hv : v.length = l)
    (au : ∀ x ∈ u, x ∈ A) (av : ∀ x ∈ v, x ∈ A) :
    flip u v p ≤ growth k N ((N+1)*(2*l)) * 2^l := by
  let S := u.toFinset ∪ v.toFinset
  let D := B.image (fun y => S.filter (r y))
  have sub : S ⊆ A := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact au x (List.mem_toFinset.mp h)
    · exact av x (List.mem_toFinset.mp h)
  have card : S.card ≤ 2*l := by
    have h := (Finset.card_union_le u.toFinset v.toFinset).trans
      (Nat.add_le_add u.toFinset_card_le v.toFinset_card_le)
    exact h.trans (by omega)
  have d : D.card ≤ growth k N ((N+1)*(2*l)) := (tr _ sub).le.trans
    (growth_mono _ _ (Nat.mul_le_mul_left _ card))
  apply le_trans (flip_mono S u v (hu.trans hv.symm) (fun _ hx => Finset.mem_union_left _ (List.mem_toFinset.mpr hx))
    (fun _ hx => Finset.mem_union_right _ (List.mem_toFinset.mpr hx))
    p (fun i j => ∑ a ∈ D, score a i j) ?_)
  · rw [flip_sum]
    have h := Finset.sum_le_card_nsmul D (fun a => flip u v (score a)) (2^l)
      (fun a _ => hu ▸ flip_score a u v (hv.trans hu.symm))
    exact h.trans (by simpa using Nat.mul_le_mul_right (2^l) d)
  · intro i j hi si sj
    obtain ⟨y,hy,hm,he⟩ := miss i (hi.trans hu) (fun x hx => sub (si x hx))
    have hn : ∀ x ∈ i, x ∉ S.filter (r y) := fun x hx h => hm x hx (Finset.mem_filter.mp h).2
    apply le_trans _ (Finset.single_le_sum (f:= fun a => score a i j) (fun _ _ => Nat.zero_le _)
      (show S.filter (r y) ∈ D from Finset.mem_image_of_mem _ hy))
    rw [he,score,if_pos hn,reward_restrict S _ j sj]
theorem enough (k N m l : ℕ)
    (room : m^l * growth k N ((N+1)*(2*l)) < (m+1)^l) :
    NetBound k N m l := by
  classical
  intro X Y _ _ A B r _ tr f pos
  by_contra! hn
  have bad (i : List X) : ∃ y ∈ B, mass A f Set.univ ≤ m * mass A f {x | r y x} ∧
      ∀ x ∈ i, ¬ r y x ∨ x ∉ A ∨ i.length ≠ l := by
    let S := if i.length = l then i.toFinset ∩ A else ∅
    have sub : S ⊆ A := by unfold S; split; exact Finset.inter_subset_right; exact Finset.empty_subset _
    have len : S.card ≤ l := by
      unfold S; split
      · exact (Finset.card_le_card Finset.inter_subset_left).trans (i.toFinset_card_le.trans
          (by omega))
      · simp
    obtain ⟨y,hy,hm,h⟩ := hn S sub len
    refine ⟨y,hy,hm,fun x hx => ?_⟩
    by_cases ax : x ∈ A
    · by_cases hi : i.length = l
      · exact Or.inl (h x (by simp [S,hi,hx,ax]))
      exact Or.inr (Or.inr hi)
    exact Or.inr (Or.inl ax)
  choose y hb hm miss using bad
  let p := fun i => reward (r (y i))
  have upper := avg_le A f l (growth k N ((N+1)*(2*l)) * 2^l) (fun u v => flip u v p)
    (flip_bound A B r k N l tr p (fun i hi si =>
      ⟨y i,hb i,fun x hx => (miss i x hx).resolve_right
        (not_or.mpr ⟨not_not.mpr (si x hx),not_not.mpr hi⟩),fun _ => rfl⟩))
  have lower := avg_low A f (m := m) (l := l) p 1 1 r (fun i _ _ => ⟨y i,hm i,fun _ => le_rfl⟩)
  rw [exchange,mul_comm _ (2^l),← mul_assoc,mul_comm _ (2^l),mul_assoc] at upper
  have cap := le_of_mul_le_mul_left upper (Nat.pow_pos (by decide : 0 < 2))
  rw [mul_one,mul_one] at lower
  have end' := lower.trans (Nat.mul_le_mul_left _ cap)
  rw [mul_comm (mass A f Set.univ ^ _),← mul_assoc] at end'
  exact (Nat.mul_lt_mul_of_pos_right room (Nat.pow_pos pos : 0 < mass A f Set.univ ^ (2*l))).not_ge end'
theorem chooseBound (a r : ℕ) : a.choose r ≤ (a+1)^r := by
  induction a generalizing r with
  | zero => cases r <;> simp
  | succ a ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.choose_succ_succ,pow_succ (a+1+1), Nat.mul_succ, add_comm]
      apply Nat.add_le_add
      · exact (ih (r+1)).trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) r))
      · exact (ih r).trans (Nat.pow_le_pow_left (by omega) r)
theorem exp_big (c b z : ℕ) : ∃ j ≥ z, c*j^b < 2^j := by
  induction b generalizing z with
  | zero =>
    refine ⟨c+z,by omega,?_⟩
    rw [pow_zero,mul_one]
    exact lt_of_le_of_lt (Nat.le_add_right _ _) Nat.lt_two_pow_self
  | succ b ih =>
    obtain ⟨j,hj,h⟩ := ih (z + b + 1)
    refine ⟨4*j,by omega,?_⟩
    rw [mul_pow,pow_succ j,show 4 = 2^2 by decide,← pow_mul]
    calc
      _ = (c*j^b)*j * 2^(2*(b+1)) := by ac_rfl
      _ < 2^j*2^j * 2^(2*(b+1)) := by
        exact Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_lt_of_le h Nat.lt_two_pow_self.le (by omega)) (Nat.pow_pos (by decide))
      _ ≤ _ := by
        rw [← pow_add,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
theorem majorant (k N m : ℕ) :
    ∃ c b : ℕ, ∀ j : ℕ, 0 < j → growth k N ((N+1)*(2*(m*j))) ≤ c * j^b := by
  let D := dimBound k N
  let u := (N+1)*(2*m)
  let d := (u+1)^D
  refine ⟨(k+D*d+1)^k,D*k,?_⟩
  intro j hj
  have sum : sauer ((N+1)*(2*(m*j))) D ≤ D * (d * j^D) := by
    rw [show (N+1)*(2*(m*j))=u*j by unfold u; ac_rfl]
    have ub (i : ℕ) (hi : i ∈ Finset.range D) : (u*j).choose i ≤ d*j^D := by
      have h := Finset.mem_range.mp hi
      apply (chooseBound (u*j) i).trans
      unfold d
      rw [← mul_pow]
      apply (Nat.pow_le_pow_left (show u*j+1 ≤ (u+1)*j by rw [Nat.succ_mul]; omega) i).trans
      exact Nat.pow_le_pow_right (by exact Nat.mul_pos (Nat.succ_pos _) hj) h.le
    simpa [sauer] using Finset.sum_le_card_nsmul _ _ _ ub
  unfold growth
  apply (chooseBound _ _).trans
  rw [pow_mul,← mul_pow]
  apply Nat.pow_le_pow_left
  have h1 : 1 ≤ j^D := Nat.pow_pos hj
  have h2 := Nat.mul_le_mul_left k h1
  rw [Nat.add_mul (k+D*d) 1, Nat.add_mul k (D*d),Nat.mul_assoc D,one_mul]
  unfold D at *
  omega
end Net
theorem epsilonNet : EpsilonNet := by
  intro k N m hm
  obtain ⟨c,b,h⟩ := Net.majorant k N m
  obtain ⟨j,hj,hj'⟩ := Net.exp_big c b 1
  have pw : 2*m^m ≤ (m+1)^m := by
    apply le_of_mul_le_mul_left _ hm
    rw [← mul_assoc,mul_comm m 2,two_mul]
    exact lowerPow m m
  refine ⟨m*j,Nat.mul_pos hm hj,Net.enough _ _ _ _ ?_⟩
  have le := Nat.pow_le_pow_left pw j
  rw [mul_pow,← pow_mul,← pow_mul] at le
  rw [mul_comm]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (h j hj) hj')
    (Nat.pow_pos hm)) le
theorem sampling [Fintype W] (ht : T.IsTree) (k n : ℕ) (hn : 0 < n) :
    ∃ l : ℕ, 0 < l ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V), ¬ T ⊴ G →
      G.cliqueNum ≤ k → ∀ (C : Finset V) (w : Set V → ℕ),
      w ∅ = 0 → Monotone w → (∀ S U, w (S ∪ U) ≤ w S + w U) →
      0 < w C → Sampler G C w (Fintype.card W) n l :=
  lemma19 ht k n hn epsilonNet
end Sampling
end GS
end Mod_Sampling

section Mod_Shadow
namespace GS
namespace Shadow
open SimpleGraph Sampling
variable {W V : Type} {T : SimpleGraph W} {G : SimpleGraph V}
inductive Plan (T : SimpleGraph W) : W → Set W → Prop
| point (x : W) : Plan T x {x}
| join {x y : W} {S U : Set W} (left : Plan T x S) (right : Plan T y U)
    (dis : Disjoint S U)
    (cross : ∀ u ∈ S, ∀ v ∈ U, T.Adj u v ↔ u = x ∧ v = y) :
    Plan T x (S ∪ U)
theorem root_mem {x : W} {S : Set W} (t : Plan T x S) : x ∈ S := by
  induction t with
  | point => exact rfl
  | join _ _ _ _ a _ => exact Or.inl a
theorem cut {x y : W} (ht : T.IsAcyclic) (h : T.Adj x y) :
    ∃ A : Set W, x ∈ A ∧ y ∉ A ∧ ∀ u ∈ A, ∀ v ∉ A, T.Adj u v ↔ u = x ∧ v = y := by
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
    ∃ A ⊆ S, Plan T x A ∧ ∀ u ∈ A, ∀ v ∈ S, T.Adj u v → v ∈ A := by
  classical
  by_cases a : ∃ y ∈ S, T.Adj x y
  · obtain ⟨y,hy,h⟩ := a
    obtain ⟨C,cx,cy,cc⟩ := cut ht h
    have sa : (S ∩ C).ncard < S.ncard := Set.ncard_lt_ncard
      ⟨Set.inter_subset_left, fun e => cy (e hy).2⟩
    have sb : (S \ C).ncard < S.ncard := Set.ncard_lt_ncard
      ⟨Set.sdiff_subset, fun e => (e hx).2 cx⟩
    obtain ⟨A,ha,pa,ea⟩ := component ht (S ∩ C) x ⟨hx,cx⟩
    obtain ⟨B,hb,pb,eb⟩ := component ht (S \ C) y ⟨hy,cy⟩
    refine ⟨A ∪ B,Set.union_subset (ha.trans Set.inter_subset_left)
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
  · refine ⟨{x}, Set.singleton_subset_iff.mpr hx, .point x, ?_⟩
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
structure CopyOn (T : SimpleGraph W) (G : SimpleGraph V) (S : Set W) (f : W → V) : Prop where
  inj : Set.InjOn f S
  adj : ∀ u ∈ S, ∀ v ∈ S, G.Adj (f u) (f v) ↔ T.Adj u v
def Far (G : SimpleGraph V) (E : Set V) (x : V) := ∀ y ∈ E, ¬ Near G y x
theorem glue {S U : Set W} {x y : W} {f g : W → V}
    (ha : CopyOn T G S f) (hb : CopyOn T G U g)
    (dis : Disjoint S U) (cross : ∀ u ∈ S, ∀ v ∈ U, T.Adj u v ↔ u = x ∧ v = y)
    (edge : G.Adj (f x) (g y))
    (miss : ∀ u ∈ S, ∀ v ∈ U, u ≠ x ∨ v ≠ y → ¬ Near G (f u) (g v)) :
    ∃ j, CopyOn T G (S ∪ U) j ∧ Set.EqOn j f S ∧ Set.EqOn j g U := by
  classical
  let j := fun u => if u ∈ S then f u else g u
  have a : Set.EqOn j f S := fun _ hu => if_pos hu
  have b : Set.EqOn j g U := fun _ hu => if_neg (Set.disjoint_right.mp dis hu)
  have c (u) (hu : u ∈ S) (v) (hv : v ∈ U) :
      j u ≠ j v ∧ (G.Adj (j u) (j v) ↔ T.Adj u v) := by
    rw [a hu,b hv,cross u hu v hv]
    by_cases h : u = x ∧ v = y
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
    (q : V) (good : V → Prop) (E : Set V) (N : ℕ) (room : E.ncard + U.ncard ≤ N)
    (put : ∀ z B, Plan T z B → B.ncard < U.ncard →
      ∀ D : Set V, D.ncard ≤ N → (∀ v ∈ D, good v) →
      ∃ g, CopyOn T G B g ∧ G.Adj q (g z) ∧
        (∀ v ∈ B, good (g v) ∧ Far G D (g v)) ∧
        ∀ v ∈ B, v ≠ z → ¬ Near G q (g v))
    (ge : ∀ v ∈ E, good v) :
    ∃ f, CopyOn T G U f ∧ f y = q ∧ ∀ v ∈ U, v ≠ y → good (f v) ∧ Far G E (f v) := by
  classical
  induction t with
  | point y => exact ⟨_,singletonCopy T G y q,rfl,fun _ h ne => (ne h).elim⟩
  | @join y z A B ta tb dis cross ih _ =>
    have ca := Set.ncard_lt_ncard (show A ⊂ A ∪ B from
      ⟨Set.subset_union_left,fun he => Set.disjoint_left.mp dis
        (he (Or.inr (root_mem tb))) (root_mem tb)⟩)
    have cb := Set.ncard_lt_ncard (show B ⊂ A ∪ B from
      ⟨Set.subset_union_right,fun he => Set.disjoint_left.mp dis
        (root_mem ta) (he (Or.inl (root_mem ta)))⟩)
    obtain ⟨f,hf,eq,hg⟩ := ih (by omega) (fun z B t h => put z B t (h.trans ca))
    let D := E ∪ f '' (A \ {y})
    have dn : D.ncard ≤ N := by
      have hd : (f '' (A \ {y})).ncard ≤ A.ncard :=
        (Set.ncard_image_le (s := A \ {y}) (f := f)).trans (Set.ncard_le_ncard Set.sdiff_subset)
      exact (Set.ncard_union_le _ _).trans (by omega)
    have gd : ∀ v ∈ D, good v := by
      rintro v (h|⟨u,hu,rfl⟩)
      · exact ge v h
      · exact (hg u hu.1 hu.2).1
    obtain ⟨g,hg',edge,safe,away⟩ := put z B tb cb D dn gd
    have miss : ∀ u ∈ A, ∀ v ∈ B, u ≠ y ∨ v ≠ z → ¬ Near G (f u) (g v) := by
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
  mu : Set V → Set V → ℕ
  empty : ∀ Z, mu ∅ Z = 0
  empty' : ∀ Q, mu Q ∅ = 0
  mono : ∀ {Q Q' Z Z'}, Q ⊆ Q' → Z ⊆ Z' → mu Q Z ≤ mu Q' Z'
  sub : ∀ Q A B, mu Q (A ∪ B) ≤ mu Q A + mu Q B
  sub' : ∀ A B Z, mu (A ∪ B) Z ≤ mu A Z + mu B Z
  sep : Disjoint C D
  indep : G.IsIndepSet C
def Pair.trim (p : Pair G) (Q Z : Set V) (hq : Q ⊆ p.C) (hz : Z ⊆ p.D) : Pair G :=
  { p with
    C := Q
    D := Z
    sep := p.sep.mono hq hz
    indep := G.isIndepSet_iff.mpr ((G.isIndepSet_iff.mp p.indep).mono hq) }
def Pair.total (p : Pair G) := p.mu p.C p.D
def Pair.atRow (p : Pair G) (x : V) := p.C ∩ G.neighborSet x
def Pair.value (p : Pair G) (x : V) := p.mu (p.atRow x) p.D
structure World (G : SimpleGraph V) (a : ℕ) where
  ok : Pair G → Prop
  trim : ∀ p, ok p → ∀ Q Z hq hz, ok (p.trim Q Z hq hz)
  point : ∀ p, ok p → ∀ x ∈ p.C, p.mu {x} p.D ≤ a
  cost : ∀ p, ok p → ∀ F : Set V, p.mu p.C {y | y ∈ p.D ∧ ¬ Far G F y} ≤ F.ncard * a
structure System (T : SimpleGraph W) (a : ℕ) where
  I : Type
  g : I → Graph
  free : ∀ i, ¬ T ⊴ (g i).G
  w : ∀ i, World (g i).G a
  large : ∀ m, ∃ i p, (w i).ok p ∧ m < p.total
  second : ∀ b m : ℕ, ∃ n : ℕ, ∀ i p, (w i).ok p → n < p.total →
    ∀ F : Set (g i).V, F.ncard ≤ b →
      ∃ q, (w i).ok q ∧ m < q.total ∧ q.D ⊆ p.D ∧
        (∀ y ∈ q.C, y ∉ p.C ∧ Far (g i).G F y) ∧
        (∀ Z ⊆ q.D, q.mu q.C Z ≤ p.mu p.C Z)
variable {a : ℕ}
def Conclusion (L : System T a) : Prop :=
  ∃ b, ∀ m, ∃ i p, (L.w i).ok p ∧ m < p.total ∧ ∀ x ∈ p.D, p.value x ≤ b
theorem light (L : System T a) (bad : ¬ Conclusion L) (b : ℕ) :
    ∃ m, ∀ i p, (L.w i).ok p →
      p.mu p.C {x | x ∈ p.D ∧ p.value x ≤ b} ≤ m := by
  classical
  unfold Conclusion at bad
  push Not at bad
  obtain ⟨m,hm⟩ := bad b
  refine ⟨m,?_⟩
  intro i p hp
  let Z := {x | x ∈ p.D ∧ p.value x ≤ b}
  have hz : Z ⊆ p.D := fun _ h => h.1
  by_contra! h
  obtain ⟨x,hx,e⟩ := hm i _ ((L.w i).trim p hp p.C Z (Set.Subset.refl _) hz) h
  exact e.not_ge ((p.mono (Set.Subset.refl _) hz).trans hx.2)
theorem doubleRows (L : System T a) (bad : ¬ Conclusion L) (b m : ℕ) :
    ∃ n, ∀ i p, (L.w i).ok p → n < p.total → ∀ F : Set (L.g i).V, F.ncard ≤ b →
      ∃ x P Q, (L.w i).ok P ∧ (L.w i).ok Q ∧ m < P.total ∧ m < Q.total ∧
        Far (L.g i).G F x ∧ P.C ⊆ p.C ∧
        (∀ u ∈ P.C, (L.g i).G.Adj x u) ∧
        (∀ v ∈ Q.C, (L.g i).G.Adj x v ∧ v ∉ p.C ∧ Far (L.g i).G F v) := by
  classical
  obtain ⟨t,ht⟩ := light L bad m
  obtain ⟨n,hn⟩ := L.second b (t+t+b*a)
  refine ⟨n,?_⟩
  intro i p hp size F hf
  obtain ⟨q,hq,large,sub,sep,dom⟩ := hn i p hp size F hf
  have ex : ∃ x ∈ q.D, Far (L.g i).G F x ∧ m < p.value x ∧ m < q.value x := by
    let A := {x | x ∈ q.D ∧ p.value x ≤ m}
    let B := {x | x ∈ q.D ∧ q.value x ≤ m}
    let R := {x | x ∈ q.D ∧ ¬ Far (L.g i).G F x}
    have ca : q.mu q.C A ≤ t := (dom A fun _ h => h.1).trans
      ((p.mono (Set.Subset.refl _) (show A ⊆ {x | x ∈ p.D ∧ p.value x ≤ m} from
        fun _ h => ⟨sub h.1,h.2⟩)).trans (ht i p hp))
    have cb : q.mu q.C B ≤ t := ht i q hq
    have cr : q.mu q.C R ≤ b*a := ((L.w i).cost q hq F).trans (Nat.mul_le_mul_right _ hf)
    by_contra! no
    have cover : q.D ⊆ (A ∪ B) ∪ R := by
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
  ∀ i p, (L.w i).ok p → 0 < p.total →
    ∀ C : Finset (L.g i).V, ↑C = p.C →
    Sampler (L.g i).G C (fun S => p.mu S p.D) (Nat.card W) (4*(Nat.card W+1)) l
theorem near_symm {x y : V} (h : Near G x y) : Near G y x := h.imp Eq.symm Adj.symm
theorem mass_sub (C : Finset V) (π : V → ℕ) {S U : Set V} (sub : S ⊆ U) :
    mass C π S ≤ mass C π U := by
  classical
  apply Finset.sum_le_sum_of_subset
  intro x hx
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,sub (Finset.mem_filter.mp hx).2⟩
theorem mass_union (C : Finset V) (π : V → ℕ) (S U : Set V) :
    mass C π (S ∪ U) ≤ mass C π S + mass C π U := by
  classical
  unfold mass
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  split_ifs <;> simp_all
theorem mass_avoid [Finite V] (G : SimpleGraph V) (C : Finset V) (π : V → ℕ)
    (n : ℕ) (E : Set V)
    (thin : ∀ x ∈ E, n * mass C π {v | Near G x v} < mass C π Set.univ) :
    n * mass C π {v | ¬ Far G E v} ≤ E.ncard * mass C π Set.univ := by
  classical
  have hfin := Set.toFinite E
  induction E, hfin using Set.Finite.induction_on with
  | empty => simp [Far,mass]
  | @insert x E hx _ ih =>
    rw [Set.ncard_insert_of_notMem hx, Nat.succ_mul]
    have su : {v | ¬ Far G (insert x E) v} ⊆ {v | ¬ Far G E v} ∪ {v | Near G x v} := by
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
    ∃ D : Set (L.g i).V, D.ncard ≤ l ∧
      ∃ good : (L.g i).V → Prop, (∀ v ∈ p.C, good v) ∧
        (∀ v, Far (L.g i).G D v → good v) ∧
        ∀ u, ∃ side : Prop, ∀ E : Set (L.g i).V, E.ncard ≤ Nat.card W →
          (∀ v ∈ E, good v) → ∃ A ⊆ p.C, m < p.mu A p.D ∧
            ∀ v ∈ A, Far (L.g i).G E v ∧ (Near (L.g i).G u v ↔ side) := by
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
    have sub : p.C ∩ {x | Near G v x} ⊆ {v} := by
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
    have part : ∃ s : Prop, M ≤ 2 * mass C π {v | Near G u v ↔ s} := by
      have sub : (Set.univ : Set (L.g i).V) ⊆
          {v | Near G u v ↔ True} ∪ {v | Near G u v ↔ False} := by
        intro v _; simp; tauto
      have le : M ≤ _ := (mass_sub C π sub).trans (mass_union _ _ _ _)
      by_cases h : M ≤ 2 * mass C π {v | Near G u v ↔ True}
      · exact ⟨True,h⟩
      exact ⟨False,by omega⟩
    obtain ⟨s,hs⟩ := part
    refine ⟨s,?_⟩
    intro E he hg
    let R := {v | Far G E v ∧ (Near G u v ↔ s)}
    have heavy : M ≤ n * mass C π R := by
      have sub : {v | Near G u v ↔ s} ⊆ R ∪ {v | ¬ Far G E v} :=
        fun v hv => or_iff_not_imp_right.mpr fun h => ⟨not_not.mp h,hv⟩
      have le := Nat.mul_le_mul_left n ((mass_sub C π sub).trans (mass_union _ _ _ _))
      rw [Nat.mul_add] at le
      have err : n * mass C π {v | ¬ Far G E v} ≤ N*M :=
        (mass_avoid G C π n E hg).trans (Nat.mul_le_mul_right _ he)
      have mul := Nat.mul_le_mul_left n hs
      rw [← Nat.mul_assoc n 2, Nat.mul_comm n 2, Nat.mul_assoc 2 n] at mul
      have eq : n*M = 4*(N*M+M) := by unfold n; rw [Nat.mul_assoc 4, Nat.succ_mul N]
      omega
    have rep : ∃ P Q : Finset (L.g i).V, P.card + Q.card ≤ N+1 ∧ region G P Q = R := by
      let A := (Set.toFinite E).toFinset
      have ca : A.card ≤ N := by simpa [A,Set.ncard_eq_toFinset_card E (Set.toFinite E)] using he
      by_cases h : s
      · exact ⟨{u},A,by simp; omega,by ext; simp [region,R,Far,A,h,and_comm]⟩
      refine ⟨∅,insert u A,by simp; exact (Finset.card_insert_le _ _).trans (by omega),?_⟩
      ext; simp [region,R,Far,A,h,and_comm]
    obtain ⟨P,Q,hcard,eq⟩ := rep
    have bound := high P Q hcard
    rw [eq] at bound
    refine ⟨p.C ∩ R,Set.inter_subset_left,?_,fun _ h => h.2⟩
    exact lt_of_not_ge fun h => big.not_ge ((bound heavy).le.trans
      (Nat.mul_le_mul_left _ (h.trans (Nat.le_add_right _ _))))
def Force (L : System T a) (n b m : ℕ) : Prop :=
  ∀ x S, Plan T x S → S.ncard ≤ n → ∀ i p, (L.w i).ok p → m < p.total →
    ∀ F : Set (L.g i).V, F.ncard ≤ b → ∃ f, CopyOn T (L.g i).G S f ∧ f x ∈ p.C ∧
      ∀ v ∈ S, v ≠ x → Far (L.g i).G F (f v)
theorem force [Finite W] (L : System T a) (bad : ¬ Conclusion L)
    {l : ℕ} (sam : Samples L l) (n b : ℕ) : ∃ m, Force L n b m := by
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
      have bound : (A ∪ B).ncard ≤ N := Set.ncard_le_card _
      obtain ⟨q,P,Q,okP,okQ,sp,sq,qf,sub,ap,aq⟩ := ht i p hp total F hf
      obtain ⟨D,hd,good,gq,gd,split⟩ := robust L sam i Q okQ m
        (lt_of_le_of_lt (le_max_right _ _) sq)
      let G := (L.g i).G
      let U := insert q (F ∪ D)
      have cu : U.ncard ≤ b+l+1 := (Set.ncard_insert_le _ _).trans
        (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans (Nat.add_le_add hf hd)) _)
      obtain ⟨f,cf,fx,away⟩ := hm x A ta (by omega) i P okP
        (lt_of_le_of_lt (le_max_left _ _) sp) U (by omega)
      let E := f '' (A \ {x})
      have ce : E.ncard ≤ A.ncard := (Set.ncard_image_le (s := A \ {x}) (f := f)).trans
        (Set.ncard_le_ncard Set.sdiff_subset)
      have farE : ∀ v ∈ E, Far G U v := by
        rintro v ⟨u,hu,rfl⟩
        exact away u hu.1 hu.2
      have safeE : ∀ v ∈ E, good v :=
        fun v hv => gd v fun w hw => farE v hv w (Or.inr (Or.inr hw))
      obtain ⟨side,rich⟩ := split (f x)
      have pick (z : W) (R : Set W) (tr : Plan T z R) (cr : R.ncard ≤ n)
          (J : Set (L.g i).V) (cj : J.ncard ≤ N) (gj : ∀ v ∈ J, good v) :
          ∃ g, CopyOn T G R g ∧ G.Adj q (g z) ∧ (G.Adj (f x) (g z) ↔ side) ∧
            f x ≠ g z ∧
            (∀ v ∈ R, good (g v) ∧ Far G F (g v) ∧ Far G J (g v)) ∧
            ∀ v ∈ R, v ≠ z → ¬ Near G q (g v) ∧ ¬ Near G (f x) (g v) := by
        obtain ⟨H,hs,hbig,hr⟩ := rich J cj gj
        let Z := insert (f x) (U ∪ J)
        have cz : Z.ncard ≤ b+l+1+N+1 := (Set.ncard_insert_le _ _).trans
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
      have graft : ∃ g, CopyOn T G B g ∧ G.Adj (f x) (g y) ∧
          (∀ v ∈ B, Far G F (g v) ∧ Far G E (g v)) ∧
          ∀ v ∈ B, v ≠ y → ¬ Near G (f x) (g v) := by
        by_cases hs : side
        · obtain ⟨g,cg,_,test,_,hg,extra⟩ := pick y B tb (by omega) E (by omega) safeE
          exact ⟨g,cg,test.mpr hs,fun v hv => (hg v hv).2,fun v hv ne => (extra v hv ne).2⟩
        · let ok := fun v => good v ∧ Far G F v ∧ ¬ Near G (f x) v
          have make : ∀ z R, Plan T z R → R.ncard < B.ncard →
              ∀ J : Set (L.g i).V, J.ncard ≤ N → (∀ v ∈ J, ok v ∨ v ∈ E) →
              ∃ g, CopyOn T G R g ∧ G.Adj q (g z) ∧
              (∀ v ∈ R, (ok (g v) ∨ g v ∈ E) ∧ Far G J (g v)) ∧
              ∀ v ∈ R, v ≠ z → ¬ Near G q (g v) := by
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
          obtain ⟨g,cg,gy,hg⟩ := assemble tb q (fun v => ok v ∨ v ∈ E) E N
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
      have miss : ∀ u ∈ A, ∀ v ∈ B, u ≠ x ∨ v ≠ y → ¬ Near G (f u) (g v) := by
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
    (clique : ∀ i, (L.g i).G.cliqueNum ≤ k) (net : EpsilonNet) : Conclusion L := by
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
end Mod_Shadow

section Mod_Capture
namespace GS
open SimpleGraph Shadow Sampling
open scoped Classical
noncomputable section
variable {p : BipHost} {j : Stage p} {a s : ℕ}
def Stage.reach (j : Stage p) (Q : Set p.V) :=
  {y | ∃ x ∈ Q, p.g.G.Adj x y ∧ Disjoint (j.J x) (j.J y)}
def BipHost.ends (p : BipHost) (P : p.Edges) : Set p.V :=
  {v | ∃ z ∈ P, z.1 = v ∨ z.2 = v}
theorem side_cost (p : BipHost) {P : p.Edges} (sub : P ⊆ p.all)
    (mass : p.limited a) (v : p.V) :
    p.μ P (p.g.G.neighborSet v) ≤ a+1 := by
  let L := fun y : p.V => if p.side y = p.side v ∨ p.g.G.Adj v y then
    ({()} : Finset Unit) else ∅
  refine (eta_le _ _ _).mpr ⟨Unit,L,?_,?_,?_⟩
  · intro y; unfold L; split <;> simp
  · intro u
    refine ⟨!p.side v,le_trans (p.mono _ ?_) ((mass (!p.side v) v).trans (Nat.le_succ a))⟩
    rintro y ⟨hy,hmem⟩
    refine ⟨hy,?_⟩
    by_contra hn
    have ne : p.side y ≠ p.side v := by rw [hy]; simp
    simp [L,hn,ne] at hmem
  · rintro ⟨x,y⟩ ⟨hz,ht⟩
    have e : p.g.G.Adj x y := sub hz
    change p.g.G.Adj v x ∨ p.g.G.Adj v y at ht
    apply Finset.not_disjoint_iff.mpr
    rcases ht with h|h
    · have he := boolMatch (p.split e) (p.split h.symm)
      exact ⟨(),by simp [L,h],by simp [L,he]⟩
    · have he := boolMatch (p.split e.symm) (p.split h.symm)
      exact ⟨(),by simp [L,he],by simp [L,h]⟩
theorem mu_far (p : BipHost) {P : p.Edges} (sub : P ⊆ p.all)
    (mass : p.limited a) (F : Set p.V) :
    p.μ P {x | ¬ Far p.g.G F x} ≤ F.ncard * ((a+1)+(a+1)) := by
  have hfin : F.Finite := Set.toFinite _
  induction F, hfin using Set.Finite.induction_on with
  | empty =>
    have e : {x | ¬ Far p.g.G ∅ x} = ∅ := by ext; simp [Far]
    rw [e,mu_empty]; omega
  | @insert v F hv h ih =>
    let X := {x | ¬ Far p.g.G F x}
    have cov : {x | ¬ Far p.g.G (insert v F) x} ⊆ X ∪ ({v} ∪ p.g.G.neighborSet v) := by
      intro x hx
      apply or_iff_not_imp_left.mpr
      intro hn
      by_contra hc
      apply hx
      rintro y (rfl|hy)
      · exact fun e => hc (e.imp Eq.symm id)
      · exact not_not.mp (show ¬ x ∈ X from hn) y hy
    rw [Set.ncard_insert_of_notMem hv,Nat.succ_mul]
    exact (mu_mono (Set.Subset.refl _) cov).trans ((mu_subadd _ _ _ _).trans
      (Nat.add_le_add ih ((mu_subadd _ _ _ _).trans
        (Nat.add_le_add (mu_point p sub mass v) (side_cost p sub mass v)))))
structure Bridge (j : Stage p) (d : Bool) (P : p.Edges) (q : Pair p.g.G) : Prop where
  sub : P ⊆ j.F
  source : ∀ x ∈ q.C, x ∈ j.ends ∧ p.side x ≠ d ∧ x ∉ p.ends P
  target : ∀ x ∈ q.D, p.side x = d
  val : ∀ Q Z, q.mu Q Z = p.μ P (Z ∩ j.reach Q)
def bridgeWorld (j : Stage p) (d : Bool) (mass : p.limited a) :
    World p.g.G ((a+1)+(a+1)) where
  ok q := ∃ P, Bridge j d P q
  trim := by
    rintro q ⟨P,h⟩ Q Z hQ hZ
    exact ⟨P,h.sub,fun x hx => h.source x (hQ hx),fun x hx => h.target x (hZ hx),h.val⟩
  point := by
    rintro q ⟨P,h⟩ x _
    rw [h.val]
    refine le_trans (mu_mono (Set.Subset.refl _) ?_) ((side_cost p (h.sub.trans j.sub)
      mass x).trans (Nat.le_add_right _ _))
    rintro y ⟨_,u,hu,e,_⟩
    change u = x at hu
    subst u; exact e
  cost := by
    rintro q ⟨P,h⟩ F
    rw [h.val]
    refine le_trans (mu_mono (Set.Subset.refl _) ?_)
      (mu_far p (h.sub.trans j.sub) mass F)
    exact fun _ hx => hx.1.2
def bridgePair (j : Stage p) (d : Bool) (P : p.Edges) (C D : Set p.V)
    (sc : ∀ x ∈ C, p.side x ≠ d) (sd : ∀ y ∈ D, p.side y = d) : Pair p.g.G where
  C := C
  D := D
  mu Q Z := p.μ P (Z ∩ j.reach Q)
  empty := by intro Z; simp [Stage.reach,mu_empty]
  empty' := by intro Q; simp [mu_empty]
  mono := by
    intro Q Q' Z Z' hQ hZ
    apply mu_mono (Set.Subset.refl _)
    rintro y ⟨hy,x,hx,e,dis⟩
    exact ⟨hZ hy,x,hQ hx,e,dis⟩
  sub := by
    intro Q A B
    rw [Set.union_inter_distrib_right]
    apply mu_subadd
  sub' := by
    intro A B Z
    have eq : j.reach (A ∪ B) = j.reach A ∪ j.reach B := by
      ext y; simp [Stage.reach,or_and_right,exists_or]
    rw [eq,Set.inter_union_distrib_left]
    apply mu_subadd
  sep := Set.disjoint_left.mpr fun x hx hy => sc x hx (sd x hy)
  indep := p.g.G.isIndepSet_iff.mpr fun x hx y hy _ e =>
    p.split e (boolMatch (sc x hx).symm (sc y hy).symm)
structure Seed (j : Stage p) (d : Bool) (P : p.Edges) where
  Q : p.Edges
  sub : Q ⊆ P
  C : Set p.V
  source : ∀ x ∈ C, x ∈ p.ends P ∧ p.side x ≠ d ∧ x ∉ p.ends Q
  covers : ∀ z ∈ Q, (z.1 ∈ targets p d (j.reach C) ∨ z.2 ∈ targets p d (j.reach C))
def StageEligible (j : Stage p) := ∀ z ∈ j.F, Disjoint (j.J z.1) (j.J z.2)
def SeedSupply (allowed : BipHost → Prop) :=
  ∀ d s m, ∃ n, ∀ p, allowed p → ∀ j : Stage p, j.ok s → StageEligible j →
    ∀ P ⊆ j.F, n < p.η P → ∃ b : Seed j d P, m < p.η b.Q
variable {d : Bool} {P : p.Edges}
def Seed.D (b : Seed j d P) :=
  p.ends b.Q ∩ targets p d (j.reach b.C)
def Seed.pair (b : Seed j d P) :=
  bridgePair j d b.Q b.C b.D (fun x hx => (b.source x hx).2.1) (fun _ hy => hy.2.1)
theorem seed_ok (b : Seed j d P) (sub : P ⊆ j.F) (mass : p.limited a) :
    (bridgeWorld j d mass).ok b.pair := by
  refine ⟨b.Q,b.sub.trans sub,?_,fun _ h => h.2.1,fun _ _ => rfl⟩
  intro x hx
  obtain ⟨⟨z,hz,he⟩,hd,hn⟩ := b.source x hx
  exact ⟨⟨z,sub hz,he⟩,hd,hn⟩
theorem seed_size (b : Seed j d P) : p.η b.Q ≤ b.pair.total := by
  apply eta_mono
  intro z hz
  refine ⟨hz,?_⟩
  rcases b.covers z hz with h|h
  · exact Or.inl ⟨⟨⟨z,hz,Or.inl rfl⟩,h⟩,h.2⟩
  · exact Or.inr ⟨⟨⟨z,hz,Or.inr rfl⟩,h⟩,h.2⟩
theorem bridge_second (mass : p.limited a)
    {b m n : ℕ}
    (supply : ∀ P ⊆ j.F, n < p.η P → ∃ seed : Seed j d P, m < p.η seed.Q)
    (q : Pair p.g.G) (hq : (bridgeWorld j d mass).ok q)
    (big : n + b * ((a+1)+(a+1)) < q.total) (F : Set p.V) (small : F.ncard ≤ b) :
    ∃ q', (bridgeWorld j d mass).ok q' ∧ m < q'.total ∧ q'.D ⊆ q.D ∧
        (∀ y ∈ q'.C, y ∉ q.C ∧ Far p.g.G F y) ∧
        ∀ Z ⊆ q'.D, q'.mu q'.C Z ≤ q.mu q.C Z := by
  obtain ⟨R,hr⟩ := hq
  let U := q.D ∩ j.reach q.C
  let bad := {x | ¬ Far p.g.G F x}
  let P := p.touch R U \ p.touch R bad
  have pr : P ⊆ R := fun _ h => h.1.1
  have le : q.total ≤ p.η P + b * ((a+1)+(a+1)) := by
    have sub : p.touch R U ⊆ P ∪ p.touch R bad :=
      fun _ h => or_iff_not_imp_right.mpr fun hn => ⟨h,hn⟩
    rw [Pair.total,hr.val]
    exact (eta_mono sub).trans ((eta_subadd p _ _).trans
      (Nat.add_le_add le_rfl ((mu_far p (hr.sub.trans j.sub) mass F).trans
      (Nat.mul_le_mul_right _ small))))
  obtain ⟨seed,hseed⟩ := supply P (pr.trans hr.sub) (by omega)
  have tgt : seed.D ⊆ U := by
    rintro x ⟨⟨z,hz,eq⟩,hd,_⟩
    have hz' := seed.sub hz
    have ne := p.split (show p.g.G.Adj z.1 z.2 from j.sub (hr.sub hz'.1.1))
    rcases eq with rfl|rfl <;> rcases hz'.1.2 with hl|hr'
    · exact hl
    · exact (ne (hd.trans (hr.target _ hr'.1).symm)).elim
    · exact (ne ((hr.target _ hl.1).trans hd.symm)).elim
    · exact hr'
  refine ⟨seed.pair,seed_ok _ (pr.trans hr.sub) mass,hseed.trans_le (seed_size _),
    fun _ h => (tgt h).1,?_,?_⟩
  · intro y hy
    obtain ⟨⟨z,hz,eq⟩,_⟩ := seed.source _ hy
    refine ⟨fun h => (hr.source y h).2.2 ⟨z,pr hz,eq⟩,?_⟩
    by_contra hn
    apply hz.2
    refine ⟨pr hz,?_⟩
    rcases eq with rfl|rfl
    · exact Or.inl hn
    · exact Or.inr hn
  · intro Z hZ
    rw [hr.val]
    exact mu_mono (seed.sub.trans pr) (fun _ hx => ⟨hx.1,(tgt (hZ hx.1)).2⟩)
variable {W : Type} {T : SimpleGraph W}
def selectionSystem (ht : SeedSupply (BipFamily T a)) (d : Bool) (s : ℕ)
    (g : ℕ → BipHost) (f : ∀ i, Stage (g i))
    (hg : ∀ i, BipFamily T a (g i)) (ok : ∀ i, (f i).ok s)
    (elig : ∀ i, StageEligible (f i)) (big : ∀ i, i < (g i).η (f i).F) :
    System T ((a+1)+(a+1)) where
  I := ℕ
  g i := (g i).g
  free i := (hg i).1
  w i := bridgeWorld (f i) d (hg i).2
  large := by
    intro m
    obtain ⟨n,hn⟩ := ht d s m
    obtain ⟨b,hb⟩ := hn _ (hg n) _ (ok n) (elig n) _ (Set.Subset.refl _) (big n)
    exact ⟨n,b.pair,seed_ok _ (Set.Subset.refl _) (hg n).2,hb.trans_le (seed_size b)⟩
  second := by
    intro b m
    obtain ⟨n,hn⟩ := ht d s m
    exact ⟨n+b*((a+1)+(a+1)),fun i =>
      bridge_second (hg i).2 (hn _ (hg i) _ (ok i) (elig i))⟩
theorem bipClique (p : BipHost) : p.g.G.cliqueNum ≤ 2 := by
  have hc : p.g.G.Colorable 2 := by
    refine ⟨Coloring.mk (fun x => if p.side x then 1 else 0) ?_⟩
    intro x y e
    have h := p.split e
    cases hx : p.side x <;> cases hy : p.side y <;> simp_all
  exact Nat.cast_le.mp ((p.g.G.cliqueNum_le_chromaticNumber).trans hc.chromaticNumber_le)
structure ThinPiece (j : Stage p) (d : Bool) (P : p.Edges) (C D : Set p.V) (t : ℕ) where
  M : Set p.V
  Y : Set p.V
  sub : M ⊆ C
  st : Y ⊆ D
  cover : Y ⊆ j.reach M
  A : Type
  K : p.V → Finset A
  L : p.V → Finset A
  wK : ∀ x, (K x).card ≤ t
  wL : ∀ y, (L y).card ≤ t
  traceK : ∀ a, p.μ P (Y ∩ j.reach {x | x ∈ M ∧ a ∈ K x}) ≤ t
  traceL : ∀ a, p.μ P {y | y ∈ Y ∧ a ∈ L y} ≤ t
  hit : ∀ x ∈ M, ∀ y ∈ Y, p.g.G.Adj x y → ¬ Disjoint (K x) (L y)
variable {q : Pair p.g.G}
theorem captureOfThin (br : Bridge j d P q) (piece : ThinPiece j d P q.C q.D t) :
    ∃ c : Capture j d (t+t), c.P = p.touch P piece.Y := by
  have pick (x : p.V) : ∃ u, x ∈ piece.Y →
      u ∈ piece.M ∧ p.g.G.Adj u x ∧ Disjoint (j.J u) (j.J x) := by
    by_cases h : x ∈ piece.Y
    · obtain ⟨u,hu⟩ := piece.cover h
      exact ⟨u,fun _ => hu⟩
    exact ⟨x,fun hx => (h hx).elim⟩
  choose u hu using pick
  let I := fun x => if x ∈ piece.Y then piece.L x ∪ piece.K (u x) else ∅
  have wi (x) : (I x).card ≤ t+t := by
    unfold I; split
    · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (piece.wL _) (piece.wK _))
    · simp
  let Q := p.touch P piece.Y
  have sub : Q ⊆ P := fun _ hz => hz.1
  have tr (b : piece.A) : p.μ Q {x | b ∈ I x} ≤ t+t := by
    refine le_trans (mu_mono sub ?_) ((mu_subadd p P _ _).trans
      (Nat.add_le_add (piece.traceL b) (piece.traceK b)))
    intro x hx
    by_cases h : x ∈ piece.Y
    · change b ∈ I x at hx
      rw [show I x = piece.L x ∪ piece.K (u x) by simp [I,h]] at hx
      rcases Finset.mem_union.mp hx with hb|hb
      · exact Or.inl ⟨h,hb⟩
      · exact Or.inr ⟨h,u x,⟨(hu x h).1,hb⟩,(hu x h).2⟩
    · simp [I,h] at hx
  have tgt (x) (hx : x ∈ p.ends Q) (hd : p.side x = d) : x ∈ piece.Y := by
    obtain ⟨z,hz,eq⟩ := hx
    have ne := p.split (show p.g.G.Adj z.1 z.2 from j.sub (br.sub hz.1))
    rcases eq with rfl|rfl <;> rcases hz.2 with h|h
    · exact h
    · exact (ne (hd.trans (br.target _ (piece.st h)).symm)).elim
    · exact (ne ((br.target _ (piece.st h)).trans hd.symm)).elim
    · exact h
  refine ⟨⟨Q,sub.trans br.sub,u,piece.A,I,wi,tr,?_⟩,rfl⟩
  intro x hx hd
  have h := tgt x hx hd
  have he := hu x h
  have src := br.source _ (piece.sub he.1)
  refine ⟨src.1,?_,he.2.1,he.2.2,?_⟩
  · rintro ⟨z,hz,eq⟩; exact src.2.2 ⟨z,sub hz,eq⟩
  · intro y hy yd dis e
    have ky := tgt y hy yd
    apply piece.hit _ he.1 y ky e
    rw [show I x = piece.L x ∪ piece.K (u x) by simp [I,h],
      show I y = piece.L y ∪ piece.K (u y) by simp [I,ky]] at dis
    exact dis.mono Finset.subset_union_right Finset.subset_union_left
def ThinSupply (allowed : BipHost → Prop) :=
  ∀ (s b : ℕ) (d : Bool) (g : ℕ → BipHost) (f : ∀ i, Stage (g i))
    (q : ∀ i, Pair (g i).g.G) (P : ∀ i, (g i).Edges),
    (∀ i, allowed (g i)) → (∀ i, (f i).ok s) →
    (∀ i, Bridge (f i) d (P i) (q i)) → (∀ i, i < (q i).total) →
    (∀ i x, x ∈ (q i).D → (q i).value x ≤ b) →
    ∃ t, ∀ m, ∃ i, ∃ h : ThinPiece (f i) d (P i) (q i).C (q i).D t, m < (g i).μ (P i) h.Y
theorem captureSelection [Finite W] (ht : T.IsTree) (net : EpsilonNet)
    (seed : SeedSupply (BipFamily T a)) (thin : ThinSupply (BipFamily T a)) :
    CaptureSelection (BipFamily T a) := by
  intro d s g f hg ok elig big
  let L := selectionSystem seed d s g f hg ok elig big
  obtain ⟨b,hb⟩ := lemma6 ht L 2 (fun i => bipClique (g i)) net
  have pick (m : ℕ) : ∃ i, ∃ q : Pair (g i).g.G, ∃ P : (g i).Edges,
      Bridge (f i) d P q ∧ m < q.total ∧ ∀ x ∈ q.D, q.value x ≤ b := by
    obtain ⟨i,q,⟨P,h⟩,hm,low⟩ := hb m
    exact ⟨i,q,P,h,hm,low⟩
  choose i q P br large low using pick
  obtain ⟨t,hh⟩ := thin s b d (fun m => g (i m)) (fun m => f (i m)) q P
    (fun m => hg _) (fun m => ok _) br large low
  refine ⟨t+t,?_⟩
  intro m
  obtain ⟨u,h,hm⟩ := hh m
  obtain ⟨c,eq⟩ := captureOfThin (br u) h
  exact ⟨i u,c,by rw [eq]; exact hm⟩
theorem theorem9_of_supply [Finite W] (ht : T.IsTree) (net : EpsilonNet)
    (seed : SeedSupply (BipFamily T a)) (thin : ThinSupply (BipFamily T a)) :
    BipartiteLists T a := theorem9_of_capture ht a (captureSelection ht net seed thin)
structure EdgeMarks (j : Stage p) (d : Bool) (P : p.Edges) (t : ℕ) where
  R : p.Edges
  sub : R ⊆ P
  M : Set p.V
  side : ∀ x ∈ M, x ∈ p.ends P ∧ p.side x ≠ d
  A : Type
  J : p.V → Finset A
  width : ∀ x, (J x).card ≤ t
  trace : ∀ a, p.μ R {x | p.side x = (!d) ∧ a ∈ J x} ≤ t
  meet : ∀ z ∈ p.touch R M, ¬ Disjoint (J z.1) (J z.2)
  residual : p.η (R \ (p.touch R M ∪ p.touch R (targets p d (j.reach M)))) ≤ t
def EdgeMarking (allowed : BipHost → Prop) :=
  ∀ (d : Bool) (s : ℕ) (g : ℕ → BipHost) (f : ∀ i, Stage (g i)) (P : ∀ i, (g i).Edges),
    (∀ i, allowed (g i)) → (∀ i, (f i).ok s) → (∀ i, StageEligible (f i)) →
    (∀ i, P i ⊆ (f i).F) → (∀ i, i < (g i).η (P i)) →
    ∃ t, ∀ m, ∃ i, ∃ h : EdgeMarks (f i) d (P i) t, m < (g i).η h.R
theorem mark28 {P : p.Edges} (sub : P ⊆ j.F) (h : EdgeMarks j d P t) :
    ∃ b : Seed j d P, p.η h.R ≤ p.η b.Q + t*t + t := by
  have cost : p.η (p.touch h.R h.M) ≤ t*t :=
    eta_composition (P := p.touch h.R h.M) (fun _ hz => hz.1) (h.sub.trans (sub.trans j.sub)) t h.J h.width
      (fun a => ⟨!d,h.trace a⟩) h.meet
  let T := p.touch h.R (targets p d (j.reach h.M))
  let Z := p.touch h.R h.M
  let Q := T \ Z
  let b : Seed j d P := {
    Q := Q
    sub := fun _ hz => h.sub hz.1.1
    C := h.M
    source := by
      intro x hx
      refine ⟨(h.side x hx).1,(h.side x hx).2,?_⟩
      rintro ⟨z,hz,eq⟩
      apply hz.2
      refine ⟨hz.1.1,?_⟩
      rcases eq with rfl|rfl
      · exact Or.inl hx
      · exact Or.inr hx
    covers := fun _ hz => hz.1.2 }
  refine ⟨b,?_⟩
  have cover : h.R ⊆ (Q ∪ Z) ∪ (h.R \ (Z ∪ T)) := by
    intro z hz
    by_cases hZ : z ∈ Z
    · exact Or.inl (.inr hZ)
    by_cases hT : z ∈ T
    · exact Or.inl (.inl ⟨hT,hZ⟩)
    exact Or.inr ⟨hz,fun h => h.elim hZ hT⟩
  exact (eta_mono cover).trans ((eta_subadd p _ _).trans
    (Nat.add_le_add ((eta_subadd p Q Z).trans (Nat.add_le_add le_rfl cost)) h.residual))
theorem seedOfMarking {allowed : BipHost → Prop} (mark : EdgeMarking allowed) :
    SeedSupply allowed := by
  intro d s m
  by_contra! failed
  choose g hg f ok elig P sub big no using failed
  obtain ⟨t,h⟩ := mark d s g f P hg ok elig sub big
  obtain ⟨i,h,he⟩ := h (m+t*t+t)
  obtain ⟨b,le⟩ := mark28 (sub i) h
  exact (no i b).not_gt (Nat.lt_of_add_lt_add_right
    (Nat.lt_of_add_lt_add_right (he.trans_le le)))
theorem theorem9_of_marking [Finite W] (ht : T.IsTree) (net : EpsilonNet)
    (mark : EdgeMarking (BipFamily T a)) (thin : ThinSupply (BipFamily T a)) :
    BipartiteLists T a := theorem9_of_supply ht net (seedOfMarking mark) thin
structure ShadowMarks (j : Stage p) (d : Bool) (P : p.Edges) (C D : Set p.V) (t : ℕ) where
  M : Set p.V
  Y : Set p.V
  sub : M ⊆ C
  st : Y ⊆ D
  cover : Y ⊆ j.reach M
  A : Type
  K : p.V → Finset A
  L : p.V → Finset A
  wK : ∀ x, (K x).card ≤ t
  wL : ∀ y, (L y).card ≤ t
  traceK : ∀ a, p.μ P (Y ∩ j.reach {x | x ∈ M ∧ a ∈ K x}) ≤ t
  traceL : ∀ a, p.μ P {y | y ∈ Y ∧ a ∈ L y} ≤ t
  old : ∀ x ∈ M, ∀ y ∈ Y, p.g.G.Adj x y → ¬ Disjoint (j.J x) (j.J y) →
    ¬ Disjoint (K x) (L y)
  B : p.V → Finset p.V
  count : ∀ y, (B y).card ≤ t
  valid : ∀ y ∈ Y, ∀ x ∈ B y, x ∈ M ∧ p.g.G.Adj x y ∧ Disjoint (j.J x) (j.J y)
  maximal : ∀ x ∈ M, ∀ y ∈ Y, p.g.G.Adj x y → Disjoint (j.J x) (j.J y) →
    ∃ z ∈ B y, ¬ Disjoint (K x) (K z)
theorem appendMatching {C D : Set p.V} (h : ShadowMarks j d P C D t) :
    ∃ b : ThinPiece j d P C D (t+t*t+t), b.Y = h.Y := by
  let U := fun y => (h.B y).biUnion h.K
  let I := fun y => h.L y ∪ U y
  have width (y) : (I y).card ≤ t+t*t+t := by
    have low : (U y).card ≤ t*t := by
      apply Finset.card_biUnion_le.trans
      apply (Finset.sum_le_card_nsmul _ _ _ (fun x _ => h.wK x)).trans
      exact Nat.mul_le_mul_right _ (h.count y)
    exact ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (h.wL y) low)).trans (Nat.le_add_right _ _)
  have tr (a) : p.μ P {y | y ∈ h.Y ∧ a ∈ I y} ≤ t+t*t+t := by
    have small : p.μ P {y | y ∈ h.Y ∧ a ∈ I y} ≤ t+t := by
      refine le_trans (mu_mono (Set.Subset.refl _) ?_) ((mu_subadd _ _ _ _).trans
        (Nat.add_le_add (h.traceL a) (h.traceK a)))
      rintro y ⟨hy,ha⟩
      rcases Finset.mem_union.mp ha with hm|hm
      · exact Or.inl ⟨hy,hm⟩
      obtain ⟨x,hx,hm⟩ := Finset.mem_biUnion.mp hm
      have he := h.valid y hy x hx
      exact Or.inr ⟨hy,x,⟨he.1,hm⟩,he.2⟩
    omega
  have hit : ∀ x ∈ h.M, ∀ y ∈ h.Y, p.g.G.Adj x y → ¬ Disjoint (h.K x) (I y) := by
    intro x hx y hy e dis
    by_cases el : Disjoint (j.J x) (j.J y)
    · obtain ⟨z,hz,hne⟩ := h.maximal x hx y hy e el
      exact hne (dis.mono_right (Finset.Subset.trans (Finset.subset_biUnion_of_mem h.K hz)
        Finset.subset_union_right))
    exact h.old x hx y hy e el (dis.mono_right Finset.subset_union_left)
  exact ⟨⟨h.M,h.Y,h.sub,h.st,h.cover,h.A,h.K,I,
    fun x => (h.wK x).trans (by omega),width,fun a => (h.traceK a).trans (by omega),tr,hit⟩,rfl⟩
def ShadowMarking (allowed : BipHost → Prop) :=
  ∀ (s b : ℕ) (d : Bool) (g : ℕ → BipHost) (f : ∀ i, Stage (g i))
    (q : ∀ i, Pair (g i).g.G) (P : ∀ i, (g i).Edges),
    (∀ i, allowed (g i)) → (∀ i, (f i).ok s) →
    (∀ i, Bridge (f i) d (P i) (q i)) → (∀ i, i < (q i).total) →
    (∀ i x, x ∈ (q i).D → (q i).value x ≤ b) →
    ∃ t, ∀ m, ∃ i, ∃ h : ShadowMarks (f i) d (P i) (q i).C (q i).D t, m < (g i).μ (P i) h.Y
theorem thinOfMarking {allowed : BipHost → Prop} (mark : ShadowMarking allowed) :
    ThinSupply allowed := by
  intro s b d g f q P hg ok br big low
  obtain ⟨t,h⟩ := mark s b d g f q P hg ok br big low
  refine ⟨t+t*t+t,?_⟩
  intro m
  obtain ⟨i,h,hm⟩ := h m
  obtain ⟨b,eq⟩ := appendMatching h
  exact ⟨i,b,by rw [eq]; exact hm⟩
theorem theorem9_remaining [Finite W] (ht : T.IsTree) (net : EpsilonNet)
    (mark : EdgeMarking (BipFamily T a)) (shadow : ShadowMarking (BipFamily T a)) :
    BipartiteLists T a := theorem9_of_marking ht net mark (thinOfMarking shadow)
end
end GS
end Mod_Capture

section Mod_Marking
namespace GS
open SimpleGraph Shadow Sampling
open scoped Classical
noncomputable section
variable {p : BipHost} {j : Stage p} {s t : ℕ} {d : Bool} {q : Pair p.g.G}
  {P : p.Edges}
def Packed {A : Type} (j : Stage p) (K : p.V → Finset A) (M : Set p.V)
    (y : p.V) (B : Finset p.V) : Prop :=
  (∀ x ∈ B, x ∈ M ∧ p.g.G.Adj x y ∧ Disjoint (j.J x) (j.J y)) ∧
  ∀ x ∈ B, ∀ z ∈ B, x ≠ z → Disjoint (K x) (K z)
theorem packed_max {A : Type} (j : Stage p) (K : p.V → Finset A) (M : Set p.V)
    (y : p.V) (hne : ∀ x ∈ M, (K x).Nonempty) :
    ∃ B, Packed j K M y B ∧ ∀ x ∈ M, p.g.G.Adj x y → Disjoint (j.J x) (j.J y) →
      ∃ z ∈ B, ¬ Disjoint (K x) (K z) := by
  let _ := Fintype.ofFinite p.g.V
  let F := Finset.univ.filter (Packed j K M y)
  have hF : F.Nonempty := ⟨∅,by simp [F,Packed]⟩
  obtain ⟨B,hB,mx⟩ := Finset.exists_max_image F Finset.card hF
  have hb := (Finset.mem_filter.mp hB).2
  refine ⟨B,hb,?_⟩
  intro x hx e hx'
  by_contra! bad
  have xn : x ∉ B := by
    intro h
    obtain ⟨a,ha⟩ := hne x hx
    exact Finset.disjoint_left.mp (bad x h) ha ha
  have h : Packed j K M y (insert x B) := by
    constructor
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact ⟨hx,e,hx'⟩
      · exact hb.1 z hz
    · intro u hu v hv ne
      rcases Finset.mem_insert.mp hu with rfl|huB
      · exact bad v ((Finset.mem_insert.mp hv).resolve_left ne.symm)
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact (bad u huB).symm
      exact hb.2 u huB v hv ne
  have le := mx (insert x B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  rw [Finset.card_insert_of_notMem xn] at le
  omega
def Safe {A : Type} (j : Stage p) (K : p.V → Finset A) (H : ℕ)
    (M U : Set p.V) : Prop :=
  ∀ y ∈ U, ∀ B, Packed j K M y B → B.card ≤ H
theorem maximalMarked {A : Type} (j : Stage p) (K : p.V → Finset A) (H : ℕ)
    (W U : Set p.V) :
    ∃ M ⊆ W, Safe j K H M U ∧
      ∀ x ∈ W \ M, ∃ y ∈ U, p.g.G.Adj x y ∧
        ∃ B, Packed j K M y B ∧ H ≤ B.card := by
  let _ := Fintype.ofFinite p.g.V
  let F := Finset.univ.filter (fun B : Finset p.V => ↑B ⊆ W ∧ Safe j K H B U)
  have hF : F.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,?_⟩⟩
    intro y _ B h
    have e : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      (Finset.notMem_empty x) (h.1 x hx).1
    simp [e]
  obtain ⟨M,hM,mx⟩ := F.exists_max_image Finset.card hF
  obtain ⟨mw,cap⟩ := (Finset.mem_filter.mp hM).2
  refine ⟨M,mw,cap,?_⟩
  rintro x ⟨hx,hn⟩
  have bad : ¬ Safe j K H (↑(insert x M : Finset p.V)) U := by
    intro h
    have inc : ↑(insert x M : Finset p.V) ⊆ W := by
      rw [Finset.coe_insert]
      exact Set.insert_subset hx mw
    have le := mx _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,inc,h⟩)
    rw [Finset.card_insert_of_notMem hn] at le
    omega
  unfold Safe at bad
  push Not at bad
  obtain ⟨y,hy,B,hB,big⟩ := bad
  have xb : x ∈ B := by
    by_contra nx
    apply big.not_ge
    exact cap y hy B ⟨fun z hz => ⟨(Finset.mem_insert.mp (hB.1 z hz).1).resolve_left
      (fun e => nx (e ▸ hz)),(hB.1 z hz).2⟩, hB.2⟩
  refine ⟨y,hy,(hB.1 x xb).2.1,B.erase x,⟨?_,?_⟩,?_⟩
  · intro z hz
    have h := hB.1 z (Finset.mem_of_mem_erase hz)
    exact ⟨(Finset.mem_insert.mp h.1).resolve_left (Finset.ne_of_mem_erase hz),h.2⟩
  · exact fun u hu v hv => hB.2 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
  · rw [Finset.card_erase_of_mem xb]; omega
structure MarkInput (j : Stage p) (d : Bool) (q : Pair p.g.G) (s : ℕ) where
  Cside : ∀ x ∈ q.C, p.side x ≠ d
  Dside : ∀ y ∈ q.D, p.side y = d
  Cbound : ∀ y ∈ q.D, q.mu (q.C ∩ p.g.G.neighborSet y) q.D ≤ s
  Dbound : ∀ x ∈ q.C, q.mu q.C (q.D ∩ p.g.G.neighborSet x) ≤ s
  Cpoint : ∀ x ∈ q.C, q.mu {x} q.D ≤ s
  Dpoint : ∀ y ∈ q.D, q.mu q.C {y} ≤ s
  A : Type
  D : p.V → Finset A
  L : p.V → Finset A
  widthD : ∀ x, (D x).card ≤ s
  widthL : ∀ y, (L y).card ≤ s
  traceD : ∀ a, q.mu {x | x ∈ q.C ∧ a ∈ D x} q.D ≤ s
  traceL : ∀ a, q.mu q.C {y | y ∈ q.D ∧ a ∈ L y} ≤ s
  hit : ∀ x ∈ q.C, ∀ y ∈ q.D, p.g.G.Adj x y → ¬ Disjoint (j.J x) (j.J y) →
    ¬ Disjoint (D x) (L y)
structure MarkOutput (j : Stage p) (q : Pair p.g.G) (t : ℕ) where
  W : Set p.V
  U : Set p.V
  wc : W ⊆ q.C
  ud : U ⊆ q.D
  A : Type
  K : p.V → Finset A
  L : p.V → Finset A
  wK : ∀ x, (K x).card ≤ t
  wL : ∀ y, (L y).card ≤ t
  ne : ∀ x ∈ W, (K x).Nonempty
  trK : ∀ a, q.mu {x | x ∈ W ∧ a ∈ K x} U ≤ t
  trL : ∀ a, q.mu W {y | y ∈ U ∧ a ∈ L y} ≤ t
  hit : ∀ x ∈ W, ∀ y ∈ U, p.g.G.Adj x y → ¬ Disjoint (j.J x) (j.J y) →
    ¬ Disjoint (K x) (L y)
  H : ℕ
  pos : 0 < H
  le : H ≤ t
  residual : ∀ M ⊆ W, ∀ S ⊆ U, S ⊆ j.reach M →
    (∀ y ∈ S, ∃ B, Packed j K M y B ∧ H ≤ B.card) →
    (∀ x ∈ W \ M, ∃ y ∈ S, p.g.G.Adj x y) →
    q.mu (W \ M) (U \ j.reach M) ≤ t
def BipartiteMarking (allowed : BipHost → Prop) :=
  ∀ (d : Bool) (s : ℕ) (g : ℕ → BipHost) (f : ∀ i, Stage (g i))
    (q : ∀ i, Pair (g i).g.G),
    (∀ i, allowed (g i)) → (∀ i, MarkInput (f i) d (q i) s) →
    (∀ i, i < (q i).total) → ∃ t, ∀ m, ∃ i, ∃ h : MarkOutput (f i) (q i) t,
      m < (q i).mu h.W h.U
structure Trim (j : Stage p) (q : Pair p.g.G) (t : ℕ) (h : MarkOutput j q t) where
  M : Set p.V
  mw : M ⊆ h.W
  B : p.V → Finset p.V
  count : ∀ y, (B y).card ≤ t
  valid : ∀ y ∈ h.U, ∀ x ∈ B y, x ∈ M ∧ p.g.G.Adj x y ∧ Disjoint (j.J x) (j.J y)
  maximal : ∀ x ∈ M, ∀ y ∈ h.U, p.g.G.Adj x y → Disjoint (j.J x) (j.J y) →
    ∃ z ∈ B y, ¬ Disjoint (h.K x) (h.K z)
  residual : q.mu (h.W \ M) (h.U \ j.reach M) ≤ t
theorem trimMarked (h : MarkOutput j q t) : Nonempty (Trim j q t h) := by
  obtain ⟨M,mw,cap,sat⟩ := maximalMarked j h.K h.H h.W h.U
  let S := {y | y ∈ h.U ∧ ∃ B, Packed j h.K M y B ∧ h.H ≤ B.card}
  have tr : S ⊆ j.reach M := by
    rintro y ⟨_,B,hB,lb⟩
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (h.pos.trans_le lb)
    exact ⟨x,hB.1 x hx⟩
  have res := h.residual M mw S (fun _ h => h.1) tr (fun _ h => h.2) (by
    intro x hx
    obtain ⟨y,hy,e,bt⟩ := sat _ hx
    exact ⟨y,⟨hy,bt⟩,e⟩)
  choose B hb mx using fun y => packed_max j h.K M y (fun x hx => h.ne x (mw hx))
  let B' := fun y => if y ∈ h.U then B y else ∅
  refine ⟨⟨M,mw,B',?_,?_,?_,res⟩⟩
  · intro y
    unfold B'; split
    · exact (cap y ‹_› (B y) (hb y)).trans h.le
    · simp
  · intro y hy
    rw [show B' y = B y by simp [B',hy]]
    exact (hb y).1
  · intro x hx y hy
    rw [show B' y = B y by simp [B',hy]]
    exact mx y x hx
def BipHost.crossing (p : BipHost) (P : p.Edges) (X Y : Set p.V) :=
  p.touch P X ∩ p.touch P Y
def edgePair (p : BipHost) (P : p.Edges) (d : Bool) : Pair p.g.G where
  C := {x | x ∈ p.ends P ∧ p.side x ≠ d}
  D := {x | x ∈ p.ends P ∧ p.side x = d}
  mu X Y := p.η (p.crossing P X Y)
  empty := by intro; simp [BipHost.crossing,BipHost.touch,eta_empty]
  empty' := by intro; simp [BipHost.crossing,BipHost.touch,eta_empty]
  mono := by
    intro Q Q' U U' hQ hU
    apply eta_mono
    rintro z ⟨⟨hz,hx⟩,_,hy⟩
    exact ⟨⟨hz,hx.imp (@hQ _) (@hQ _)⟩,hz,hy.imp (@hU _) (@hU _)⟩
  sub := by
    intro X Y Z
    refine le_trans (eta_mono ?_) (eta_subadd p _ _)
    rintro z ⟨hx,hz,(a|a)|(a|a)⟩
    · exact Or.inl ⟨hx,hz,Or.inl a⟩
    · exact Or.inr ⟨hx,hz,Or.inl a⟩
    · exact Or.inl ⟨hx,hz,Or.inr a⟩
    · exact Or.inr ⟨hx,hz,Or.inr a⟩
  sub' := by
    intro X Y Z
    refine le_trans (eta_mono ?_) (eta_subadd p _ _)
    rintro z ⟨⟨hz,(a|a)|(a|a)⟩,hy⟩
    · exact Or.inl ⟨⟨hz,Or.inl a⟩,hy⟩
    · exact Or.inr ⟨⟨hz,Or.inl a⟩,hy⟩
    · exact Or.inl ⟨⟨hz,Or.inr a⟩,hy⟩
    · exact Or.inr ⟨⟨hz,Or.inr a⟩,hy⟩
  sep := Set.disjoint_left.mpr fun _ hx hy => hx.2 hy.2
  indep := p.g.G.isIndepSet_iff.mpr fun _ hx _ hy _ e =>
    p.split e (boolMatch hx.2.symm hy.2.symm)
theorem edgeTotal (sub : P ⊆ p.all) (d : Bool) : p.η P ≤ (edgePair p P d).total := by
  apply eta_mono
  intro z hz
  have ne := p.split (show p.g.G.Adj z.1 z.2 from sub hz)
  have fst : z.1 ∈ p.ends P := ⟨z,hz,Or.inl rfl⟩
  have snd : z.2 ∈ p.ends P := ⟨z,hz,Or.inr rfl⟩
  by_cases e : p.side z.1 = d
  · exact ⟨⟨hz,.inr ⟨snd,fun h => ne (e.trans h.symm)⟩⟩,hz,.inl ⟨fst,e⟩⟩
  · exact ⟨⟨hz,.inl ⟨fst,e⟩⟩,hz,.inr ⟨snd,boolMatch ne e⟩⟩
def edgeInput (sub : P ⊆ j.F) {a : ℕ} (mass : p.limited a)
    (ok : j.ok s) (d : Bool) : MarkInput j d (edgePair p P d) (a+1+s) where
  Cside _ hx := hx.2
  Dside _ hy := hy.2
  Cbound y _ := by
    refine le_trans (eta_mono ?_) ((side_cost p (sub.trans j.sub) mass y).trans (Nat.le_add_right _ _))
    exact fun _ h => ⟨h.1.1,h.1.2.imp And.right And.right⟩
  Dbound x _ := by
    refine le_trans (eta_mono ?_) ((side_cost p (sub.trans j.sub) mass x).trans (Nat.le_add_right _ _))
    exact fun _ h => ⟨h.2.1,h.2.2.imp And.right And.right⟩
  Cpoint x _ := le_trans (eta_mono (fun _ h => h.1))
    ((mu_point p (sub.trans j.sub) mass x).trans (Nat.le_add_right _ _))
  Dpoint x _ := le_trans (eta_mono (fun _ h => h.2))
    ((mu_point p (sub.trans j.sub) mass x).trans (Nat.le_add_right _ _))
  A := j.A
  D := j.J
  L := j.J
  widthD x := (ok.1 x).trans (Nat.le_add_left _ _)
  widthL x := (ok.1 x).trans (Nat.le_add_left _ _)
  traceD a := by
    refine le_trans (eta_mono ?_) ((ok.2.1 a).trans (Nat.le_add_left _ _))
    exact fun _ h => ⟨sub h.1.1,h.1.2.imp And.right And.right⟩
  traceL a := by
    refine le_trans (eta_mono ?_) ((ok.2.1 a).trans (Nat.le_add_left _ _))
    exact fun _ h => ⟨sub h.2.1,h.2.2.imp And.right And.right⟩
  hit _ _ _ _ _ h := h
theorem edgeOutput (sub : P ⊆ j.F) (elig : StageEligible j)
    (h : MarkOutput j (edgePair p P d) t) :
    ∃ b : EdgeMarks j d P (t + t*t), b.R = p.crossing P h.W h.U := by
  obtain ⟨k⟩ := trimMarked h
  let J := fun x => if x ∈ k.M then h.K x else
    (if x ∈ h.U then (k.B x).biUnion h.K else ∅)
  let R := p.crossing P h.W h.U
  have wu : ∀ x ∈ h.W, p.side x ≠ d := fun _ hx => (h.wc hx).2
  have ud : ∀ y ∈ h.U, p.side y = d := fun _ hy => (h.ud hy).2
  have meet (x y) (hx : x ∈ k.M) (hy : y ∈ h.U) (e : p.g.G.Adj x y)
      (dis : Disjoint (j.J x) (j.J y)) : ¬ Disjoint (J x) (J y) := by
    obtain ⟨z,hz,hn⟩ := k.maximal x hx y hy e dis
    have ym : y ∉ k.M := fun h' => wu y (k.mw h') (ud y hy)
    rw [show J x = h.K x by simp [J,hx],
      show J y = (k.B y).biUnion h.K by simp [J,ym,hy]]
    exact fun h' => hn (h'.mono_right (Finset.subset_biUnion_of_mem h.K hz))
  refine ⟨⟨R,fun _ hz => hz.1.1,k.M,fun _ hx => h.wc (k.mw hx),h.A,J,?_,?_,?_,?_⟩,rfl⟩
  · intro x
    unfold J
    split
    · exact (h.wK x).trans (Nat.le_add_right _ _)
    split
    · apply Finset.card_biUnion_le.trans
      apply (Finset.sum_le_card_nsmul _ _ _ (fun z _ => h.wK z)).trans
      exact (Nat.mul_le_mul_right _ (k.count x)).trans (Nat.le_add_left _ _)
    · simp
  · intro a
    have key (x) (hx : p.side x = !d ∧ a ∈ J x) : x ∈ h.W ∧ a ∈ h.K x := by
      have hn : x ∉ h.U := by intro hy; have := (ud x hy).symm.trans hx.1; simp at this
      by_cases hm : x ∈ k.M
      · exact ⟨k.mw hm,by simpa [J,hm] using hx.2⟩
      · simp [J,hm,hn] at hx
    refine le_trans (eta_mono ?_) ((h.trK a).trans (Nat.le_add_right _ _))
    exact fun z hz => ⟨⟨hz.1.1.1,hz.2.imp (key _) (key _)⟩,hz.1.2⟩
  · rintro z ⟨hz,hmem⟩
    have e : p.g.G.Adj z.1 z.2 := j.sub (sub hz.1.1)
    have dis := elig z (sub hz.1.1)
    rcases hmem with hx | hy
    · exact meet _ _ hx (hz.2.2.resolve_left (fun h' => wu _ (k.mw hx) (ud _ h'))) e dis
    · exact fun bad => meet _ _ hy (hz.2.2.resolve_right
        (fun h' => wu _ (k.mw hy) (ud _ h'))) e.symm dis.symm bad.symm
  · refine le_trans (eta_mono ?_) (k.residual.trans (Nat.le_add_right _ _))
    rintro z ⟨hz,hn⟩
    refine ⟨⟨hz.1.1,?_⟩,hz.1.1,?_⟩
    · exact hz.1.2.imp (fun h' => ⟨h',fun h'' => hn (.inl ⟨hz,.inl h''⟩)⟩)
        (fun h' => ⟨h',fun h'' => hn (.inl ⟨hz,.inr h''⟩)⟩)
    · exact hz.2.2.imp (fun h' => ⟨h',fun h'' => hn (.inr ⟨hz,.inl ⟨ud _ h',h''⟩⟩)⟩)
        (fun h' => ⟨h',fun h'' => hn (.inr ⟨hz,.inr ⟨ud _ h',h''⟩⟩)⟩)
theorem edgeOfBipartiteMarking {T : SimpleGraph W} {a : ℕ}
    (mark : BipartiteMarking (BipFamily T a)) : EdgeMarking (BipFamily T a) := by
  intro d s g f P hg ok elig sub big
  obtain ⟨t,ht⟩ := mark d (a+1+s) g f (fun i => edgePair (g i) (P i) d) hg
    (fun i => edgeInput (sub i) (hg i).2 (ok i) d)
    (fun i => (big i).trans_le (edgeTotal ((sub i).trans (f i).sub) d))
  refine ⟨t+t*t,?_⟩
  intro m
  obtain ⟨i,h,hm⟩ := ht m
  obtain ⟨b,eq⟩ := edgeOutput (sub i) (elig i) h
  exact ⟨i,b,by rw [eq]; exact hm⟩
theorem shadowOutput (br : Bridge j d P q) (h : MarkOutput j q t) {m : ℕ}
    (big : m+t < q.mu h.W h.U) :
    ∃ b : ShadowMarks j d P q.C q.D t, m < p.μ P b.Y := by
  obtain ⟨k⟩ := trimMarked h
  let Y := h.U ∩ j.reach k.M
  have large : m < p.μ P Y := by
    have res := k.residual
    rw [br.val] at big res
    have inc : h.U ∩ j.reach h.W ⊆ Y ∪ ((h.U \ j.reach k.M) ∩ j.reach (h.W \ k.M)) := by
      rintro y ⟨hy,x,hx,e,el⟩
      by_cases hn : y ∈ j.reach k.M
      · exact Or.inl ⟨hy,hn⟩
      exact Or.inr ⟨⟨hy,hn⟩,x,⟨hx,fun hm => hn ⟨x,hm,e,el⟩⟩,e,el⟩
    have le := (mu_mono (Set.Subset.refl P) inc).trans ((mu_subadd _ _ _ _).trans
      (Nat.add_le_add le_rfl res))
    omega
  refine ⟨⟨k.M,Y,k.mw.trans h.wc,fun _ hy => h.ud hy.1,fun _ hy => hy.2,h.A,h.K,h.L,
    h.wK,h.wL,?_,?_,fun x hx y hy => h.hit x (k.mw hx) y hy.1,
    k.B,k.count,fun y hy => k.valid y hy.1,fun x hx y hy => k.maximal x hx y hy.1⟩,large⟩
  · intro a
    have le := h.trK a
    rw [br.val] at le
    refine le_trans (mu_mono (Set.Subset.refl _) ?_) le
    rintro y ⟨hy,x,⟨hx,ha⟩,e,el⟩
    exact ⟨hy.1,x,⟨k.mw hx,ha⟩,e,el⟩
  · intro a
    have le := h.trL a
    rw [br.val] at le
    refine le_trans (mu_mono (Set.Subset.refl _) ?_) le
    rintro y ⟨⟨hy,x,hx,e,el⟩,ha⟩
    exact ⟨⟨hy,ha⟩,x,k.mw hx,e,el⟩
variable {a b r n : ℕ}
def erasedPair (j : Stage p) (q : Pair p.g.G) (U : Set p.V) (Q : Finset j.A) :=
  q.trim (q.C ∩ U) (q.D \ j.bad Q) (fun _ h => h.1) (fun _ h => h.1)
theorem erasedBridge (br : Bridge j d P q) (U : Set p.V) (Q : Finset j.A) :
    Bridge j d P (erasedPair j q U Q) :=
  ⟨br.sub,fun x hx => br.source x hx.1,fun x hx => br.target x hx.1,br.val⟩
theorem erasedLarge (br : Bridge j d P q) (ok : j.ok s) {U : Set p.V} {Q : Finset j.A}
    (big : n+s*s < q.mu (q.C ∩ U) q.D) (com : ∀ x ∈ U, Q ⊆ j.J x) :
    n < (erasedPair j q U Q).total := by
  have ne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    rintro rfl
    simp [q.empty] at big)
  obtain ⟨x,hx⟩ := ne
  have le : q.mu (q.C ∩ U) (j.bad Q) ≤ s*s := by
    rw [br.val]
    exact (mu_mono br.sub (by exact fun _ h => h.1)).trans ((badCost ok Q).trans
      (Nat.mul_le_mul_right _ ((Finset.card_le_card (com _ hx)).trans (ok.1 x))))
  have cov : q.D ⊆ (q.D \ j.bad Q) ∪ j.bad Q :=
    fun _ h => or_iff_not_imp_right.mpr fun hn => ⟨h,hn⟩
  have le' := (q.mono (Set.Subset.refl (q.C ∩ U)) cov).trans ((q.sub _ _ _).trans
    (Nat.add_le_add le_rfl le))
  change n < q.mu (q.C ∩ U) (q.D \ j.bad Q)
  omega
def shadowInput (br : Bridge j d P q) (ok : j.ok s) (mass : p.limited a)
    (low : ∀ y ∈ q.D, q.value y ≤ b) (U : Set p.V) (Q : Finset j.A)
    (rem : ∀ c ∉ Q, q.mu (q.C ∩ {x | x ∈ U ∧ c ∈ j.J x}) q.D ≤ r) :
    MarkInput j d (erasedPair j q U Q) (a+1+s+b+r) where
  Cside x hx := (br.source x hx.1).2.1
  Dside x hx := br.target x hx.1
  Cbound y hy := by
    refine (q.mono ?_ (by exact fun _ h => h.1)).trans ((low y hy.1).trans (by omega))
    exact fun _ h => ⟨h.1.1,h.2⟩
  Dbound x _ := by
    rw [(erasedBridge br U Q).val]
    refine (mu_mono (Set.Subset.refl _) ?_).trans
      ((side_cost p (br.sub.trans j.sub) mass x).trans (by omega))
    exact fun _ h => h.1.2
  Cpoint x _ := by
    rw [(erasedBridge br U Q).val]
    refine (mu_mono (Set.Subset.refl _) ?_).trans
      ((side_cost p (br.sub.trans j.sub) mass x).trans (by omega))
    rintro y ⟨_,z,hz,e,_⟩
    change z = x at hz
    subst z
    exact e
  Dpoint y _ := by
    rw [(erasedBridge br U Q).val]
    exact (mu_mono (Set.Subset.refl _) (by exact fun _ h => h.1)).trans
      ((mu_point p (br.sub.trans j.sub) mass y).trans (by omega))
  A := j.A
  D x := j.J x \ Q
  L := j.J
  widthD x := (Finset.card_le_card Finset.sdiff_subset).trans ((ok.1 x).trans (by omega))
  widthL x := (ok.1 x).trans (by omega)
  traceD c := by
    by_cases hc : c ∈ Q
    · simp [hc,(erasedPair j q U Q).empty]
    · refine (q.mono ?_ (by exact fun _ h => h.1)).trans ((rem c hc).trans (by omega))
      exact fun _ h => ⟨h.1.1,h.1.2,(Finset.mem_sdiff.mp h.2).1⟩
  traceL c := by
    rw [(erasedBridge br U Q).val]
    exact (mu_mono br.sub (by exact fun _ h => h.1.2)).trans ((ok.2.1 c).trans (by omega))
  hit x _ y hy _ h := by
    obtain ⟨c,hx,hc⟩ := Finset.not_disjoint_iff.mp h
    exact Finset.not_disjoint_iff.mpr ⟨c,Finset.mem_sdiff.mpr ⟨hx,fun h => hy.2 ⟨c,h,hc⟩⟩,hc⟩
theorem shadowOfBipartiteMarking {T : SimpleGraph W} {a : ℕ}
    (mark : BipartiteMarking (BipFamily T a)) : ShadowMarking (BipFamily T a) := by
  intro s b d g f q P hg ok br big low
  obtain ⟨r,small⟩ := eraseCommon (fun i => (f i).J)
    (fun i X => (q i).mu ((q i).C ∩ X) (q i).D)
    (fun i => by simp [(q i).empty]) s (fun i => (ok i).1)
    (fun n => ⟨n,by simpa [Pair.total] using big n⟩)
  choose i U Q large com rem using fun n => small (n+s*s)
  obtain ⟨t,ht⟩ := mark d (a+1+s+b+r) (fun n => g (i n)) (fun n => f (i n))
    (fun n => erasedPair (f (i n)) (q (i n)) (U n) (Q n)) (fun n => hg (i n))
    (fun n => shadowInput (br (i n)) (ok (i n)) (hg (i n)).2 (low (i n)) (U n) (Q n) (rem n))
    (fun n => erasedLarge (br (i n)) (ok (i n)) (large n) (com n))
  refine ⟨t,?_⟩
  intro m
  obtain ⟨n,h,hm⟩ := ht (m+t)
  obtain ⟨piece,le⟩ := shadowOutput (erasedBridge (br (i n)) (U n) (Q n)) h hm
  exact ⟨i n,{piece with
    sub := fun _ hx => (piece.sub hx).1
    st := fun _ hy => (piece.st hy).1},le⟩
theorem theorem9_of_bipartite_marking {W : Type} [Finite W] {T : SimpleGraph W}
    {a : ℕ} (ht : T.IsTree) (mark : BipartiteMarking (BipFamily T a)) :
    BipartiteLists T a :=
  theorem9_remaining ht epsilonNet (edgeOfBipartiteMarking mark) (shadowOfBipartiteMarking mark)
end
end GS
end Mod_Marking

section Mod_Mark
namespace GS.Mark
open SimpleGraph Shadow Sampling
open scoped Classical
noncomputable section
variable {W : Type} {T : SimpleGraph W} {p : BipHost} {d : Bool} {s t b h H : ℕ}
def nb (p : BipHost) (X : Set p.V) := {y | ∃ x ∈ X, p.g.G.Adj x y}
structure Cover (p : BipHost) (d : Bool) (b : ℕ) where
  C : Set p.V
  D : Set p.V
  sc : ∀ x ∈ C, p.side x = d
  sd : ∀ x ∈ D, p.side x ≠ d
  ν : Set p.V → ℕ
  zero : ν ∅ = 0
  mono : Monotone ν
  sub : ∀ X Y, ν (X ∪ Y) ≤ ν X + ν Y
  cov : D ⊆ nb p C
  shadow : ∀ x ∈ D, ν (D ∩ nb p (C ∩ p.g.G.neighborSet x)) ≤ b
structure Thin (c : Cover p d b) (t : ℕ) where
  U : Set p.V
  V : Set p.V
  uc : U ⊆ c.C
  vd : V ⊆ c.D
  cov : V ⊆ nb p U
  A : Type
  K : p.V → Finset A
  I : p.V → Finset A
  widthK : ∀ x, (K x).card ≤ t
  widthI : ∀ y, (I y).card ≤ t
  cross : ∀ x ∈ U, ∀ y ∈ V, p.g.G.Adj x y → ¬ Disjoint (K x) (I y)
  trK : ∀ a, c.ν (V ∩ nb p {x | x ∈ U ∧ a ∈ K x}) ≤ t
  trI : ∀ a, c.ν {y | y ∈ V ∧ a ∈ I y} ≤ t
abbrev Family := ∀ (p : BipHost), Set p.V → Set p.V → Prop
def Fair (T : SimpleGraph W) (d : Bool) (R : Family) : Prop :=
  ∀ b (g : ℕ → BipHost) (c : ∀ i, Cover (g i) d b),
    (∀ i, ¬ T ⊴ (g i).g.G) → (∀ i, R (g i) (c i).D (c i).C) →
    (∀ i, i < (c i).ν (c i).D) →
    ∃ t, ∀ m, ∃ i, ∃ u : Thin (c i) t, m < (c i).ν u.V
def Her (R : Family) := ∀ {p X Y X' Y'}, R p X Y → X' ⊆ X → Y' ⊆ Y → R p X' Y'
def Goal (T : SimpleGraph W) (d : Bool) (R : Family) :=
  ∀ s (g : ℕ → BipHost) (j : ∀ i, Stage (g i)) (q : ∀ i, Pair (g i).g.G),
    (∀ i, ¬ T ⊴ (g i).g.G) → (∀ i, R (g i) (q i).C (q i).D) →
    (∀ i, MarkInput (j i) d (q i) s) → (∀ i, i < (q i).total) →
    ∃ t, ∀ m, ∃ i, ∃ h : MarkOutput (j i) (q i) t, m < (q i).mu h.W h.U
structure Job (p : BipHost) (d : Bool) (s : ℕ) where
  j : Stage p
  q : Pair p.g.G
  l : MarkInput j d q s
  ne : ∀ x ∈ q.C, (l.D x).Nonempty
variable (w : Job p d s)
def mask : SimpleGraph p.V where
  Adj x y := p.g.G.Adj x y ∧ x ∈ w.q.C ∪ w.q.D ∧ y ∈ w.q.C ∪ w.q.D
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩
theorem masked [Finite W] (ht : T.IsTree) (free : ¬ T ⊴ p.g.G) : ¬ T ⊴ mask w := by
  rintro ⟨f⟩
  apply free
  refine ⟨⟨f.toEmbedding,?_⟩⟩
  intro x y
  change p.g.G.Adj (f x) (f y) ↔ T.Adj x y
  by_cases eq : x = y
  · simp [eq]
  have inside (a b : W) (ne : a ≠ b) : f a ∈ w.q.C ∪ w.q.D := by
    obtain ⟨u⟩ := ht.connected a b
    cases u with
    | nil => exact (ne rfl).elim
    | cons e _ => exact (f.map_rel_iff.mpr e).2.1
  exact ⟨fun e => f.map_rel_iff.mp ⟨e,inside x y eq,inside y x (Ne.symm eq)⟩,
    fun e => (f.map_rel_iff.mpr e).1⟩
def maskedHost : BipHost :=
  {p with g := ⟨p.g.V,p.g.fin,mask w⟩,split := fun h => p.split h.1}
structure Zone (H : ℕ) (u : Pair (mask w)) where
  M : Set p.V
  Y : Set p.V
  mc : M ⊆ w.q.C
  yd : Y ⊆ w.q.D
  split : u.C ⊆ w.q.D \ Y
  dc : u.D ⊆ w.q.C \ M
  away : ∀ y ∈ Y, y ∉ w.j.reach M
  sat : ∀ y ∈ u.C, ∃ B, Packed w.j w.l.D M y B ∧ H ≤ B.card
  val : ∀ A B, u.mu A B = w.q.mu (B ∩ nb p A) Y
def zonePair (U V Y : Set p.V) (uc : U ⊆ w.q.D) (vc : V ⊆ w.q.C) : Pair (mask w) where
  C := U
  D := V
  mu A B := w.q.mu (B ∩ nb p A) Y
  empty := by intro; simp [nb,w.q.empty]
  empty' := by intro; simp [w.q.empty]
  mono := by
    intro A A' B B' hA hB
    apply w.q.mono _ (Set.Subset.refl _)
    rintro y ⟨hy,x,hx,e⟩
    exact ⟨hB hy,x,hA hx,e⟩
  sub := by
    intro A B C
    rw [Set.union_inter_distrib_right]
    exact w.q.sub' _ _ _
  sub' := by
    intro A B C
    rw [show nb p (A ∪ B) = nb p A ∪ nb p B by ext; simp [nb,or_and_right,exists_or],
      Set.inter_union_distrib_left]
    exact w.q.sub' _ _ _
  sep := w.q.sep.symm.mono uc vc
  indep := (mask w).isIndepSet_iff.mpr fun x hx y hy _ e =>
    p.split e.1 ((w.l.Dside x (uc hx)).trans (w.l.Dside y (uc hy)).symm)
theorem maskCost (X : Set p.V) (xc : X ⊆ w.q.C) (F : Set p.V) :
    w.q.mu {x | x ∈ X ∧ ¬ Far (mask w) F x} w.q.D ≤ F.ncard * (s+s) := by
  have hf := Set.toFinite F
  induction F,hf using Set.Finite.induction_on with
  | empty => simp [Far,w.q.empty]
  | @insert v F hv _ ih =>
    let Z := X ∩ (mask w).neighborSet v
    have small : w.q.mu Z w.q.D ≤ s := by
      by_cases hd : v ∈ w.q.D
      · refine (w.q.mono ?_ (Set.Subset.refl _)).trans (w.l.Cbound v hd)
        exact fun _ h => ⟨xc h.1,h.2.1⟩
      have e : Z = ∅ := by
        ext x
        refine iff_of_false (fun h => ?_) (by simp)
        exact p.split h.2.1 (boolMatch (w.l.Cside v (h.2.2.1.resolve_right hd)).symm
          (w.l.Cside x (xc h.1)).symm)
      rw [e,w.q.empty]; omega
    have pt : w.q.mu (X ∩ {v}) w.q.D ≤ s := by
      by_cases h : v ∈ X
      · exact (w.q.mono Set.inter_subset_right (Set.Subset.refl _)).trans (w.l.Cpoint v (xc h))
      simp [show X ∩ {v} = ∅ by ext; simp; grind,w.q.empty]
    let A := {x | x ∈ X ∧ ¬ Far (mask w) F x}
    rw [Set.ncard_insert_of_notMem hv,Nat.succ_mul]
    refine (w.q.mono ?_ (Set.Subset.refl _)).trans ((w.q.sub' A (X ∩ {v} ∪ Z) _).trans
      (Nat.add_le_add ih ((w.q.sub' _ _ _).trans (Nat.add_le_add pt small))))
    rintro x ⟨hx,hn⟩
    by_contra hc
    apply hn
    rintro y (rfl|hy)
    · rintro (rfl|e)
      · exact hc (.inr (.inl ⟨hx,rfl⟩))
      · exact hc (.inr (.inr ⟨hx,e⟩))
    · exact fun e => hc (.inl ⟨hx,fun f => f _ hy e⟩)
def zoneWorld (H : ℕ) : World (mask w) (s+s) where
  ok u := Nonempty (Zone w H u)
  trim := by
    rintro u ⟨z⟩ A B hA hB
    exact ⟨⟨z.M,z.Y,z.mc,z.yd,hA.trans z.split,hB.trans z.dc,z.away,
      fun x hx => z.sat x (hA hx),z.val⟩⟩
  point := by
    rintro u ⟨z⟩ x hx
    rw [z.val]
    refine (w.q.mono ?_ z.yd).trans ((w.l.Cbound x (z.split hx).1).trans (by omega))
    rintro y ⟨hy,a,(rfl : a = x),e⟩
    exact ⟨(z.dc hy).1,e⟩
  cost := by
    rintro u ⟨z⟩ F
    rw [z.val]
    exact (w.q.mono (by exact fun _ h => h.1) z.yd).trans (maskCost w u.D (fun _ h => (z.dc h).1) F)
theorem rowCost (X : Set p.V) (xd : X ⊆ w.q.D) (F : Set p.V) :
    w.q.mu w.q.C {x | x ∈ X ∧ ¬ Far (mask w) F x} ≤ F.ncard * (s+s) := by
  have hf := Set.toFinite F
  induction F,hf using Set.Finite.induction_on with
  | empty => simp [Far,w.q.empty']
  | @insert v F hv _ ih =>
    let Z := X ∩ (mask w).neighborSet v
    have small : w.q.mu w.q.C Z ≤ s := by
      by_cases hc : v ∈ w.q.C
      · refine (w.q.mono (Set.Subset.refl _) ?_).trans (w.l.Dbound v hc)
        exact fun _ h => ⟨xd h.1,h.2.1⟩
      have e : Z = ∅ := by
        ext x
        refine iff_of_false (fun h => ?_) (by simp)
        exact p.split h.2.1 ((w.l.Dside v (h.2.2.1.resolve_left hc)).trans
          (w.l.Dside x (xd h.1)).symm)
      rw [e,w.q.empty']; omega
    have pt : w.q.mu w.q.C (X ∩ {v}) ≤ s := by
      by_cases h : v ∈ X
      · exact (w.q.mono (Set.Subset.refl _) Set.inter_subset_right).trans (w.l.Dpoint v (xd h))
      simp [show X ∩ {v} = ∅ by ext; simp; grind,w.q.empty']
    let A := {x | x ∈ X ∧ ¬ Far (mask w) F x}
    rw [Set.ncard_insert_of_notMem hv,Nat.succ_mul]
    refine (w.q.mono (Set.Subset.refl _) ?_).trans ((w.q.sub _ A (X ∩ {v} ∪ Z)).trans
      (Nat.add_le_add ih ((w.q.sub _ _ _).trans (Nat.add_le_add pt small))))
    rintro x ⟨hx,hn⟩
    by_contra hc
    apply hn
    rintro y (rfl|hy)
    · rintro (rfl|e)
      · exact hc (.inr (.inl ⟨hx,rfl⟩))
      · exact hc (.inr (.inr ⟨hx,e⟩))
    · exact fun e => hc (.inl ⟨hx,fun f => f _ hy e⟩)
def Failed (m n : ℕ) :=
  ∀ h : MarkOutput w.j w.q m, w.q.mu h.W h.U ≤ n
theorem extractZone {m n : ℕ} (pos : 0 < H) (fail : Failed w (m+H+s) n)
    (X Y : Set p.V) (xc : X ⊆ w.q.C) (yd : Y ⊆ w.q.D) (large : n < w.q.mu X Y) :
    ∃ u : Pair (mask w), ∃ z : Zone w H u,
      m < u.total ∧ u.C ⊆ Y ∧ u.D ⊆ X ∧ z.Y ⊆ Y := by
  have bad : ¬ (∀ M ⊆ X, ∀ S ⊆ Y, S ⊆ w.j.reach M →
      (∀ y ∈ S, ∃ B, Packed w.j w.l.D M y B ∧ H ≤ B.card) →
      (∀ x ∈ X \ M, ∃ y ∈ S, p.g.G.Adj x y) →
      w.q.mu (X \ M) (Y \ w.j.reach M) ≤ m+H+s) := by
    intro good
    refine large.not_ge (fail ⟨X,Y,xc,yd,w.l.A,w.l.D,w.l.L,
      fun x => (w.l.widthD x).trans (by omega),fun x => (w.l.widthL x).trans (by omega),
      fun x hx => w.ne x (xc hx),?_,?_,fun x hx y hy => w.l.hit x (xc hx) y (yd hy),
      H,pos,by omega,good⟩)
    · intro a
      refine (w.q.mono ?_ yd).trans ((w.l.traceD a).trans (by omega))
      exact fun _ h => ⟨xc h.1,h.2⟩
    · intro a
      refine (w.q.mono xc ?_).trans ((w.l.traceL a).trans (by omega))
      exact fun _ h => ⟨yd h.1,h.2⟩
  push Not at bad
  obtain ⟨M,mx,S,sy,reach,sat,cov,gt⟩ := bad
  let V := X \ M
  let A := Y \ w.j.reach M
  have vc : V ⊆ w.q.C := fun _ h => xc h.1
  have ad : A ⊆ w.q.D := fun _ h => yd h.1
  refine ⟨zonePair w S V A (sy.trans yd) vc,
    ⟨M,A,mx.trans xc,ad,fun _ h => ⟨yd (sy h),fun a => a.2 (reach h)⟩,
      fun _ h => ⟨xc h.1,h.2⟩,fun _ h => h.2,sat,fun _ _ => rfl⟩,?_,sy,
      fun _ h => h.1,fun _ h => h.1⟩
  change m < w.q.mu (V ∩ nb p S) A
  have h : V ⊆ nb p S := by
    intro x hx
    obtain ⟨y,hy,e⟩ := cov x hx
    exact ⟨y,hy,e.symm⟩
  rw [Set.inter_eq_left.mpr h]
  exact (Nat.le_add_right m _).trans_lt ((Nat.le_add_right _ s).trans_lt gt)
variable {g : ℕ → BipHost} (f : ∀ i, Job (g i) d s)
def Fails := ∀ t, ∃ n, ∀ i, Failed (f i) t n
def zones (free : ∀ i, ¬ T ⊴ (g i).g.G) [Finite W] (ht : T.IsTree)
    (big : ∀ i, i < (f i).q.total) (fail : Fails f) (pos : 0 < H) :
    System T (s+s) where
  I := ℕ
  g i := (maskedHost (f i)).g
  free i := masked _ ht (free i)
  w i := zoneWorld (f i) H
  large := by
    intro m
    obtain ⟨n,hn⟩ := fail (m+H+s)
    obtain ⟨u,z,gt,_⟩ := extractZone (f n) pos (hn n) _ _
      (Set.Subset.refl _) (Set.Subset.refl _) (big n)
    exact ⟨n,u,⟨z⟩,gt⟩
  second := by
    intro b m
    obtain ⟨n,hn⟩ := fail (m+H+s)
    refine ⟨n+b*(s+s),?_⟩
    rintro i u ⟨z⟩ gt F hf
    let X := u.D ∩ nb (g i) u.C
    let A := {y | y ∈ z.Y ∧ Far (mask (f i)) F y}
    let B := {y | y ∈ z.Y ∧ ¬ Far (mask (f i)) F y}
    have xc : X ⊆ (f i).q.C := fun _ h => (z.dc h.1).1
    have le : u.total ≤ (f i).q.mu X A + b*(s+s) := by
      erw [Pair.total,z.val]
      have cov : z.Y ⊆ A ∪ B := fun y hy => (em _).imp (And.intro hy) (And.intro hy)
      exact ((f i).q.mono (Set.Subset.refl _) cov).trans (((f i).q.sub _ _ _).trans
        (Nat.add_le_add le_rfl (((f i).q.mono xc (Set.Subset.refl _)).trans
          ((rowCost _ _ z.yd F).trans (Nat.mul_le_mul_right _ hf)))))
    obtain ⟨v,l,hv,va,vx,la⟩ := extractZone (f i) pos (hn i) X A xc (fun _ h => z.yd h.1)
      (by omega)
    refine ⟨v,⟨l⟩,hv,fun _ h => (vx h).1,
      fun _ h => ⟨fun h' => (z.split h').2 (va h).1,(va h).2⟩,?_⟩
    intro Z hz
    erw [l.val,z.val]
    exact (f i).q.mono (fun _ h => ⟨h.1,(vx (hz h.1)).2⟩) (fun _ h => (la h).1)
variable {w} {u : Pair (mask w)} (z : Zone w H u)
def cover (low : ∀ x ∈ u.D, u.value x ≤ b) : Cover p d b where
  C := u.C
  D := u.D ∩ nb p u.C
  sc x hx := w.l.Dside x (z.split hx).1
  sd x hx := w.l.Cside x (z.dc hx.1).1
  ν X := w.q.mu X z.Y
  zero := w.q.empty _
  mono _ _ h := w.q.mono h (Set.Subset.refl _)
  sub X Y := w.q.sub' X Y z.Y
  cov _ h := h.2
  shadow x hx := by
    have le := low x hx.1
    rw [Pair.value,z.val] at le
    refine (w.q.mono ?_ (Set.Subset.refl _)).trans le
    rintro y ⟨hy,a,⟨ha,e⟩,e'⟩
    exact ⟨hy.1,a,⟨ha,e,Or.inl (z.dc hx.1).1,Or.inr (z.split ha).1⟩,e'⟩
structure Reverse (w : Job p d s) (v : Job p d t) (H : ℕ) : Prop where
  src : v.q.C ⊆ w.q.C
  tgt : v.q.D ⊆ w.q.D
  fail : ∀ m n, Failed w m n → Failed v m n
  old : ∀ x y, Disjoint (v.l.D x) (v.l.D y) → Disjoint (w.l.D x) (w.l.D y)
  lift : ∀ x ∈ v.q.C, ∃ a ∈ w.q.D, a ∉ v.q.D ∧ p.g.G.Adj a x ∧
    (∀ y ∈ v.q.C, Disjoint (v.l.D x) (v.l.D y) → ¬ p.g.G.Adj a y) ∧
    ∃ M ⊆ w.q.C, ∃ B, Packed w.j w.l.D M a B ∧ H ≤ B.card ∧
      ∀ y ∈ v.q.D, y ∉ w.j.reach M
theorem advance {low : ∀ x ∈ u.D, u.value x ≤ b} (a : Thin (cover z low) t) :
    ∃ v : Job p d (s+(t+t)), Reverse w v H ∧ v.q.total = (cover z low).ν a.V := by
  have get : ∀ x, x ∈ a.V → ∃ y ∈ a.U, p.g.G.Adj y x := fun _ h => a.cov h
  let r := fun x => if hx : x ∈ a.V then (get x hx).choose else x
  have hr (x) (hx : x ∈ a.V) : r x ∈ a.U ∧ p.g.G.Adj (r x) x := by
    simp only [r,dif_pos hx]
    exact (get x hx).choose_spec
  let L := fun x => a.I x ∪ a.K (r x)
  let D := fun x => ((w.l.D x).map (Function.Embedding.inl (β := a.A))) ∪
    ((L x).map Function.Embedding.inr)
  let E := fun x => (w.l.L x).map (Function.Embedding.inl (β := a.A))
  have xc : a.V ⊆ w.q.C := fun _ h => (z.dc (a.vd h).1).1
  let q := w.q.trim a.V z.Y xc z.yd
  let l : MarkInput w.j d q (s+(t+t)) := by
    refine ⟨fun _ hx => w.l.Cside _ (xc hx),fun _ hy => w.l.Dside _ (z.yd hy),
      ?_,?_,?_,?_,w.l.A ⊕ a.A,D,E,?_,?_,?_,?_,?_⟩
    · intro y hy
      refine (w.q.mono ?_ z.yd).trans ((w.l.Cbound y (z.yd hy)).trans (by omega))
      exact fun _ h => ⟨xc h.1,h.2⟩
    · intro x hx
      refine (w.q.mono xc ?_).trans ((w.l.Dbound x (xc hx)).trans (by omega))
      exact fun _ h => ⟨z.yd h.1,h.2⟩
    · exact fun x hx => (w.q.mono (Set.Subset.refl _) z.yd).trans
        ((w.l.Cpoint x (xc hx)).trans (by omega))
    · exact fun y hy => (w.q.mono xc (Set.Subset.refl _)).trans
        ((w.l.Dpoint y (z.yd hy)).trans (by omega))
    · intro x
      exact (Finset.card_union_le _ _).trans (by
        simpa using Nat.add_le_add (w.l.widthD x)
          ((Finset.card_union_le _ _).trans (Nat.add_le_add (a.widthI x) (a.widthK (r x)))))
    · intro x
      simpa [E] using (w.l.widthL x).trans (Nat.le_add_right s (t+t))
    · rintro (c|c)
      · refine (w.q.mono ?_ z.yd).trans ((w.l.traceD c).trans (by omega))
        exact fun _ h => ⟨xc h.1,by simpa [D,GS.inlValue,GS.inrValue] using h.2⟩
      · refine (w.q.mono ?_ (Set.Subset.refl _)).trans ((w.q.sub' _ _ _).trans
          ((Nat.add_le_add (a.trI c) (a.trK c)).trans (by omega)))
        rintro x ⟨hx,hc⟩
        simp only [D,L] at hc
        have hh : c ∈ L x := by simpa [L] using hc
        exact (Finset.mem_union.mp hh).imp (And.intro hx) (fun h =>
          ⟨hx,r x,⟨(hr x hx).1,h⟩,(hr x hx).2⟩)
    · rintro (c|c)
      · refine (w.q.mono xc ?_).trans ((w.l.traceL c).trans (by omega))
        exact fun _ h => ⟨z.yd h.1,by simpa [E,GS.inlValue] using h.2⟩
      · change w.q.mu a.V {y | y ∈ z.Y ∧ Sum.inr c ∈ E y} ≤ _
        simp [E,w.q.empty']
    · intro x hx y hy e bad
      obtain ⟨c,hc,hc'⟩ := Finset.not_disjoint_iff.mp (w.l.hit x (xc hx) y (z.yd hy) e bad)
      exact Finset.not_disjoint_iff.mpr ⟨.inl c,by simp [D,hc],
        by simp [E,hc']⟩
  have ne : ∀ x ∈ q.C, (l.D x).Nonempty := by
    intro x hx
    obtain ⟨c,hc⟩ := w.ne x (xc hx)
    exact ⟨Sum.inl c,show Sum.inl c ∈ D x by simp [D,hc]⟩
  let v : Job p d (s+(t+t)) := ⟨w.j,q,l,ne⟩
  refine ⟨v,⟨xc,z.yd,?_,?_,?_⟩,rfl⟩
  · intro m n hn out
    exact hn {out with wc := out.wc.trans xc,ud := out.ud.trans z.yd}
  · intro x y dis
    change Disjoint (D x) (D y) at dis
    exact Finset.disjoint_left.mpr fun c hx hy => Finset.disjoint_left.mp dis
      (show Sum.inl c ∈ D x by simp [D,hx])
      (by simp [D,hy])
  · intro x hx
    have hc : r x ∈ u.C := a.uc (hr x hx).1
    obtain ⟨B,hB,le⟩ := z.sat _ hc
    refine ⟨r x,(z.split hc).1,(z.split hc).2,(hr x hx).2,?_,z.M,z.mc,B,hB,le,z.away⟩
    intro y hy dis e
    obtain ⟨c,hl,hr'⟩ := Finset.not_disjoint_iff.mp (a.cross _ (hr x hx).1 y hy e)
    change Disjoint (D x) (D y) at dis
    exact Finset.disjoint_left.mp dis
      (show Sum.inr c ∈ D x by simp [D,L,hl])
      (by simp [D,L,hr'])
variable {R : Family}
theorem round [Finite W] (ht : T.IsTree) (her : Her R) (fair : Fair T d R)
    (free : ∀ i, ¬ T ⊴ (g i).g.G) (rel : ∀ i, R (g i) (f i).q.C (f i).q.D)
    (big : ∀ i, i < (f i).q.total) (fail : Fails f) (pos : 0 < H) :
    ∃ t, ∀ m, ∃ i, ∃ v : Job (g i) d t, Reverse (f i) v H ∧ m < v.q.total := by
  let L := zones f free ht big fail pos
  obtain ⟨b,hb⟩ := lemma6 ht L 2 (fun i => bipClique (maskedHost (f i))) epsilonNet
  have pick (m : ℕ) : ∃ i, ∃ u : Pair (mask (f i)), ∃ _ : Zone (f i) H u,
      m < u.total ∧ ∀ x ∈ u.D, u.value x ≤ b := by
    obtain ⟨i,u,⟨z⟩,hu,low⟩ := hb m
    exact ⟨i,u,z,hu,low⟩
  choose i u z hu low using pick
  let c := fun m => cover (z m) (low m)
  have large m : m < (c m).ν (c m).D := by
    have gt := hu m
    rw [Pair.total,(z m).val] at gt
    exact gt
  obtain ⟨t,thin⟩ := fair b (fun m => g (i m)) c (fun m => free (i m))
    (fun m => her (rel _) (fun _ h => ((z m).dc h.1).1) (fun _ h => ((z m).split h).1)) large
  refine ⟨s+(t+t),?_⟩
  intro m
  obtain ⟨n,a,ha⟩ := thin m
  obtain ⟨v,rev,eq⟩ := advance (z n) a
  exact ⟨i n,v,rev,by rw [eq]; exact ha⟩
structure Start (T : SimpleGraph W) (E O : Set W) : Prop where
  ne : E.Nonempty
  dis : Disjoint E O
  even : ∀ x ∈ E, ∀ y ∈ E, ¬ T.Adj x y
  odd : ∀ x ∈ O, ∀ y ∈ O, ¬ T.Adj x y
  closed : ∀ x ∈ O, ∀ y, T.Adj x y → y ∈ E
  conn : ∀ A : Set W, ∀ x ∈ E ∪ O, x ∈ A →
    (∀ y ∈ E ∪ O, y ∈ A → ∀ z ∈ E ∪ O, T.Adj y z → z ∈ A) → E ∪ O ⊆ A
structure Grow (T : SimpleGraph W) (E O : Set W) (x y : W) (K : Set W) : Prop where
  xe : x ∈ E
  out : y ∉ E ∪ O
  leaf : ∀ u ∈ E, T.Adj y u ↔ u = x
  fresh : ∀ v ∈ K, v ∉ E ∪ O
  att : ∀ v ∈ K, T.Adj y v
  avoid : ∀ v ∈ K, ∀ u ∈ O, ¬ T.Adj u v
variable {E O K : Set W} {x y : W}
theorem grow (ht : T.IsTree) (st : Start T E O) (sub : E ∪ O ≠ Set.univ) :
    ∃ x y K, Grow T E O x y K ∧ Start T (E ∪ K) (insert y O) := by
  have pick : ∃ x ∈ E, ∃ y ∉ E ∪ O, T.Adj x y := by
    by_contra! no
    obtain ⟨a,ha⟩ := st.ne
    have aux {b c : W} (u : T.Walk b c) (hb : b ∈ E ∪ O) : c ∈ E ∪ O := by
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
  have sa : E ∪ O ⊆ A := st.conn A _ (Or.inl hx) ax (by
    intro u _ hu v hv e
    exact by_contra fun hn => hy (((cross u hu v hn).mp e).2 ▸ hv))
  let K := T.neighborSet y \ {x}
  have ka (v) (hv : v ∈ K) : v ∉ A := by
    intro av
    exact hv.2 ((cross v av y ay).mp hv.1.symm).1
  have miss (u) (hu : u ∈ E ∪ O) (v) (hv : v ∈ K) : ¬ T.Adj u v := by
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
    have inc : E ∪ O ⊆ (E ∪ K) ∪ insert y O :=
      fun _ h => h.imp Or.inl Or.inr
    have yn : y ∈ (E ∪ K) ∪ insert y O := .inr (.inl rfl)
    have old : ∃ u ∈ E ∪ O, u ∈ B := by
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
structure Placed (w : Job p d s) (T : SimpleGraph W) (E O : Set W) where
  e : W → p.V
  o : W → p.V
  src : ∀ x ∈ E, e x ∈ w.q.C
  tgt : ∀ y ∈ O, o y ∈ w.q.D
  dis : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → Disjoint (w.l.D (e x)) (w.l.D (e y))
  inj : Set.InjOn o O
  adj : ∀ x ∈ E, ∀ y ∈ O, p.g.G.Adj (o y) (e x) ↔ T.Adj y x
theorem complete (st : Start T E O) (eq : E ∪ O = Set.univ) (u : Placed w T E O) :
    T ⊴ p.g.G := by
  let j := fun x => if x ∈ E then u.e x else u.o x
  have eo (x) (hx : x ∉ E) : x ∈ O :=
    Or.resolve_left (show x ∈ E ∪ O by simp [eq]) hx
  have ne (x) (hx : x ∈ E) (y) (hy : y ∈ O) : u.e x ≠ u.o y := fun e =>
    w.l.Cside _ (u.src x hx) ((congrArg p.side e).trans (w.l.Dside _ (u.tgt y hy)))
  refine ⟨⟨⟨j,?_⟩,?_⟩⟩
  · intro x y e
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp only [j,hx,hy,ite_true,ite_false] at e
    · by_contra h
      obtain ⟨a,ha⟩ := w.ne _ (u.src x hx)
      exact Finset.disjoint_left.mp (u.dis x hx y hy h) ha (e ▸ ha)
    · exact (ne x hx y (eo y hy) e).elim
    · exact (ne y hy x (eo x hx) e.symm).elim
    · exact u.inj (eo x hx) (eo y hy) e
  · intro x y
    change p.g.G.Adj (j x) (j y) ↔ _
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E <;> simp only [j,hx,hy,ite_true,ite_false]
    · exact iff_of_false (fun e => p.split e (boolMatch (w.l.Cside _ (u.src x hx)).symm
        (w.l.Cside _ (u.src y hy)).symm)) (st.even x hx y hy)
    · rw [p.g.G.adj_comm,T.adj_comm]; exact u.adj x hx y (eo y hy)
    · exact u.adj y hy x (eo x hx)
    · exact iff_of_false (fun e => p.split e ((w.l.Dside _ (u.tgt x (eo x hx))).trans
        (w.l.Dside _ (u.tgt y (eo y hy))).symm)) (st.odd x (eo x hx) y (eo y hy))
def cap (n s : ℕ) := n*s + n*s + n + 1
theorem lift [Fintype W] {v : Job p d t} (gr : Grow T E O x y K)
    (step : Reverse w v (cap (Fintype.card W) s)) (u : Placed v T E O) :
    Nonempty (Placed w T (E ∪ K) (insert y O)) := by
  obtain ⟨a,ha,na,ea,miss,M,mc,B,hB,big,away⟩ := step.lift _ (u.src x gr.xe)
  let D := Finset.univ.biUnion fun i => w.l.D (u.e i)
  let L := Finset.univ.biUnion fun i => w.l.L (u.o i)
  let n := Fintype.card W
  have width : (D ∪ L).card + n ≤ B.card := by
    refine le_trans ?_ big
    unfold cap
    refine le_trans ?_ (Nat.le_succ _)
    refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) _
    · exact Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ s (fun i _ => w.l.widthD _))
    · exact Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ s (fun i _ => w.l.widthL _))
  obtain ⟨A,ab,cnt,good⟩ := avoidUsed w.l.D B (D ∪ L) hB.2 n width
  let r := (Fintype.equivOfCardEq (α := W) (β := A) (by simpa [n] using cnt.symm))
  let k := fun i => (r i).val
  have kb i : k i ∈ B := ab (r i).property
  have kd i j : Disjoint (w.l.D (k i)) (w.l.D (u.e j)) :=
    (good _ (r i).property).mono_right ((Finset.subset_biUnion_of_mem
      (fun i => w.l.D (u.e i)) (Finset.mem_univ j)).trans Finset.subset_union_left)
  have ok i j (hj : j ∈ O) : ¬ p.g.G.Adj (u.o j) (k i) := by
    intro e
    have h' := hB.1 _ (kb i)
    have tgt := u.tgt j hj
    have hit := w.l.hit _ (mc h'.1) _ (step.tgt tgt) e.symm
      (fun dis => away _ tgt ⟨k i,h'.1,e.symm,dis⟩)
    exact hit ((good _ (r i).property).mono_right ((Finset.subset_biUnion_of_mem
      (fun i => w.l.L (u.o i)) (Finset.mem_univ j)).trans Finset.subset_union_right))
  let e := fun i => if i ∈ E then u.e i else k i
  let o := fun i => if i = y then a else u.o i
  have ek (i) (hi : i ∈ K) : e i = k i := if_neg fun h => gr.fresh _ hi (.inl h)
  have oo (i) (hi : i ∈ O) : o i = u.o i := if_neg fun (h : i = y) => gr.out (.inr (h ▸ hi))
  refine ⟨⟨e,o,?_,?_,?_,?_,?_⟩⟩
  · rintro i (hi|hi)
    · rw [show e i = u.e i from if_pos hi]; exact step.src (u.src i hi)
    · rw [ek i hi]; exact mc (hB.1 _ (kb i)).1
  · rintro i (rfl|hi)
    · simpa [o] using ha
    · rw [oo _ hi]; exact step.tgt (u.tgt _ hi)
  · rintro i (hi|hi) j (hj|hj) hn
    · simp only [e,hi,hj,ite_true]; exact step.old _ _ (u.dis i hi j hj hn)
    · rw [ek j hj,show e i = u.e i from if_pos hi]; exact (kd j i).symm
    · rw [ek i hi,show e j = u.e j from if_pos hj]; exact kd i j
    · rw [ek i hi,ek j hj]
      exact hB.2 _ (kb i) _ (kb j) (fun h => hn (r.injective (Subtype.ext h)))
  · rintro i (rfl|hi) j (rfl|hj) he
    · rfl
    · rw [oo _ hj,show o _ = a from if_pos rfl] at he
      exact (na (he.symm ▸ u.tgt _ hj)).elim
    · rw [oo _ hi,show o _ = a from if_pos rfl] at he
      exact (na (he ▸ u.tgt _ hi)).elim
    · rw [oo _ hi,oo _ hj] at he; exact u.inj hi hj he
  · rintro i (hi|hi) j (rfl|hj)
    · rw [show e i = u.e i from if_pos hi,show o _ = a from if_pos rfl,gr.leaf i hi]
      exact ⟨fun h => by_contra fun hn => miss _ (u.src i hi) (u.dis x gr.xe i hi (Ne.symm hn)) h,
        by rintro rfl; exact ea⟩
    · rw [show e i = u.e i from if_pos hi,oo _ hj]; exact u.adj i hi _ hj
    · rw [ek i hi,show o _ = a from if_pos rfl]
      exact iff_of_true (hB.1 _ (kb i)).2.1.symm (gr.att _ hi)
    · rw [ek i hi,oo _ hj]; exact iff_of_false (ok i j hj) (gr.avoid i hi j hj)
def Force (T : SimpleGraph W) (d : Bool) (R : Family) (E O : Set W) :=
  ∀ s (g : ℕ → BipHost) (f : ∀ i, Job (g i) d s),
    (∀ i, ¬ T ⊴ (g i).g.G) → (∀ i, R (g i) (f i).q.C (f i).q.D) →
    (∀ i, i < (f i).q.total) → Fails f →
    ∃ i, Nonempty (Placed (f i) T E O)
theorem one (T : SimpleGraph W) (d : Bool) (R : Family) (x : W) :
    Force T d R {x} ∅ := by
  intro s g f _ _ big _
  have ne : (f 0).q.C.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro e
    have h := big 0
    rw [Pair.total,e,(f 0).q.empty] at h
    omega)
  obtain ⟨a,ha⟩ := ne
  exact ⟨0,⟨⟨fun _ => a,fun _ => a,fun _ _ => ha,by simp,by simp,by simp [Set.InjOn],by simp⟩⟩⟩
theorem more [Fintype W] (ht : T.IsTree) (her : Her R) (fair : Fair T d R)
    (gr : Grow T E O x y K) (ih : Force T d R E O) : Force T d R (E ∪ K) (insert y O) := by
  intro s g f free rel big fail
  obtain ⟨t,h⟩ := round f ht her fair free rel big fail
    (show 0 < cap (Fintype.card W) s by unfold cap; omega)
  choose i v rev large using h
  have bad : Fails v := by
    intro t
    obtain ⟨n,hn⟩ := fail t
    exact ⟨n,fun m => (rev m).fail _ _ (hn _)⟩
  obtain ⟨m,⟨u⟩⟩ := ih t (fun m => g (i m)) v (fun _ => free _)
    (fun m => her (rel _) (rev m).src (rev m).tgt) large bad
  exact ⟨i m,lift gr (rev m) u⟩
theorem all [Fintype W] (ht : T.IsTree) (her : Her R) (fair : Fair T d R) :
    ∃ E O, Start T E O ∧ E ∪ O = Set.univ ∧ Force T d R E O := by
  obtain ⟨x⟩ := ht.connected.nonempty
  let S := Finset.univ.filter fun O : Finset W => ∃ E, Start T E O ∧ Force T d R E O
  have st : Start T {x} ∅ :=
    ⟨⟨x,rfl⟩,by simp,by simp,by simp,by simp,by simp⟩
  have ns : S.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by simpa using (show ∃ E, Start T E ∅ ∧ Force T d R E ∅ from ⟨_,st,one _ _ _ x⟩)⟩⟩
  obtain ⟨O,hO,mx⟩ := S.exists_max_image Finset.card ns
  obtain ⟨E,st,force⟩ := (Finset.mem_filter.mp hO).2
  refine ⟨E,O,st,?_,force⟩
  by_contra hn
  obtain ⟨x,y,K,gr,st'⟩ := grow ht st hn
  have le := mx (insert y O) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [Finset.coe_insert]
    exact ⟨_,st',more ht her fair gr force⟩⟩)
  rw [Finset.card_insert_of_notMem (show y ∉ O from fun h => gr.out (.inr h))] at le
  omega
def init {j : Stage p} {q : Pair p.g.G} (a : MarkInput j d q s) : Job p d (s+1) where
  j := j
  q := q
  l := by
    let L := fun x => (a.L x).map (Function.Embedding.inl (β := p.V))
    refine ⟨a.Cside,a.Dside,fun x hx => (a.Cbound x hx).trans (by omega),
      fun x hx => (a.Dbound x hx).trans (by omega),fun x hx => (a.Cpoint x hx).trans (by omega),
      fun x hx => (a.Dpoint x hx).trans (by omega),a.A ⊕ p.V,named a.D,L,namedWidth _ a.widthD,
      fun x => by simpa [L] using (a.widthL x).trans (Nat.le_succ _),?_,?_,?_⟩
    · rintro (c|x)
      · simpa [named,GS.inlValue] using (a.traceD c).trans (Nat.le_succ _)
      · by_cases hx : x ∈ q.C
        · have he : {y | y ∈ q.C ∧ Sum.inr x ∈ named a.D y} = {x} := by
            ext; simp [named]; grind
          rw [he]; exact (a.Cpoint x hx).trans (Nat.le_succ _)
        · have he : {y | y ∈ q.C ∧ Sum.inr x ∈ named a.D y} = ∅ := by
            ext; simp [named]; grind
          rw [he,q.empty]; omega
    · rintro (c|x)
      · simpa [L,GS.inlValue] using (a.traceL c).trans (Nat.le_succ _)
      · simp [L,q.empty']
    · intro x hx y hy e bad
      obtain ⟨c,hc,hc'⟩ := Finset.not_disjoint_iff.mp (a.hit _ hx _ hy e bad)
      exact Finset.not_disjoint_iff.mpr ⟨.inl c,by simp [named,hc],
        by simp [L,hc']⟩
  ne := fun x _ => ⟨Sum.inr x,Finset.mem_insert_self _ _⟩
theorem claim20 [Finite W] (ht : T.IsTree) (her : Her R) (fair : Fair T d R) :
    Goal T d R := by
  let _ := Fintype.ofFinite W
  obtain ⟨E,O,st,eq,force⟩ := all ht her fair
  intro s g j q free rel l big
  by_contra! fail
  obtain ⟨i,⟨u⟩⟩ := force (s+1) g (fun i => init (l i)) free rel big fail
  exact free i (complete st eq u)
structure Grove (T : SimpleGraph W) (k : ℕ) (p : BipHost) (C D : Set p.V) where
  F : p.V → Set p.V
  root : ∀ x ∈ C, x ∈ F x
  quiet : ∀ x ∈ C, ∀ y ∈ F x, y ≠ x → Far p.g.G D y
  sep : ∀ x ∈ C, ∀ z ∈ C, x ≠ z → ∀ u ∈ F x, ∀ v ∈ F z, ¬ Near p.g.G u v
  tree : ∀ x ∈ C, ∀ a S, Plan T a S → S.ncard ≤ k →
    ∃ f, CopyOn T p.g.G S f ∧ f a = x ∧ ∀ i ∈ S, f i ∈ F x
def Trees (T : SimpleGraph W) (k : ℕ) : Family := fun p C D => Nonempty (Grove T k p C D)
variable {k m : ℕ} {c : Cover p d b} {U V : Set p.V}
theorem treesHer (T : SimpleGraph W) (k : ℕ) : Her (Trees T k) := by
  rintro p X Y X' Y' ⟨a⟩ hx hy
  exact ⟨⟨a.F,fun _ h => a.root _ (hx h),fun _ h _ hv ne _ hu =>
    a.quiet _ (hx h) _ hv ne _ (hy hu),fun _ h _ g => a.sep _ (hx h) _ (hx g),
    fun _ h => a.tree _ (hx h)⟩⟩
structure Saved (c : Cover p d b) (k : ℕ) (U V : Set p.V) where
  uc : U ⊆ c.C
  vd : V ⊆ c.D
  cov : V ⊆ nb p U
  S : p.V → Set p.V
  many : ∀ x ∈ U, k ≤ (S x).ncard
  sub : ∀ x ∈ U, S x ⊆ c.D \ V
  hit : ∀ x ∈ U, ∀ z ∈ S x, ∀ y ∈ U, p.g.G.Adj y z ↔ y = x
theorem revNear {u v : p.V} (h : Near p.g.G u v) : Near p.g.G v u :=
  h.imp Eq.symm Adj.symm
theorem nextTrees [Finite W] (a : Grove T k p c.D c.C)
    (r : Saved c (k+2) U V) : Trees T (k+1) p U V := by
  let Y := fun x => {v | ∃ z ∈ r.S x, v ∈ a.F z}
  let F := fun x => insert x (Y x)
  have sub (x) (hx : x ∈ U) (z) (hz : z ∈ r.S x) := (r.sub x hx hz).1
  have miss (x) (hx : x ∈ U) (z) (hz : z ∈ r.S x)
      (y) (hy : y ∈ U) (ne : y ≠ x) (v) (hv : v ∈ a.F z) : ¬ Near p.g.G y v := by
    by_cases e : v = z
    · subst v
      rintro (rfl|h)
      · exact c.sd _ (sub _ hx _ hz) (c.sc _ (r.uc hy))
      · exact ne ((r.hit _ hx _ hz _ hy).mp h)
    exact a.quiet _ (sub _ hx _ hz) _ hv e _ (r.uc hy)
  refine ⟨⟨F,fun _ _ => .inl rfl,?_,?_,?_⟩⟩
  · rintro x hx v (rfl|⟨z,hz,hv⟩) ne y hy
    · exact (ne rfl).elim
    exact a.sep y (r.vd hy) z (sub _ hx _ hz) (fun e => (r.sub _ hx hz).2 (e ▸ hy))
      y (a.root y (r.vd hy)) v hv
  · rintro x hx y hy ne u (rfl|⟨z,hz,hu⟩) v (rfl|⟨w,hw,hv⟩)
    · exact fun h => h.elim ne fun e => p.split e
        ((c.sc _ (r.uc hx)).trans (c.sc _ (r.uc hy)).symm)
    · exact miss _ hy _ hw _ hx ne v hv
    · exact fun h => miss _ hx _ hz _ hy ne.symm u hu (revNear h)
    · have zw : z ≠ w := by
        intro e; subst w
        exact ne ((r.hit _ hy _ hw _ hx).mp ((r.hit _ hx _ hz _ hx).mpr rfl))
      exact a.sep _ (sub _ hx _ hz) _ (sub _ hy _ hw) zw _ hu _ hv
  · intro x hx i A plan bound
    have put : ∀ j B, Plan T j B → B.ncard < A.ncard →
        ∀ D : Set p.V, D.ncard ≤ k+1 → (∀ v ∈ D, v ∈ Y x) →
        ∃ f, CopyOn T p.g.G B f ∧ p.g.G.Adj x (f j) ∧
          (∀ i ∈ B, f i ∈ Y x ∧ Far p.g.G D (f i)) ∧
          ∀ i ∈ B, i ≠ j → ¬ Near p.g.G x (f i) := by
      intro j B t small D hd good
      let own := fun v => if hv : v ∈ D then (good v hv).choose else x
      have ho (v) (hv : v ∈ D) : own v ∈ r.S x ∧ v ∈ a.F (own v) := by
        simp only [own,dif_pos hv]
        exact (good v hv).choose_spec
      have big := r.many x hx
      have ex : ¬ r.S x ⊆ own '' D := fun h => by
        have := (Set.ncard_le_ncard h).trans Set.ncard_image_le
        omega
      obtain ⟨z,hz,hn⟩ := Set.not_subset.mp ex
      obtain ⟨f,hf,eq,mem⟩ := a.tree z (sub _ hx _ hz) j B t (by omega)
      refine ⟨f,hf,by rw [eq]; exact (r.hit _ hx _ hz _ hx).mpr rfl,?_,?_⟩
      · intro i hi
        refine ⟨⟨z,hz,mem i hi⟩,?_⟩
        intro v hv
        exact a.sep _ (sub _ hx _ (ho v hv).1) z (sub _ hx _ hz)
          (fun e => hn ⟨v,hv,e⟩) v (ho v hv).2 _ (mem i hi)
      · intro i hi ne
        exact a.quiet z (sub _ hx _ hz) _ (mem i hi)
          (fun e => ne (hf.inj hi (root_mem t) (e.trans eq.symm))) _ (r.uc hx)
    obtain ⟨f,hf,he,mem⟩ := assemble plan x (fun v => v ∈ Y x) ∅ (k+1)
      (by simpa using bound) put (by simp)
    refine ⟨f,hf,he,?_⟩
    intro j hj
    by_cases h : j = i
    · exact Or.inl (h ▸ he)
    exact Or.inr (mem j hj h).1
theorem singleton (y : p.V) (hy : y ∈ c.D) : c.ν {y} ≤ b := by
  obtain ⟨x,hx,e⟩ := c.cov hy
  refine (c.mono ?_).trans (c.shadow y hy)
  rintro _ (rfl : _ = y)
  exact ⟨hy,x,⟨hx,e.symm⟩,e⟩
theorem minimal (uc : U ⊆ c.C) (vd : V ⊆ c.D) (cov : V ⊆ nb p U) :
    ∃ X ⊆ U, V ⊆ nb p X ∧ ∃ a : Thin c (b+1), a.U = X ∧ a.V ⊆ V ∧
      ∀ x ∈ X, ∃ z ∈ a.V, ∀ y ∈ X, p.g.G.Adj y z ↔ y = x := by
  let _ := Fintype.ofFinite p.g.V
  let G := Finset.univ.filter fun A : Finset p.V => ↑A ⊆ U ∧ V ⊆ nb p ↑A
  have ng : G.Nonempty := ⟨U.toFinset,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa⟩⟩
  obtain ⟨A,hA,mn⟩ := G.exists_min_image Finset.card ng
  obtain ⟨au,va⟩ := (Finset.mem_filter.mp hA).2
  have ex (x : p.V) (hx : x ∈ A) : ∃ z ∈ V, ∀ y ∈ A, p.g.G.Adj y z ↔ y = x := by
    have hn : ¬ V ⊆ nb p ↑(A.erase x) := by
      intro h
      have le := mn (A.erase x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun _ h => au (Finset.mem_of_mem_erase h),h⟩)
      rw [Finset.card_erase_of_mem hx] at le
      have := Finset.card_pos.mpr ⟨x,hx⟩
      omega
    obtain ⟨z,hz,nz⟩ := Set.not_subset.mp hn
    have one (y) (hy : y ∈ A) (e : p.g.G.Adj y z) : y = x :=
      by_contra fun ne => nz ⟨y,Finset.mem_erase.mpr ⟨ne,hy⟩,e⟩
    obtain ⟨y,hy,e⟩ := va hz
    exact ⟨z,hz,fun u hu => ⟨one u hu,fun eq => (show y = u from
      (one y hy e).trans eq.symm) ▸ e⟩⟩
  let z := fun x => if h : x ∈ A then (ex x h).choose else x
  have hz (x) (hx : x ∈ A) : z x ∈ V ∧ ∀ y ∈ A, p.g.G.Adj y (z x) ↔ y = x := by
    simp only [z,dif_pos hx]
    exact (ex x hx).choose_spec
  let Z := z '' (A : Set p.V)
  have zv : Z ⊆ V := by rintro _ ⟨x,hx,rfl⟩; exact (hz x hx).1
  let own := fun y => if h : y ∈ Z then h.choose else y
  have owner (x) (hx : x ∈ A) : own (z x) = x := by
    have h : z x ∈ Z := ⟨x,hx,rfl⟩
    have h' := h.choose_spec
    simp only [own,dif_pos h]
    apply ((hz x hx).2 _ h'.1).mp
    have ee := ((hz _ h'.1).2 _ h'.1).mpr rfl
    rw [h'.2] at ee
    exact ee
  have bound (x : p.V) (B : Set p.V) (sub : B ⊆ Z)
      (unique : ∀ y ∈ B, own y = x) : c.ν B ≤ b+1 := by
    rcases B.eq_empty_or_nonempty with e|⟨y,hy⟩
    · rw [e,c.zero]; omega
    obtain ⟨i,hi,he⟩ := sub hy
    have e : B ⊆ {y} := by
      intro u hu
      obtain ⟨j,hj,hj'⟩ := sub hu
      have ij : i = j := by
        rw [← owner i hi,he,← owner j hj,hj',unique _ hy,unique _ hu]
      exact hj'.symm.trans ((congrArg z ij.symm).trans he)
    exact (c.mono e).trans ((singleton _ (vd (zv (sub hy)))).trans (by omega))
  refine ⟨A,au,va,⟨A,Z,au.trans uc,zv.trans vd,zv.trans va,p.V,fun x => {x},fun y => {own y},
    by simp,by simp,?_,?_,?_⟩,rfl,zv,fun x hx => ⟨z x,⟨x,hx,rfl⟩,(hz x hx).2⟩⟩
  · rintro x hx _ ⟨y,hy,rfl⟩ e
    simp [owner _ hy,((hz _ hy).2 x hx).mp e]
  · intro x
    refine bound x _ (fun _ h => h.1) ?_
    rintro _ ⟨⟨y,hy,rfl⟩,i,⟨hi,hm⟩,e⟩
    exact (owner _ hy).trans ((((hz y hy).2 i hi).mp e).symm.trans (Finset.mem_singleton.mp hm).symm)
  · exact fun x => bound x _ (fun _ h => h.1) (fun _ h => (Finset.mem_singleton.mp h.2).symm)
theorem save (bad : ∀ u : Thin c (b+1), c.ν u.V ≤ m) (k : ℕ) :
    ∃ U V, Nonempty (Saved c k U V) ∧ c.ν c.D ≤ c.ν V + k*m := by
  induction k with
  | zero =>
    exact ⟨_,_,⟨⟨Set.Subset.refl _,Set.Subset.refl _,c.cov,fun _ => ∅,
      by simp,by simp,by simp⟩⟩,by simp⟩
  | succ k ih =>
    obtain ⟨U,V,⟨r⟩,le⟩ := ih
    obtain ⟨X,xu,cov,a,_,av,pick⟩ := minimal r.uc r.vd r.cov
    let S := fun x => r.S x ∪ {z | z ∈ a.V ∧ ∀ y ∈ X, p.g.G.Adj y z ↔ y = x}
    refine ⟨X,V \ a.V,⟨⟨xu.trans r.uc,fun _ h => r.vd h.1,fun _ h => cov h.1,S,?_,?_,?_⟩⟩,?_⟩
    · intro x hx
      obtain ⟨z,hz,hp⟩ := pick x hx
      have h : z ∉ r.S x := fun h => (r.sub _ (xu hx) h).2 (av hz)
      refine (Nat.succ_le_succ (r.many _ (xu hx))).trans ?_
      rw [Nat.succ_eq_add_one,← Set.ncard_insert_of_notMem h]
      exact Set.ncard_le_ncard (Set.insert_subset (.inr ⟨hz,hp⟩) Set.subset_union_left)
    · rintro x hx z (h|h)
      · exact ⟨(r.sub _ (xu hx) h).1,fun e => (r.sub _ (xu hx) h).2 e.1⟩
      · exact ⟨a.vd h.1,fun e => e.2 h.1⟩
    · rintro x hx z (h|h) y hy
      · exact r.hit x (xu hx) z h y (xu hy)
      exact h.2 _ hy
    · have u : V ⊆ (V \ a.V) ∪ a.V := fun _ h =>
        or_iff_not_imp_right.mpr fun hn => ⟨h,hn⟩
      have := (c.mono u).trans (c.sub _ _)
      have := bad a
      rw [Nat.succ_mul]
      omega
def ordinary (p : BipHost) : Stage p := ⟨∅,Set.empty_subset _,Unit,fun _ => ∅⟩
def ordinaryPair (r : Saved c k U V) : Pair p.g.G where
  C := U
  D := V
  mu A B := c.ν (B ∩ nb p A)
  empty := by intro; simp [nb,c.zero]
  empty' := by intro; simp [c.zero]
  mono := by
    intro A A' B B' hA hB
    apply c.mono
    rintro y ⟨hy,x,hx,e⟩
    exact ⟨hB hy,x,hA hx,e⟩
  sub := by
    intro A B C
    rw [Set.union_inter_distrib_right]
    exact c.sub _ _
  sub' := by
    intro A B C
    rw [show nb p (A ∪ B) = nb p A ∪ nb p B by ext; simp [nb,or_and_right,exists_or],
      Set.inter_union_distrib_left]
    exact c.sub _ _
  sep := Set.disjoint_left.mpr fun x hx hy => c.sd x (r.vd hy) (c.sc x (r.uc hx))
  indep := p.g.G.isIndepSet_iff.mpr fun x hx y hy _ e =>
    p.split e ((c.sc x (r.uc hx)).trans (c.sc y (r.uc hy)).symm)
theorem hood (x) (hx : x ∈ c.C) : c.ν (c.D ∩ p.g.G.neighborSet x) ≤ b := by
  rcases (c.D ∩ p.g.G.neighborSet x).eq_empty_or_nonempty with h|⟨y,hy,e⟩
  · rw [h,c.zero]; omega
  refine (c.mono ?_).trans (c.shadow y hy)
  exact fun _ h => ⟨h.1,x,⟨hx,e.symm⟩,h.2⟩
def ordinaryInput (r : Saved c k U V) :
    MarkInput (ordinary p) (!d) (ordinaryPair r) b where
  Cside x hx := by rw [c.sc x (r.uc hx)]; simp
  Dside y hy := boolMatch (c.sd y (r.vd hy)).symm (by simp)
  Cbound y hy := by
    refine (c.mono ?_).trans (c.shadow y (r.vd hy))
    rintro z ⟨hz,x,⟨hx,e⟩,e'⟩
    exact ⟨r.vd hz,x,⟨r.uc hx,e⟩,e'⟩
  Dbound x hx := by
    refine (c.mono ?_).trans (hood x (r.uc hx))
    exact fun _ h => ⟨r.vd h.1.1,h.1.2⟩
  Cpoint x hx := by
    refine (c.mono ?_).trans (hood x (r.uc hx))
    rintro y ⟨hy,z,(rfl : z = x),e⟩
    exact ⟨r.vd hy,e⟩
  Dpoint y hy := (c.mono Set.inter_subset_left).trans (singleton _ (r.vd hy))
  A := Empty
  D _ := ∅
  L _ := ∅
  widthD := by simp
  widthL := by simp
  traceD a := nomatch a
  traceL a := nomatch a
  hit _ _ _ _ _ bad := (bad (Finset.disjoint_left.mpr fun _ h => (Finset.notMem_empty _ h).elim)).elim
theorem getThin {r : Saved c k U V} (h : MarkOutput (ordinary p) (ordinaryPair r) t)
    (large : m+t < (ordinaryPair r).mu h.W h.U) :
    ∃ a : Thin c (t+t*t), m < c.ν a.V := by
  obtain ⟨z⟩ := trimMarked h
  let Y := h.U ∩ nb p z.M
  have big : m < c.ν Y := by
    have inc : h.U ∩ nb p h.W ⊆ Y ∪ ((h.U \ (ordinary p).reach z.M) ∩ nb p (h.W \ z.M)) := by
      rintro y ⟨hy,x,hx,e⟩
      by_cases hn : y ∈ nb p z.M
      · exact Or.inl ⟨hy,hn⟩
      refine Or.inr ⟨⟨hy,?_⟩,x,⟨hx,fun h => hn ⟨x,h,e⟩⟩,e⟩
      rintro ⟨w,hw,e,_⟩; exact hn ⟨w,hw,e⟩
    have le : (ordinaryPair r).mu h.W h.U ≤ c.ν Y + t :=
      (c.mono inc).trans ((c.sub _ _).trans (Nat.add_le_add le_rfl z.residual))
    omega
  let I := fun y => (z.B y).biUnion h.K
  have tr (a) : c.ν (Y ∩ nb p {x | x ∈ z.M ∧ a ∈ h.K x}) ≤ t+t*t := by
    refine (c.mono ?_).trans ((h.trK a).trans (by omega))
    rintro y ⟨hy,x,⟨hx,ha⟩,e⟩
    exact ⟨hy.1,x,⟨z.mw hx,ha⟩,e⟩
  refine ⟨⟨z.M,Y,z.mw.trans (h.wc.trans r.uc),fun _ hy => r.vd (h.ud hy.1),
    fun _ h => h.2,h.A,h.K,I,fun x => (h.wK x).trans (by omega),?_,?_,tr,?_⟩,big⟩
  · intro y
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun x _ => h.wK x)).trans
    exact (Nat.mul_le_mul_right _ (z.count y)).trans (Nat.le_add_left _ _)
  · intro x hx y hy e
    obtain ⟨w,hw,hn⟩ := z.maximal x hx y hy.1 e (Finset.disjoint_left.mpr fun _ bad => (Finset.notMem_empty _ bad).elim)
    exact fun bad => hn (bad.mono_right (Finset.subset_biUnion_of_mem _ hw))
  · intro a
    refine (c.mono ?_).trans (tr a)
    rintro y ⟨hy,ha⟩
    obtain ⟨x,hx,hc⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨hm,e,_⟩ := z.valid _ hy.1 _ hx
    exact ⟨hy,x,⟨hm,hc⟩,e⟩
theorem fairNext (goal : Goal T (!d) (Trees T (k+1))) [Finite W] :
    Fair T d (Trees T k) := by
  intro b g c free trees big
  by_contra! bad
  obtain ⟨m,hm⟩ := bad (b+1)
  let i := fun n => n+(k+2)*m
  have pick (n : ℕ) : ∃ U V, ∃ r : Saved (c (i n)) (k+2) U V, n < (ordinaryPair r).total := by
    obtain ⟨U,V,⟨r⟩,le⟩ := save (hm (i n)) (k+2)
    refine ⟨U,V,r,?_⟩
    have h := big (i n)
    change n + (k+2)*m < _ at h
    change n < (c (i n)).ν (V ∩ nb _ U)
    rw [Set.inter_eq_left.mpr r.cov]
    omega
  choose U V r large using pick
  obtain ⟨t,ht⟩ := goal b (fun n => g (i n)) (fun n => ordinary (g (i n)))
    (fun n => ordinaryPair (r n)) (fun n => free _)
    (fun n => nextTrees (Classical.choice (trees (i n))) (r n))
    (fun n => ordinaryInput (r n)) large
  obtain ⟨m',hm'⟩ := bad (t+t*t)
  obtain ⟨n,h,le⟩ := ht (m'+t)
  obtain ⟨a,gt⟩ := getThin h le
  exact gt.not_ge (hm' (i n) a)
theorem inductionMark [Finite W] (ht : T.IsTree) (n k : ℕ)
    (room : (Set.univ : Set W).ncard ≤ k+n) (d : Bool) : Goal T d (Trees T k) := by
  induction n generalizing k d with
  | succ n ih =>
    exact claim20 ht (treesHer T k) (fairNext (ih (k+1) (by omega) (!d)))
  | zero =>
    intro s g j q free trees _ big
    obtain ⟨a⟩ := trees 0
    have ne : (q 0).C.Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro e
      have h := big 0
      rw [Pair.total,e,(q 0).empty] at h
      omega)
    obtain ⟨x,hx⟩ := ne
    obtain ⟨y⟩ := ht.connected.nonempty
    obtain ⟨f,hf,_⟩ := a.tree x hx y _ (plan_all ht y) room
    exact (free 0 ⟨⟨⟨f,fun _ _ eq => hf.inj trivial trivial eq⟩,
      fun {_ _} => hf.adj _ trivial _ trivial⟩⟩).elim
theorem bipartiteMarking [Finite W] (ht : T.IsTree) (a : ℕ) :
    BipartiteMarking (BipFamily T a) := by
  intro d s g j q hg l big
  apply inductionMark ht (Set.univ : Set W).ncard 0 (by omega) d
    s g j q (fun i => (hg i).1) _ l big
  intro i
  refine ⟨⟨fun x => {x},fun _ _ => rfl,fun _ _ _ h ne => (ne h).elim,?_,?_⟩⟩
  · rintro x hx y hy ne _ (rfl : _ = x) _ (rfl : _ = y)
    exact fun h => h.elim ne fun e => (g i).split e (boolMatch ((l i).Cside _ hx).symm ((l i).Cside _ hy).symm)
  · intro x hx y S t h
    have := Set.ncard_lt_ncard (show ∅ ⊂ S from ⟨Set.empty_subset _,fun e => e (root_mem t)⟩)
    omega
theorem theorem9 [Finite W] (ht : T.IsTree) (a : ℕ) : BipartiteLists T a :=
  theorem9_of_bipartite_marking ht (bipartiteMarking ht a)
end
end GS.Mark
end Mod_Mark

end GSProofLocal

theorem OMA.solution : OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R3.H2 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro W _ T ht a
    obtain ⟨b, hb⟩ := GSProofLocal.GS.Mark.theorem9 ht a
    refine ⟨b, fun {V} _ G s m hfree hsplit hmeas hlim => ?_⟩
    let p : GSProofLocal.GS.BipHost :=
      ⟨⟨V, inferInstance, G⟩, s, fun h => hsplit _ _ h, m,
       fun d => (hmeas d).1, fun d => (hmeas d).2.1, fun d => (hmeas d).2.2⟩
    obtain ⟨A, L, hw, htr, hhit⟩ := hb p ⟨hfree, hlim⟩
    exact ⟨A, L, hw, htr, fun x y hxy => hhit (x, y) hxy⟩
  · intro W _ T ht b V hfin G s C D ν hall
    have hfair : GSProofLocal.GS.Mark.Fair T true (GSProofLocal.GS.Mark.Trees T 0) :=
      GSProofLocal.GS.Mark.fairNext (GSProofLocal.GS.Mark.inductionMark ht (Set.univ : Set W).ncard 1 (by omega) (!true))
    let g : ℕ → GSProofLocal.GS.BipHost := fun i =>
      ⟨⟨V i, hfin i, G i⟩, s i, fun h => (hall i).2.1 _ _ h, fun _ _ => 0,
       fun _ => rfl, fun _ _ _ _ => le_rfl, fun _ _ _ => Nat.zero_le _⟩
    let cov : ∀ i, GSProofLocal.GS.Mark.Cover (g i) true b := fun i =>
      { C := C i, D := D i, sc := (hall i).2.2.1, sd := (hall i).2.2.2.1,
        ν := ν i, zero := (hall i).2.2.2.2.1, mono := (hall i).2.2.2.2.2.1,
        sub := (hall i).2.2.2.2.2.2.1, cov := (hall i).2.2.2.2.2.2.2.1,
        shadow := fun x hx => by
          have heq : D i ∩ GSProofLocal.GS.Mark.nb (g i) (C i ∩ (G i).neighborSet x) =
              {y ∈ D i | ∃ z ∈ C i, (G i).Adj x z ∧ (G i).Adj z y} := by
            ext y
            constructor
            · rintro ⟨hyD, z, ⟨hzC, hxz⟩, hzy⟩; exact ⟨hyD, z, hzC, hxz, hzy⟩
            · rintro ⟨hyD, z, hzC, hxz, hzy⟩; exact ⟨hyD, z, ⟨hzC, hxz⟩, hzy⟩
          rw [heq]
          exact (hall i).2.2.2.2.2.2.2.2.1 x hx }
    have htrees : ∀ i, GSProofLocal.GS.Mark.Trees T 0 (g i) (cov i).D (cov i).C := by
      intro i
      refine ⟨⟨fun x => {x}, fun _ _ => rfl, fun _ _ _ h ne => (ne h).elim, ?_, ?_⟩⟩
      · intro x hx y hy ne u hu v hv h
        have hux : u = x := hu
        have hvy : v = y := hv
        rw [hux, hvy] at h
        rcases h with rfl | e
        · exact ne rfl
        · have hsx : s i x ≠ true := (cov i).sd x hx
          have hsy : s i y ≠ true := (cov i).sd y hy
          have : s i x = s i y := by cases h1 : s i x <;> cases h2 : s i y <;> simp_all
          exact (g i).split e this
      · intro x hx y S t h
        have := Set.ncard_lt_ncard (show ∅ ⊂ S from ⟨Set.empty_subset _, fun e => e (GSProofLocal.GS.Shadow.root_mem t)⟩)
        omega
    obtain ⟨t, ht'⟩ := hfair b g cov (fun i => (hall i).1) htrees (fun i => (hall i).2.2.2.2.2.2.2.2.2)
    refine ⟨t, fun m => ?_⟩
    obtain ⟨i, u, hu⟩ := ht' m
    refine ⟨i, u.U, u.V, u.uc, u.vd, u.cov, hu, u.A, u.K, u.I, u.widthK, u.widthI, u.cross, ?_, u.trI⟩
    intro a
    have heq : {y ∈ u.V | ∃ x ∈ u.U, a ∈ u.K x ∧ (G i).Adj x y} =
        u.V ∩ GSProofLocal.GS.Mark.nb (g i) {x | x ∈ u.U ∧ a ∈ u.K x} := by
      ext y
      constructor
      · rintro ⟨hyV, x, hxU, hax, hxy⟩; exact ⟨hyV, x, ⟨hxU, hax⟩, hxy⟩
      · rintro ⟨hyV, x, ⟨hxU, hax⟩, hxy⟩; exact ⟨hyV, x, hxU, hax, hxy⟩
    rw [heq]
    exact u.trK a
  · intro k N m hm
    obtain ⟨l, hl, hnet⟩ := GSProofLocal.GS.Sampling.epsilonNet k N m hm
    refine ⟨l, hl, fun {X Y} _ _ A B r _ hgrow f hf => ?_⟩
    have hmass_univ : GSProofLocal.GS.Sampling.mass A f Set.univ = ∑ x ∈ A, f x := by
      unfold GSProofLocal.GS.Sampling.mass; simp
    have hmass_r : ∀ y, GSProofLocal.GS.Sampling.mass A f {x | r y x} = ∑ x ∈ A.filter (r y), f x := by
      intro y; unfold GSProofLocal.GS.Sampling.mass; congr 1; ext x; simp
    obtain ⟨D, hDA, hDl, hhit⟩ := hnet A B r hgrow f (by rw [hmass_univ]; exact hf)
    refine ⟨D, hDA, hDl, fun y hy hheavy => hhit y hy ?_⟩
    rw [hmass_univ, hmass_r]
    exact hheavy
