import OMAStatements.S_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded
import Mathlib

-- Reduction opg-graphs-with-a-forbidden-induced-tree-are-chi-bounded.R3 of Graphs with a forbidden induced tree are chi-bounded (Gyárfás–Sumner conjecture)
-- Adapted from RaphaelSteiner21/gyarfas-sumner (Apache-2.0, Hodor-Illingworth-Micek-Steiner 2026)
-- Credit: @laurilehtinen

namespace OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R3

open SimpleGraph Finset

/-- Appendix A normalization (Lemma 18, ordinary case) and list-coloring bound (Lemma 3). -/
def H1 : Prop :=
  (∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree → ∀ k : ℕ, 0 < k →
    ∀ (V : ℕ → Type) [∀ n, Finite (V n)] (G : ∀ n, SimpleGraph (V n)),
      (∀ n, ¬ T ⊴ G n) → (∀ n, (G n).cliqueNum ≤ k) → (∀ n, ¬ (G n).Colorable n) →
      ∃ β : ℕ → ℕ, ∀ m : ℕ, ∃ (n : ℕ) (S : Set (V n)),
        ¬ ((G n).induce S).Colorable m ∧
        ∀ (C : Set (V n)) (t : ℕ), C ⊆ S →
          ((G n).induce {x | x ∈ S ∧ x ∉ C ∧ 1 ≤ (C ∩ (G n).neighborSet x).ncard ∧
            (C ∩ (G n).neighborSet x).ncard ≤ t}).Colorable (β t)) ∧
  (∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree → ∀ r b : ℕ, ∃ c : ℕ,
    ∀ {V A : Type} [Finite V] (G : SimpleGraph V) (L : V → Finset A),
      ¬ T ⊴ G → (∀ x, #(L x) ≤ r) → (∀ a, (G.induce {x | a ∈ L x}).Colorable b) →
      (∀ x y, G.Adj x y → ¬ Disjoint (L x) (L y)) → G.Colorable c)

/-- Appendix D bipartite lists (Theorem 9), tree-marking thinning (Fair), and finite ε-net bound. -/
def H2 : Prop :=
  (∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree → ∀ a, ∃ b,
    ∀ {V : Type} [Finite V] (G : SimpleGraph V) (s : V → Bool) (m : Bool → Set V → ℕ),
      ¬ T ⊴ G → (∀ x y, G.Adj x y → s x ≠ s y) → (∀ d, m d ∅ = 0 ∧ Monotone (m d) ∧
      ∀ X Y, m d (X ∪ Y) ≤ m d X + m d Y) → (∀ d x, m d {y | s y = d ∧ G.Adj x y} ≤ a) →
      ∃ (A : Type) (L : V → Finset A), (∀ x, #(L x) ≤ b) ∧
        (∀ c, ∃ d, m d {x | s x = d ∧ c ∈ L x} ≤ b) ∧ (∀ x y, G.Adj x y → ¬ Disjoint (L x) (L y))) ∧
  (∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree → ∀ b (V : ℕ → Type) [∀ i, Finite (V i)]
    (G : ∀ i, SimpleGraph (V i)) (s : ∀ i, V i → Bool) (C D : ∀ i, Set (V i)) (ν : ∀ i, Set (V i) → ℕ),
    (∀ i, ¬ T ⊴ G i ∧ (∀ x y, (G i).Adj x y → s i x ≠ s i y) ∧ (∀ x ∈ C i, s i x = true) ∧
      (∀ x ∈ D i, s i x ≠ true) ∧ ν i ∅ = 0 ∧ Monotone (ν i) ∧ (∀ X Y, ν i (X ∪ Y) ≤ ν i X + ν i Y) ∧
      (∀ y ∈ D i, ∃ x ∈ C i, (G i).Adj x y) ∧
      (∀ x ∈ D i, ν i {y ∈ D i | ∃ z ∈ C i, (G i).Adj x z ∧ (G i).Adj z y} ≤ b) ∧ i < ν i (D i)) →
    ∃ t, ∀ m, ∃ i, ∃ U V' : Set (V i), U ⊆ C i ∧ V' ⊆ D i ∧ (∀ y ∈ V', ∃ x ∈ U, (G i).Adj x y) ∧
      m < ν i V' ∧ ∃ (A : Type) (K I : V i → Finset A), (∀ x, #(K x) ≤ t) ∧ (∀ y, #(I y) ≤ t) ∧
        (∀ x ∈ U, ∀ y ∈ V', (G i).Adj x y → ¬ Disjoint (K x) (I y)) ∧
        (∀ a, ν i {y ∈ V' | ∃ x ∈ U, a ∈ K x ∧ (G i).Adj x y} ≤ t) ∧ (∀ a, ν i {y ∈ V' | a ∈ I y} ≤ t)) ∧
  (∀ k N m, 0 < m → ∃ l > 0, ∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] (A : Finset X) (B : Finset Y)
    (r : Y → X → Prop) [∀ y, DecidablePred (r y)],
    (∀ S ⊆ A, #(B.image fun y => S.filter (r y)) < (k + ∑ i ∈ range ((k + (N + N)).choose k), ((N + 1) * #S).choose i).choose k) →
    ∀ f : X → ℕ, 0 < (∑ x ∈ A, f x) → ∃ D ⊆ A, #D ≤ l ∧
      ∀ y ∈ B, (∑ x ∈ A, f x) ≤ m * (∑ x ∈ A.filter (r y), f x) → ∃ x ∈ D, r y x)

/-- Main cover-and-vertex induction: given list bounds, bipartite lists, marking thinning, and ε-nets,
no tree-free clique-bounded β-sparse sequence has unbounded chromatic number. -/
def H3 : Prop :=
  ∀ {W : Type} [Finite W] (T : SimpleGraph W), T.IsTree →
  (∀ r b,∃ c,∀ {V A : Type} [Finite V] (G : SimpleGraph V) (L : V → Finset A),¬T ⊴ G → (∀ x,#(L x) ≤ r) → (∀ a,(G.induce {x|a∈L x}).Colorable b) → (∀ x y,G.Adj x y → ¬Disjoint (L x) (L y)) → G.Colorable c) →
  (∀ a,∃ b,∀ {V : Type} [Finite V] (G : SimpleGraph V) (s : V → Bool) (m : Bool → Set V → ℕ),¬T ⊴ G → (∀ x y,G.Adj x y → s x≠s y) → (∀ d,m d ∅=0∧Monotone (m d)∧∀ X Y,m d (X∪Y) ≤ m d X+m d Y) → (∀ d x,m d {y|s y=d∧G.Adj x y} ≤ a) → ∃ (A : Type) (L : V → Finset A),(∀ x,#(L x) ≤ b)∧(∀ c,∃ d,m d {x|s x=d∧c∈L x} ≤ b)∧∀ x y,G.Adj x y → ¬Disjoint (L x) (L y)) →
  (∀ b (V : ℕ → Type) [∀ i,Finite (V i)] (G : ∀ i,SimpleGraph (V i)) (s : ∀ i,V i → Bool) (C D : ∀ i,Set (V i)) (ν : ∀ i,Set (V i) → ℕ),(∀ i,¬T ⊴ G i∧(∀ x y,(G i).Adj x y → s i x≠s i y)∧(∀ x∈C i,s i x=true)∧(∀ x∈D i,s i x≠true)∧ν i ∅=0∧Monotone (ν i)∧(∀ X Y,ν i (X∪Y) ≤ ν i X+ν i Y)∧(∀ y∈D i,∃ x∈C i,(G i).Adj x y)∧(∀ x∈D i,ν i {y∈D i|∃ z∈C i,(G i).Adj x z∧(G i).Adj z y} ≤ b)∧i < ν i (D i)) → ∃ t,∀ m,∃ i,∃ U V' : Set (V i),U⊆C i∧V'⊆D i∧(∀ y∈V',∃ x∈U,(G i).Adj x y)∧m < ν i V'∧∃ (A : Type) (K I : V i → Finset A),(∀ x,#(K x) ≤ t)∧(∀ y,#(I y) ≤ t)∧(∀ x∈U,∀ y∈V',(G i).Adj x y → ¬Disjoint (K x) (I y))∧(∀ a,ν i {y∈V'|∃ x∈U,a∈K x∧(G i).Adj x y} ≤ t)∧∀ a,ν i {y∈V'|a∈I y} ≤ t) →
  (∀ k N m,0 < m → ∃ l > 0,∀ {X Y : Type} [DecidableEq X] [DecidableEq Y] (A : Finset X) (B : Finset Y) (r : Y → X → Prop) [∀ y,DecidablePred (r y)],(∀ S⊆A,#(B.image fun y => S.filter (r y)) < (k+∑ i∈range ((k+(N+N)).choose k),((N+1) * #S).choose i).choose k) → ∀ f : X → ℕ,0 < (∑ x∈A,f x) → ∃ D⊆A,#D ≤ l∧∀ y∈B,(∑ x∈A,f x) ≤ m * (∑ x∈A.filter (r y),f x) → ∃ x∈D,r y x) →
  ∀ k > 0,∀ β : ℕ → ℕ,¬∀ m,∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),¬T ⊴ G∧G.cliqueNum ≤ k∧¬G.Colorable m∧∀ S t,(G.induce {x|x∉S∧1 ≤ (S∩G.neighborSet x).ncard∧(S∩G.neighborSet x).ncard ≤ t}).Colorable (β t)
theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded.main := by
  classical
  intro h1 h2 h3 W _ T ht
  have hbound : ∀ k : ℕ, 0 < k → ∃ c : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      G.cliqueNum ≤ k → ¬ T ⊴ G → G.Colorable c := by
    intro k hk
    by_contra hfail
    push Not at hfail
    choose V hfin G hcl hfree hncol using hfail
    obtain ⟨β, hβ⟩ := h1.1 T ht k hk V G hfree hcl hncol
    refine h3 T ht (h1.2 T ht) (h2.1 T ht) (h2.2.1 T ht) h2.2.2 k hk β fun m => ?_
    obtain ⟨n, S, hm, hsp⟩ := hβ m
    refine ⟨S, inferInstance, (G n).induce S, ?_, ?_, hm, ?_⟩
    · intro he
      exact hfree n (he.trans ⟨⟨Function.Embedding.subtype _, Iff.rfl⟩⟩)
    · have hcf : (G n).CliqueFree (k + 1) := by
        intro s hs
        have hle := hs.isClique.card_le_cliqueNum
        rw [hs.card_eq] at hle
        exact Nat.not_succ_le_self k (hle.trans (hcl n))
      have hcf' : ((G n).induce S).CliqueFree (k + 1) :=
        hcf.comap (show ((G n).induce S) ⊴ G n from ⟨⟨Function.Embedding.subtype _, Iff.rfl⟩⟩).isContained
      by_contra hlt
      push Not at hlt
      obtain ⟨s, hs⟩ := ((G n).induce S).exists_isNClique_cliqueNum
      exact hcf'.mono hlt s hs
    · intro U t
      let C : Set (V n) := Subtype.val '' U
      have hCS : C ⊆ S := by rintro _ ⟨x, _, rfl⟩; exact x.2
      obtain ⟨col⟩ := hsp C t hCS
      refine ⟨⟨fun x => col ⟨x.1.1, ?_⟩, ?_⟩⟩
      · have hcard : (C ∩ (G n).neighborSet x.1.1).ncard =
            (U ∩ ((G n).induce S).neighborSet x.1).ncard := by
          have heq : Subtype.val '' (U ∩ ((G n).induce S).neighborSet x.1) =
              C ∩ (G n).neighborSet x.1.1 := by
            ext y
            constructor
            · rintro ⟨z, ⟨hzU, hza⟩, rfl⟩; exact ⟨⟨z, hzU, rfl⟩, hza⟩
            · rintro ⟨⟨z, hzU, rfl⟩, hza⟩; exact ⟨z, ⟨hzU, hza⟩, rfl⟩
          rw [← heq, Set.ncard_image_of_injective _ Subtype.val_injective]
        refine ⟨x.1.2, ?_, by rw [hcard]; exact x.2.2.1, by rw [hcard]; exact x.2.2.2⟩
        rintro ⟨z, hzU, hzeq⟩
        exact x.2.1 (Subtype.ext hzeq ▸ hzU)
      · intro a b hab
        exact col.valid hab
  have hb := fun n : ℕ => hbound (n + 1) (Nat.succ_pos n)
  refine ⟨fun n => Classical.choose (hb n), ?_⟩
  intro V _ G hG
  exact (Classical.choose_spec (hb G.cliqueNum) G (Nat.le_succ _) hG).chromaticNumber_le

end OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R3
