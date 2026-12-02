import Mathlib

/-!
# A dense regular pair at an absolute sampling threshold

Source: https://mathoverflow.net/questions/435527
Credit: @laurilehtinen

The question tests subsets with at least εn vertices, where n is the original
part size. The explicit word graphs below also give a negative answer with the standard threshold relative to each chosen part. The first permitted value of k is the ceiling of εn. Larger k also
work whenever deleting vertices changes less than an ε fraction of the cells.
-/

namespace OMA.S_mo_435527

open Finset

abbrev Vert (n : ℕ) := Fin n

noncomputable def density {α : Type*} [DecidableEq α] (E : Finset (α × α))
    (X Y : Finset α) : ℝ :=
  (∑ z ∈ X ×ˢ Y, (if z ∈ E then (1 : ℝ) else 0)) / (X.card * (Y.card : ℝ))

def regular {n : ℕ} (E : Finset (Vert n × Vert n))
    (ε : ℝ) (X Y : Finset (Vert n)) : Prop :=
  ∀ A ⊆ X, ∀ B ⊆ Y, ε * n ≤ (A.card : ℝ) → ε * n ≤ (B.card : ℝ) →
    |density E A B - density E X Y| < ε

def relativelyRegular {α : Type*} [DecidableEq α] (E : Finset (α × α))
    (η : ℝ) (X Y : Finset α) : Prop :=
  ∀ A ⊆ X, ∀ B ⊆ Y, η * X.card ≤ (A.card : ℝ) → η * Y.card ≤ (B.card : ℝ) →
    |density E A B - density E X Y| < η

abbrev Word (t : ℕ) := Fin t → Fin (2*t)

def wordEdges (t : ℕ) : Finset (Word t × Word t) :=
  univ.filter (fun z => ∀ i, z.1 i ≠ z.2 i)

/-- The subgraph with absolute sampling threshold and its allowed sizes. -/
def absoluteConclusion (n : ℕ) (ε : ℝ) (E : Finset (Vert n × Vert n)) : Prop :=
  ∀ k : ℕ, k ≤ n →
      (k = ⌈ε * n⌉₊ ∨ (⌈ε * n⌉₊ ≤ k ∧
        (1 - ε) * (k : ℝ)^2 < (⌈ε * n⌉₊ : ℝ)^2)) →
      ∃ X Y : Finset (Vert n), X.card = k ∧ Y.card = k ∧
        density E univ univ ≤ density E X Y ∧ regular E ε X Y

theorem main :
    (∀ (n : ℕ), 0 < n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ E : Finset (Vert n × Vert n), ⌈ε*n⌉₊ ≤ n ∧ absoluteConclusion n ε E) ∧
    (∀ t : ℕ, 0 < t → Fintype.card (Word t) = (2*t)^t ∧
      (1/2 : ℝ) ≤ density (wordEdges t) univ univ ∧
      ∀ X Y : Finset (Word t), 2*t^t < X.card → 2*t^t < Y.card →
        ∀ η : ℝ, 0 < η → η ≤ 1/(4*(t:ℝ)^2) → η ≤ density (wordEdges t) X Y →
          ¬ relativelyRegular (wordEdges t) η X Y) ∧
    (∀ D : ℕ, ∀ᶠ t : ℕ in Filter.atTop,
      4*(t:ℝ)^2 ≤ (Real.log ((2*(t:ℝ))^t))^100 ∧
      2*(t:ℝ)^t * (Real.log ((2*(t:ℝ))^t))^D < (2*(t:ℝ))^t) := by
  sorry

end OMA.S_mo_435527
