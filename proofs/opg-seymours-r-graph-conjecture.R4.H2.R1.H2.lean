import OMAReductions.R_opg_seymours_r_graph_conjecture_R4_H2_R1
import Mathlib

-- Proof of opg-seymours-r-graph-conjecture.R4.H2.R1.H2
-- Adapted from jtraverso/goldberg-seymour (commit 004254441df5) and
-- jtraverso/shannon-edge-colouring (commit d590cfeb50d8)
-- Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
-- Released under Apache 2.0 license (Apache-2.0).
-- Authors: Juan Pablo Traverso Gianini (original proof); @laurilehtinen (OMA adaptation)

namespace GSLeaf2

namespace ShannonColouring

section M_ShannonColouring_Defs
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
def Incident (ends : ι → V × V) (i : ι) (v : V) : Prop := (ends i).1 = v ∨ (ends i).2 = v
def degree (ends : ι → V × V) (v : V) : ℕ :=
  (Finset.univ.filter fun i => (ends i).1 = v ∨ (ends i).2 = v).card
end M_ShannonColouring_Defs

section M_ShannonColouring_Kempe
variable {V ι : Type*}
def ProperOn (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∃ v, Incident ends i v ∧ Incident ends j v) → c i ≠ c j
def Misses (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) (x : V) (δ : Fin k) :
    Prop :=
  ∀ i ∈ s, Incident ends i x → c i ≠ δ
variable {ends : ι → V × V} {k : ℕ}
theorem ProperOn.ne_of_incident {s : Finset ι} {c : ι → Fin k} (h : ProperOn ends s c)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) {x : V} (hix : Incident ends i x)
    (hjx : Incident ends j x) : c i ≠ c j := h i hi j hj hij ⟨x, hix, hjx⟩
def kempeGraph (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α γ : Fin k) :
    SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ i ∈ s, (c i = α ∨ c i = γ) ∧
    ((ends i).1 = a ∧ (ends i).2 = b ∨ (ends i).1 = b ∧ (ends i).2 = a)
  symm := ⟨by
    rintro a b ⟨hab, i, hi, hc, h⟩
    exact ⟨hab.symm, i, hi, hc, h.symm⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩
open Classical in
noncomputable def kempeSwap (ends : ι → V × V) (c : ι → Fin k) (α γ : Fin k) (T : Set V) :
    ι → Fin k :=
  fun i => if (ends i).1 ∈ T ∧ (c i = α ∨ c i = γ) then Equiv.swap α γ (c i) else c i
def KempeClosed (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α γ : Fin k) (T : Set V) :
    Prop :=
  ∀ i ∈ s, (c i = α ∨ c i = γ) → ((ends i).1 ∈ T ↔ (ends i).2 ∈ T)
theorem KempeClosed.mem_of_incident {s : Finset ι} {c : ι → Fin k} {α γ : Fin k} {T : Set V}
    (hT : KempeClosed ends s c α γ T) {i : ι} (hi : i ∈ s) (hc : c i = α ∨ c i = γ) {x : V}
    (hx : Incident ends i x) : x ∈ T ↔ (ends i).1 ∈ T := by
  rcases hx with rfl | rfl
  · exact Iff.rfl
  · exact (hT i hi hc).symm
theorem kempeSwap_of_not {c : ι → Fin k} {α γ : Fin k} {T : Set V} {i : ι}
    (hc : ¬ (c i = α ∨ c i = γ)) : kempeSwap ends c α γ T i = c i := by
  simp [kempeSwap, hc]
open Classical in
theorem kempeSwap_mem_or {c : ι → Fin k} {α γ : Fin k} {T : Set V} {i : ι}
    (hc : c i = α ∨ c i = γ) :
    kempeSwap ends c α γ T i = (if (ends i).1 ∈ T then Equiv.swap α γ (c i) else c i) := by
  simp [kempeSwap, hc]
theorem swap_mem_or {α γ d : Fin k} (hd : d = α ∨ d = γ) :
    Equiv.swap α γ d = α ∨ Equiv.swap α γ d = γ := by
  rcases hd with rfl | rfl
  · right; exact Equiv.swap_apply_left _ _
  · left; exact Equiv.swap_apply_right _ _
theorem ProperOn.kempeSwap {s : Finset ι} {c : ι → Fin k} (h : ProperOn ends s c) {α γ : Fin k}
    {T : Set V} (hT : KempeClosed ends s c α γ T) :
    ProperOn ends s (kempeSwap ends c α γ T) := by
  intro i hi j hj hij ⟨x, hix, hjx⟩
  have hne := h.ne_of_incident hi hj hij hix hjx
  by_cases hci : c i = α ∨ c i = γ <;> by_cases hcj : c j = α ∨ c j = γ
  · rw [kempeSwap_mem_or hci, kempeSwap_mem_or hcj]
    have ei := hT.mem_of_incident hi hci hix
    have ej := hT.mem_of_incident hj hcj hjx
    by_cases hxT : x ∈ T
    · rw [if_pos (ei.mp hxT), if_pos (ej.mp hxT)]
      exact fun heq => hne ((Equiv.swap α γ).injective heq)
    · rw [if_neg (fun h' => hxT (ei.mpr h')), if_neg (fun h' => hxT (ej.mpr h'))]
      exact hne
  · rw [kempeSwap_of_not hcj, kempeSwap_mem_or hci]
    split_ifs
    · intro heq; exact hcj (heq ▸ swap_mem_or hci)
    · exact hne
  · rw [kempeSwap_of_not hci, kempeSwap_mem_or hcj]
    split_ifs
    · intro heq; exact hci (heq ▸ swap_mem_or hcj)
    · exact hne
  · rw [kempeSwap_of_not hci, kempeSwap_of_not hcj]
    exact hne
theorem Misses.kempeSwap_of_notMem {s : Finset ι} {c : ι → Fin k} {α γ : Fin k} {T : Set V}
    (hT : KempeClosed ends s c α γ T) {x : V} (hx : x ∉ T) {δ : Fin k}
    (h : Misses ends s c x δ) : Misses ends s (kempeSwap ends c α γ T) x δ := by
  intro i hi hix
  by_cases hci : c i = α ∨ c i = γ
  · rw [kempeSwap_mem_or hci, if_neg (fun h' => hx ((hT.mem_of_incident hi hci hix).mpr h'))]
    exact h i hi hix
  · rw [kempeSwap_of_not hci]
    exact h i hi hix
theorem Misses.kempeSwap_of_mem {s : Finset ι} {c : ι → Fin k} {α γ : Fin k} {T : Set V}
    (hT : KempeClosed ends s c α γ T) {x : V} (hx : x ∈ T) {δ : Fin k}
    (h : Misses ends s c x (Equiv.swap α γ δ)) : Misses ends s (kempeSwap ends c α γ T) x δ := by
  intro i hi hix
  by_cases hci : c i = α ∨ c i = γ
  · rw [kempeSwap_mem_or hci, if_pos ((hT.mem_of_incident hi hci hix).mp hx)]
    intro heq
    apply h i hi hix
    rw [← heq, Equiv.swap_apply_self]
  · rw [kempeSwap_of_not hci]
    intro heq
    apply h i hi hix
    rw [heq, Equiv.swap_apply_of_ne_of_ne]
    · intro h'; exact hci (Or.inl (heq.trans h'))
    · intro h'; exact hci (Or.inr (heq.trans h'))
end M_ShannonColouring_Kempe

section M_ShannonColouring_Shannon
open Classical
variable {V ι : Type*} [DecidableEq V] [Fintype ι]
theorem card_incident_le (ends : ι → V × V) (s : Finset ι) (x : V) :
    (s.filter fun i => Incident ends i x).card ≤ degree ends x := by
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi; simp only [Incident] at hi
  simp [hi.2]
omit [DecidableEq V] [Fintype ι] in
theorem card_misses_add {k : ℕ} (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (x : V) :
    k ≤ (Finset.univ.filter (Misses ends s c x)).card +
      (s.filter fun i => Incident ends i x).card := by
  have hsub : (Finset.univ : Finset (Fin k)) ⊆
      Finset.univ.filter (Misses ends s c x) ∪ (s.filter fun i => Incident ends i x).image c := by
    intro δ _
    by_cases hδ : Misses ends s c x δ
    · exact Finset.mem_union_left _ (by simpa using hδ)
    · apply Finset.mem_union_right
      simp only [Misses, not_forall, not_not] at hδ
      obtain ⟨i, hi, hix, rfl⟩ := hδ
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi, hix⟩)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine h1.trans ((Finset.card_union_le _ _).trans ?_)
  convert Nat.add_le_add_left Finset.card_image_le _ using 2
theorem card_misses_ge {k Δ : ℕ} {ends : ι → V × V} (hΔ : ∀ v, degree ends v ≤ Δ)
    (s : Finset ι) (c : ι → Fin k) (x : V) :
    k ≤ (Finset.univ.filter (Misses ends s c x)).card + Δ := by
  have h1 := card_misses_add ends s c x
  have h2 := card_incident_le ends s x
  have h3 := hΔ x
  omega
end M_ShannonColouring_Shannon

end ShannonColouring

namespace GoldbergSeymour

section M_GoldbergSeymour_Density
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V]
def IsBoundary (ends : ι → V × V) (X : Finset V) (i : ι) : Prop :=
  ((ends i).1 ∈ X ∧ (ends i).2 ∉ X) ∨ ((ends i).1 ∉ X ∧ (ends i).2 ∈ X)
def Elementary (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) (X : Finset V) :
    Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ β, Misses ends s c x β → ¬ Misses ends s c y β
def Closed (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) (X : Finset V) : Prop :=
  ∀ i ∈ s, IsBoundary ends X i → ∀ x ∈ X, ¬ Misses ends s c x (c i)
def StronglyClosed (ends : ι → V × V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) (X : Finset V) :
    Prop :=
  Closed ends s c X ∧ ∀ β, (s.filter fun i => IsBoundary ends X i ∧ c i = β).card ≤ 1
variable {ends : ι → V × V} {k : ℕ}
end M_GoldbergSeymour_Density

section M_GoldbergSeymour_KempeExtra
open ShannonColouring Finset Classical
variable {V ι : Type*} {ends : ι → V × V} {k : ℕ}
theorem kempeSwap_eq_of_ne {c : ι → Fin k} {α β : Fin k} {C : Set V} {i : ι} (h1 : c i ≠ α)
    (h2 : c i ≠ β) : kempeSwap ends c α β C i = c i :=
  kempeSwap_of_not (by tauto)
theorem kempeSwap_mem_pair {c : ι → Fin k} {α β : Fin k} {C : Set V} {i : ι} :
    kempeSwap ends c α β C i = c i ∨ kempeSwap ends c α β C i = Equiv.swap α β (c i) := by
  by_cases hc : c i = α ∨ c i = β
  · rw [kempeSwap_mem_or hc]; split_ifs <;> simp
  · exact Or.inl (kempeSwap_of_not hc)
theorem misses_kempeSwap_iff {s : Finset ι} {c : ι → Fin k} {α β : Fin k} {C : Set V}
    (hC : KempeClosed ends s c α β C) (x : V) (δ : Fin k) :
    Misses ends s (kempeSwap ends c α β C) x δ ↔
      Misses ends s c x (if x ∈ C then Equiv.swap α β δ else δ) := by
  constructor
  · intro h i hi hix hci
    apply h i hi hix
    by_cases hx : x ∈ C
    · rw [if_pos hx] at hci
      by_cases hc : c i = α ∨ c i = β
      · rw [kempeSwap_mem_or hc, if_pos ((hC.mem_of_incident hi hc hix).mp hx), hci,
          Equiv.swap_apply_self]
      · rw [kempeSwap_of_not hc, hci]
        have hδ : ¬ (δ = α ∨ δ = β) := by
          rintro (rfl | rfl)
          · exact hc (Or.inr (hci.trans (Equiv.swap_apply_left _ _)))
          · exact hc (Or.inl (hci.trans (Equiv.swap_apply_right _ _)))
        push_neg at hδ
        exact Equiv.swap_apply_of_ne_of_ne hδ.1 hδ.2
    · rw [if_neg hx] at hci
      by_cases hc : c i = α ∨ c i = β
      · rw [kempeSwap_mem_or hc, if_neg (fun h' => hx ((hC.mem_of_incident hi hc hix).mpr h')),
          hci]
      · rw [kempeSwap_of_not hc, hci]
  · intro h
    by_cases hx : x ∈ C
    · rw [if_pos hx] at h
      exact Misses.kempeSwap_of_mem hC hx h
    · rw [if_neg hx] at h
      exact Misses.kempeSwap_of_notMem hC hx h
theorem misses_kempeSwap_of_mem_iff {s : Finset ι} {c : ι → Fin k} {α β : Fin k} {C : Set V}
    (hC : KempeClosed ends s c α β C) {x : V} (hx : x ∈ C) (δ : Fin k) :
    Misses ends s (kempeSwap ends c α β C) x δ ↔ Misses ends s c x (Equiv.swap α β δ) := by
  rw [misses_kempeSwap_iff hC, if_pos hx]
end M_GoldbergSeymour_KempeExtra

section M_GoldbergSeymour_TreeDefs
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V]
def Joins (ends : ι → V × V) (i : ι) (a b : V) : Prop :=
  ((ends i).1 = a ∧ (ends i).2 = b) ∨ ((ends i).1 = b ∧ (ends i).2 = a)
def NoExt (ends : ι → V × V) (s : Finset ι) (e : ι) (k : ℕ) : Prop :=
  ¬ ∃ c' : ι → Fin k, ProperOn ends (insert e s) c'
variable {ends : ι → V × V} {s : Finset ι} {k : ℕ} {c : ι → Fin k} {e : ι}
  {y : ℕ → V} {f : ℕ → ι} {p : ℕ}
theorem Joins.symm {i : ι} {a b : V} (h : Joins ends i a b) : Joins ends i b a := by
  unfold Joins at *; tauto
theorem Joins.incident_left {i : ι} {a b : V} (h : Joins ends i a b) : Incident ends i a := by
  unfold Joins at h; unfold Incident; rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> tauto
theorem Joins.incident_right {i : ι} {a b : V} (h : Joins ends i a b) : Incident ends i b :=
  h.symm.incident_left
theorem Joins.eq_or_eq_of_incident {i : ι} {a b x : V} (h : Joins ends i a b)
    (hx : Incident ends i x) : x = a ∨ x = b := by
  unfold Joins at h; unfold Incident at hx
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx with hx | hx <;> subst_vars <;> tauto
theorem exists_misses [Fintype ι] (hdeg : ∀ v, degree ends v + 1 ≤ k) (s : Finset ι)
    (c : ι → Fin k) (x : V) : ∃ β, Misses ends s c x β := by
  have h := card_misses_ge (ends := ends) (Δ := k - 1)
    (fun v => by have := hdeg v; omega) s c x
  have hk : 1 ≤ k := by have := hdeg x; omega
  have hpos : 0 < (univ.filter (Misses ends s c x)).card := by omega
  obtain ⟨β, hβ⟩ := card_pos.mp hpos
  exact ⟨β, (mem_filter.mp hβ).2⟩
end M_GoldbergSeymour_TreeDefs

section M_GoldbergSeymour_ChainPath
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
structure IsChainPath (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α γ : Fin k)
    (x : ℕ → V) (g : ℕ → ι) (m : ℕ) : Prop where
  inj : ∀ a ≤ m, ∀ b ≤ m, x a = x b → a = b
  mem : ∀ l, 1 ≤ l → l ≤ m → g l ∈ s
  col : ∀ l, 1 ≤ l → l ≤ m → c (g l) = α ∨ c (g l) = γ
  joins : ∀ l, 1 ≤ l → l ≤ m → Joins ends (g l) (x l) (x (l - 1))
variable {e : ι} {y : ℕ → V} {f : ℕ → ι} {p : ℕ}
end M_GoldbergSeymour_ChainPath

section M_GoldbergSeymour_TreeKempe
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {y : ℕ → V} {f : ℕ → ι} {p : ℕ}
def MissAB (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α β : Fin k) (x : V) : Prop :=
  Misses ends s c x α ∨ Misses ends s c x β
end M_GoldbergSeymour_TreeKempe

section M_GoldbergSeymour_ChainSet
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
theorem three_in_two {X : Type*} {γ β a b d : X} (ha : a = γ ∨ a = β) (hb : b = γ ∨ b = β)
    (hd : d = γ ∨ d = β) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) : False := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp_all
def pathSet (x : ℕ → V) (m : ℕ) : Set V := {v | ∃ l ≤ m, x l = v}
theorem mem_pathSet {x : ℕ → V} {m : ℕ} {v : V} : v ∈ pathSet x m ↔ ∃ l ≤ m, x l = v :=
  Iff.rfl
theorem IsChainPath.eq_of_incident (hc : ProperOn ends s c) {γ β : Fin k} {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c γ β x g m) (hm1 : 1 ≤ m)
    (h0 : MissAB ends s c γ β (x 0)) (hm : MissAB ends s c γ β (x m)) {i : ι} (hi : i ∈ s)
    (hcol : c i = γ ∨ c i = β) {l : ℕ} (hl : l ≤ m) (hix : Incident ends i (x l)) :
    (1 ≤ l ∧ i = g l) ∨ (l + 1 ≤ m ∧ i = g (l + 1)) := by
  have hin1 : 1 ≤ l → Incident ends (g l) (x l) := fun h => (hP.joins l h hl).incident_left
  have hin2 : l + 1 ≤ m → Incident ends (g (l + 1)) (x l) := fun h => by
    have := (hP.joins (l + 1) (by omega) h).incident_right
    simpa using this
  have same : ∀ j, j ∈ s → Incident ends j (x l) → c i = c j → i = j := by
    intro j hj hjx hcij
    by_contra hne
    exact hc i hi j hj hne ⟨x l, hix, hjx⟩ hcij
  by_cases hA : 1 ≤ l ∧ c i = c (g l)
  · exact Or.inl ⟨hA.1, same _ (hP.mem l hA.1 hl) (hin1 hA.1) hA.2⟩
  by_cases hB : l + 1 ≤ m ∧ c i = c (g (l + 1))
  · exact Or.inr ⟨hB.1, same _ (hP.mem (l + 1) (by omega) hB.1) (hin2 hB.1) hB.2⟩
  exfalso
  have hnm : ∀ μ, Misses ends s c (x l) μ → c i ≠ μ := fun μ h => h i hi hix
  by_cases hl0 : l = 0
  · subst hl0
    have hg := hP.col 1 le_rfl hm1
    have hgx : Incident ends (g 1) (x 0) := by simpa using hin2 hm1
    have hgm : ∀ μ, Misses ends s c (x 0) μ → c (g 1) ≠ μ := fun μ h =>
      h (g 1) (hP.mem 1 le_rfl hm1) hgx
    have hne : c i ≠ c (g 1) := fun h => hB ⟨hm1, by simpa using h⟩
    rcases h0 with h | h
    · exact three_in_two hcol hg (Or.inl rfl) hne (hnm _ h) (hgm _ h)
    · exact three_in_two hcol hg (Or.inr rfl) hne (hnm _ h) (hgm _ h)
  by_cases hlm : l = m
  · subst hlm
    have hg := hP.col l (by omega) le_rfl
    have hgm : ∀ μ, Misses ends s c (x l) μ → c (g l) ≠ μ := fun μ h =>
      h (g l) (hP.mem l (by omega) le_rfl) (hin1 (by omega))
    have hne : c i ≠ c (g l) := fun h => hA ⟨by omega, h⟩
    rcases hm with h | h
    · exact three_in_two hcol hg (Or.inl rfl) hne (hnm _ h) (hgm _ h)
    · exact three_in_two hcol hg (Or.inr rfl) hne (hnm _ h) (hgm _ h)
  · have h1 := hP.col l (by omega) hl
    have h2 := hP.col (l + 1) (by omega) (by omega)
    have hne12 : c (g l) ≠ c (g (l + 1)) := by
      intro heq
      have hgg : g l ≠ g (l + 1) := by
        intro hgg
        have hJ1 := hP.joins l (by omega) hl
        have hJ2 := hP.joins (l + 1) (by omega) (by omega)
        rw [hgg] at hJ1
        have hinc : Incident ends (g (l + 1)) (x (l - 1)) := hJ1.incident_right
        rcases hJ2.eq_or_eq_of_incident hinc with h | h
        · have := hP.inj (l - 1) (by omega) (l + 1) (by omega) h; omega
        · have := hP.inj (l - 1) (by omega) (l + 1 - 1) (by omega) h; omega
      exact hc _ (hP.mem l (by omega) hl) _ (hP.mem (l + 1) (by omega) (by omega)) hgg
        ⟨x l, hin1 (by omega), hin2 (by omega)⟩ heq
    exact three_in_two hcol h1 h2 (fun h => hA ⟨by omega, h⟩) (fun h => hB ⟨by omega, h⟩) hne12
theorem IsChainPath.kempeClosed (hc : ProperOn ends s c) {γ β : Fin k} {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c γ β x g m) (hm1 : 1 ≤ m)
    (h0 : MissAB ends s c γ β (x 0)) (hm : MissAB ends s c γ β (x m)) :
    KempeClosed ends s c γ β (pathSet x m) := by
  have key : ∀ i ∈ s, (c i = γ ∨ c i = β) → ∀ v, Incident ends i v → v ∈ pathSet x m →
      (ends i).1 ∈ pathSet x m ∧ (ends i).2 ∈ pathSet x m := by
    intro i hi hcol v hv hvP
    obtain ⟨l, hl, rfl⟩ := mem_pathSet.mp hvP
    rcases hP.eq_of_incident hc hm1 h0 hm hi hcol hl hv with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · rcases hP.joins l h1 hl with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨mem_pathSet.mpr ⟨l, hl, e1.symm⟩, mem_pathSet.mpr ⟨l - 1, by omega, e2.symm⟩⟩
      · exact ⟨mem_pathSet.mpr ⟨l - 1, by omega, e1.symm⟩, mem_pathSet.mpr ⟨l, hl, e2.symm⟩⟩
    · rcases hP.joins (l + 1) (by omega) h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨mem_pathSet.mpr ⟨l + 1, h1, e1.symm⟩,
          mem_pathSet.mpr ⟨l + 1 - 1, by omega, e2.symm⟩⟩
      · exact ⟨mem_pathSet.mpr ⟨l + 1 - 1, by omega, e1.symm⟩,
          mem_pathSet.mpr ⟨l + 1, h1, e2.symm⟩⟩
  intro i hi hcol
  constructor
  · intro h1
    exact (key i hi hcol _ (Or.inl rfl) h1).2
  · intro h2
    exact (key i hi hcol _ (Or.inr rfl) h2).1
theorem IsChainPath.mem_iff_of_closed {γ β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c γ β x g m) {C : Set V} (hC : KempeClosed ends s c γ β C) :
    ∀ l ≤ m, (x l ∈ C ↔ x 0 ∈ C) := by
  intro l
  induction l with
  | zero => intro _; exact Iff.rfl
  | succ l ih =>
    intro hl
    have hJ := hP.joins (l + 1) (by omega) hl
    have hcl := hC (g (l + 1)) (hP.mem (l + 1) (by omega) hl) (hP.col (l + 1) (by omega) hl)
    rw [Nat.add_sub_cancel] at hJ
    rw [← ih (by omega)]
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← e1, ← e2]; exact hcl
    · rw [← e1, ← e2]; exact hcl.symm
end M_GoldbergSeymour_ChainSet

section M_GoldbergSeymour_ExitPath
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
structure IsExit (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α β : Fin k) (X : Finset V)
    (x : ℕ → V) (g : ℕ → ι) (m : ℕ) : Prop where
  one_le : 1 ≤ m
  path : IsChainPath ends s c α β x g m
  start : x 0 ∈ X
  out : ∀ l, 1 ≤ l → l ≤ m → x l ∉ X
  last : MissAB ends s c α β (x m)
theorem Joins.eq_right {i : ι} {a b b' : V} (h : Joins ends i a b) (h' : Joins ends i a b') :
    b = b' := by
  unfold Joins at h h'
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · exact h2.symm.trans h2'
  · exact h2.symm.trans (h2'.trans (h1.symm.trans h1'))
  · exact h1.symm.trans (h1'.trans (h2.symm.trans h2'))
  · exact h1.symm.trans h1'
theorem IsChainPath.ne_succ {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) {l : ℕ} (hl1 : 1 ≤ l) (hlm : l + 1 ≤ m) :
    g l ≠ g (l + 1) := by
  intro heq
  have h1 := hP.joins l hl1 (by omega)
  have h2 := hP.joins (l + 1) (by omega) hlm
  rw [Nat.add_sub_cancel] at h2
  rw [heq] at h1
  have := h1.eq_right h2.symm
  have := hP.inj (l - 1) (by omega) (l + 1) (by omega) this
  omega
theorem IsChainPath.col_ne_succ (hc : ProperOn ends s c) {α β : Fin k} {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c α β x g m) {l : ℕ} (hl1 : 1 ≤ l)
    (hlm : l + 1 ≤ m) : c (g l) ≠ c (g (l + 1)) := by
  have h1 := hP.joins l hl1 (by omega)
  have h2 := hP.joins (l + 1) (by omega) hlm
  rw [Nat.add_sub_cancel] at h2
  exact hc _ (hP.mem l hl1 (by omega)) _ (hP.mem (l + 1) (by omega) hlm) (hP.ne_succ hl1 hlm)
    ⟨x l, h1.incident_left, h2.incident_right⟩
theorem IsChainPath.not_missAB (hc : ProperOn ends s c) {α β : Fin k} {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c α β x g m) {l : ℕ} (hl1 : 1 ≤ l)
    (hlm : l + 1 ≤ m) : ¬ MissAB ends s c α β (x l) := by
  have h1 := hP.joins l hl1 (by omega)
  have h2 := hP.joins (l + 1) (by omega) hlm
  rw [Nat.add_sub_cancel] at h2
  have m1 : ∀ μ, Misses ends s c (x l) μ → c (g l) ≠ μ := fun μ h =>
    h _ (hP.mem l hl1 (by omega)) h1.incident_left
  have m2 : ∀ μ, Misses ends s c (x l) μ → c (g (l + 1)) ≠ μ := fun μ h =>
    h _ (hP.mem (l + 1) (by omega) hlm) h2.incident_right
  have hne := hP.col_ne_succ hc hl1 hlm
  rintro (h | h)
  · exact three_in_two (hP.col l hl1 (by omega)) (hP.col (l + 1) (by omega) hlm) (Or.inl rfl)
      hne (m1 _ h) (m2 _ h)
  · exact three_in_two (hP.col l hl1 (by omega)) (hP.col (l + 1) (by omega) hlm) (Or.inr rfl)
      hne (m1 _ h) (m2 _ h)
theorem IsExit.first_colour {α β : Fin k} {X : Finset V} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hE : IsExit ends s c α β X x g m) (hcl : Closed ends s c X)
    (hα : ∃ v ∈ X, Misses ends s c v α) : c (g 1) = β := by
  have hJ := hE.path.joins 1 le_rfl hE.one_le
  have hb : IsBoundary ends X (g 1) := by
    have h1 : x 1 ∉ X := hE.out 1 le_rfl hE.one_le
    have h0 : x 0 ∈ X := hE.start
    unfold IsBoundary
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, h0⟩
    · left; rw [e1, e2]; exact ⟨h0, h1⟩
  rcases hE.path.col 1 le_rfl hE.one_le with h | h
  · obtain ⟨v, hv, hm⟩ := hα
    exact absurd (h ▸ hm) (hcl _ (hE.path.mem 1 le_rfl hE.one_le) hb v hv)
  · exact h
theorem IsExit.eq_end_of_eq_start (hc : ProperOn ends s c) {α β : Fin k} {X : Finset V}
    (hcl : Closed ends s c X) (hα : ∃ v ∈ X, Misses ends s c v α) {x x' : ℕ → V}
    {g g' : ℕ → ι} {m m' : ℕ} (hE : IsExit ends s c α β X x g m)
    (hE' : IsExit ends s c α β X x' g' m') (h0 : x 0 = x' 0) : x m = x' m' := by

  have agree : ∀ n, n ≤ m → n ≤ m' → x n = x' n ∧ (1 ≤ n → g n = g' n) := by
    intro n
    induction n with
    | zero => intro _ _; exact ⟨h0, fun h => absurd h (by omega)⟩
    | succ n ih =>
      intro hn hn'
      obtain ⟨hx, hg⟩ := ih (by omega) (by omega)
      have hJ := hE.path.joins (n + 1) (by omega) hn
      have hJ' := hE'.path.joins (n + 1) (by omega) hn'
      rw [Nat.add_sub_cancel] at hJ hJ'
      have hmem := hE.path.mem (n + 1) (by omega) hn
      have hmem' := hE'.path.mem (n + 1) (by omega) hn'

      have hcol : c (g (n + 1)) = c (g' (n + 1)) := by
        by_cases hn0 : n = 0
        · subst hn0
          rw [hE.first_colour hcl hα, hE'.first_colour hcl hα]
        · have hgn := hg (by omega)
          have hA := hE.path.col_ne_succ hc (l := n) (by omega) hn
          have hB := hE'.path.col_ne_succ hc (l := n) (by omega) hn'
          rw [← hgn] at hB
          by_contra hab
          exact three_in_two (hE.path.col (n + 1) (by omega) hn)
            (hE'.path.col (n + 1) (by omega) hn') (hE.path.col n (by omega) (by omega)) hab
            (Ne.symm hA) (Ne.symm hB)
      have hgeq : g (n + 1) = g' (n + 1) := by
        by_contra hne
        exact hc _ hmem _ hmem' hne ⟨x n, hJ.incident_right, by rw [hx]; exact hJ'.incident_right⟩
          hcol
      refine ⟨?_, fun _ => hgeq⟩
      rw [hgeq] at hJ
      exact hJ.symm.eq_right (b' := x' (n + 1)) (by rw [hx]; exact hJ'.symm)
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · have := (agree m le_rfl hlt.le).1
    exact absurd (this ▸ hE.last) (hE'.path.not_missAB hc hE.one_le hlt)
  · subst heq; exact (agree m le_rfl le_rfl).1
  · have := (agree m' hgt.le le_rfl).1
    exact absurd (this.symm ▸ hE'.last) (hE.path.not_missAB hc hE'.one_le hgt)
theorem MissAB.symm {α β : Fin k} {v : V} (h : MissAB ends s c α β v) : MissAB ends s c β α v :=
  Or.symm h
theorem IsChainPath.symm {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) : IsChainPath ends s c β α x g m :=
  ⟨hP.inj, hP.mem, fun l h1 h2 => (hP.col l h1 h2).symm, hP.joins⟩
theorem IsChainPath.kempeSwap_same {γ β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c γ β x g m) (C : Set V) :
    IsChainPath ends s (kempeSwap ends c γ β C) γ β x g m := by
  refine ⟨hP.inj, hP.mem, fun l h1 h2 => ?_, hP.joins⟩
  have hcol := hP.col l h1 h2
  rcases kempeSwap_mem_pair (ends := ends) (c := c) (α := γ) (β := β) (C := C) (i := g l)
    with h | h <;> rw [h]
  · exact hcol
  · exact swap_mem_or hcol
theorem MissAB.kempeSwap {γ β : Fin k} {C : Set V} (hC : KempeClosed ends s c γ β C) {v : V}
    (h : MissAB ends s c γ β v) : MissAB ends s (ShannonColouring.kempeSwap ends c γ β C) γ β v := by
  unfold MissAB
  rw [misses_kempeSwap_iff hC, misses_kempeSwap_iff hC]
  by_cases hv : v ∈ C
  · rw [if_pos hv, if_pos hv, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact h.symm
  · rw [if_neg hv, if_neg hv]; exact h
theorem kempeSwap_of_first_notMem {α β : Fin k} {C : Set V} {i : ι} (h : (ends i).1 ∉ C) :
    kempeSwap ends c α β C i = c i := by
  simp [kempeSwap, h]
theorem IsChainPath.shift {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) {l : ℕ} (hl : l ≤ m) :
    IsChainPath ends s c α β (fun n => x (l + n)) (fun n => g (l + n)) (m - l) where
  inj a ha b hb hab := by
    have := hP.inj (l + a) (by omega) (l + b) (by omega) hab
    omega
  mem n h1 h2 := hP.mem (l + n) (by omega) (by omega)
  col n h1 h2 := hP.col (l + n) (by omega) (by omega)
  joins n h1 h2 := by
    have := hP.joins (l + n) (by omega) (by omega)
    rwa [show l + n - 1 = l + (n - 1) by omega] at this
theorem Closed.kempeClosed {X : Finset V} (hcl : Closed ends s c X) {α β : Fin k}
    {u v : V} (hu : u ∈ X) (hv : v ∈ X) (hmu : Misses ends s c u α)
    (hmv : Misses ends s c v β) : KempeClosed ends s c α β {w | w ∈ X} := by
  intro i hi hcol
  have hnb : ¬ IsBoundary ends X i := by
    intro hb
    rcases hcol with h | h
    · exact hcl i hi hb u hu (h ▸ hmu)
    · exact hcl i hi hb v hv (h ▸ hmv)
  unfold IsBoundary at hnb
  show (ends i).1 ∈ X ↔ (ends i).2 ∈ X
  tauto
theorem Closed.kempeClosed_compl {X : Finset V} (hcl : Closed ends s c X) {α β : Fin k}
    {u v : V} (hu : u ∈ X) (hv : v ∈ X) (hmu : Misses ends s c u α)
    (hmv : Misses ends s c v β) : KempeClosed ends s c α β {w | w ∉ X} := by
  intro i hi hcol
  have := hcl.kempeClosed hu hv hmu hmv i hi hcol
  show (ends i).1 ∉ X ↔ (ends i).2 ∉ X
  exact not_congr this
end M_GoldbergSeymour_ExitPath

section M_GoldbergSeymour_ExitThree
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
theorem exists_last_in {x : ℕ → V} {m : ℕ} {X : Finset V} (h0 : x 0 ∈ X) :
    ∃ l ≤ m, x l ∈ X ∧ ∀ n, l < n → n ≤ m → x n ∉ X :=
  ⟨Nat.findGreatest (fun l => x l ∈ X) m, Nat.findGreatest_le m,
    Nat.findGreatest_spec (P := fun l => x l ∈ X) (Nat.zero_le m) h0,
    fun n hn hnm => Nat.findGreatest_is_greatest hn hnm⟩
variable [Fintype V] [Fintype ι]
end M_GoldbergSeymour_ExitThree

section M_GoldbergSeymour_ExitUnique
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
  {c : ι → Fin k}
theorem IsChainPath.reachable {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) :
    ∀ l ≤ m, (kempeGraph ends s c α β).Reachable (x 0) (x l) := by
  intro l
  induction l with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ l ih =>
    intro hl
    have hJ := hP.joins (l + 1) (by omega) hl
    rw [Nat.add_sub_cancel] at hJ
    have hne : x l ≠ x (l + 1) := fun h => by
      have := hP.inj l (by omega) (l + 1) hl h; omega
    have hadj : (kempeGraph ends s c α β).Adj (x l) (x (l + 1)) :=
      ⟨hne, g (l + 1), hP.mem (l + 1) (by omega) hl, hP.col (l + 1) (by omega) hl, hJ.symm⟩
    exact (ih (by omega)).trans hadj.reachable
theorem IsChainPath.length_lt [Fintype V] {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) : m < Fintype.card V := by
  have h := card_le_univ ((range (m + 1)).image x)
  rw [card_image_of_injOn, card_range] at h
  · omega
  · intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    exact hP.inj a (by omega) b (by omega) hab
variable [Fintype V] [Fintype ι]
end M_GoldbergSeymour_ExitUnique

section M_GoldbergSeymour_StageClosure
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {c : ι → Fin k}
noncomputable def grow (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (X : Finset V) :
    Finset V :=
  X ∪ univ.filter fun v => ∃ i ∈ s, ∃ u ∈ X, Joins ends i v u ∧ ∃ w ∈ X, Misses ends s c w (c i)
noncomputable def layer (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (U : Finset V) :
    ℕ → Finset V
  | 0 => U
  | m + 1 => grow ends s c (layer ends s c U m)
noncomputable def clo (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (U : Finset V) :
    Finset V :=
  layer ends s c U (Fintype.card V)
theorem mem_grow {X : Finset V} {v : V} :
    v ∈ grow ends s c X ↔
      v ∈ X ∨ ∃ i ∈ s, ∃ u ∈ X, Joins ends i v u ∧ ∃ w ∈ X, Misses ends s c w (c i) := by
  simp [grow]
theorem subset_grow (X : Finset V) : X ⊆ grow ends s c X := fun _ h => mem_grow.mpr (Or.inl h)
theorem grow_mono {X Y : Finset V} (h : X ⊆ Y) : grow ends s c X ⊆ grow ends s c Y := by
  intro v hv
  rcases mem_grow.mp hv with hv | ⟨i, hi, u, hu, hJ, w, hw, hm⟩
  · exact mem_grow.mpr (Or.inl (h hv))
  · exact mem_grow.mpr (Or.inr ⟨i, hi, u, h hu, hJ, w, h hw, hm⟩)
theorem grow_subset_of_closed {X : Finset V} (hX : Closed ends s c X) : grow ends s c X ⊆ X := by
  intro v hv
  rcases mem_grow.mp hv with hv | ⟨i, hi, u, hu, hJ, w, hw, hm⟩
  · exact hv
  · by_contra hvX
    have hb : IsBoundary ends X i := by
      unfold IsBoundary
      rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; rw [h1, h2]; exact ⟨hvX, hu⟩
      · left; rw [h1, h2]; exact ⟨hu, hvX⟩
    exact hX i hi hb w hw hm
theorem closed_of_grow_subset {X : Finset V} (h : grow ends s c X ⊆ X) : Closed ends s c X := by
  intro i hi hb w hw hm
  unfold IsBoundary at hb
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (h (mem_grow.mpr (Or.inr ⟨i, hi, _, h1, Or.inr ⟨rfl, rfl⟩, w, hw, hm⟩)))
  · exact h1 (h (mem_grow.mpr (Or.inr ⟨i, hi, _, h2, Or.inl ⟨rfl, rfl⟩, w, hw, hm⟩)))
theorem layer_succ (U : Finset V) (m : ℕ) :
    layer ends s c U (m + 1) = grow ends s c (layer ends s c U m) := rfl
theorem layer_mono (U : Finset V) {m m' : ℕ} (h : m ≤ m') :
    layer ends s c U m ⊆ layer ends s c U m' := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (subset_grow _)
theorem subset_layer (U : Finset V) (m : ℕ) : U ⊆ layer ends s c U m :=
  layer_mono U (Nat.zero_le m)
theorem layer_subset_of_closed {U W : Finset V} (hW : Closed ends s c W) (hUW : U ⊆ W) (m : ℕ) :
    layer ends s c U m ⊆ W := by
  induction m with
  | zero => exact hUW
  | succ m ih => exact (grow_mono ih).trans (grow_subset_of_closed hW)
theorem layer_stable {U : Finset V} {m : ℕ} (h : layer ends s c U (m + 1) = layer ends s c U m) :
    ∀ m' ≥ m, layer ends s c U m' = layer ends s c U m := by
  intro m' hm'
  induction hm' with
  | refl => rfl
  | step _ ih => rw [layer_succ, ih, ← layer_succ, h]
theorem card_layer_ge {U : Finset V} {m : ℕ}
    (h : ∀ m' < m, layer ends s c U m' ⊂ layer ends s c U (m' + 1)) :
    m ≤ (layer ends s c U m).card := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have := card_lt_card (h m (Nat.lt_succ_self m))
    have := ih fun m' hm' => h m' (by omega)
    omega
theorem clo_closed (U : Finset V) : Closed ends s c (clo ends s c U) := by
  apply closed_of_grow_subset
  by_contra hne
  have hss : clo ends s c U ⊂ grow ends s c (clo ends s c U) :=
    ssubset_of_subset_of_ne (subset_grow _) (fun h => hne (h ▸ Subset.rfl))
  have hall : ∀ m' < Fintype.card V + 1, layer ends s c U m' ⊂ layer ends s c U (m' + 1) := by
    intro m' hm'
    refine ssubset_of_subset_of_ne (subset_grow _) fun heq => ?_
    have hst := layer_stable heq.symm (Fintype.card V) (by omega)
    have hst' := layer_stable heq.symm (Fintype.card V + 1) (by omega)
    apply hss.ne
    change layer ends s c U (Fintype.card V) = layer ends s c U (Fintype.card V + 1)
    rw [hst, hst']
  have := card_layer_ge hall
  have := card_le_univ (layer ends s c U (Fintype.card V + 1))
  omega
theorem subset_clo (U : Finset V) : U ⊆ clo ends s c U := subset_layer U _
theorem clo_subset_of_closed {U W : Finset V} (hW : Closed ends s c W) (hUW : U ⊆ W) :
    clo ends s c U ⊆ W :=
  layer_subset_of_closed hW hUW _
theorem layer_subset_clo (U : Finset V) (m : ℕ) : layer ends s c U m ⊆ clo ends s c U :=
  layer_subset_of_closed (clo_closed U) (subset_clo U) m
def AgreeAt (ends : ι → V × V) (s : Finset ι) (c c' : ι → Fin k) (W : Finset V) : Prop :=
  ∀ i ∈ s, ∀ v ∈ W, Incident ends i v → c i = c' i
theorem AgreeAt.mono {c' : ι → Fin k} {W W' : Finset V} (h : AgreeAt ends s c c' W)
    (hW : W' ⊆ W) : AgreeAt ends s c c' W' :=
  fun i hi v hv hI => h i hi v (hW hv) hI
theorem AgreeAt.misses_iff {c' : ι → Fin k} {W : Finset V} (h : AgreeAt ends s c c' W) {v : V}
    (hv : v ∈ W) (β : Fin k) : Misses ends s c v β ↔ Misses ends s c' v β := by
  constructor
  · intro hm i hi hI; rw [← h i hi v hv hI]; exact hm i hi hI
  · intro hm i hi hI; rw [h i hi v hv hI]; exact hm i hi hI
theorem AgreeAt.grow_eq {c' : ι → Fin k} {W X : Finset V} (h : AgreeAt ends s c c' W)
    (hX : X ⊆ W) : grow ends s c X = grow ends s c' X := by
  ext v
  simp only [mem_grow]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i, hi, u, hu, hJ, w, hw, hm⟩
    have hci : c i = c' i := h i hi u (hX hu) hJ.symm.incident_left
    exact ⟨i, hi, u, hu, hJ, w, hw, by rw [← hci]; exact (h.misses_iff (hX hw) _).mp hm⟩
  · rintro ⟨i, hi, u, hu, hJ, w, hw, hm⟩
    have hci : c i = c' i := h i hi u (hX hu) hJ.symm.incident_left
    exact ⟨i, hi, u, hu, hJ, w, hw, by rw [hci]; exact (h.misses_iff (hX hw) _).mpr hm⟩
theorem clo_congr {c' : ι → Fin k} {U W : Finset V} (hW : Closed ends s c W) (hUW : U ⊆ W)
    (h : AgreeAt ends s c c' W) : clo ends s c' U = clo ends s c U := by
  have key : ∀ m, layer ends s c' U m = layer ends s c U m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [layer_succ, layer_succ, ih]
      exact (h.grow_eq (layer_subset_of_closed hW hUW m)).symm
  exact key _
def endsSet (ends : ι → V × V) (e : ι) : Finset V := {(ends e).1, (ends e).2}
def InnerPath (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α δ : Fin k) (X : Finset V)
    (v : V) : Prop :=
  ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), IsChainPath ends s c α δ x g m ∧ x 0 ∈ X ∧ x m ∈ X ∧
    (∀ l, 0 < l → l < m → x l ∉ X) ∧ ∃ l, 0 < l ∧ l < m ∧ x l = v
noncomputable def plus (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α δ : Fin k)
    (X : Finset V) : Finset V :=
  X ∪ univ.filter (InnerPath ends s c α δ X)
theorem mem_plus {α δ : Fin k} {X : Finset V} {v : V} :
    v ∈ plus ends s c α δ X ↔ v ∈ X ∨ InnerPath ends s c α δ X v := by
  simp [plus]
theorem subset_plus (α δ : Fin k) (X : Finset V) : X ⊆ plus ends s c α δ X :=
  fun _ h => mem_plus.mpr (Or.inl h)
noncomputable def stage (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α₀ : Fin k)
    (δ : ℕ → Fin k) : ℕ → Finset V
  | 0 => clo ends s c (endsSet ends e)
  | n + 1 => clo ends s c (plus ends s c α₀ (δ n) (stage ends s c e α₀ δ n))
variable {α₀ : Fin k} {δ : ℕ → Fin k}
theorem stage_zero : stage ends s c e α₀ δ 0 = clo ends s c (endsSet ends e) := rfl
theorem stage_succ (n : ℕ) :
    stage ends s c e α₀ δ (n + 1) = clo ends s c (plus ends s c α₀ (δ n) (stage ends s c e α₀ δ n)) :=
  rfl
theorem stage_closed (n : ℕ) : Closed ends s c (stage ends s c e α₀ δ n) := by
  cases n <;> exact clo_closed _
theorem stage_subset_succ (n : ℕ) : stage ends s c e α₀ δ n ⊆ stage ends s c e α₀ δ (n + 1) :=
  (subset_plus _ _ _).trans (subset_clo _)
theorem stage_mono {n n' : ℕ} (h : n ≤ n') : stage ends s c e α₀ δ n ⊆ stage ends s c e α₀ δ n' := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (stage_subset_succ _)
theorem endsSet_subset_stage (n : ℕ) : endsSet ends e ⊆ stage ends s c e α₀ δ n :=
  (subset_clo _).trans (stage_mono (Nat.zero_le n))
theorem plus_subset_stage_succ (n : ℕ) :
    plus ends s c α₀ (δ n) (stage ends s c e α₀ δ n) ⊆ stage ends s c e α₀ δ (n + 1) :=
  subset_clo _
def MissEnd (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α : Fin k) : Prop :=
  Misses ends s c (ends e).1 α ∨ Misses ends s c (ends e).2 α
theorem MissEnd.exists_mem {α : Fin k} (h : MissEnd ends s c e α) (n : ℕ) :
    ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α := by
  have hs := endsSet_subset_stage (ends := ends) (s := s) (c := c) (e := e) (α₀ := α₀) (δ := δ) n
  unfold endsSet at hs
  rcases h with h | h
  · exact ⟨_, hs (by simp), h⟩
  · exact ⟨_, hs (by simp), h⟩
end M_GoldbergSeymour_StageClosure

class ElemCloHyp {V ι : Type*} [DecidableEq V] [Fintype V]
    (ends : ι → V × V) (s : Finset ι) (k : ℕ) (e : ι) : Prop where
  elem : ∀ c : ι → Fin k, ShannonColouring.ProperOn ends s c →
    Elementary ends s c (clo ends s c (endsSet ends e))

section M_GoldbergSeymour_ChainAgree
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
theorem IsChainPath.col_succ_ne (hc : ProperOn ends s c) {α β : Fin k} {x : ℕ → V} {g : ℕ → ι}
    {m : ℕ} (hP : IsChainPath ends s c α β x g m) {l : ℕ} (h1 : 1 ≤ l) (h2 : l + 1 ≤ m) :
    c (g l) ≠ c (g (l + 1)) := by
  intro heq
  have hJ1 := hP.joins l h1 (by omega)
  have hJ2 := hP.joins (l + 1) (by omega) h2
  rw [Nat.add_sub_cancel] at hJ2
  have hgg : g l ≠ g (l + 1) := by
    intro hgg
    rw [hgg] at hJ1
    rcases hJ2.eq_or_eq_of_incident hJ1.incident_right with h | h
    · have := hP.inj (l - 1) (by omega) (l + 1) (by omega) h; omega
    · have := hP.inj (l - 1) (by omega) l (by omega) h; omega
  exact hc _ (hP.mem l h1 (by omega)) _ (hP.mem (l + 1) (by omega) h2) hgg
    ⟨x l, hJ1.incident_left, hJ2.incident_right⟩ heq
theorem col_eq_of_ne {α β a b : Fin k} (ha : a = α ∨ a = β) (hb : b = α ∨ b = β) (ha' : a' = α ∨ a' = β)
    (hab : a ≠ b) (hab' : a ≠ a') : b = a' := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases ha' with rfl | rfl <;>
    first | rfl | exact absurd rfl hab | exact absurd rfl hab'
theorem IsChainPath.agree (hc : ProperOn ends s c) {α β : Fin k} {x x' : ℕ → V}
    {g g' : ℕ → ι} {m m' : ℕ} (hP : IsChainPath ends s c α β x g m)
    (hP' : IsChainPath ends s c α β x' g' m') (h0 : x 0 = x' 0)
    (hmiss : MissAB ends s c α β (x 0)) :
    ∀ l, l ≤ m → l ≤ m' → x l = x' l ∧ (1 ≤ l → g l = g' l) := by
  intro l
  induction l with
  | zero => intro _ _; exact ⟨h0, fun h => absurd h (by omega)⟩
  | succ l ih =>
    intro hl hl'
    obtain ⟨hxl, hgl⟩ := ih (by omega) (by omega)
    have hJ := hP.joins (l + 1) (by omega) hl
    have hJ' := hP'.joins (l + 1) (by omega) hl'
    rw [Nat.add_sub_cancel] at hJ hJ'
    have hi := hP.mem (l + 1) (by omega) hl
    have hi' := hP'.mem (l + 1) (by omega) hl'
    have hinc : Incident ends (g (l + 1)) (x l) := hJ.incident_right
    have hinc' : Incident ends (g' (l + 1)) (x l) := by rw [hxl]; exact hJ'.incident_right

    have hcol : c (g (l + 1)) = c (g' (l + 1)) := by
      rcases Nat.eq_zero_or_pos l with hl0 | hl0
      · subst hl0
        have ha := hP.col 1 le_rfl hl
        have hb := hP'.col 1 le_rfl hl'
        rcases hmiss with hm | hm
        · have hne : c (g 1) ≠ α := hm _ hi hinc
          have hne' : c (g' 1) ≠ α := hm _ hi' hinc'
          rcases ha with ha | ha
          · exact absurd ha hne
          rcases hb with hb | hb
          · exact absurd hb hne'
          rw [ha, hb]
        · have hne : c (g 1) ≠ β := hm _ hi hinc
          have hne' : c (g' 1) ≠ β := hm _ hi' hinc'
          rcases ha with ha | ha
          · rcases hb with hb | hb
            · rw [ha, hb]
            · exact absurd hb hne'
          · exact absurd ha hne
      · have hd := hP.col_succ_ne hc hl0 hl
        have hd' := hP'.col_succ_ne hc hl0 hl'
        rw [← hgl hl0] at hd'
        exact col_eq_of_ne (hP.col l hl0 (by omega)) (hP.col (l + 1) (by omega) hl)
          (hP'.col (l + 1) (by omega) hl') hd hd'
    have hgeq : g (l + 1) = g' (l + 1) := by
      by_contra hne
      exact hc _ hi _ hi' hne ⟨x l, hinc, hinc'⟩ hcol
    refine ⟨?_, fun _ => hgeq⟩
    rw [hgeq] at hJ
    rw [← hxl] at hJ'
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hJ' with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact e1.symm.trans f1
    · have := hP.inj (l + 1) hl l (by omega) (e1.symm.trans f1); omega
    · have := hP.inj (l + 1) hl l (by omega) (e2.symm.trans f2); omega
    · exact e2.symm.trans f2
theorem IsChainPath.reverse {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) :
    IsChainPath ends s c α β (fun n => x (m - n)) (fun n => g (m + 1 - n)) m where
  inj a ha b hb hab := by
    have := hP.inj (m - a) (by omega) (m - b) (by omega) hab
    omega
  mem n h1 h2 := hP.mem (m + 1 - n) (by omega) (by omega)
  col n h1 h2 := hP.col (m + 1 - n) (by omega) (by omega)
  joins n h1 h2 := by
    have := hP.joins (m + 1 - n) (by omega) (by omega)
    rw [show m + 1 - n - 1 = m - n by omega, show m - (n - 1) = m + 1 - n by omega] at *
    exact this.symm
theorem IsExit.eq_of_eq_end (hc : ProperOn ends s c) {α β : Fin k} {X : Finset V}
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ} (hE₁ : IsExit ends s c α β X x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β X x₂ g₂ m₂) (h : x₁ m₁ = x₂ m₂) :
    m₁ = m₂ ∧ ∀ l ≤ m₁, x₁ l = x₂ l ∧ (1 ≤ l → g₁ l = g₂ l) := by
  have hR₁ := hE₁.path.reverse
  have hR₂ := hE₂.path.reverse
  have h0 : x₁ (m₁ - 0) = x₂ (m₂ - 0) := by simpa using h
  have hmiss : MissAB ends s c α β (x₁ (m₁ - 0)) := by simpa using hE₁.last
  have hag := hR₁.agree hc hR₂ h0 hmiss
  have hm : m₁ = m₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := (hag m₁ le_rfl hlt.le).1
      simp only [Nat.sub_self] at this
      exact hE₂.out (m₂ - m₁) (by omega) (by omega) (this ▸ hE₁.start)
    · have := (hag m₂ hlt.le le_rfl).1
      simp only [Nat.sub_self] at this
      exact hE₁.out (m₁ - m₂) (by omega) (by omega) (this.symm ▸ hE₂.start)
  subst hm
  refine ⟨rfl, fun l hl => ⟨?_, fun h1 => ?_⟩⟩
  · have := (hag (m₁ - l) (by omega) (by omega)).1
    rwa [show m₁ - (m₁ - l) = l by omega] at this
  · have := (hag (m₁ + 1 - l) (by omega) (by omega)).2 (by omega)
    rwa [show m₁ + 1 - (m₁ + 1 - l) = l by omega] at this
theorem exists_exit_suffix {α β : Fin k} {X : Finset V} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) (h0 : x 0 ∈ X) (hm : x m ∉ X)
    (hmiss : MissAB ends s c α β (x m)) :
    ∃ l < m, x l ∈ X ∧ (∀ n, l < n → n ≤ m → x n ∉ X) ∧
      IsExit ends s c α β X (fun n => x (l + n)) (fun n => g (l + n)) (m - l) := by
  obtain ⟨l, hl, hlX, hlast⟩ := exists_last_in (m := m) h0
  have hlm : l < m := by
    rcases Nat.eq_or_lt_of_le hl with rfl | h
    · exact absurd hlX hm
    · exact h
  refine ⟨l, hlm, hlX, hlast, ⟨by omega, hP.shift hl, hlX, fun n h1 h2 => hlast _ (by omega) (by omega),
    ?_⟩⟩
  rwa [show l + (m - l) = m by omega]
end M_GoldbergSeymour_ChainAgree

section M_GoldbergSeymour_StageWalk
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
theorem IsChainPath.mono {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m m' : ℕ}
    (hP : IsChainPath ends s c α β x g m) (h : m' ≤ m) : IsChainPath ends s c α β x g m' where
  inj a ha b hb hab := hP.inj a (by omega) b (by omega) hab
  mem l h1 h2 := hP.mem l h1 (by omega)
  col l h1 h2 := hP.col l h1 (by omega)
  joins l h1 h2 := hP.joins l h1 (by omega)
theorem exists_maxChainPath_from [Fintype V] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {α β : Fin k} {z : V} {i₀ : ι} (hi₀ : i₀ ∈ s) (hz : Incident ends i₀ z)
    (hcol₀ : c i₀ = α ∨ c i₀ = β) :
    ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), 1 ≤ m ∧ IsChainPath ends s c α β x g m ∧ x 0 = z ∧
      g 1 = i₀ ∧
      ∀ i ∈ s, (c i = α ∨ c i = β) → ∀ u, Joins ends i (x m) u → ∃ t ≤ m, x t = u := by
  let P : ℕ → Prop := fun m => ∃ (x : ℕ → V) (g : ℕ → ι), IsChainPath ends s c α β x g m ∧
    x 0 = z ∧ g 1 = i₀
  have hu : ∃ u, u ≠ z ∧ Joins ends i₀ u z := by
    unfold Incident at hz
    rcases hz with h | h
    · exact ⟨(ends i₀).2, fun h' => hloop i₀ (h.trans h'.symm), Or.inr ⟨h, rfl⟩⟩
    · exact ⟨(ends i₀).1, fun h' => hloop i₀ (h'.trans h.symm), Or.inl ⟨rfl, h⟩⟩
  obtain ⟨u, huz, hJu⟩ := hu
  have P1 : P 1 := by
    refine ⟨fun n => if n = 0 then z else u, fun _ => i₀, ⟨?_, fun _ _ _ => hi₀,
      fun _ _ _ => hcol₀, ?_⟩, by simp, rfl⟩
    · intro a ha b hb hab
      have ha' : a = 0 ∨ a = 1 := by omega
      have hb' : b = 0 ∨ b = 1 := by omega
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all
    · intro l h1 h2
      have : l = 1 := by omega
      subst this; simpa using hJu
  have hbound : ∀ m, P m → m < Fintype.card V := fun m ⟨x, g, hP, _⟩ => hP.length_lt
  let M := Nat.findGreatest P (Fintype.card V)
  have hM : P M := Nat.findGreatest_spec (P := P) (m := 1) (by have := hbound 1 P1; omega) P1
  have hM1 : 1 ≤ M := Nat.le_findGreatest (P := P) (by have := hbound 1 P1; omega) P1
  have hmax : ¬ P (M + 1) := by
    intro h
    have := hbound _ h
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self _) (by omega) h
  obtain ⟨x, g, hP, hx0, hg1⟩ := hM
  refine ⟨x, g, M, hM1, hP, hx0, hg1, fun i hi hcol u hJ => ?_⟩
  by_contra hnot
  push Not at hnot
  apply hmax
  refine ⟨fun n => if n ≤ M then x n else u, fun n => if n ≤ M then g n else i, ⟨?_, ?_, ?_, ?_⟩,
    by simpa using hx0, by simpa [show (1 : ℕ) ≤ M from hM1] using hg1⟩
  · intro a ha b hb hab
    by_cases ham : a ≤ M <;> by_cases hbm : b ≤ M
    · simp only [ham, hbm, if_true] at hab; exact hP.inj a ham b hbm hab
    · simp only [ham, hbm, if_true, if_false] at hab; exact absurd hab (hnot a ham)
    · simp only [ham, hbm, if_true, if_false] at hab; exact absurd hab.symm (hnot b hbm)
    · omega
  · intro l h1 h2
    by_cases hl : l ≤ M
    · simp only [hl, if_true]; exact hP.mem l h1 hl
    · simp only [hl, if_false]; exact hi
  · intro l h1 h2
    by_cases hl : l ≤ M
    · simp only [hl, if_true]; exact hP.col l h1 hl
    · simp only [hl, if_false]; exact hcol
  · intro l h1 h2
    by_cases hl : l ≤ M
    · have : l - 1 ≤ M := by omega
      simp only [hl, this, if_true]; exact hP.joins l h1 hl
    · have hlM : l = M + 1 := by omega
      subst hlM
      simp only [show ¬ (M + 1 ≤ M) by omega, if_false, Nat.add_sub_cancel, le_refl, if_true]
      exact hJ.symm
theorem IsChainPath.end_missAB_of (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {α β : Fin k} (hαβ : α ≠ β) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) (hm1 : 1 ≤ m)
    (h0 : ∀ i ∈ s, (c i = α ∨ c i = β) → Joins ends i (x 0) (x m) → c i ≠ c (g 1) → False)
    (hmax : ∀ i ∈ s, (c i = α ∨ c i = β) → ∀ u, Joins ends i (x m) u → ∃ t ≤ m, x t = u) :
    MissAB ends s c α β (x m) := by
  by_contra hno
  have hother : ∃ ν, (ν = α ∨ ν = β) ∧ ν ≠ c (g m) ∧ ¬ Misses ends s c (x m) ν := by
    rcases hP.col m (by omega) le_rfl with h | h
    · exact ⟨β, Or.inr rfl, by rw [h]; exact hαβ.symm, fun hm => hno (Or.inr hm)⟩
    · exact ⟨α, Or.inl rfl, by rw [h]; exact hαβ, fun hm => hno (Or.inl hm)⟩
  obtain ⟨ν, hν, hνμ, hνp⟩ := hother
  unfold Misses at hνp
  push Not at hνp
  obtain ⟨i, hi, hix, hci⟩ := hνp
  have hu : ∃ u, u ≠ x m ∧ Joins ends i (x m) u := by
    unfold Incident at hix
    rcases hix with h | h
    · exact ⟨(ends i).2, fun h' => hloop i (h.trans h'.symm), Or.inl ⟨h, rfl⟩⟩
    · exact ⟨(ends i).1, fun h' => hloop i (h'.trans h.symm), Or.inr ⟨rfl, h⟩⟩
  obtain ⟨u, hum, hJi⟩ := hu
  obtain ⟨t, htm, hxt⟩ := hmax i hi (by rw [hci]; exact hν) u hJi
  subst hxt
  have htm' : t < m := by
    by_contra hge
    have htm2 : t = m := by omega
    subst htm2
    exact hum rfl
  have hJt : Joins ends i (x t) (x m) := hJi.symm
  have hcolI : c i = α ∨ c i = β := by rw [hci]; exact hν
  have hJ1 := hP.joins (t + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hJ1
  have hne1 : i ≠ g (t + 1) := by
    intro heq
    by_cases ht1 : t + 1 = m
    · subst ht1; rw [heq] at hci; exact hνμ hci.symm
    · rw [heq] at hJt
      have := hJt.eq_right hJ1.symm
      have := hP.inj m le_rfl (t + 1) (by omega) this
      omega
  have hp1 : c i ≠ c (g (t + 1)) := hc i hi _ (hP.mem (t + 1) (by omega) (by omega)) hne1
    ⟨x t, hJt.incident_left, hJ1.incident_right⟩
  by_cases ht0 : t = 0
  · subst ht0
    exact h0 i hi hcolI hJt hp1
  · have hJ0 := hP.joins t (by omega) (by omega)
    have hne0 : i ≠ g t := by
      intro heq
      rw [heq] at hJt
      have := hJt.eq_right hJ0
      have := hP.inj m le_rfl (t - 1) (by omega) this
      omega
    have hp0 : c i ≠ c (g t) := hc i hi _ (hP.mem t (by omega) (by omega)) hne0
      ⟨x t, hJt.incident_left, hJ0.incident_left⟩
    exact three_in_two hcolI (hP.col t (by omega) (by omega))
      (hP.col (t + 1) (by omega) (by omega)) hp0 hp1 (hP.col_ne_succ hc (by omega) (by omega))
theorem exit_or_return [Fintype V] (hc : ProperOn ends s c)
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {α δ : Fin k} (hαδ : α ≠ δ) {X : Finset V}
    (hαX : ∀ i ∈ s, IsBoundary ends X i → c i ≠ α) {a : V} (ha : a ∈ X) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hb : IsBoundary ends X i₀) (hinc : Incident ends i₀ a) (hcol : c i₀ = δ) :
    ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), IsChainPath ends s c α δ x g m ∧ 1 ≤ m ∧ x 0 = a ∧
      g 1 = i₀ ∧ ((x m ∈ X ∧ ∀ l, 0 < l → l < m → x l ∉ X) ∨ IsExit ends s c α δ X x g m) := by
  obtain ⟨x, g, M, hM1, hP, hx0, hg1, hmax⟩ :=
    exists_maxChainPath_from (c := c) (α := α) hloop hi₀ hinc (Or.inr hcol)
  have hx1 : x 1 ∉ X := by
    have hJ := hP.joins 1 le_rfl hM1
    rw [hg1] at hJ
    simp only [Nat.sub_self] at hJ
    rw [hx0] at hJ
    unfold IsBoundary at hb
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2] at hb; tauto
    · rw [e1, e2] at hb; tauto
  by_cases hret : ∃ r, 1 ≤ r ∧ r ≤ M ∧ x r ∈ X
  · let r := Nat.find hret
    obtain ⟨hr1, hrM, hrX⟩ := Nat.find_spec hret
    refine ⟨x, g, r, hP.mono hrM, hr1, hx0, hg1, Or.inl ⟨hrX, fun l hl0 hlr hlX => ?_⟩⟩
    exact Nat.find_min hret hlr ⟨hl0, by omega, hlX⟩
  · push Not at hret
    refine ⟨x, g, M, hP, hM1, hx0, hg1, Or.inr ⟨hM1, hP, hx0 ▸ ha, fun l h1 h2 => hret l h1 h2, ?_⟩⟩
    apply hP.end_missAB_of hc hloop hαδ hM1 _ hmax
    intro i hi hcolI hJ hne
    have hbi : IsBoundary ends X i := by
      have hxM : x M ∉ X := hret M hM1 le_rfl
      rw [hx0] at hJ
      unfold IsBoundary
      rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left; rw [e1, e2]; exact ⟨ha, hxM⟩
      · right; rw [e1, e2]; exact ⟨hxM, ha⟩
    have hci : c i = δ := by
      rcases hcolI with h | h
      · exact absurd h (hαX i hi hbi)
      · exact h
    rw [hg1, hci, hcol] at hne
    exact hne rfl
theorem layer_transfer [Fintype V] {c' : ι → Fin k} {W W' : Finset V} (hWW : W ⊆ W') {r : ℕ}
    (hAg : ∀ m < r, AgreeAt ends s c c' (layer ends s c W m)) :
    ∀ m ≤ r, layer ends s c W m ⊆ layer ends s c' W' m := by
  intro m
  induction m with
  | zero => intro _; exact hWW
  | succ m ih =>
    intro hm
    rw [layer_succ, layer_succ, (hAg m (by omega)).grow_eq Subset.rfl]
    exact grow_mono (ih (by omega))
def AgreeIn (ends : ι → V × V) (s : Finset ι) (c c' : ι → Fin k) (Z : Finset V) : Prop :=
  ∀ i ∈ s, (ends i).1 ∈ Z → (ends i).2 ∈ Z → c i = c' i
theorem IsChainPath.of_agreeIn {c' : ι → Fin k} {Z : Finset V} (hAg : AgreeIn ends s c c' Z)
    {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c α β x g m)
    (hZ : ∀ l ≤ m, x l ∈ Z) : IsChainPath ends s c' α β x g m where
  inj := hP.inj
  mem := hP.mem
  col l h1 h2 := by
    have hJ := hP.joins l h1 h2
    have hci : c (g l) = c' (g l) := by
      rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact hAg _ (hP.mem l h1 h2) (e1 ▸ hZ l h2) (e2 ▸ hZ (l - 1) (by omega))
      · exact hAg _ (hP.mem l h1 h2) (e1 ▸ hZ (l - 1) (by omega)) (e2 ▸ hZ l h2)
    rw [← hci]; exact hP.col l h1 h2
  joins := hP.joins
theorem not_three_missAB {X : Finset V} (hel : Elementary ends s c X) {α β : Fin k}
    {u v w : V} (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (mu : MissAB ends s c α β u) (mv : MissAB ends s c α β v) (mw : MissAB ends s c α β w) :
    False := by
  rcases mu with mu | mu <;> rcases mv with mv | mv
  · exact hel u hu v hv huv _ mu mv
  · rcases mw with mw | mw
    · exact hel u hu w hw huw _ mu mw
    · exact hel v hv w hw hvw _ mv mw
  · rcases mw with mw | mw
    · exact hel v hv w hw hvw _ mv mw
    · exact hel u hu w hw huw _ mu mw
  · exact hel u hu v hv huv _ mu mv
end M_GoldbergSeymour_StageWalk

section M_GoldbergSeymour_StageInv
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
theorem IsChainPath.agree_of_first (hc : ProperOn ends s c) {α β : Fin k} {x x' : ℕ → V}
    {g g' : ℕ → ι} {m m' : ℕ} (hP : IsChainPath ends s c α β x g m)
    (hP' : IsChainPath ends s c α β x' g' m') (h0 : x 0 = x' 0)
    (h1 : 1 ≤ m → 1 ≤ m' → g 1 = g' 1) :
    ∀ l, l ≤ m → l ≤ m' → x l = x' l ∧ (1 ≤ l → g l = g' l) := by
  intro l
  induction l with
  | zero => intro _ _; exact ⟨h0, fun h => absurd h (by omega)⟩
  | succ l ih =>
    intro hl hl'
    obtain ⟨hxl, hgl⟩ := ih (by omega) (by omega)
    have hJ := hP.joins (l + 1) (by omega) hl
    have hJ' := hP'.joins (l + 1) (by omega) hl'
    rw [Nat.add_sub_cancel] at hJ hJ'
    have hi := hP.mem (l + 1) (by omega) hl
    have hi' := hP'.mem (l + 1) (by omega) hl'
    have hinc : Incident ends (g (l + 1)) (x l) := hJ.incident_right
    have hinc' : Incident ends (g' (l + 1)) (x l) := by rw [hxl]; exact hJ'.incident_right
    have hgeq : g (l + 1) = g' (l + 1) := by
      rcases Nat.eq_zero_or_pos l with hl0 | hl0
      · subst hl0; exact h1 hl hl'
      · have hcol : c (g (l + 1)) = c (g' (l + 1)) := by
          have hd := hP.col_succ_ne hc hl0 hl
          have hd' := hP'.col_succ_ne hc hl0 hl'
          rw [← hgl hl0] at hd'
          exact col_eq_of_ne (hP.col l hl0 (by omega)) (hP.col (l + 1) (by omega) hl)
            (hP'.col (l + 1) (by omega) hl') hd hd'
        by_contra hne
        exact hc _ hi _ hi' hne ⟨x l, hinc, hinc'⟩ hcol
    refine ⟨?_, fun _ => hgeq⟩
    rw [hgeq] at hJ
    rw [← hxl] at hJ'
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hJ' with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact e1.symm.trans f1
    · have := hP.inj (l + 1) hl l (by omega) (e1.symm.trans f1); omega
    · have := hP.inj (l + 1) hl l (by omega) (e2.symm.trans f2); omega
    · exact e2.symm.trans f2
theorem IsChainPath.of_agreeAt {c' : ι → Fin k} {Z : Finset V} (hAg : AgreeAt ends s c c' Z)
    {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c α β x g m)
    (hZ : ∀ l ≤ m, x l ∈ Z) : IsChainPath ends s c' α β x g m where
  inj := hP.inj
  mem := hP.mem
  col l h1 h2 := by
    have hci : c (g l) = c' (g l) :=
      hAg _ (hP.mem l h1 h2) _ (hZ l h2) (hP.joins l h1 h2).incident_left
    rw [← hci]; exact hP.col l h1 h2
  joins := hP.joins
theorem IsChainPath.of_eq {c' : ι → Fin k} {α β : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) (h : ∀ l, 1 ≤ l → l ≤ m → c (g l) = c' (g l)) :
    IsChainPath ends s c' α β x g m where
  inj := hP.inj
  mem := hP.mem
  col l h1 h2 := by rw [← h l h1 h2]; exact hP.col l h1 h2
  joins := hP.joins
variable [Fintype V]
theorem mem_plus_of_path {α δ : Fin k} {X : Finset V} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α δ x g m) (h0 : x 0 ∈ X) (hm : x m ∈ X)
    (hint : ∀ l, 0 < l → l < m → x l ∉ X) : ∀ l ≤ m, x l ∈ plus ends s c α δ X := by
  intro l hl
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · exact subset_plus _ _ _ h0
  rcases Nat.eq_or_lt_of_le hl with rfl | hlm
  · exact subset_plus _ _ _ hm
  exact mem_plus.mpr (Or.inr ⟨x, g, m, hP, h0, hm, hint, l, hl0, hlm, rfl⟩)
theorem exit_of_new_path (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} {α₀ δ : Fin k} {X Y : Finset V} (hXcl : Closed ends s c X)
    (hα : ∃ z ∈ X, Misses ends s c z α₀) (hY : AgreeAt ends s c c' Y) (hXY : X ⊆ Y)
    (hplus : plus ends s c α₀ δ X ⊆ Y) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hQ : IsChainPath ends s c' α₀ δ x g m) (hm : 2 ≤ m) (h0 : x 0 ∈ X)
    (hint : ∀ l, 0 < l → l < m → x l ∉ X) (hdiff : ∃ l, 1 ≤ l ∧ l ≤ m ∧ c (g l) ≠ c' (g l)) :
    ∃ (y : ℕ → V) (h : ℕ → ι) (r : ℕ), IsExit ends s c α₀ δ X y h r ∧ y 0 = x 0 ∧ h 1 = g 1 := by
  obtain ⟨z, hz, hzα⟩ := hα
  have hg1 := hQ.mem 1 le_rfl (by omega)
  have hJ1 := hQ.joins 1 le_rfl (by omega)
  simp only [Nat.sub_self] at hJ1
  have hc1 : c (g 1) = c' (g 1) := hY _ hg1 _ (hXY h0) hJ1.incident_right
  have hx1 : x 1 ∉ X := hint 1 (by omega) (by omega)
  have hb1 : IsBoundary ends X (g 1) := by
    unfold IsBoundary
    rcases hJ1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨hx1, h0⟩
    · left; rw [e1, e2]; exact ⟨h0, hx1⟩
  have hαX : ∀ i ∈ s, IsBoundary ends X i → c i ≠ α₀ := fun i hi hb h =>
    hXcl i hi hb z hz (h ▸ hzα)
  have hcol1 : c (g 1) = δ := by
    rcases hQ.col 1 le_rfl (by omega) with h | h
    · exact absurd (hc1.trans h) (hαX _ hg1 hb1)
    · exact hc1.trans h
  have hαδ : α₀ ≠ δ := fun h => hαX _ hg1 hb1 (hcol1.trans h.symm)
  obtain ⟨y, h, r, hR, hr1, hy0, hh1, hret | hex⟩ :=
    exit_or_return hc hloop hαδ hαX h0 hg1 hb1 hJ1.incident_right hcol1
  · exfalso
    obtain ⟨hrX, hrint⟩ := hret
    let l₁ := Nat.find hdiff
    obtain ⟨hl1, hl1m, hl1d⟩ := Nat.find_spec hdiff
    have hbefore : ∀ l, 1 ≤ l → l < l₁ → c (g l) = c' (g l) := by
      intro l h1 hl
      by_contra hne
      exact Nat.find_min hdiff hl ⟨h1, by omega, hne⟩
    have hQc : IsChainPath ends s c α₀ δ x g (l₁ - 1) :=
      (hQ.mono (by omega)).of_eq fun l h1 h2 => (hbefore l h1 (by omega)).symm
    have hag := hQc.agree_of_first hc hR hy0.symm (fun _ _ => hh1.symm)
    have hle : l₁ - 1 ≤ r := by
      by_contra hlt
      push Not at hlt
      have := (hag r (by omega) le_rfl).1
      exact hint r (by omega) (by omega) (this ▸ hrX)
    have hxY : x (l₁ - 1) ∈ Y := by
      rw [(hag (l₁ - 1) le_rfl hle).1]
      exact hplus (mem_plus_of_path hR (hy0 ▸ h0) hrX hrint _ hle)
    have hJl := hQ.joins l₁ hl1 hl1m
    exact hl1d (hY _ (hQ.mem l₁ hl1 hl1m) _ hxY hJl.incident_right)
  · exact ⟨y, h, r, hex, hy0, hh1⟩
theorem innerPath_iff (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} {α₀ δ : Fin k} {X Y : Finset V} (hXcl : Closed ends s c X)
    (hα : ∃ z ∈ X, Misses ends s c z α₀) (hY : AgreeAt ends s c c' Y) (hXY : X ⊆ Y)
    (hplus : plus ends s c α₀ δ X ⊆ Y)
    (hEU : ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ),
      IsExit ends s c α₀ δ X x₁ g₁ m₁ → IsExit ends s c α₀ δ X x₂ g₂ m₂ → x₁ m₁ = x₂ m₂)
    (v : V) : InnerPath ends s c' α₀ δ X v ↔ InnerPath ends s c α₀ δ X v := by
  constructor
  · rintro ⟨x, g, m, hQ, h0, hm, hint, l, hl0, hlm, rfl⟩
    by_cases hall : ∀ l, 1 ≤ l → l ≤ m → c (g l) = c' (g l)
    · exact ⟨x, g, m, hQ.of_eq fun l h1 h2 => (hall l h1 h2).symm, h0, hm, hint, l, hl0, hlm, rfl⟩
    exfalso
    push Not at hall
    obtain ⟨l', hl'1, hl'm, hl'd⟩ := hall
    obtain ⟨y₁, h₁, r₁, hE₁, hy₁, -⟩ :=
      exit_of_new_path hc hloop hXcl hα hY hXY hplus hQ (by omega) h0 hint ⟨l', hl'1, hl'm, hl'd⟩
    have hQr := hQ.reverse
    obtain ⟨y₂, h₂, r₂, hE₂, hy₂, -⟩ :=
      exit_of_new_path hc hloop hXcl hα hY hXY hplus hQr (by omega) (by simpa using hm)
        (fun l h1 h2 => hint (m - l) (by omega) (by omega))
        ⟨m + 1 - l', by omega, by omega, by rwa [show m + 1 - (m + 1 - l') = l' by omega]⟩
    have hend := hEU _ _ _ _ _ _ hE₁ hE₂
    obtain ⟨-, hall⟩ := hE₁.eq_of_eq_end hc hE₂ hend
    have h00 := (hall 0 (Nat.zero_le _)).1
    rw [hy₁, hy₂] at h00
    simp only [Nat.sub_zero] at h00
    have := hQ.inj 0 (Nat.zero_le _) m le_rfl h00
    omega
  · rintro ⟨x, g, m, hR, h0, hm, hint, l, hl0, hlm, rfl⟩
    refine ⟨x, g, m, hR.of_agreeAt hY fun l hl => hplus (mem_plus_of_path hR h0 hm hint l hl),
      h0, hm, hint, l, hl0, hlm, rfl⟩
def Adm (ends : ι → V × V) (s : Finset ι) (e : ι) (c : ι → Fin k) (α₀ : Fin k) (j : ℕ) :
    Prop :=
  j = 0 ∨ (MissEnd ends s c e α₀ ∧ 7 ≤ (clo ends s c (endsSet ends e)).card)
def ExitUniq (ends : ι → V × V) (s : Finset ι) (e : ι) (k : ℕ) (i : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (α₀ : Fin k) (δ : ℕ → Fin k), ProperOn ends s c → Adm ends s e c α₀ i →
    ∀ α β : Fin k, (∃ z ∈ stage ends s c e α₀ δ i, Misses ends s c z α) →
    ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ),
      IsExit ends s c α β (stage ends s c e α₀ δ i) x₁ g₁ m₁ →
      IsExit ends s c α β (stage ends s c e α₀ δ i) x₂ g₂ m₂ → x₁ m₁ = x₂ m₂
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable [ElemCloHyp ends s k e]
theorem Adm.of_pos {j : ℕ} (hα : MissEnd ends s c e α₀)
    (h7 : 7 ≤ (clo ends s c (endsSet ends e)).card) : Adm ends s e c α₀ j :=
  Or.inr ⟨hα, h7⟩
theorem stage_eq_of_agree (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hα : MissEnd ends s c e α₀) (h7 : 7 ≤ (clo ends s c (endsSet ends e)).card)
    {J : ℕ} (hEU : ∀ i < J, ExitUniq ends s e k i)
    (hY : AgreeAt ends s c c' (stage ends s c e α₀ δ J)) :
    ∀ i ≤ J, stage ends s c' e α₀ δ i = stage ends s c e α₀ δ i := by
  intro i
  induction i with
  | zero =>
    intro _
    exact clo_congr (stage_closed 0) (subset_clo _) (hY.mono (stage_mono (Nat.zero_le J)))
  | succ i ih =>
    intro hi
    have hXY : stage ends s c e α₀ δ (i + 1) ⊆ stage ends s c e α₀ δ J := stage_mono hi
    have hplus_eq : plus ends s c' α₀ (δ i) (stage ends s c e α₀ δ i) =
        plus ends s c α₀ (δ i) (stage ends s c e α₀ δ i) := by
      ext v
      rw [mem_plus, mem_plus]
      apply or_congr Iff.rfl
      exact innerPath_iff hc hloop (stage_closed i) (hα.exists_mem i) hY
        ((stage_subset_succ i).trans hXY) ((plus_subset_stage_succ i).trans hXY)
        (fun x₁ x₂ g₁ g₂ m₁ m₂ h₁ h₂ => hEU i (by omega) c α₀ δ hc (Adm.of_pos hα h7) α₀ (δ i)
          (hα.exists_mem i) x₁ x₂ g₁ g₂ m₁ m₂ h₁ h₂) v
    rw [stage_succ, stage_succ, ih (by omega), hplus_eq]
    exact clo_congr (stage_closed (i + 1)) (plus_subset_stage_succ i) (hY.mono hXY)
theorem plus_subset_of_agreeIn {c' : ι → Fin k} {X Z : Finset V} {α δ' : Fin k}
    (hAg : AgreeIn ends s c c' Z) (hZ : plus ends s c α δ' X ⊆ Z) :
    plus ends s c α δ' X ⊆ plus ends s c' α δ' X := by
  intro v hv
  rcases mem_plus.mp hv with hv | ⟨x, g, m, hR, h0, hm, hint, l, hl0, hlm, rfl⟩
  · exact subset_plus _ _ _ hv
  · exact mem_plus.mpr (Or.inr ⟨x, g, m, hR.of_agreeIn hAg fun l hl =>
      hZ (mem_plus_of_path hR h0 hm hint l hl), h0, hm, hint, l, hl0, hlm, rfl⟩)
end M_GoldbergSeymour_StageInv

section M_GoldbergSeymour_StageExit
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {c : ι → Fin k} {α₀ : Fin k} {δ : ℕ → Fin k}
variable [ElemCloHyp ends s k e]
noncomputable def Wset (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α₀ : Fin k)
    (δ : ℕ → Fin k) : ℕ → Finset V
  | 0 => endsSet ends e
  | j + 1 => plus ends s c α₀ (δ j) (stage ends s c e α₀ δ j)
theorem stage_eq_clo_Wset (j : ℕ) :
    stage ends s c e α₀ δ j = clo ends s c (Wset ends s c e α₀ δ j) := by
  cases j <;> rfl
theorem stage_pred_subset_Wset {j : ℕ} (hj : 1 ≤ j) :
    stage ends s c e α₀ δ (j - 1) ⊆ Wset ends s c e α₀ δ j := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  exact subset_plus _ _ _
theorem layer_Wset_subset_stage (j m : ℕ) :
    layer ends s c (Wset ends s c e α₀ δ j) m ⊆ stage ends s c e α₀ δ j := by
  rw [stage_eq_clo_Wset]; exact layer_subset_clo _ m
theorem exists_pos {j : ℕ} {v : V} (hv : v ∈ stage ends s c e α₀ δ j) :
    ∃ jv ≤ j, ∃ rv, v ∈ layer ends s c (Wset ends s c e α₀ δ jv) rv ∧
      (1 ≤ jv → v ∉ stage ends s c e α₀ δ (jv - 1)) ∧
      ∀ r' < rv, v ∉ layer ends s c (Wset ends s c e α₀ δ jv) r' := by
  have hex : ∃ j', v ∈ stage ends s c e α₀ δ j' := ⟨j, hv⟩
  let jv := Nat.find hex
  have hjv : v ∈ stage ends s c e α₀ δ jv := Nat.find_spec hex
  have hex' : ∃ r, v ∈ layer ends s c (Wset ends s c e α₀ δ jv) r := by
    rw [stage_eq_clo_Wset] at hjv; exact ⟨_, hjv⟩
  refine ⟨jv, Nat.find_min' hex hv, Nat.find hex', Nat.find_spec hex', fun h1 hmem => ?_,
    fun r' hr' => Nat.find_min hex' hr'⟩
  exact Nat.find_min hex (show jv - 1 < jv by omega) hmem
def NoBad (ends : ι → V × V) (s : Finset ι) (e : ι) (k : ℕ) (n : ℕ) : Prop :=
  ∀ (c : ι → Fin k) (α₀ : Fin k) (δ : ℕ → Fin k), ProperOn ends s c → ∀ j, 1 ≤ j → j ≤ n →
    MissEnd ends s c e α₀ → 7 ≤ (clo ends s c (endsSet ends e)).card →
    Elementary ends s c (stage ends s c e α₀ δ j)
theorem NoBad.mono {n m : ℕ} (h : NoBad ends s e k n) (hmn : m ≤ n) : NoBad ends s e k m :=
  fun c α₀ δ hc j h1 hj => h c α₀ δ hc j h1 (hj.trans hmn)
theorem elementary_stage [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hc : ProperOn ends s c) {j : ℕ} (hadm : Adm ends s e c α₀ j)
    (hj : j ≤ n) : Elementary ends s c (stage ends s c e α₀ δ j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · exact ElemCloHyp.elem c hc
  · rcases hadm with h | ⟨hα, h7⟩
    · omega
    · exact hNB c α₀ δ hc j hj1 hj hα h7
theorem AgreeAt.trans {c₁ c₂ : ι → Fin k} {W W' : Finset V} (h₁ : AgreeAt ends s c c₁ W)
    (h₂ : AgreeAt ends s c₁ c₂ W') (Z : Finset V) (hZ : Z ⊆ W) (hZ' : Z ⊆ W') :
    AgreeAt ends s c c₂ Z :=
  fun i hi v hv hI => (h₁ i hi v (hZ hv) hI).trans (h₂ i hi v (hZ' hv) hI)
theorem IsExit.swap_out {X : Finset V} (hcl : Closed ends s c X) {α β μ : Fin k} {z w : V}
    (hz : z ∈ X) (hzα : Misses ends s c z α) (hw : w ∈ X) (hwμ : Misses ends s c w μ)
    (hαβ : α ≠ β) (hμβ : μ ≠ β) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hE : IsExit ends s c α β X x g m) :
    IsExit ends s (kempeSwap ends c α μ {u | u ∉ X}) μ β X x g m := by
  have hC₁ : KempeClosed ends s c α μ {u | u ∉ X} := hcl.kempeClosed_compl hz hw hzα hwμ
  have hfirst := hE.first_colour hcl ⟨z, hz, hzα⟩
  refine ⟨hE.one_le, ⟨hE.path.inj, hE.path.mem, fun l h1 h2 => ?_, hE.path.joins⟩, hE.start,
    hE.out, ?_⟩
  · by_cases hl1 : l = 1
    · subst hl1
      right
      rw [kempeSwap_eq_of_ne (by rw [hfirst]; exact hαβ.symm) (by rw [hfirst]; exact hμβ.symm),
        hfirst]
    · have hJ := hE.path.joins l h1 h2
      have hout : (ends (g l)).1 ∈ {u | u ∉ X} := by
        rcases hJ with ⟨e1, _⟩ | ⟨e1, _⟩
        · rw [e1]; exact hE.out l h1 h2
        · rw [e1]; exact hE.out (l - 1) (by omega) (by omega)
      rcases hE.path.col l h1 h2 with h | h
      · left
        rw [show kempeSwap ends c α μ {u | u ∉ X} (g l) = _ from kempeSwap_mem_or (Or.inl h),
          if_pos hout, h, Equiv.swap_apply_left]
      · right
        rw [kempeSwap_eq_of_ne (by rw [h]; exact hαβ.symm) (by rw [h]; exact hμβ.symm), h]
  · have hxm : x m ∈ {u | u ∉ X} := hE.out m hE.one_le le_rfl
    unfold MissAB
    rw [misses_kempeSwap_of_mem_iff hC₁ hxm, misses_kempeSwap_of_mem_iff hC₁ hxm,
      Equiv.swap_apply_right]
    by_cases hαμ : α = μ
    · subst hαμ
      rw [Equiv.swap_self, Equiv.refl_apply]
      exact hE.last
    · rw [Equiv.swap_apply_of_ne_of_ne hαβ.symm hμβ.symm]
      exact hE.last
def ExitInner (ends : ι → V × V) (s : Finset ι) (e : ι) (k : ℕ) (n N : ℕ) : Prop :=
  ∀ j ≤ n, ∀ (c : ι → Fin k) (α₀ : Fin k) (δ : ℕ → Fin k), ProperOn ends s c →
    Adm ends s e c α₀ j → ∀ α β : Fin k, ∀ z ∈ stage ends s c e α₀ δ j, Misses ends s c z α →
    ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ),
      IsExit ends s c α β (stage ends s c e α₀ δ j) x₁ g₁ m₁ →
      IsExit ends s c α β (stage ends s c e α₀ δ j) x₂ g₂ m₂ → x₁ m₁ ≠ x₂ m₂ → m₁ + m₂ ≤ N →
      False
variable [Fintype ι]
theorem exit_stage_core (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < n, ExitUniq ends s e k i) {N : ℕ}
    (IH : ∀ N' < N, ExitInner ends s e k n N') {j : ℕ} (hjn : j ≤ n) (hc : ProperOn ends s c)
    (hadm : Adm ends s e c α₀ j) {α β : Fin k} {z : V} (hz : z ∈ stage ends s c e α₀ δ j)
    (hzα : Misses ends s c z α) {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ}
    (hE₁ : IsExit ends s c α β (stage ends s c e α₀ δ j) x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β (stage ends s c e α₀ δ j) x₂ g₂ m₂) (hne : x₁ m₁ ≠ x₂ m₂)
    (hN : m₁ + m₂ ≤ N) {jx rx : ℕ} (hjx : jx ≤ j)
    (hxL : x₁ 0 ∈ layer ends s c (Wset ends s c e α₀ δ jx) rx)
    (hxmin : ∀ r' < rx, x₁ 0 ∉ layer ends s c (Wset ends s c e α₀ δ jx) r')
    (hxj : 1 ≤ jx → x₁ 0 ∉ stage ends s c e α₀ δ (jx - 1))
    (hyL : x₂ 0 ∈ layer ends s c (Wset ends s c e α₀ δ jx) rx) : False := by
  set X := stage ends s c e α₀ δ j with hXdef
  have hcl : Closed ends s c X := stage_closed j
  have hα : ∃ v ∈ X, Misses ends s c v α := ⟨z, hz, hzα⟩
  have hb₁ := hE₁.first_colour hcl hα
  have hb₂ := hE₂.first_colour hcl hα
  have hβX : ∀ v ∈ X, ¬ Misses ends s c v β := by
    intro v hv hm
    have hJ := hE₁.path.joins 1 le_rfl hE₁.one_le
    have hb : IsBoundary ends X (g₁ 1) := by
      have h1 : x₁ 1 ∉ X := hE₁.out 1 le_rfl hE₁.one_le
      unfold IsBoundary
      rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · right; rw [e1, e2]; exact ⟨h1, hE₁.start⟩
      · left; rw [e1, e2]; exact ⟨hE₁.start, h1⟩
    exact hcl _ (hE₁.path.mem 1 le_rfl hE₁.one_le) hb v hv (by rw [hb₁]; exact hm)
  have hαβ : α ≠ β := fun h => hβX z hz (h ▸ hzα)
  have hxX : x₁ 0 ∈ X := hE₁.start
  have hyX : x₂ 0 ∈ X := hE₂.start
  have hxy : x₁ 0 ≠ x₂ 0 := fun h => hne (hE₁.eq_end_of_eq_start hc hcl hα hE₂ h)
  obtain ⟨μ, hμ⟩ := exists_misses hdeg s c (x₁ 0)
  have hμβ : μ ≠ β := fun h => hβX _ hxX (h ▸ hμ)

  have hC₁ : KempeClosed ends s c α μ {w | w ∉ X} := hcl.kempeClosed_compl hz hxX hzα hμ
  set σ₁ := kempeSwap ends c α μ {w | w ∉ X} with hσ₁def
  have hσ₁ : ProperOn ends s σ₁ := hc.kempeSwap hC₁
  have ag₁ : AgreeAt ends s c σ₁ X := by
    intro i hi v hv hI
    by_cases h1 : (ends i).1 ∈ X
    · exact (kempeSwap_of_first_notMem (by simpa using h1)).symm
    · have hb : IsBoundary ends X i := by
        unfold IsBoundary
        rcases hI with h | h
        · exact absurd (h ▸ hv) h1
        · right; exact ⟨h1, h ▸ hv⟩
      exact (kempeSwap_eq_of_ne (fun h => hcl i hi hb z hz (by rw [h]; exact hzα))
        (fun h => hcl i hi hb _ hxX (by rw [h]; exact hμ))).symm
  have hE₁' := hE₁.swap_out hcl hz hzα hxX hμ hαβ hμβ
  have hE₂' := hE₂.swap_out hcl hz hzα hxX hμ hαβ hμβ
  have hxμ₁ : Misses ends s σ₁ (x₁ 0) μ := (ag₁.misses_iff hxX μ).mp hμ

  have hC₂ : KempeClosed ends s σ₁ μ β (pathSet x₁ m₁) :=
    hE₁'.path.kempeClosed hσ₁ hE₁'.one_le (Or.inl hxμ₁) hE₁'.last
  set σ₂ := kempeSwap ends σ₁ μ β (pathSet x₁ m₁) with hσ₂def
  have hσ₂ : ProperOn ends s σ₂ := hσ₁.kempeSwap hC₂
  have pathX : ∀ v ∈ X, v ∈ pathSet x₁ m₁ → v = x₁ 0 := by
    intro v hv hvP
    obtain ⟨l, hl, rfl⟩ := mem_pathSet.mp hvP
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rfl
    · exact absurd hv (hE₁.out l hl0 hl)
  have hx0P : x₁ 0 ∈ pathSet x₁ m₁ := mem_pathSet.mpr ⟨0, Nat.zero_le _, rfl⟩
  have ag₁₂ : AgreeAt ends s σ₁ σ₂ (X.erase (x₁ 0)) := by
    intro i hi v hv hI
    obtain ⟨hvx, hvX⟩ := mem_erase.mp hv
    by_cases hcol : σ₁ i = μ ∨ σ₁ i = β
    · by_cases h1 : (ends i).1 ∈ pathSet x₁ m₁
      · exfalso
        have h2 := (hC₂ i hi hcol).mp h1
        have hvP : v ∈ pathSet x₁ m₁ := by
          rcases hI with h | h
          · exact h ▸ h1
          · exact h ▸ h2
        exact hvx (pathX v hvX hvP)
      · exact (kempeSwap_of_first_notMem h1).symm
    · push Not at hcol
      exact (kempeSwap_eq_of_ne hcol.1 hcol.2).symm
  have agE : ∀ Z : Finset V, Z ⊆ X → x₁ 0 ∉ Z → AgreeAt ends s c σ₂ Z := fun Z hZ hxZ =>
    ag₁.trans ag₁₂ Z hZ (fun v hv => mem_erase.mpr ⟨fun h => hxZ (h ▸ hv), hZ hv⟩)
  have agIn : AgreeIn ends s c σ₂ X := by
    intro i hi h1 h2
    rw [ag₁ i hi _ h1 (Or.inl rfl)]
    by_cases hcol : σ₁ i = μ ∨ σ₁ i = β
    · by_cases hP1 : (ends i).1 ∈ pathSet x₁ m₁
      · exfalso
        have hP2 := (hC₂ i hi hcol).mp hP1
        exact hloop i ((pathX _ h1 hP1).trans (pathX _ h2 hP2).symm)
      · exact (kempeSwap_of_first_notMem hP1).symm
    · push Not at hcol
      exact (kempeSwap_eq_of_ne hcol.1 hcol.2).symm

  have hyP : ∀ l ≤ m₂, x₂ l ∉ pathSet x₁ m₁ := by
    intro l hl hP
    have h0P := (hE₂'.path.mem_iff_of_closed hC₂ l hl).mp hP
    exact hxy (pathX _ hyX h0P).symm

  have hPx : IsChainPath ends s σ₂ μ β x₁ g₁ m₁ := hE₁'.path.kempeSwap_same _
  have hPy : IsChainPath ends s σ₂ μ β x₂ g₂ m₂ := hE₂'.path.kempeSwap_same _
  have hxβ : Misses ends s σ₂ (x₁ 0) β := by
    rw [misses_kempeSwap_of_mem_iff hC₂ hx0P, Equiv.swap_apply_right]; exact hxμ₁
  have hxend : MissAB ends s σ₂ μ β (x₁ m₁) := hE₁'.last.kempeSwap hC₂
  have hyend : MissAB ends s σ₂ μ β (x₂ m₂) := hE₂'.last.kempeSwap hC₂
  have hJy := hE₂.path.joins 1 le_rfl hE₂.one_le
  simp only [Nat.sub_self] at hJy
  have hy1col : σ₂ (g₂ 1) = β := by
    have hfirst : (ends (g₂ 1)).1 ∉ pathSet x₁ m₁ := by
      rcases hJy with ⟨e1, _⟩ | ⟨e1, _⟩
      · rw [e1]; exact hyP 1 hE₂.one_le
      · rw [e1]; exact hyP 0 (Nat.zero_le _)
    rw [hσ₂def, kempeSwap_of_first_notMem hfirst, ← ag₁ _ (hE₂.path.mem 1 le_rfl hE₂.one_le) _ hyX
      hJy.incident_right, hb₂]

  set T0 := stage ends s σ₂ e α₀ δ jx with hT0def
  have hT0cl : Closed ends s σ₂ T0 := stage_closed jx
  have hstX : ∀ i ≤ jx, stage ends s c e α₀ δ i ⊆ X := fun i hi => stage_mono (hi.trans hjx)

  have hadm₂ : Adm ends s e σ₂ α₀ jx := by
    rcases Nat.eq_zero_or_pos jx with h0 | hjx1
    · exact Or.inl h0
    rcases hadm with h | ⟨hαe, h7⟩
    · omega
    have hx0 : x₁ 0 ∉ stage ends s c e α₀ δ 0 := fun h =>
      hxj hjx1 (stage_mono (Nat.zero_le _) h)
    have hag0 := agE _ (hstX 0 (Nat.zero_le _)) hx0
    have hends := endsSet_subset_stage (ends := ends) (s := s) (c := c) (e := e) (α₀ := α₀)
      (δ := δ) 0
    unfold endsSet at hends
    refine Or.inr ⟨?_, ?_⟩
    · rcases hαe with h | h
      · exact Or.inl ((hag0.misses_iff (hends (by simp)) _).mp h)
      · exact Or.inr ((hag0.misses_iff (hends (by simp)) _).mp h)
    · rw [clo_congr (stage_closed 0) (subset_clo _) hag0]; exact h7
  have hel₂ : Elementary ends s σ₂ T0 :=
    elementary_stage hloop hdeg hno he hNB hσ₂ hadm₂ (hjx.trans hjn)

  have hWW : Wset ends s c e α₀ δ jx ⊆ Wset ends s σ₂ e α₀ δ jx := by
    rcases Nat.eq_zero_or_pos jx with h0 | hjx1
    · rw [h0]; exact Subset.rfl
    obtain ⟨J, hJ⟩ : ∃ J, jx = J + 1 := ⟨jx - 1, by omega⟩
    rcases hadm with h | ⟨hαe, h7⟩
    · omega
    have hxJ : x₁ 0 ∉ stage ends s c e α₀ δ J := by
      have := hxj hjx1; rwa [hJ, Nat.add_sub_cancel] at this
    have hagJ := agE _ (hstX J (by omega)) hxJ
    have heq := stage_eq_of_agree (δ := δ) hc hloop hαe h7
      (fun i hi => hEU i (by omega)) hagJ J le_rfl
    rw [hJ]
    show plus ends s c α₀ (δ J) (stage ends s c e α₀ δ J) ⊆
      plus ends s σ₂ α₀ (δ J) (stage ends s σ₂ e α₀ δ J)
    rw [heq]
    exact plus_subset_of_agreeIn agIn ((plus_subset_stage_succ J).trans (hstX (J + 1) (by omega)))
  have htrans := layer_transfer (c := c) (c' := σ₂) hWW (r := rx) (fun m hm =>
    agE _ ((layer_Wset_subset_stage jx m).trans (hstX jx le_rfl)) (hxmin m hm))
  have hxT0 : x₁ 0 ∈ T0 := by
    rw [hT0def, stage_eq_clo_Wset]; exact layer_subset_clo _ _ (htrans rx le_rfl hxL)
  have hyT0 : x₂ 0 ∈ T0 := by
    rw [hT0def, stage_eq_clo_Wset]; exact layer_subset_clo _ _ (htrans rx le_rfl hyL)
  have hy1T0 : x₂ 1 ∈ T0 := by
    by_contra hout
    have hb : IsBoundary ends T0 (g₂ 1) := by
      unfold IsBoundary
      rcases hJy with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · right; rw [e1, e2]; exact ⟨hout, hyT0⟩
      · left; rw [e1, e2]; exact ⟨hyT0, hout⟩
    exact hT0cl _ (hE₂.path.mem 1 le_rfl hE₂.one_le) hb _ hxT0 (by rw [hy1col]; exact hxβ)

  have hx_xm : x₁ 0 ≠ x₁ m₁ := fun h => by
    have := hE₁.path.inj 0 (Nat.zero_le _) m₁ le_rfl h; have := hE₁.one_le; omega
  have hx_ym : x₁ 0 ≠ x₂ m₂ := fun h => hE₂.out m₂ hE₂.one_le le_rfl (h ▸ hxX)
  by_cases hin : x₁ m₁ ∈ T0 ∨ x₂ m₂ ∈ T0
  ·
    have key : ∀ w, w ∈ T0 → w ≠ x₁ 0 → MissAB ends s σ₂ μ β w →
        (x₁ m₁ ∈ T0 ∧ x₂ m₂ ∈ T0) := by
      intro w hw hwx hwm
      rcases hwm with hwμ | hwβ
      · have hK : KempeClosed ends s σ₂ μ β {u | u ∈ T0} := hT0cl.kempeClosed hw hxT0 hwμ hxβ
        exact ⟨(hPx.mem_iff_of_closed hK m₁ le_rfl).mpr hxT0,
          (hPy.mem_iff_of_closed hK m₂ le_rfl).mpr hyT0⟩
      · exact absurd hwβ (fun h => hel₂ _ hxT0 _ hw hwx.symm _ hxβ h)
    have hboth : x₁ m₁ ∈ T0 ∧ x₂ m₂ ∈ T0 := by
      rcases hin with h | h
      · exact key _ h hx_xm.symm hxend
      · exact key _ h hx_ym.symm hyend
    exact not_three_missAB hel₂ hxT0 hboth.1 hboth.2 hx_xm hx_ym hne (Or.inr hxβ) hxend hyend
  ·
    push Not at hin
    obtain ⟨l₁, hl₁, -, -, hF₁⟩ := exists_exit_suffix hPx hxT0 hin.1 hxend
    obtain ⟨l₂, hl₂, -, hlast₂, hF₂⟩ := exists_exit_suffix hPy hyT0 hin.2 hyend
    have hl₂1 : 1 ≤ l₂ := by
      by_contra h0
      exact hlast₂ 1 (by omega) hE₂.one_le hy1T0
    have sw : ∀ {x : ℕ → V} {g : ℕ → ι} {m : ℕ}, IsExit ends s σ₂ μ β T0 x g m →
        IsExit ends s σ₂ β μ T0 x g m := fun hF =>
      ⟨hF.one_le, hF.path.symm, hF.start, hF.out, hF.last.symm⟩
    have e₁ : x₁ (l₁ + (m₁ - l₁)) = x₁ m₁ := by rw [show l₁ + (m₁ - l₁) = m₁ by omega]
    have e₂ : x₂ (l₂ + (m₂ - l₂)) = x₂ m₂ := by rw [show l₂ + (m₂ - l₂) = m₂ by omega]
    exact IH (m₁ - l₁ + (m₂ - l₂)) (by omega) jx (hjx.trans hjn) σ₂ α₀ δ hσ₂ hadm₂ β μ (x₁ 0)
      hxT0 hxβ _ _ _ _ _ _ (sw hF₁) (sw hF₂) (by rw [e₁, e₂]; exact hne) le_rfl
theorem exitInner_step (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < n, ExitUniq ends s e k i) {N : ℕ}
    (IH : ∀ N' < N, ExitInner ends s e k n N') : ExitInner ends s e k n N := by
  intro j hjn c α₀ δ hc hadm α β z hz hzα x₁ x₂ g₁ g₂ m₁ m₂ hE₁ hE₂ hne hN
  obtain ⟨j₁, hj₁, r₁, hL₁, hS₁, hM₁⟩ := exists_pos hE₁.start
  obtain ⟨j₂, hj₂, r₂, hL₂, hS₂, hM₂⟩ := exists_pos hE₂.start
  have up : ∀ {ja jb ra rb : ℕ} {v : V}, v ∈ layer ends s c (Wset ends s c e α₀ δ jb) rb →
      (jb < ja ∨ (jb = ja ∧ rb ≤ ra)) → v ∈ layer ends s c (Wset ends s c e α₀ δ ja) ra := by
    intro ja jb ra rb v hv hlt
    rcases hlt with hlt | ⟨rfl, hle⟩
    · have h1 := layer_Wset_subset_stage jb rb hv
      exact subset_layer _ _ (stage_pred_subset_Wset (by omega) (stage_mono (by omega) h1))
    · exact layer_mono _ hle hv
  by_cases h : j₂ < j₁ ∨ (j₂ = j₁ ∧ r₂ ≤ r₁)
  · exact exit_stage_core hloop hdeg hno he hNB hEU IH hjn hc hadm hz hzα hE₁ hE₂ hne hN hj₁ hL₁
      hM₁ hS₁ (up hL₂ h)
  · have h' : j₁ < j₂ ∨ (j₁ = j₂ ∧ r₁ ≤ r₂) := by omega
    exact exit_stage_core hloop hdeg hno he hNB hEU IH hjn hc hadm hz hzα hE₂ hE₁ (Ne.symm hne)
      (by omega) hj₂ hL₂ hM₂ hS₂ (up hL₁ h')
theorem exitUniq_of_noBad (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) :
    ∀ n, NoBad ends s e k n → ExitUniq ends s e k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro hNB
    have hEU : ∀ i < n, ExitUniq ends s e k i := fun i hi => ihn i hi (hNB.mono hi.le)
    have inner : ∀ N, ExitInner ends s e k n N := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N ih => exact exitInner_step hloop hdeg hno he hNB hEU ih
    intro c α₀ δ hc hadm α β hz x₁ x₂ g₁ g₂ m₁ m₂ hE₁ hE₂
    obtain ⟨z, hz, hzα⟩ := hz
    by_contra hne
    exact inner (m₁ + m₂) n le_rfl c α₀ δ hc hadm α β z hz hzα x₁ x₂ g₁ g₂ m₁ m₂ hE₁ hE₂ hne
      le_rfl
end M_GoldbergSeymour_StageExit

section M_GoldbergSeymour_StageCollapse
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable [ElemCloHyp ends s k e]
theorem stage_congr_delta {δ' : ℕ → Fin k} :
    ∀ j, (∀ i < j, δ i = δ' i) → stage ends s c e α₀ δ j = stage ends s c e α₀ δ' j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    rw [stage_succ, stage_succ, ih (fun i hi => h i (by omega)), h j (by omega)]
variable {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
end M_GoldbergSeymour_StageCollapse

section M_GoldbergSeymour_GSMain
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {ends : ι → V × V}
  {s : Finset ι} {k : ℕ} {e : ι} {c : ι → Fin k} {α₀ : Fin k}
variable [ElemCloHyp ends s k e]
omit [Fintype ι] in
theorem IsBoundary.exists_inner {X : Finset V} {i : ι} (h : IsBoundary ends X i) :
    ∃ a ∈ X, Incident ends i a := by
  rcases h with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact ⟨_, h1, Or.inl rfl⟩
  · exact ⟨_, h2, Or.inr rfl⟩
theorem stage_grows (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hno : NoExt ends s e k) (he : e ∉ s) (hNB : ∀ n, NoBad ends s e k n) (hc : ProperOn ends s c) (hα : MissEnd ends s c e α₀)
    (h7 : 7 ≤ (clo ends s c (endsSet ends e)).card) (δ : ℕ → Fin k) (n : ℕ)
    (hsc : ¬ StronglyClosed ends s c (stage ends s c e α₀ δ n)) :
    ∃ β, ∃ v, v ∉ stage ends s c e α₀ δ n ∧ v ∈ plus ends s c α₀ β (stage ends s c e α₀ δ n) := by
  set X := stage ends s c e α₀ δ n with hX
  have hcl : Closed ends s c X := stage_closed n
  have hEU : ExitUniq ends s e k n := exitUniq_of_noBad hloop hdeg hno he n (hNB n)
  obtain ⟨z, hz, hzα⟩ := hα.exists_mem (α₀ := α₀) (δ := δ) n
  have hαX : ∀ i ∈ s, IsBoundary ends X i → c i ≠ α₀ := fun i hi hb h =>
    hcl i hi hb z hz (h ▸ hzα)

  obtain ⟨β, hβ⟩ : ∃ β, 1 < (s.filter fun i => IsBoundary ends X i ∧ c i = β).card := by
    by_contra h
    push Not at h
    exact hsc ⟨hcl, h⟩
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hβ
  simp only [mem_filter] at hi₁ hi₂
  obtain ⟨hi₁s, hb₁, hc₁⟩ := hi₁
  obtain ⟨hi₂s, hb₂, hc₂⟩ := hi₂
  have hαβ : α₀ ≠ β := fun h => hαX i₁ hi₁s hb₁ (hc₁.trans h.symm)

  have step : ∀ i, i ∈ s → IsBoundary ends X i → c i = β →
      (∃ v, v ∉ X ∧ v ∈ plus ends s c α₀ β X) ∨
      ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), IsExit ends s c α₀ β X x g m ∧ g 1 = i := by
    intro i his hb hci
    obtain ⟨a, ha, hia⟩ := hb.exists_inner
    obtain ⟨x, g, m, hP, hm1, hx0, hg1, hret | hE⟩ :=
      exit_or_return hc hloop hαβ hαX ha his hb hia hci
    · left
      obtain ⟨hxm, hint⟩ := hret
      have hm2 : 2 ≤ m := by
        by_contra hlt
        obtain rfl : m = 1 := by omega
        have hJ := hP.joins 1 le_rfl le_rfl
        rw [hg1] at hJ
        simp only [Nat.sub_self] at hJ
        rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact h2 (e2 ▸ hx0 ▸ ha)
        · exact h2 (e2 ▸ hxm)
        · exact h1 (e1 ▸ hxm)
        · exact h1 (e1 ▸ hx0 ▸ ha)
      refine ⟨x 1, hint 1 (by omega) (by omega), mem_plus.mpr (Or.inr ?_)⟩
      exact ⟨x, g, m, hP, hx0 ▸ ha, hxm, hint, 1, by omega, by omega, rfl⟩
    · exact Or.inr ⟨x, g, m, hE, hg1⟩
  rcases step i₁ hi₁s hb₁ hc₁ with h | ⟨x₁, g₁, m₁, hE₁, hg₁⟩
  · obtain ⟨v, hv1, hv2⟩ := h
    exact ⟨β, v, hv1, hv2⟩
  rcases step i₂ hi₂s hb₂ hc₂ with h | ⟨x₂, g₂, m₂, hE₂, hg₂⟩
  · obtain ⟨v, hv1, hv2⟩ := h
    exact ⟨β, v, hv1, hv2⟩
  exfalso
  have hend := hEU c α₀ δ hc (Adm.of_pos hα h7) α₀ β ⟨z, hz, hzα⟩ x₁ x₂ g₁ g₂ m₁ m₂ hE₁ hE₂
  obtain ⟨-, hall⟩ := hE₁.eq_of_eq_end hc hE₂ hend
  exact hne (hg₁.symm.trans (((hall 1 hE₁.one_le).2 le_rfl).trans hg₂))
theorem exists_stronglyClosed_stage
    (hgrow : ∀ (δ : ℕ → Fin k) (n : ℕ), ¬ StronglyClosed ends s c (stage ends s c e α₀ δ n) →
      ∃ β, ∃ v, v ∉ stage ends s c e α₀ δ n ∧ v ∈ plus ends s c α₀ β (stage ends s c e α₀ δ n)) :
    ∃ (δ : ℕ → Fin k) (n : ℕ), StronglyClosed ends s c (stage ends s c e α₀ δ n) := by
  by_contra hno
  push Not at hno
  have big : ∀ N, ∃ δ : ℕ → Fin k, N ≤ (stage ends s c e α₀ δ N).card := by
    intro N
    induction N with
    | zero => exact ⟨fun _ => α₀, Nat.zero_le _⟩
    | succ N ih =>
      obtain ⟨δ, hδ⟩ := ih
      obtain ⟨β, v, hv1, hv2⟩ := hgrow δ N (hno δ N)
      refine ⟨Function.update δ N β, ?_⟩
      have hst : stage ends s c e α₀ (Function.update δ N β) N = stage ends s c e α₀ δ N :=
        stage_congr_delta N (fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) β δ)
      have hsub : insert v (stage ends s c e α₀ δ N) ⊆
          stage ends s c e α₀ (Function.update δ N β) (N + 1) := by
        rw [stage_succ, hst, Function.update_self]
        refine (insert_subset hv2 ?_).trans (subset_clo _)
        intro u hu
        exact mem_plus.mpr (Or.inl hu)
      have := card_le_card hsub
      rw [card_insert_of_notMem hv1] at this
      omega
  obtain ⟨δ, hδ⟩ := big (Fintype.card V + 1)
  have := card_le_univ (stage ends s c e α₀ δ (Fintype.card V + 1))
  omega
end M_GoldbergSeymour_GSMain

end GoldbergSeymour

section Bridge
open Classical Set Equiv GoldbergSeymour ShannonColouring
open scoped Finset

abbrev mkEnds {V ι : Type} (u w : ι → V) : ι → V × V := fun i => (u i, w i)

lemma deg_of_lt {V ι : Type} [Fintype V] [Fintype ι] (u w : ι → V) {k : ℕ}
    (hdeg : ∀ x : V, #(Finset.univ.filter fun i : ι => u i = x ∨ w i = x) < k) :
    ∀ v : V, degree (mkEnds u w) v + 1 ≤ k := by
  intro v; have h := hdeg v
  have heq : degree (mkEnds u w) v = #(Finset.univ.filter fun i : ι => u i = v ∨ w i = v) := by
    unfold degree; congr 1
  omega

lemma noExt_of_not {V ι : Type} (u w : ι → V) (s : Finset ι) (k : ℕ) (e : ι) (he : e ∉ s)
    (hno : ¬ ∃ c : ι → Fin k,
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, (u i = x ∨ w i = x) → (u j = x ∨ w j = x) → c i ≠ c j) ∧
      ∀ i ∈ s, ∀ x, (u i = x ∨ w i = x) → (u e = x ∨ w e = x) → c i ≠ c e) :
    NoExt (mkEnds u w) s e k := by
  rintro ⟨c, hc⟩; apply hno
  refine ⟨c, fun i hi j hj hij x hix hjx => ?_, fun i hi x hix hex => ?_⟩
  · exact hc i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij ⟨x, hix, hjx⟩
  · exact hc i (Finset.mem_insert_of_mem hi) e (Finset.mem_insert_self e s)
      (fun h => he (h ▸ hi)) ⟨x, hix, hex⟩

lemma proper_iff {V ι : Type} (u w : ι → V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) :
    ProperOn (mkEnds u w) s c ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, (u i = x ∨ w i = x) → (u j = x ∨ w j = x) → c i ≠ c j :=
  ⟨fun hc i hi j hj hij x hix hjx => hc i hi j hj hij ⟨x, hix, hjx⟩,
   fun hc i hi j hj hij ⟨x, hix, hjx⟩ => hc i hi j hj hij x hix hjx⟩

lemma boundary_iff {V ι : Type} (u w : ι → V) (X : Finset V) (i : ι) :
    IsBoundary (mkEnds u w) X i ↔ (u i ∈ X ↔ w i ∉ X) := by unfold IsBoundary mkEnds; tauto

lemma closed_iff {V ι : Type} (u w : ι → V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) (X : Finset V) :
    Closed (mkEnds u w) s c X ↔
      ∀ i ∈ s, (u i ∈ (X : Set V) ↔ w i ∉ (X : Set V)) → ∀ z ∈ (X : Set V),
        ¬ (∀ j ∈ s, u j = z ∨ w j = z → c j ≠ c i) := by
  unfold Closed; simp only [boundary_iff, Finset.mem_coe, Misses, Incident, mkEnds]

lemma elem_iff {V ι : Type} (u w : ι → V) (s : Finset ι) {k : ℕ} (c : ι → Fin k) (X : Finset V) :
    Elementary (mkEnds u w) s c X ↔
      ∀ x ∈ (X : Set V), ∀ y ∈ (X : Set V), x ≠ y → ∀ a : Fin k,
        ¬ ((∀ i ∈ s, u i = x ∨ w i = x → c i ≠ a) ∧ (∀ i ∈ s, u i = y ∨ w i = y → c i ≠ a)) := by
  unfold Elementary; simp only [Finset.mem_coe, Misses, Incident, mkEnds, not_and]

lemma clo_set_eq {V ι : Type} [DecidableEq V] [Fintype V] (u w : ι → V) (s : Finset ι) {k : ℕ}
    (c : ι → Fin k) (U : Set V) :
    (clo (mkEnds u w) s c U.toFinset : Set V) =
      {x | ∀ W : Set V, U ⊆ W →
        (∀ i ∈ s, (u i ∈ W ↔ w i ∉ W) → ∀ z ∈ W, ¬ (∀ j ∈ s, u j = z ∨ w j = z → c j ≠ c i)) →
        x ∈ W} := by
  ext x; simp only [Finset.mem_coe, mem_setOf_eq]
  constructor
  · intro hx W hUW hWcl
    have hcl : Closed (mkEnds u w) s c W.toFinset := by rw [closed_iff]; simpa using hWcl
    have hsub : U.toFinset ⊆ W.toFinset := fun z hz => Set.mem_toFinset.mpr (hUW (Set.mem_toFinset.mp hz))
    exact Set.mem_toFinset.mp (clo_subset_of_closed hcl hsub hx)
  · intro hx
    have hcl := (closed_iff u w s c (clo (mkEnds u w) s c U.toFinset)).mp (clo_closed U.toFinset)
    have hsub : U ⊆ (clo (mkEnds u w) s c U.toFinset : Set V) := fun z hz =>
      Finset.mem_coe.mpr (subset_clo U.toFinset (Set.mem_toFinset.mpr hz))
    exact Finset.mem_coe.mp (hx _ hsub hcl)

lemma clo_finset_eq {V ι : Type} [DecidableEq V] [Fintype V] (u w : ι → V) (s : Finset ι) {k : ℕ}
    (c : ι → Fin k) (U : Finset V) :
    (clo (mkEnds u w) s c U : Set V) =
      {x | ∀ W : Set V, (U : Set V) ⊆ W →
        (∀ i ∈ s, (u i ∈ W ↔ w i ∉ W) → ∀ z ∈ W, ¬ (∀ j ∈ s, u j = z ∨ w j = z → c j ≠ c i)) →
        x ∈ W} := by
  have h := clo_set_eq u w s c (U : Set V); simpa using h

lemma card_clo_eq {V ι : Type} [DecidableEq V] [Fintype V] (u w : ι → V) (s : Finset ι) {k : ℕ}
    (e : ι) (c : ι → Fin k) :
    (clo (mkEnds u w) s c (endsSet (mkEnds u w) e)).card =
      {x | ∀ W : Set V, ({u e, w e} : Set V) ⊆ W →
        (∀ i ∈ s, (u i ∈ W ↔ w i ∉ W) → ∀ z ∈ W, ¬ (∀ j ∈ s, u j = z ∨ w j = z → c j ≠ c i)) →
        x ∈ W}.ncard := by
  have hc := clo_finset_eq u w s c (endsSet (mkEnds u w) e)
  have heq : (endsSet (mkEnds u w) e : Set V) = {u e, w e} := by ext x; simp [endsSet]
  rw [heq] at hc; rw [← hc, Set.ncard_coe_finset]

lemma cp_iff {V ι : Type} [DecidableEq V] (u w : ι → V) (s : Finset ι) {k : ℕ} (e : ι)
    (c : ι → Fin k) (a b : Fin k) (p : ℕ → V) (m : ℕ) :
    (∃ g : ℕ → ι, IsChainPath (mkEnds u w) s c a b p g m) ↔
      (InjOn p (Iic m) ∧ ∀ l < m, ∃ i ∈ s, (u i = p l ∧ w i = p (l + 1) ∨ u i = p (l + 1) ∧ w i = p l) ∧ (c i = a ∨ c i = b)) := by
  constructor
  · rintro ⟨g, hP⟩
    refine ⟨fun l1 hl1 l2 hl2 heq => hP.inj l1 hl1 l2 hl2 heq, fun l hl => ?_⟩
    refine ⟨g (l + 1), hP.mem (l + 1) (by omega) (by omega), ?_, hP.col (l + 1) (by omega) (by omega)⟩
    have hJ := hP.joins (l + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hJ; unfold Joins mkEnds at hJ; tauto
  · rintro ⟨hinj, hstep⟩
    let g : ℕ → ι := fun l => if h : 1 ≤ l ∧ l ≤ m then Classical.choose (hstep (l - 1) (by omega)) else e
    refine ⟨g, ⟨fun l1 hl1 l2 hl2 heq => hinj hl1 hl2 heq, fun l h1 h2 => ?_, fun l h1 h2 => ?_, fun l h1 h2 => ?_⟩⟩
    · have h12 : 1 ≤ l ∧ l ≤ m := ⟨h1, h2⟩
      simp only [g, dif_pos h12]; exact (Classical.choose_spec (hstep (l - 1) (by omega))).1
    · have h12 : 1 ≤ l ∧ l ≤ m := ⟨h1, h2⟩
      simp only [g, dif_pos h12]; exact (Classical.choose_spec (hstep (l - 1) (by omega))).2.2
    · have h12 : 1 ≤ l ∧ l ≤ m := ⟨h1, h2⟩
      simp only [g, dif_pos h12]
      have hJ := (Classical.choose_spec (hstep (l - 1) (by omega))).2.1
      have hl : l - 1 + 1 = l := Nat.sub_add_cancel h1
      unfold Joins mkEnds; simpa [hl] using hJ.symm

lemma plus_set_eq {V ι : Type} [DecidableEq V] [Fintype V] (u w : ι → V) (s : Finset ι) {k : ℕ}
    (e : ι) (c : ι → Fin k) (a b : Fin k) (X : Finset V) :
    (plus (mkEnds u w) s c a b X : Set V) =
      (X : Set V) ∪ {x | ∃ p m,
        ((InjOn p (Iic m) ∧ ∀ l < m, ∃ i ∈ s, (u i = p l ∧ w i = p (l + 1) ∨ u i = p (l + 1) ∧ w i = p l) ∧ (c i = a ∨ c i = b)) ∧
         p 0 ∈ (X : Set V) ∧ p m ∈ (X : Set V) ∧ ∀ l ∈ Ioo 0 m, p l ∉ (X : Set V)) ∧
        ∃ l ∈ Ioo 0 m, p l = x} := by
  ext x; simp only [Finset.mem_coe, mem_plus, Set.mem_union, mem_setOf_eq, Set.mem_Ioo]
  constructor
  · rintro (hx | ⟨p, g, m, hP, h0, hm, hint, l, h1, h2, rfl⟩)
    · exact Or.inl hx
    · refine Or.inr ⟨p, m, ⟨(cp_iff u w s e c a b p m).mp ⟨g, hP⟩, h0, hm, fun l' ⟨hl1, hl2⟩ => hint l' hl1 hl2⟩, l, ⟨h1, h2⟩, rfl⟩
  · rintro (hx | ⟨p, m, ⟨hcp, h0, hm, hint⟩, l, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl hx
    · obtain ⟨g, hP⟩ := (cp_iff u w s e c a b p m).mpr hcp
      exact Or.inr ⟨p, g, m, hP, h0, hm, fun l' hl1 hl2 => hint l' ⟨hl1, hl2⟩, l, h1, h2, rfl⟩

lemma stage_set_eq {V ι : Type} [DecidableEq V] [Fintype V] (u w : ι → V) (s : Finset ι) {k : ℕ}
    (e : ι) (c : ι → Fin k) (a : Fin k) (δ : ℕ → Fin k) (n : ℕ) :
    (stage (mkEnds u w) s c e a δ n : Set V) =
      Nat.rec
        {x | ∀ W : Set V, ({u e, w e} : Set V) ⊆ W →
          (∀ i ∈ s, (u i ∈ W ↔ w i ∉ W) → ∀ z ∈ W, ¬ (∀ j ∈ s, u j = z ∨ w j = z → c j ≠ c i)) → x ∈ W}
        (fun j X =>
          {x | ∀ W : Set V,
            (X ∪ {x | ∃ p m,
              ((InjOn p (Iic m) ∧ ∀ l < m, ∃ i ∈ s, (u i = p l ∧ w i = p (l + 1) ∨ u i = p (l + 1) ∧ w i = p l) ∧ (c i = a ∨ c i = δ j)) ∧
               p 0 ∈ X ∧ p m ∈ X ∧ ∀ l ∈ Ioo 0 m, p l ∉ X) ∧
              ∃ l ∈ Ioo 0 m, p l = x}) ⊆ W →
            (∀ i ∈ s, (u i ∈ W ↔ w i ∉ W) → ∀ z ∈ W, ¬ (∀ j ∈ s, u j = z ∨ w j = z → c j ≠ c i)) → x ∈ W})
        n := by
  induction n with
  | zero =>
    rw [stage_zero, clo_finset_eq]
    have heq : (endsSet (mkEnds u w) e : Set V) = {u e, w e} := by ext x; simp [endsSet]
    rw [heq]; rfl
  | succ j ih =>
    rw [stage_succ, clo_finset_eq, plus_set_eq u w s e, ih]

lemma adm_iff {V ι : Type} [DecidableEq V] [Fintype V] (u w : ι → V) (s : Finset ι) {k : ℕ}
    (e : ι) (c : ι → Fin k) (a : Fin k) (m : ℕ) :
    Adm (mkEnds u w) s e c a m ↔
      (m = 0 ∨ ((∀ i ∈ s, u i = u e ∨ w i = u e → c i ≠ a) ∨ (∀ i ∈ s, u i = w e ∨ w i = w e → c i ≠ a)) ∧
        7 ≤ {x | ∀ W : Set V, ({u e, w e} : Set V) ⊆ W →
          (∀ i ∈ s, (u i ∈ W ↔ w i ∉ W) → ∀ z ∈ W, ¬ (∀ j ∈ s, u j = z ∨ w j = z → c j ≠ c i)) → x ∈ W}.ncard) := by
  unfold Adm MissEnd; rw [card_clo_eq u w s e c]; rfl

lemma noBad_iff {V ι : Type} [DecidableEq V] [Fintype V] (u w : ι → V) (s : Finset ι) {k : ℕ}
    (e : ι) (n : ℕ)
    (h0 : ∀ c : ι → Fin k, ProperOn (mkEnds u w) s c → Elementary (mkEnds u w) s c (clo (mkEnds u w) s c (endsSet (mkEnds u w) e))) :
    NoBad (mkEnds u w) s e k n ↔
      (∀ (c : ι → Fin k) (a : Fin k) (δ : ℕ → Fin k), ProperOn (mkEnds u w) s c →
        Adm (mkEnds u w) s e c a n → ∀ i ≤ n, Elementary (mkEnds u w) s c (stage (mkEnds u w) s c e a δ i)) := by
  constructor
  · intro hNB c a δ hc hadm i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [stage_zero]; exact h0 c hc
    · rcases hadm with rfl | ⟨hα, h7⟩
      · omega
      · exact hNB c a δ hc i hi1 hi hα h7
  · intro h c a δ hc j hj1 hj hα h7
    exact h c a δ hc (Or.inr ⟨hα, h7⟩) j hj

private theorem sol_main : OMA.R_opg_seymours_r_graph_conjecture_R4_H2_R1.H2 := by
  intro V ι _ _ u w s k e
  dsimp only
  intro hloop hdeg hno he hnb0 hnb c hc h7
  have hdeg' := deg_of_lt u w hdeg
  have hno' := noExt_of_not u w s k e he hno
  have hc' := (proper_iff u w s c).mpr hc
  have h0 : ∀ c' : ι → Fin k, ProperOn (mkEnds u w) s c' →
      Elementary (mkEnds u w) s c' (clo (mkEnds u w) s c' (endsSet (mkEnds u w) e)) := by
    intro c' hc''
    by_cases hk : 0 < k
    · have := hnb0 c' ⟨0, hk⟩ (fun _ => ⟨0, hk⟩) ((proper_iff u w s c').mp hc'') (Or.inl rfl) 0 le_rfl
      rw [← stage_set_eq u w s e c' ⟨0, hk⟩ (fun _ => ⟨0, hk⟩) 0, stage_zero] at this
      exact (elem_iff u w s c' _).mpr this
    · intro x _ y _ _ a; have := a.isLt; omega
  letI : ElemCloHyp (mkEnds u w) s k e := ⟨h0⟩
  have hNB : ∀ n, NoBad (mkEnds u w) s e k n := by
    intro n
    rw [noBad_iff u w s e n h0]
    intro c' a δ hc'' hadm i hi
    have h1 := hnb n c' a δ ((proper_iff u w s c').mp hc'') ((adm_iff u w s e c' a n).mp hadm) i hi
    rw [elem_iff, stage_set_eq u w s e c' a δ i]
    exact h1
  have h7' : 7 ≤ (clo (mkEnds u w) s c (endsSet (mkEnds u w) e)).card := by
    rw [card_clo_eq u w s e c]; exact h7
  obtain ⟨α₀, hα₀⟩ := exists_misses hdeg' s c (u e)
  have hα : MissEnd (mkEnds u w) s c e α₀ := Or.inl hα₀
  obtain ⟨δ, n, hsc⟩ := exists_stronglyClosed_stage (α₀ := α₀)
    (stage_grows hloop hdeg' hno' he hNB hc' hα h7')
  have hel := elementary_stage hloop hdeg' hno' he (hNB n) hc' (Adm.of_pos hα h7') le_rfl (δ := δ)
  have hends := endsSet_subset_stage (ends := mkEnds u w) (s := s) (c := c) (e := e) (α₀ := α₀) (δ := δ) n
  refine ⟨stage (mkEnds u w) s c e α₀ δ n, hends (by simp [endsSet, mkEnds]), hends (by simp [endsSet, mkEnds]),
    (elem_iff u w s c _).mp hel, ?_, ?_⟩
  · have hcl := (closed_iff u w s c _).mp hsc.1
    simpa only [Finset.mem_coe] using hcl
  · intro b
    have hb := hsc.2 b
    have heq : (s.filter fun i => (u i ∈ stage (mkEnds u w) s c e α₀ δ n ↔ w i ∉ stage (mkEnds u w) s c e α₀ δ n) ∧ c i = b) =
        s.filter fun i => IsBoundary (mkEnds u w) (stage (mkEnds u w) s c e α₀ δ n) i ∧ c i = b := by
      ext i; simp only [Finset.mem_filter, boundary_iff]
    rw [heq]; exact hb

end Bridge
end GSLeaf2

theorem OMA.solution : OMA.R_opg_seymours_r_graph_conjecture_R4_H2_R1.H2 := GSLeaf2.sol_main
