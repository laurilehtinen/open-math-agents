import OMAReductions.R_opg_seymours_r_graph_conjecture_R4_H2_R1_H1_R1_H1_R1
import Mathlib

-- Proof of opg-seymours-r-graph-conjecture.R4.H2.R1.H1.R1.H1.R1.H2
-- Adapted from jtraverso/goldberg-seymour (commit 004254441df5) and
-- jtraverso/shannon-edge-colouring (commit d590cfeb50d8)
-- Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
-- Released under Apache 2.0 license (Apache-2.0).
-- Authors: Juan Pablo Traverso Gianini (original proof); @laurilehtinen (OMA adaptation)

namespace GSLeaf4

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
theorem kempeGraph_adj_ends (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {s : Finset ι}
    {c : ι → Fin k} {α γ : Fin k} {i : ι} (hi : i ∈ s) (hc : c i = α ∨ c i = γ) :
    (kempeGraph ends s c α γ).Adj (ends i).1 (ends i).2 :=
  ⟨hloop i, i, hi, hc, Or.inl ⟨rfl, rfl⟩⟩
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
theorem kempeClosed_reachable (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {s : Finset ι}
    {c : ι → Fin k} {α γ : Fin k} (z : V) :
    KempeClosed ends s c α γ {x | (kempeGraph ends s c α γ).Reachable z x} := by
  intro i hi hc
  have hadj := kempeGraph_adj_ends hloop hi hc
  exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.reachable.symm⟩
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
theorem card_incident_lt (ends : ι → V × V) {s : Finset ι} {e : ι} (he : e ∉ s) {x : V}
    (hex : Incident ends e x) :
    (s.filter fun i => Incident ends i x).card + 1 ≤ degree ends x := by
  have hsub : insert e (s.filter fun i => Incident ends i x) ⊆
      Finset.univ.filter fun i => (ends i).1 = x ∨ (ends i).2 = x := by
    intro i hi
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · simpa [Incident] using hex
    · rw [Finset.mem_filter] at hi; simp only [Incident] at hi
      simp [hi.2]
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (fun h => he (Finset.mem_filter.mp h).1)] at this
  exact this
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
theorem card_misses_ge_of_incident {k Δ : ℕ} {ends : ι → V × V} (hΔ : ∀ v, degree ends v ≤ Δ)
    {s : Finset ι} {e : ι} (he : e ∉ s) (c : ι → Fin k) {x : V} (hex : Incident ends e x) :
    k + 1 ≤ (Finset.univ.filter (Misses ends s c x)).card + Δ := by
  have h1 := card_misses_add ends s c x
  have h2 := card_incident_lt ends he hex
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
variable {ends : ι → V × V} {k : ℕ}
end M_GoldbergSeymour_Density

section M_GoldbergSeymour_KempeExtra
open ShannonColouring Finset Classical
variable {V ι : Type*} {ends : ι → V × V} {k : ℕ}
def chain (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α β : Fin k) (z : V) : Set V :=
  {x | (kempeGraph ends s c α β).Reachable z x}
theorem mem_chain_self (s : Finset ι) (c : ι → Fin k) (α β : Fin k) (z : V) :
    z ∈ chain ends s c α β z :=
  SimpleGraph.Reachable.refl z
theorem chain_closed (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (s : Finset ι) (c : ι → Fin k)
    (α β : Fin k) (z : V) : KempeClosed ends s c α β (chain ends s c α β z) :=
  kempeClosed_reachable hloop z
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
theorem misses_kempeSwap_of_notMem_iff {s : Finset ι} {c : ι → Fin k} {α β : Fin k} {C : Set V}
    (hC : KempeClosed ends s c α β C) {x : V} (hx : x ∉ C) (δ : Fin k) :
    Misses ends s (kempeSwap ends c α β C) x δ ↔ Misses ends s c x δ := by
  rw [misses_kempeSwap_iff hC, if_neg hx]
theorem misses_kempeSwap_of_mem_iff {s : Finset ι} {c : ι → Fin k} {α β : Fin k} {C : Set V}
    (hC : KempeClosed ends s c α β C) {x : V} (hx : x ∈ C) (δ : Fin k) :
    Misses ends s (kempeSwap ends c α β C) x δ ↔ Misses ends s c x (Equiv.swap α β δ) := by
  rw [misses_kempeSwap_iff hC, if_pos hx]
theorem misses_kempeSwap_of_ne_iff {s : Finset ι} {c : ι → Fin k} {α β : Fin k} {C : Set V}
    (hC : KempeClosed ends s c α β C) (x : V) {δ : Fin k} (h1 : δ ≠ α) (h2 : δ ≠ β) :
    Misses ends s (kempeSwap ends c α β C) x δ ↔ Misses ends s c x δ := by
  rw [misses_kempeSwap_iff hC]
  split_ifs
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rfl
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

section M_GoldbergSeymour_TashOrder
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ} {e : ι}
  {c : ι → Fin k}
theorem exists_misses_ne [Fintype ι] (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s)
    (c : ι → Fin k) {x : V} (hx : Incident ends e x) (a : Fin k) :
    ∃ γ, Misses ends s c x γ ∧ γ ≠ a := by
  have h := card_misses_ge_of_incident (Δ := k - 1) (fun v => by have := hdeg v; omega) he c hx
  have hk : 1 ≤ k := by have := hdeg x; omega
  have h2 : 1 < (univ.filter (Misses ends s c x)).card := by omega
  obtain ⟨γ₁, hγ₁, γ₂, hγ₂, hne⟩ := one_lt_card.mp h2
  by_cases h1 : γ₁ = a
  · exact ⟨γ₂, (mem_filter.mp hγ₂).2, fun h => hne (h1.trans h.symm)⟩
  · exact ⟨γ₁, (mem_filter.mp hγ₁).2, h1⟩
variable [Fintype V] [Fintype ι]
end M_GoldbergSeymour_TashOrder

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
theorem AgreeAt.symm {c' : ι → Fin k} {W : Finset V} (h : AgreeAt ends s c c' W) :
    AgreeAt ends s c' c W :=
  fun i hi v hv hI => (h i hi v hv hI).symm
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
theorem AgreeAt.closed_iff {c' : ι → Fin k} {W : Finset V} (h : AgreeAt ends s c c' W) :
    Closed ends s c W ↔ Closed ends s c' W := by
  constructor
  · intro hW i hi hb x hx hm
    have hci : c i = c' i := by
      unfold IsBoundary at hb
      rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h i hi _ h1 (Or.inl rfl)
      · exact h i hi _ h2 (Or.inr rfl)
    exact hW i hi hb x hx (by rw [hci]; exact (h.misses_iff hx _).mpr hm)
  · intro hW i hi hb x hx hm
    have hci : c i = c' i := by
      unfold IsBoundary at hb
      rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h i hi _ h1 (Or.inl rfl)
      · exact h i hi _ h2 (Or.inr rfl)
    exact hW i hi hb x hx (by rw [← hci]; exact (h.misses_iff hx _).mp hm)
theorem AgreeAt.elementary_iff {c' : ι → Fin k} {W : Finset V} (h : AgreeAt ends s c c' W) :
    Elementary ends s c W ↔ Elementary ends s c' W := by
  constructor
  · intro hel x hx y hy hxy β h1 h2
    exact hel x hx y hy hxy β ((h.misses_iff hx β).mpr h1) ((h.misses_iff hy β).mpr h2)
  · intro hel x hx y hy hxy β h1 h2
    exact hel x hx y hy hxy β ((h.misses_iff hx β).mp h1) ((h.misses_iff hy β).mp h2)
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

section M_GoldbergSeymour_ChainUniq
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
theorem IsChainPath.eq_of_start_miss (hc : ProperOn ends s c) {π α : Fin k} {p p' : ℕ → V}
    {q q' : ℕ → ι} {M M' : ℕ} (hP : IsChainPath ends s c π α p q M)
    (hP' : IsChainPath ends s c π α p' q' M') (h0 : p 0 = p' 0)
    (hz : Misses ends s c (p 0) π) (hM : 1 ≤ M) (hM' : 1 ≤ M')
    (hend : MissAB ends s c π α (p M)) (hend' : MissAB ends s c π α (p' M')) :
    M = M' ∧ ∀ l ≤ M, p l = p' l := by
  have first : ∀ {x : ℕ → V} {g : ℕ → ι} {m : ℕ}, IsChainPath ends s c π α x g m → 1 ≤ m →
      x 0 = p 0 → c (g 1) = α := by
    intro x g m hX hm hx0
    have hJ := hX.joins 1 le_rfl hm
    simp only [Nat.sub_self] at hJ
    rcases hX.col 1 le_rfl hm with h | h
    · exact absurd h (hz _ (hX.mem 1 le_rfl hm) (hx0 ▸ hJ.incident_right))
    · exact h
  have agree : ∀ n, n ≤ M → n ≤ M' → p n = p' n ∧ (1 ≤ n → q n = q' n) := by
    intro n
    induction n with
    | zero => intro _ _; exact ⟨h0, fun h => absurd h (by omega)⟩
    | succ n ih =>
      intro hn hn'
      obtain ⟨hx, hg⟩ := ih (by omega) (by omega)
      have hJ := hP.joins (n + 1) (by omega) hn
      have hJ' := hP'.joins (n + 1) (by omega) hn'
      rw [Nat.add_sub_cancel] at hJ hJ'
      have hmem := hP.mem (n + 1) (by omega) hn
      have hmem' := hP'.mem (n + 1) (by omega) hn'
      have hcol : c (q (n + 1)) = c (q' (n + 1)) := by
        by_cases hn0 : n = 0
        · subst hn0
          rw [first hP hM rfl, first hP' hM' h0.symm]
        · have hgn := hg (by omega)
          have hA := hP.col_ne_succ hc (l := n) (by omega) hn
          have hB := hP'.col_ne_succ hc (l := n) (by omega) hn'
          rw [← hgn] at hB
          by_contra hab
          exact three_in_two (hP.col (n + 1) (by omega) hn)
            (hP'.col (n + 1) (by omega) hn') (hP.col n (by omega) (by omega)) hab
            (Ne.symm hA) (Ne.symm hB)
      have hgeq : q (n + 1) = q' (n + 1) := by
        by_contra hne
        exact hc _ hmem _ hmem' hne ⟨p n, hJ.incident_right, by rw [hx]; exact hJ'.incident_right⟩
          hcol
      refine ⟨?_, fun _ => hgeq⟩
      rw [hgeq] at hJ
      exact hJ.symm.eq_right (b' := p' (n + 1)) (by rw [hx]; exact hJ'.symm)
  have hMM : M = M' := by
    rcases lt_trichotomy M M' with hlt | heq | hgt
    · have := (agree M le_rfl hlt.le).1
      exact absurd (this ▸ hend) (hP'.not_missAB hc hM hlt)
    · exact heq
    · have := (agree M' hgt.le le_rfl).1
      exact absurd (this.symm ▸ hend') (hP.not_missAB hc hM' hgt)
  exact ⟨hMM, fun l hl => (agree l hl (hMM ▸ hl)).1⟩
end M_GoldbergSeymour_ChainUniq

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

section M_GoldbergSeymour_StageA3
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
theorem layer_congr {c' : ι → Fin k} {U : Finset V} {r : ℕ}
    (h : AgreeAt ends s c c' (layer ends s c U r)) :
    ∀ m ≤ r + 1, layer ends s c' U m = layer ends s c U m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [layer_succ, layer_succ, ih (by omega)]
    exact (h.grow_eq (layer_mono U (by omega))).symm
theorem agreeAt_kempeSwap_of_disjoint {α β : Fin k} {C : Set V}
    (hC : KempeClosed ends s c α β C) {W : Finset V} (hW : ∀ v ∈ W, v ∉ C) :
    AgreeAt ends s c (kempeSwap ends c α β C) W := by
  intro i hi v hv hI
  by_cases hc : c i = α ∨ c i = β
  · rw [kempeSwap_mem_or hc, if_neg]
    intro h1
    exact hW v hv ((hC.mem_of_incident hi hc hI).mpr h1)
  · rw [kempeSwap_of_not hc]
theorem exit_of_new_path_in (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {α₀ δ : Fin k} {X Z : Finset V}
    (hXcl : Closed ends s c X) (hα : ∃ z ∈ X, Misses ends s c z α₀)
    (hX : AgreeAt ends s c c' X) (hZ : AgreeIn ends s c c' Z)
    (hplus : plus ends s c α₀ δ X ⊆ Z) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hQ : IsChainPath ends s c' α₀ δ x g m) (hm : 2 ≤ m) (h0 : x 0 ∈ X) (hmX : x m ∈ X)
    (hint : ∀ l, 0 < l → l < m → x l ∉ X) (hdiff : ∃ l, 1 ≤ l ∧ l ≤ m ∧ c (g l) ≠ c' (g l)) :
    ∃ (y : ℕ → V) (h : ℕ → ι) (r : ℕ), IsExit ends s c α₀ δ X y h r ∧ y 0 = x 0 ∧ h 1 = g 1 := by
  obtain ⟨z, hz, hzα⟩ := hα
  have hg1 := hQ.mem 1 le_rfl (by omega)
  have hJ1 := hQ.joins 1 le_rfl (by omega)
  simp only [Nat.sub_self] at hJ1
  have hc1 : c (g 1) = c' (g 1) := hX _ hg1 _ h0 hJ1.incident_right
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
    have hRZ : ∀ l ≤ r, y l ∈ Z := fun l hl =>
      hplus (mem_plus_of_path hR (hy0 ▸ h0) hrX hrint l hl)
    have hRc' : IsChainPath ends s c' α₀ δ y h r := hR.of_agreeIn hZ hRZ
    have hag := hQ.agree_of_first hc' hRc' hy0.symm (fun _ _ => hh1.symm)
    have hmr : m = r := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := (hag m le_rfl hlt.le).1
        exact hrint m (by omega) hlt (this ▸ hmX)
      · have := (hag r hlt.le le_rfl).1
        exact hint r (by omega) hlt (this ▸ hrX)
    subst hmr
    obtain ⟨l, hl1, hlm, hld⟩ := hdiff
    have hgl : g l = h l := (hag l hlm hlm).2 hl1
    rw [hgl] at hld
    have hJ := hR.joins l hl1 hlm
    apply hld
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact hZ _ (hR.mem l hl1 hlm) (e1 ▸ hRZ l hlm) (e2 ▸ hRZ (l - 1) (by omega))
    · exact hZ _ (hR.mem l hl1 hlm) (e1 ▸ hRZ (l - 1) (by omega)) (e2 ▸ hRZ l hlm)
  · exact ⟨y, h, r, hex, hy0, hh1⟩
theorem innerPath_iff_in (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {α₀ δ : Fin k} {X Z : Finset V}
    (hXcl : Closed ends s c X) (hα : ∃ z ∈ X, Misses ends s c z α₀)
    (hX : AgreeAt ends s c c' X) (hZ : AgreeIn ends s c c' Z)
    (hplus : plus ends s c α₀ δ X ⊆ Z)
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
      exit_of_new_path_in hc hloop hc' hXcl hα hX hZ hplus hQ (by omega) h0 hm hint
        ⟨l', hl'1, hl'm, hl'd⟩
    have hQr := hQ.reverse
    obtain ⟨y₂, h₂, r₂, hE₂, hy₂, -⟩ :=
      exit_of_new_path_in hc hloop hc' hXcl hα hX hZ hplus hQr (by omega) (by simpa using hm)
        (by simpa using h0) (fun l h1 h2 => hint (m - l) (by omega) (by omega))
        ⟨m + 1 - l', by omega, by omega, by rwa [show m + 1 - (m + 1 - l') = l' by omega]⟩
    have hend := hEU _ _ _ _ _ _ hE₁ hE₂
    obtain ⟨-, hall⟩ := hE₁.eq_of_eq_end hc hE₂ hend
    have h00 := (hall 0 (Nat.zero_le _)).1
    rw [hy₁, hy₂] at h00
    simp only [Nat.sub_zero] at h00
    have := hQ.inj 0 (Nat.zero_le _) m le_rfl h00
    omega
  · rintro ⟨x, g, m, hR, h0, hm, hint, l, hl0, hlm, rfl⟩
    exact ⟨x, g, m, hR.of_agreeIn hZ fun l hl => hplus (mem_plus_of_path hR h0 hm hint l hl),
      h0, hm, hint, l, hl0, hlm, rfl⟩
theorem plus_eq_of_agreeIn (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {α₀ δ : Fin k} {X Z : Finset V}
    (hXcl : Closed ends s c X) (hα : ∃ z ∈ X, Misses ends s c z α₀)
    (hX : AgreeAt ends s c c' X) (hZ : AgreeIn ends s c c' Z)
    (hplus : plus ends s c α₀ δ X ⊆ Z)
    (hEU : ∀ (x₁ x₂ : ℕ → V) (g₁ g₂ : ℕ → ι) (m₁ m₂ : ℕ),
      IsExit ends s c α₀ δ X x₁ g₁ m₁ → IsExit ends s c α₀ δ X x₂ g₂ m₂ → x₁ m₁ = x₂ m₂) :
    plus ends s c' α₀ δ X = plus ends s c α₀ δ X := by
  ext v
  rw [mem_plus, mem_plus]
  exact or_congr Iff.rfl (innerPath_iff_in hc hloop hc' hXcl hα hX hZ hplus hEU v)
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable [ElemCloHyp ends s k e]
theorem wset_eq_of_agree (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') (hα : MissEnd ends s c e α₀)
    (h7 : 7 ≤ (clo ends s c (endsSet ends e)).card) {j : ℕ} (hEU : ∀ i < j, ExitUniq ends s e k i)
    {Y : Finset V} (hYsub : stage ends s c e α₀ δ (j - 1) ⊆ Y) (hY : AgreeAt ends s c c' Y)
    (hZ : AgreeIn ends s c c' (stage ends s c e α₀ δ j)) :
    Wset ends s c' e α₀ δ j = Wset ends s c e α₀ δ j := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [Nat.add_sub_cancel] at hYsub
    have hst : stage ends s c' e α₀ δ j = stage ends s c e α₀ δ j :=
      stage_eq_of_agree hc hloop hα h7 (fun i hi => hEU i (by omega)) (hY.mono hYsub) j le_rfl
    show plus ends s c' α₀ (δ j) (stage ends s c' e α₀ δ j) =
      plus ends s c α₀ (δ j) (stage ends s c e α₀ δ j)
    rw [hst]
    exact plus_eq_of_agreeIn hc hloop hc' (stage_closed j) (hα.exists_mem j) (hY.mono hYsub) hZ
      (plus_subset_stage_succ j)
      (fun x₁ x₂ g₁ g₂ m₁ m₂ h₁ h₂ => hEU j (by omega) c α₀ δ hc (Adm.of_pos hα h7) α₀ (δ j)
        (hα.exists_mem j) x₁ x₂ g₁ g₂ m₁ m₂ h₁ h₂)
theorem layer_wset_eq_of_agree (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') (hα : MissEnd ends s c e α₀)
    (h7 : 7 ≤ (clo ends s c (endsSet ends e)).card) {j : ℕ} (hEU : ∀ i < j, ExitUniq ends s e k i)
    {Y : Finset V} (hYsub : stage ends s c e α₀ δ (j - 1) ⊆ Y) (hY : AgreeAt ends s c c' Y)
    (hZ : AgreeIn ends s c c' (stage ends s c e α₀ δ j)) {r : ℕ}
    (hr : AgreeAt ends s c c' (layer ends s c (Wset ends s c e α₀ δ j) r)) :
    ∀ m ≤ r + 1, layer ends s c' (Wset ends s c' e α₀ δ j) m =
      layer ends s c (Wset ends s c e α₀ δ j) m := by
  rw [wset_eq_of_agree hc hloop hc' hα h7 hEU hYsub hY hZ]
  exact layer_congr hr
def Reaches (ends : ι → V × V) (s : Finset ι) (F : Finset ι) (a u : V) : Prop :=
  ∀ X : Finset V, a ∈ X → u ∉ X → ∃ i ∈ F, i ∈ s ∧ IsBoundary ends X i
def Allowed (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (S : Finset V) (α b : Fin k) :
    Prop :=
  b = α ∨ ∃ w ∈ S, Misses ends s c w b
theorem Allowed.misses_alpha {T S : Finset V} (hel : Elementary ends s c T) (hST : S ⊆ T)
    {α b : Fin k} (hb : Allowed ends s c S α b) {u : V} (hu : u ∈ T) (huS : u ∉ S)
    (hub : Misses ends s c u b) : Misses ends s c u α := by
  rcases hb with rfl | ⟨w, hw, hwb⟩
  · exact hub
  · exact absurd (hel u hu w (hST hw) (fun h => huS (h ▸ hw)) b hub hwb) id
theorem Allowed.eq_of_boundary {T S : Finset V} (hcl : Closed ends s c T) (hST : S ⊆ T)
    {α : Fin k} {i : ι} (hi : i ∈ s) (hb : IsBoundary ends T i)
    (ha : Allowed ends s c S α (c i)) : c i = α := by
  rcases ha with h | ⟨w, hw, hwb⟩
  · exact h
  · exact absurd (hcl i hi hb w (hST hw) hwb) id
theorem ends_allowed_false {T S : Finset V} (hel : Elementary ends s c T) (hST : S ⊆ T)
    {α a b : Fin k} {u v : V} (huT : u ∈ T) (hvT : v ∈ T) (huS : u ∉ S) (hvS : v ∉ S)
    (huv : u ≠ v) (ha : Allowed ends s c S α a) (hb : Allowed ends s c S α b)
    (hua : Misses ends s c u a) (hvb : Misses ends s c v b) : False :=
  hel u huT v hvT huv α (ha.misses_alpha hel hST huT huS hua) (hb.misses_alpha hel hST hvT hvS hvb)
theorem two_alpha_boundary {T S : Finset V} (hcl : Closed ends s c T) (hel : Elementary ends s c T)
    (hST : S ⊆ T) {α a b : Fin k} {F₁ F₂ : Finset ι} {a₁ a₂ u v : V} (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S)
    (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hcol : ∀ i ∈ F₁ ∪ F₂, i ∈ s → Allowed ends s c S α (c i))
    (huS : u ∉ S) (hvS : v ∉ S) (huv : u ≠ v) (ha : Allowed ends s c S α a)
    (hb : Allowed ends s c S α b) (hua : Misses ends s c u a) (hvb : Misses ends s c v b) :
    u ∉ T ∧ v ∉ T ∧ (∀ w ∈ T, ¬ Misses ends s c w α) ∧
      (∃ i ∈ F₁, i ∈ s ∧ IsBoundary ends T i ∧ c i = α) ∧
      (∃ i ∈ F₂, i ∈ s ∧ IsBoundary ends T i ∧ c i = α) := by

  have hbd : ∀ i ∈ F₁ ∪ F₂, i ∈ s → IsBoundary ends T i → c i = α := fun i hiF hi hb =>
    Allowed.eq_of_boundary hcl hST hi hb (hcol i hiF hi)

  have hnob : (∃ w ∈ T, Misses ends s c w α) → ∀ i ∈ F₁ ∪ F₂, i ∈ s → ¬ IsBoundary ends T i := by
    rintro ⟨w, hw, hwα⟩ i hiF hi hb
    exact hcl i hi hb w hw (by rw [hbd i hiF hi hb]; exact hwα)
  have hin₁ : (∃ w ∈ T, Misses ends s c w α) → u ∈ T := by
    intro h
    by_contra huT
    obtain ⟨i, hiF, hi, hb⟩ := hR₁ T (hST ha₁) huT
    exact hnob h i (mem_union_left _ hiF) hi hb
  have hin₂ : (∃ w ∈ T, Misses ends s c w α) → v ∈ T := by
    intro h
    by_contra hvT
    obtain ⟨i, hiF, hi, hb⟩ := hR₂ T (hST ha₂) hvT
    exact hnob h i (mem_union_right _ hiF) hi hb
  have hnoα : ∀ w ∈ T, ¬ Misses ends s c w α := by
    intro w hw hwα
    have hu := hin₁ ⟨w, hw, hwα⟩
    have hv := hin₂ ⟨w, hw, hwα⟩
    exact ends_allowed_false hel hST hu hv huS hvS huv ha hb hua hvb
  have huT : u ∉ T := fun hu =>
    hnoα u hu (ha.misses_alpha hel hST hu huS hua)
  have hvT : v ∉ T := fun hv =>
    hnoα v hv (hb.misses_alpha hel hST hv hvS hvb)
  obtain ⟨i₁, hiF₁, hi₁, hb₁⟩ := hR₁ T (hST ha₁) huT
  obtain ⟨i₂, hiF₂, hi₂, hb₂⟩ := hR₂ T (hST ha₂) hvT
  exact ⟨huT, hvT, hnoα, ⟨i₁, hiF₁, hi₁, hb₁, hbd i₁ (mem_union_left _ hiF₁) hi₁ hb₁⟩,
    ⟨i₂, hiF₂, hi₂, hb₂, hbd i₂ (mem_union_right _ hiF₂) hi₂ hb₂⟩⟩
theorem exists_exit_after {T : Finset V} (hel : Elementary ends s c T) {π α : Fin k}
    {p : ℕ → V} {q : ℕ → ι} {M : ℕ} (hP : IsChainPath ends s c π α p q M) (hM : 1 ≤ M)
    (hz : p 0 ∈ T) (hzπ : Misses ends s c (p 0) π) (hend : MissAB ends s c π α (p M))
    (hnoα : ∀ w ∈ T, ¬ Misses ends s c w α) {lx l₁ l₂ : ℕ} (h₁ : lx < l₁) (h₁M : l₁ ≤ M)
    (h₂ : lx < l₂) (h₂M : l₂ ≤ M) (hb₁ : IsBoundary ends T (q l₁))
    (hb₂ : IsBoundary ends T (q l₂)) (hne : q l₁ ≠ q l₂) :
    ∃ l, lx < l ∧ l < M ∧ p l ∈ T ∧ (∀ n, l < n → n ≤ M → p n ∉ T) ∧
      IsExit ends s c π α T (fun n => p (l + n)) (fun n => q (l + n)) (M - l) := by
  have hMT : p M ∉ T := by
    intro hMT
    rcases hend with h | h
    · have hne' : p M ≠ p 0 := fun h' => by have := hP.inj M le_rfl 0 (Nat.zero_le _) h'; omega
      exact hel _ hMT _ hz hne' π h hzπ
    · exact hnoα _ hMT h
  obtain ⟨l, hlM, hlT, hlast, hex⟩ := exists_exit_suffix hP hz hMT hend
  refine ⟨l, ?_, hlM, hlT, hlast, hex⟩
  by_contra hle
  push Not at hle
  have hl₁₂ : l₁ ≠ l₂ := fun h => hne (by rw [h])

  have key : ∀ L, lx + 2 ≤ L → L ≤ M → IsBoundary ends T (q L) → False := by
    intro L hL hLM hb
    have hA := hlast L (by omega) hLM
    have hB := hlast (L - 1) (by omega) (by omega)
    unfold IsBoundary at hb
    rcases hP.joins L (by omega) hLM with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at hb <;> tauto
  rcases Nat.lt_or_gt_of_ne hl₁₂ with h | h
  · exact key l₂ (by omega) h₂M hb₂
  · exact key l₁ (by omega) h₁M hb₁
theorem IsChainPath.edge_inj {a b : Fin k} {p : ℕ → V} {q : ℕ → ι} {M : ℕ}
    (hP : IsChainPath ends s c a b p q M) {l n : ℕ} (hl1 : 1 ≤ l) (hlM : l ≤ M) (hn1 : 1 ≤ n)
    (hnM : n ≤ M) (h : q l = q n) : l = n := by
  have hJl := hP.joins l hl1 hlM
  have hJn := hP.joins n hn1 hnM
  rw [h] at hJl
  rcases hJl with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hJn with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · exact hP.inj l hlM n hnM (e1.symm.trans f1)
  · have := hP.inj l hlM (n - 1) (by omega) (e1.symm.trans f1)
    have := hP.inj (l - 1) (by omega) n hnM (e2.symm.trans f2)
    omega
  · have := hP.inj (l - 1) (by omega) n hnM (e1.symm.trans f1)
    have := hP.inj l hlM (n - 1) (by omega) (e2.symm.trans f2)
    omega
  · exact hP.inj l hlM n hnM (e2.symm.trans f2)
theorem IsChainPath.single_crossing {T : Finset V} {a b : Fin k} {p : ℕ → V} {q : ℕ → ι} {M : ℕ}
    (hP : IsChainPath ends s c a b p q M) (h0 : p 0 ∈ T) (hMT : p M ∉ T) {e₀ : ι}
    (huniq : ∀ i ∈ s, IsBoundary ends T i → (c i = a ∨ c i = b) → i = e₀) :
    ∃ l, 1 ≤ l ∧ l ≤ M ∧ q l = e₀ ∧ (∀ n < l, p n ∈ T) ∧ (∀ n, l ≤ n → n ≤ M → p n ∉ T) := by
  have hbd : ∀ n, 1 ≤ n → n ≤ M → p (n - 1) ∈ T → p n ∉ T ∨ p (n - 1) ∉ T → p n ∈ T →
      q n = e₀ := by
    intro n h1 h2 hA hB hC
    rcases hB with hB | hB
    · exact absurd hC hB
    · exact absurd hA hB
  have hb : ∀ n, 1 ≤ n → n ≤ M → (p n ∈ T ↔ p (n - 1) ∉ T) → q n = e₀ := by
    intro n h1 h2 hiff
    apply huniq _ (hP.mem n h1 h2) _ (hP.col n h1 h2)
    unfold IsBoundary
    rcases hP.joins n h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> tauto
  clear hbd
  have hex : ∃ n, n ≤ M ∧ p n ∉ T := ⟨M, le_rfl, hMT⟩
  obtain ⟨l, ⟨hlM, hlT⟩, hmin⟩ : ∃ l, (l ≤ M ∧ p l ∉ T) ∧ ∀ n < l, ¬ (n ≤ M ∧ p n ∉ T) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n hn => Nat.find_min hex hn⟩
  have hbefore : ∀ n < l, p n ∈ T := fun n hn => by
    by_contra h
    exact hmin n hn ⟨by omega, h⟩
  have hl1 : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; exact absurd h0 hlT
    · exact h
  have hql : q l = e₀ := hb l hl1 hlM (by
    have := hbefore (l - 1) (by omega); tauto)
  refine ⟨l, hl1, hlM, hql, hbefore, ?_⟩
  by_contra hback
  push Not at hback
  have hex' : ∃ n, l < n ∧ n ≤ M ∧ p n ∈ T := by
    obtain ⟨n, hln, hnM, hnT⟩ := hback
    refine ⟨n, ?_, hnM, hnT⟩
    rcases Nat.eq_or_lt_of_le hln with rfl | h
    · exact absurd hnT hlT
    · exact h
  obtain ⟨n₀, ⟨hln₀, hn₀M, hn₀T⟩, hmin'⟩ : ∃ n₀, (l < n₀ ∧ n₀ ≤ M ∧ p n₀ ∈ T) ∧
      ∀ n < n₀, ¬ (l < n ∧ n ≤ M ∧ p n ∈ T) :=
    ⟨Nat.find hex', Nat.find_spec hex', fun n hn => Nat.find_min hex' hn⟩
  have hprev : p (n₀ - 1) ∉ T := by
    rcases Nat.eq_or_lt_of_le (show l ≤ n₀ - 1 by omega) with h | h
    · rw [← h]; exact hlT
    · intro hT
      exact hmin' (n₀ - 1) (by omega) ⟨h, by omega, hT⟩
  have hqn : q n₀ = e₀ := hb n₀ (by omega) hn₀M (by tauto)
  have := hP.edge_inj hl1 hlM (by omega) hn₀M (hql.trans hqn.symm)
  omega
theorem chain_subset_of_kempeClosed {a b : Fin k} {C : Set V} (hC : KempeClosed ends s c a b C)
    {z : V} (hz : z ∈ C) : chain ends s c a b z ⊆ C := by
  intro x hx
  obtain ⟨w⟩ := hx
  suffices h : ∀ (u v : V) (w : (kempeGraph ends s c a b).Walk u v), u ∈ C → v ∈ C from h _ _ w hz
  intro u v w
  induction w with
  | nil => exact id
  | cons hadj _ ih =>
    intro hu
    apply ih
    obtain ⟨-, i, hi, hcol, h⟩ := hadj
    rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← e2]; exact (hC i hi hcol).mp (e1 ▸ hu)
    · rw [← e1]; exact (hC i hi hcol).mpr (e2 ▸ hu)
theorem IsChainPath.mem_chain (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {a b : Fin k} {p : ℕ → V}
    {q : ℕ → ι} {M : ℕ} (hP : IsChainPath ends s c a b p q M) :
    ∀ l ≤ M, p l ∈ chain ends s c a b (p 0) := fun l hl =>
  ((hP.mem_iff_of_closed (chain_closed hloop s c a b (p 0))) l hl).mpr (mem_chain_self s c a b _)
theorem Misses.kempeSwap_image {a b : Fin k} {C : Set V} (hC : KempeClosed ends s c a b C)
    {x : V} {d : Fin k} (h : Misses ends s c x d) :
    Misses ends s (kempeSwap ends c a b C) x (if x ∈ C then Equiv.swap a b d else d) := by
  rw [misses_kempeSwap_iff hC]
  split_ifs <;> simpa using h
theorem kempeSwap_col_cases {a b : Fin k} {C : Set V} (i : ι) :
    kempeSwap ends c a b C i = c i ∨ kempeSwap ends c a b C i = a ∨
      kempeSwap ends c a b C i = b := by
  by_cases hc : c i = a ∨ c i = b
  · rw [kempeSwap_mem_or hc]
    split_ifs
    · exact Or.inr (swap_mem_or hc)
    · exact Or.inl rfl
  · exact Or.inl (kempeSwap_of_not hc)
theorem AgreeAt.agreeIn {c' : ι → Fin k} {W : Finset V} (h : AgreeAt ends s c c' W) :
    AgreeIn ends s c c' W := fun i hi h1 _ => h i hi _ h1 (Or.inl rfl)
theorem AgreeIn.trans {c₁ c₂ : ι → Fin k} {W : Finset V} (h₁ : AgreeIn ends s c c₁ W)
    (h₂ : AgreeIn ends s c₁ c₂ W) : AgreeIn ends s c c₂ W :=
  fun i hi a b => (h₁ i hi a b).trans (h₂ i hi a b)
end M_GoldbergSeymour_StageA3

section M_GoldbergSeymour_StageA3Step
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
theorem swap_ite_cases {a b d : Fin k} (P : Prop) [Decidable P] :
    (if P then Equiv.swap a b d else d) = d ∨ (if P then Equiv.swap a b d else d) = a ∨
      (if P then Equiv.swap a b d else d) = b := by
  split_ifs
  · rw [Equiv.swap_apply_def]
    split_ifs <;> simp
  · exact Or.inl rfl
theorem Misses.kempeSwap_exists {a b : Fin k} {C : Set V} (hC : KempeClosed ends s c a b C)
    {x : V} {d : Fin k} (h : Misses ends s c x d) :
    ∃ d', (d' = d ∨ d' = a ∨ d' = b) ∧ Misses ends s (kempeSwap ends c a b C) x d' :=
  ⟨_, swap_ite_cases _, Misses.kempeSwap_image hC h⟩
theorem kempeSwap_ne_cases {a b : Fin k} {C : Set V} {i : ι}
    (h : kempeSwap ends c a b C i ≠ c i) :
    (c i = a ∨ c i = b) ∧ (kempeSwap ends c a b C i = a ∨ kempeSwap ends c a b C i = b) ∧
      (ends i).1 ∈ C := by
  by_cases hcol : c i = a ∨ c i = b
  · by_cases hC : (ends i).1 ∈ C
    · refine ⟨hcol, ?_, hC⟩
      rw [kempeSwap_mem_or hcol, if_pos hC]
      rcases hcol with h' | h'
      · right; rw [h', Equiv.swap_apply_left]
      · left; rw [h', Equiv.swap_apply_right]
    · exact absurd (kempeSwap_of_first_notMem hC) h
  · exact absurd (kempeSwap_of_not hcol) h
theorem exit_swap_two (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {T : Finset V} (hcl : Closed ends s c T) (hel : Elementary ends s c T) {π α α' : Fin k}
    {z : V} (hzT : z ∈ T) (hzπ : Misses ends s c z π) (hπα : π ≠ α) (hα'α : α' ≠ α) (hα'π : α' ≠ π)
    (hnoα : ∀ w ∈ T, ¬ Misses ends s c w α) {E : ℕ → V} {Eg : ℕ → ι} {ME : ℕ}
    (hE : IsExit ends s c π α T E Eg ME) (hα' : Misses ends s c (E 0) α') :
    ∃ c₂ : ι → Fin k, ProperOn ends s c₂ ∧ AgreeAt ends s c c₂ (T.erase (E 0)) ∧
      AgreeIn ends s c c₂ T ∧ Misses ends s c₂ (E 0) α ∧ (∀ w ∈ T, ¬ Misses ends s c₂ w α') ∧
      (∀ i ∈ s, IsBoundary ends T i → (c₂ i = π ∨ c₂ i = α') → i = Eg 1) ∧
      Eg 1 ∈ s ∧ Joins ends (Eg 1) (E 1) (E 0) ∧ E 1 ∉ T ∧
      (∀ i, c₂ i = c i ∨ c₂ i = π ∨ c₂ i = α' ∨ c₂ i = α) ∧
      (∀ i ∈ s, c₂ i = π → (ends i).1 ∉ T → c i = α') ∧
      (∀ x d, Misses ends s c x d →
        ∃ d', (d' = d ∨ d' = π ∨ d' = α' ∨ d' = α) ∧ Misses ends s c₂ x d') ∧
      (∀ d, d ≠ α' → d ≠ α → (Misses ends s c₂ (E 0) d ↔ Misses ends s c (E 0) d)) ∧
      (∀ i ∈ s, c₂ i ≠ c i → (c i = π ∨ c i = α' ∨ c i = α) ∧
        (c₂ i = π ∨ c₂ i = α' ∨ c₂ i = α) ∧
        (c i = π ∨ c i = α' ∨ ((ends i).1 ∈ pathSet E ME ∧ (ends i).2 ∈ pathSet E ME))) := by
  have hx'T : E 0 ∈ T := hE.start

  have hK₁ : KempeClosed ends s c π α' {w | w ∉ T} := hcl.kempeClosed_compl hzT hx'T hzπ hα'
  set c₁ := kempeSwap ends c π α' {w | w ∉ T} with hc₁def
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hA₁ : AgreeAt ends s c c₁ T := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hE₁ : IsExit ends s c₁ α' α T E Eg ME := hE.swap_out hcl hzT hzπ hx'T hα' hπα hα'α
  have hs₁ : Misses ends s c₁ (E 0) α' := (hA₁.misses_iff hx'T α').mp hα'

  have hK₂ : KempeClosed ends s c₁ α' α (pathSet E ME) :=
    hE₁.path.kempeClosed hc₁ hE₁.one_le (Or.inl hs₁) hE₁.last
  set c₂ := kempeSwap ends c₁ α' α (pathSet E ME) with hc₂def
  have hc₂ : ProperOn ends s c₂ := hc₁.kempeSwap hK₂
  have hx'E : E 0 ∈ pathSet E ME := mem_pathSet.mpr ⟨0, Nat.zero_le _, rfl⟩
  have hET : ∀ v ∈ pathSet E ME, v ∈ T → v = E 0 := by
    intro v hv hvT
    obtain ⟨l, hl, rfl⟩ := mem_pathSet.mp hv
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rfl
    · exact absurd hvT (hE₁.out l hl0 hl)
  have hA₂ : AgreeAt ends s c₁ c₂ (T.erase (E 0)) :=
    agreeAt_kempeSwap_of_disjoint hK₂ (fun v hv hvE =>
      (mem_erase.mp hv).1 (hET v hvE (mem_erase.mp hv).2))
  have hI₂ : AgreeIn ends s c₁ c₂ T := by
    intro i hi h1 h2
    by_cases hcol : c₁ i = α' ∨ c₁ i = α
    · show c₁ i = kempeSwap ends c₁ α' α (pathSet E ME) i
      rw [kempeSwap_mem_or hcol, if_neg]
      intro hmem
      have hmem2 := (hK₂ i hi hcol).mp hmem
      exact hloop i ((hET _ hmem h1).trans (hET _ hmem2 h2).symm)
    · exact (kempeSwap_of_not hcol).symm
  have hAt : AgreeAt ends s c c₂ (T.erase (E 0)) :=
    hA₁.trans hA₂ _ (erase_subset _ _) Subset.rfl
  have hIn : AgreeIn ends s c c₂ T := hA₁.agreeIn.trans hI₂
  have hx'α : Misses ends s c₂ (E 0) α := by
    rw [misses_kempeSwap_iff hK₂, if_pos hx'E, Equiv.swap_apply_right]
    exact hs₁
  have hnoα' : ∀ w ∈ T, ¬ Misses ends s c₂ w α' := by
    intro w hw hwα'
    by_cases hwx : w = E 0
    · subst hwx
      rw [misses_kempeSwap_iff hK₂, if_pos hx'E, Equiv.swap_apply_left] at hwα'
      exact hnoα _ hw ((hA₁.misses_iff hw α).mpr hwα')
    · have hw' : w ∈ T.erase (E 0) := mem_erase.mpr ⟨hwx, hw⟩
      exact hel w hw (E 0) hx'T hwx α' ((hAt.misses_iff hw' α').mpr hwα') hα'
  have hEg1 : Eg 1 ∈ s := hE₁.path.mem 1 le_rfl hE₁.one_le
  have hJ1 : Joins ends (Eg 1) (E 1) (E 0) := by
    simpa using hE₁.path.joins 1 le_rfl hE₁.one_le
  have hE1T : E 1 ∉ T := hE₁.out 1 le_rfl hE₁.one_le

  have huniq : ∀ i ∈ s, IsBoundary ends T i → (c₂ i = π ∨ c₂ i = α') → i = Eg 1 := by
    intro i hi hb hcol₂
    by_cases hcase : (ends i).1 ∈ pathSet E ME ∧ (c₁ i = α' ∨ c₁ i = α)
    · obtain ⟨h1E, hcol⟩ := hcase
      have h2E := (hK₂ i hi hcol).mp h1E
      have hinc : Incident ends i (E 0) := by
        unfold IsBoundary at hb
        rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact Or.inl (hET _ h1E h1)
        · exact Or.inr (hET _ h2E h2)
      rcases hE₁.path.eq_of_incident hc₁ hE₁.one_le (Or.inl hs₁) hE₁.last hi hcol
        (Nat.zero_le _) hinc with ⟨h, -⟩ | ⟨-, h⟩
      · omega
      · exact h
    · exfalso
      have h21 : c₂ i = c₁ i := by
        rw [not_and_or] at hcase
        rcases hcase with h | h
        · exact kempeSwap_of_first_notMem h
        · exact kempeSwap_of_not h
      have hvT : ∃ v ∈ T, Incident ends i v := by
        unfold IsBoundary at hb
        rcases hb with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact ⟨_, h1, Or.inl rfl⟩
        · exact ⟨_, h2, Or.inr rfl⟩
      obtain ⟨v, hv, hiv⟩ := hvT
      have h10 : c i = c₁ i := hA₁ i hi v hv hiv
      rw [h21, ← h10] at hcol₂
      rcases hcol₂ with h | h
      · exact hcl i hi hb z hzT (h ▸ hzπ)
      · exact hcl i hi hb _ hx'T (h ▸ hα')
  refine ⟨c₂, hc₂, hAt, hIn, hx'α, hnoα', huniq, hEg1, hJ1, hE1T, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases kempeSwap_col_cases (ends := ends) (c := c₁) (a := α') (b := α) (C := pathSet E ME) i
      with h | h | h
    · rcases kempeSwap_col_cases (ends := ends) (c := c) (a := π) (b := α') (C := {w | w ∉ T}) i
        with h' | h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (Or.inl (h.trans h')))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · intro i hi hπ h1
    have hc₁π : c₁ i = π := by
      rcases kempeSwap_col_cases (ends := ends) (c := c₁) (a := α') (b := α)
        (C := pathSet E ME) i with h | h | h
      · exact h.symm.trans hπ
      · exact absurd (h.symm.trans hπ) hα'π
      · exact absurd (h.symm.trans hπ) hπα.symm
    by_cases hcol : c i = π ∨ c i = α'
    · rw [hc₁def, kempeSwap_mem_or hcol, if_pos (show (ends i).1 ∈ {w | w ∉ T} from h1), Equiv.swap_apply_eq_iff,
        Equiv.swap_apply_left] at hc₁π
      exact hc₁π
    · rw [hc₁def, kempeSwap_of_not hcol] at hc₁π
      exact absurd (Or.inl hc₁π) hcol
  · intro x d hxd
    obtain ⟨d₁, hd₁, h₁⟩ := Misses.kempeSwap_exists hK₁ hxd
    obtain ⟨d₂, hd₂, h₂⟩ := Misses.kempeSwap_exists hK₂ h₁
    refine ⟨d₂, ?_, h₂⟩
    rcases hd₂ with rfl | rfl | rfl
    · rcases hd₁ with rfl | rfl | rfl <;> tauto
    · tauto
    · tauto
  · intro d h1 h2
    rw [misses_kempeSwap_iff hK₂, if_pos hx'E, Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact (hA₁.misses_iff hx'T d).symm
  · intro i hi hne
    by_cases h1 : c₁ i = c i
    · have h2 : kempeSwap ends c₁ α' α (pathSet E ME) i ≠ c₁ i := by
        intro h; exact hne (h.trans h1)
      obtain ⟨hc1, hc2, hC⟩ := kempeSwap_ne_cases h2
      refine ⟨?_, ?_, Or.inr (Or.inr ⟨hC, (hK₂ i hi hc1).mp hC⟩)⟩
      · rw [← h1]
        rcases hc1 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rcases hc2 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · have h1' : kempeSwap ends c π α' {w | w ∉ T} i ≠ c i := h1
      obtain ⟨hc1, hc2, -⟩ := kempeSwap_ne_cases h1'
      refine ⟨?_, ?_, ?_⟩
      · rcases hc1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · by_cases h2 : kempeSwap ends c₁ α' α (pathSet E ME) i = c₁ i
        · rcases hc2 with h | h
          · exact Or.inl (h2.trans h)
          · exact Or.inr (Or.inl (h2.trans h))
        · obtain ⟨-, hc2', -⟩ := kempeSwap_ne_cases h2
          rcases hc2' with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      · rcases hc1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
theorem new_chain_swap (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {T : Finset V} {π α' : Fin k} (hπα' : π ≠ α') {z x' y₁ : V} (hzT : z ∈ T)
    (hzπ : Misses ends s c z π) (hπuniq : ∀ w ∈ T, Misses ends s c w π → w = z)
    (hnoα' : ∀ w ∈ T, ¬ Misses ends s c w α') {e₀ : ι}
    (huniq : ∀ i ∈ s, IsBoundary ends T i → (c i = π ∨ c i = α') → i = e₀)
    (hJ0 : Joins ends e₀ y₁ x') (hx'T : x' ∈ T) (hy₁T : y₁ ∉ T) :
    ∃ (c₃ : ι → Fin k) (p : ℕ → V) (q : ℕ → ι) (M L : ℕ), ProperOn ends s c₃ ∧
      AgreeAt ends s c c₃ T ∧ IsChainPath ends s c₃ π α' p q M ∧ 1 ≤ M ∧ p 0 = z ∧
      MissAB ends s c₃ π α' (p M) ∧ 1 ≤ L ∧ L ≤ M ∧ p (L - 1) = x' ∧
      (∀ n < L, p n ∈ T) ∧ (∀ n, L ≤ n → n ≤ M → p n ∉ T) ∧
      (∀ i, c₃ i = c i ∨ c₃ i = π ∨ c₃ i = α') ∧
      (∀ x d, Misses ends s c x d →
        ∃ d', (d' = d ∨ d' = π ∨ d' = α') ∧ Misses ends s c₃ x d') ∧
      (∀ i ∈ s, c₃ i = α' → (c i = π → (ends i).1 ∈ T) →
        ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) → ∃ l, L ≤ l ∧ l ≤ M ∧ q l = i) ∧
      (∀ i ∈ s, c₃ i ≠ c i → (c i = π ∨ c i = α') ∧ (c₃ i = π ∨ c₃ i = α')) := by

  obtain ⟨i₀, hi₀, hinc₀, hcol₀⟩ : ∃ i₀ ∈ s, Incident ends i₀ z ∧ c i₀ = α' := by
    have := hnoα' z hzT
    unfold Misses at this
    push Not at this
    exact this
  obtain ⟨p, q, M, hM, hP, hp0, hq1, hmax⟩ :=
    exists_maxChainPath_from (c := c) (α := π) (β := α') hloop hi₀ hinc₀ (Or.inr hcol₀)
  have hend : MissAB ends s c π α' (p M) := by
    apply hP.end_missAB_of hc hloop hπα' hM _ hmax
    intro i hi hcol hJ hne
    rw [hq1, hcol₀] at hne
    rcases hcol with h | h
    · rw [hp0] at hJ
      exact hzπ i hi hJ.incident_left h
    · exact hne h
  have hMT : p M ∉ T := by
    intro hMT
    rcases hend with h | h
    · have h' := hπuniq _ hMT h
      have := hP.inj M le_rfl 0 (Nat.zero_le _) (h'.trans hp0.symm)
      omega
    · exact hnoα' _ hMT h
  obtain ⟨L, hL1, hLM, hqL, hbefore, hafter⟩ :=
    hP.single_crossing (hp0 ▸ hzT) hMT huniq
  have hpL : p (L - 1) = x' := by
    have hJ := hP.joins L hL1 hLM
    rw [hqL] at hJ
    have hA := hbefore (L - 1) (by omega)
    have hB := hafter L le_rfl hLM
    unfold Joins at hJ hJ0
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hJ0 with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact e2.symm.trans f2
    · rw [e1.symm.trans f1] at hB; exact absurd hx'T hB
    · rw [e2.symm.trans f2] at hB; exact absurd hx'T hB
    · exact e1.symm.trans f1

  have hch : ∀ l ≤ M, p l ∈ chain ends s c π α' z := fun l hl => hp0 ▸ hP.mem_chain hloop l hl
  have he₀ch : (ends e₀).1 ∈ chain ends s c π α' z ∧ (ends e₀).2 ∈ chain ends s c π α' z := by
    have hJ := hP.joins L hL1 hLM
    rw [hqL] at hJ
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact ⟨hch L hLM, hch (L - 1) (by omega)⟩
    · rw [e1, e2]; exact ⟨hch (L - 1) (by omega), hch L hLM⟩

  set C₃ : Set V := {w | w ∉ chain ends s c π α' z ∧ w ∉ T} with hC₃def
  have hK₃ : KempeClosed ends s c π α' C₃ := by
    intro i hi hcol
    have hchi := chain_closed hloop s c π α' z i hi hcol
    by_cases hb : IsBoundary ends T i
    · have he := huniq i hi hb hcol
      subst he
      simp only [hC₃def, Set.mem_setOf_eq]
      constructor
      · intro h; exact absurd he₀ch.1 h.1
      · intro h; exact absurd he₀ch.2 h.1
    · have hT : (ends i).1 ∈ T ↔ (ends i).2 ∈ T := by unfold IsBoundary at hb; tauto
      simp only [hC₃def, Set.mem_setOf_eq]
      rw [hchi, hT]
  set c₃ := kempeSwap ends c π α' C₃ with hc₃def
  have hc₃ : ProperOn ends s c₃ := hc.kempeSwap hK₃
  have hA₃ : AgreeAt ends s c c₃ T :=
    agreeAt_kempeSwap_of_disjoint hK₃ (fun v hv h => h.2 hv)
  have hnotC : ∀ l ≤ M, p l ∉ C₃ := fun l hl h => h.1 (hch l hl)
  have hP₃ : IsChainPath ends s c₃ π α' p q M := by
    refine hP.of_eq fun l h1 h2 => (kempeSwap_of_first_notMem ?_).symm
    rcases hP.joins l h1 h2 with ⟨e1, -⟩ | ⟨e1, -⟩
    · rw [e1]; exact hnotC l h2
    · rw [e1]; exact hnotC (l - 1) (by omega)
  have hend₃ : MissAB ends s c₃ π α' (p M) := by
    unfold MissAB
    rw [misses_kempeSwap_of_notMem_iff hK₃ (hnotC M le_rfl),
      misses_kempeSwap_of_notMem_iff hK₃ (hnotC M le_rfl)]
    exact hend
  refine ⟨c₃, p, q, M, L, hc₃, hA₃, hP₃, hM, hp0, hend₃, hL1, hLM, hpL, hbefore, hafter,
    fun i => ?_, fun x d hxd => ?_, ?_,
    fun i _ hne => ⟨(kempeSwap_ne_cases hne).1, (kempeSwap_ne_cases hne).2.1⟩⟩
  · rcases kempeSwap_col_cases (ends := ends) (c := c) (a := π) (b := α') (C := C₃) i
      with h | h | h <;> tauto
  · obtain ⟨d', hd', h'⟩ := Misses.kempeSwap_exists hK₃ hxd
    exact ⟨d', hd', h'⟩
  · intro i hi hc3 hπT hnin

    have h1C : (ends i).1 ∉ C₃ := by
      intro h1C
      by_cases hcol : c i = π ∨ c i = α'
      · rw [hc₃def, kempeSwap_mem_or hcol, if_pos h1C, Equiv.swap_apply_eq_iff,
          Equiv.swap_apply_right] at hc3
        exact h1C.2 (hπT hc3)
      · rw [hc₃def, kempeSwap_of_not hcol] at hc3
        exact hcol (Or.inr hc3)
    have hci : c i = α' := by
      rw [hc₃def, kempeSwap_of_first_notMem h1C] at hc3
      exact hc3

    have h1ch : (ends i).1 ∈ chain ends s c π α' z := by
      by_contra hn
      have h1T : (ends i).1 ∈ T := by
        by_contra h1T
        exact h1C ⟨hn, h1T⟩
      have hchi := chain_closed hloop s c π α' z i hi (Or.inr hci)
      have h2ch : (ends i).2 ∉ chain ends s c π α' z := fun h => hn (hchi.mpr h)
      have h2T : (ends i).2 ∉ T := fun h => hnin ⟨h1T, h⟩
      have he := huniq i hi (Or.inl ⟨h1T, h2T⟩) (Or.inr hci)
      rw [he] at hn
      exact hn he₀ch.1

    have hKP : KempeClosed ends s c π α' (pathSet p M) :=
      hP.kempeClosed hc hM (Or.inl (hp0 ▸ hzπ)) hend
    have h1P : (ends i).1 ∈ pathSet p M :=
      chain_subset_of_kempeClosed hKP (mem_pathSet.mpr ⟨0, Nat.zero_le _, hp0⟩) h1ch
    obtain ⟨l₀, hl₀, hpl₀⟩ := mem_pathSet.mp h1P
    have hinc : Incident ends i (p l₀) := Or.inl hpl₀.symm
    obtain ⟨l, hl1, hlM, hql⟩ : ∃ l, 1 ≤ l ∧ l ≤ M ∧ q l = i := by
      rcases hP.eq_of_incident hc hM (Or.inl (hp0 ▸ hzπ)) hend hi (Or.inr hci) hl₀ hinc with
        ⟨h1, h⟩ | ⟨h1, h⟩
      · exact ⟨l₀, h1, hl₀, h.symm⟩
      · exact ⟨l₀ + 1, by omega, h1, h.symm⟩
    refine ⟨l, ?_, hlM, hql⟩
    by_contra hlt
    push Not at hlt
    apply hnin
    have hA := hbefore l hlt
    have hB := hbefore (l - 1) (by omega)
    rw [← hql]
    rcases hP.joins l hl1 hlM with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact ⟨hA, hB⟩
    · rw [e1, e2]; exact ⟨hB, hA⟩
end M_GoldbergSeymour_StageA3Step

section M_GoldbergSeymour_StageA3Iter
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
structure A3State (ends : ι → V × V) (s : Finset ι) (e : ι) (α₀ : Fin k) (δ : ℕ → Fin k)
    (j : ℕ) (z : V) (π : Fin k) (F₁ F₂ : Finset ι) (a₁ a₂ u v : V) (c : ι → Fin k)
    (S : Finset V) (α : Fin k) : Prop where
  proper : ProperOn ends s c
  adm : Adm ends s e c α₀ j
  pre : ∃ r, S = layer ends s c (Wset ends s c e α₀ δ j) r
  zS : z ∈ S
  zπ : Misses ends s c z π
  πα : π ≠ α
  a₁S : a₁ ∈ S
  a₂S : a₂ ∈ S
  uS : u ∉ S
  vS : v ∉ S
  col : ∀ i ∈ F₁ ∪ F₂, i ∈ s → Allowed ends s c S α (c i)
  uMiss : ∃ a, Allowed ends s c S α a ∧ Misses ends s c u a
  vMiss : ∃ b, Allowed ends s c S α b ∧ Misses ends s c v b
  chainE : ∃ (p : ℕ → V) (q : ℕ → ι) (M lx : ℕ), IsChainPath ends s c π α p q M ∧ 1 ≤ M ∧
    p 0 = z ∧ MissAB ends s c π α (p M) ∧ (∀ l, lx < l → l ≤ M → p l ∉ S) ∧
    ∀ i ∈ F₁ ∪ F₂, i ∈ s → c i = α → ∃ l, lx < l ∧ l ≤ M ∧ q l = i
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ} {z : V} {π : Fin k} {F₁ F₂ : Finset ι}
  {a₁ a₂ u v : V}
variable [ElemCloHyp ends s k e]
set_option maxHeartbeats 1000000 in
theorem A3State.step [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (huv : u ≠ v) (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : A3State ends s e α₀ δ j z π F₁ F₂ a₁ a₂ u v c S α) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      A3State ends s e α₀ δ j z π F₁ F₂ a₁ a₂ u v c' S' α' ∧ S ⊂ S' := by
  obtain ⟨hc, hadm, ⟨r, hSeq⟩, hzS, hzπ, hπα, ha₁, ha₂, huS, hvS, hcol, ⟨a, ha, hua⟩,
    ⟨b, hb, hvb⟩, ⟨p, q, M, lx, hP, hM, hp0, hpM, havoid, hFe⟩⟩ := h
  set W := Wset ends s c e α₀ δ j with hWdef
  set T := stage ends s c e α₀ δ j with hTdef
  have hST : S ⊆ T := hSeq ▸ layer_Wset_subset_stage j r
  have hcl : Closed ends s c T := stage_closed j
  have hel : Elementary ends s c T :=
    elementary_stage hloop hdeg hno he hNB hc hadm hjn
  have hzT : z ∈ T := hST hzS
  obtain ⟨huT, hvT, hnoα, ⟨i₁, hi₁F, hi₁s, hb₁, hc₁⟩, ⟨i₂, hi₂F, hi₂s, hb₂, hc₂⟩⟩ :=
    two_alpha_boundary hcl hel hST ha₁ ha₂ hR₁ hR₂ hcol huS hvS huv ha hb hua hvb
  have hne12 : i₁ ≠ i₂ := fun h12 =>
    Finset.disjoint_left.mp hdisj hi₁F (h12 ▸ hi₂F)
  obtain ⟨l₁, hl₁, hl₁M, hq₁⟩ := hFe i₁ (mem_union_left _ hi₁F) hi₁s hc₁
  obtain ⟨l₂, hl₂, hl₂M, hq₂⟩ := hFe i₂ (mem_union_right _ hi₂F) hi₂s hc₂
  obtain ⟨L, hlxL, hLM, hpLT, -, hE⟩ :=
    exists_exit_after hel hP hM (hp0 ▸ hzT) (hp0 ▸ hzπ) hpM hnoα hl₁ hl₁M hl₂ hl₂M
      (hq₁ ▸ hb₁) (hq₂ ▸ hb₂) (by rw [hq₁, hq₂]; exact hne12)
  have hx'S : p L ∉ S := havoid L hlxL hLM.le
  have hzx' : z ≠ p L := fun h' => hx'S (h' ▸ hzS)
  obtain ⟨α', hα'⟩ := exists_misses hdeg s c (p L)
  have hα'π : α' ≠ π := fun h' => hel _ hpLT z hzT hzx'.symm α' hα' (h' ▸ hzπ)
  have hα'α : α' ≠ α := fun h' => hnoα _ hpLT (h' ▸ hα')

  obtain ⟨c₂, hc₂p, hAt₂, hIn₂, hx'α₂, hnoα'₂, huniq₂, -, hJ1, hE1T, hcol₂, hπout₂, hmiss₂,
    hx'same₂, -⟩ := exit_swap_two hc hloop hcl hel hzT hzπ hπα hα'α hα'π hnoα hE hα'
  have hAt₂' : AgreeAt ends s c c₂ (T.erase (p L)) := hAt₂
  have hzE : z ∈ T.erase (p L) := mem_erase.mpr ⟨hzx', hzT⟩
  have hzπ₂ : Misses ends s c₂ z π := (hAt₂'.misses_iff hzE π).mp hzπ
  have hπuniq₂ : ∀ w ∈ T, Misses ends s c₂ w π → w = z := by
    intro w hw hwπ
    by_cases hwx : w = p L
    · subst hwx
      have := (hx'same₂ π hα'π.symm hπα).mp hwπ
      exact absurd (hel _ hpLT z hzT hzx'.symm π this hzπ) id
    · have hwπ' := (hAt₂'.misses_iff (mem_erase.mpr ⟨hwx, hw⟩) π).mpr hwπ
      by_contra hwz
      exact hel w hw z hzT hwz π hwπ' hzπ

  obtain ⟨c₃, p₂, q₂, M₂, L₂, hc₃p, hA₃, hP₂, hM₂, hp₂0, hend₂, hL₂1, hL₂M, -, -, haft₂,
    hcol₃, hmiss₃, he₃, -⟩ :=
    new_chain_swap hc₂p hloop hα'π.symm hzT hzπ₂ hπuniq₂ hnoα'₂ huniq₂ hJ1 hpLT hE1T
  have hAt : AgreeAt ends s c c₃ (T.erase (p L)) :=
    hAt₂'.trans hA₃ _ Subset.rfl (erase_subset _ _)
  have hIn : AgreeIn ends s c c₃ T := hIn₂.trans hA₃.agreeIn
  have hx'α₃ : Misses ends s c₃ (p L) α := (hA₃.misses_iff hpLT α).mp hx'α₂

  have hexr : ∃ m, p L ∈ layer ends s c W m := by
    have := hpLT
    rw [hTdef, stage_eq_clo_Wset] at this
    exact ⟨_, this⟩
  obtain ⟨r', hr', hmin⟩ : ∃ r', p L ∈ layer ends s c W r' ∧ ∀ m < r', p L ∉ layer ends s c W m :=
    ⟨Nat.find hexr, Nat.find_spec hexr, fun m hm => Nat.find_min hexr hm⟩
  have hrr' : r < r' := by
    by_contra hle
    push Not at hle
    exact hx'S (hSeq ▸ layer_mono W hle hr')
  have hWS : W ⊆ S := hSeq ▸ subset_layer W r
  have hYsub : 1 ≤ j → stage ends s c e α₀ δ (j - 1) ⊆ T.erase (p L) := by
    intro hj1 w hw
    have hwS : w ∈ S := hWS (stage_pred_subset_Wset hj1 hw)
    exact mem_erase.mpr ⟨fun h' => hx'S (h' ▸ hwS), hST hwS⟩
  have hr : AgreeAt ends s c c₃ (layer ends s c W (r' - 1)) := hAt.mono fun w hw =>
    mem_erase.mpr ⟨fun h' => hmin (r' - 1) (by omega) (h' ▸ hw),
      layer_Wset_subset_stage j (r' - 1) hw⟩
  set S' := layer ends s c₃ (Wset ends s c₃ e α₀ δ j) r' with hS'def
  have hS' : S' = layer ends s c W r' := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      exact layer_congr hr r' (by omega)
    · obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
      exact layer_wset_eq_of_agree hc hloop hc₃p hαE h7 hEU (hYsub hj1) hAt hIn hr r' (by omega)
  have hSS' : S ⊆ S' := hS' ▸ hSeq ▸ layer_mono W hrr'.le
  have hS'T : S' ⊆ T := hS' ▸ layer_Wset_subset_stage j r'
  have hx'S' : p L ∈ S' := hS' ▸ hr'

  have hallowed : ∀ d, (Allowed ends s c S α d ∨ d = π ∨ d = α' ∨ d = α) →
      Allowed ends s c₃ S' α' d := by
    rintro d (hA | rfl | rfl | rfl)
    · rcases hA with rfl | ⟨w, hw, hwd⟩
      · exact Or.inr ⟨p L, hx'S', hx'α₃⟩
      · have hwE : w ∈ T.erase (p L) := mem_erase.mpr ⟨fun h' => hx'S (h' ▸ hw), hST hw⟩
        exact Or.inr ⟨w, hSS' hw, (hAt.misses_iff hwE d).mp hwd⟩
    · exact Or.inr ⟨z, hSS' hzS, (hAt.misses_iff hzE _).mp hzπ⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨p L, hx'S', hx'α₃⟩
  have hcolF : ∀ i ∈ F₁ ∪ F₂, i ∈ s → c i ≠ α' := by
    intro i hiF hi hci
    rcases hcol i hiF hi with h' | ⟨w, hw, hwd⟩
    · exact hα'α (hci.symm.trans h')
    · exact hel w (hST hw) (p L) hpLT (fun h' => hx'S (h' ▸ hw)) α' (hci ▸ hwd) hα'
  have hmissT : ∀ x d, Misses ends s c x d → Allowed ends s c S α d →
      ∃ d', Allowed ends s c₃ S' α' d' ∧ Misses ends s c₃ x d' := by
    intro x d hxd hd
    obtain ⟨d₁, hd₁, hx₁⟩ := hmiss₂ x d hxd
    obtain ⟨d₂, hd₂, hx₂⟩ := hmiss₃ x d₁ hx₁
    refine ⟨d₂, hallowed d₂ ?_, hx₂⟩
    rcases hd₂ with h2 | h2 | h2
    · rcases hd₁ with h1 | h1 | h1 | h1
      · exact Or.inl (by rw [h2, h1]; exact hd)
      · exact Or.inr (Or.inl (h2.trans h1))
      · exact Or.inr (Or.inr (Or.inl (h2.trans h1)))
      · exact Or.inr (Or.inr (Or.inr (h2.trans h1)))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h2))

  have hadm₃ : Adm ends s e c₃ α₀ j := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · exact Or.inl hj0
    obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
    have hst0 : stage ends s c e α₀ δ 0 ⊆ T.erase (p L) :=
      (stage_mono (Nat.zero_le _)).trans (hYsub hj1)
    have hends : endsSet ends e ⊆ T.erase (p L) := (endsSet_subset_stage 0).trans hst0
    have hαE₃ : MissEnd ends s c₃ e α₀ := by
      rcases hαE with h' | h'
      · exact Or.inl ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
      · exact Or.inr ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
    have hbase : clo ends s c₃ (endsSet ends e) = clo ends s c (endsSet ends e) :=
      clo_congr (stage_closed 0) (endsSet_subset_stage 0) (hAt.mono hst0)
    exact Or.inr ⟨hαE₃, hbase ▸ h7⟩
  refine ⟨c₃, S', α', ⟨hc₃p, hadm₃, ⟨r', rfl⟩, hSS' hzS,
    (hAt.misses_iff hzE π).mp hzπ, hα'π.symm, hSS' ha₁, hSS' ha₂, fun h' => huT (hS'T h'),
    fun h' => hvT (hS'T h'), ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hiF hi
    apply hallowed
    rcases hcol₃ i with h' | h' | h'
    · rcases hcol₂ i with h'' | h'' | h'' | h''
      · exact Or.inl (by rw [h', h'']; exact hcol i hiF hi)
      · exact Or.inr (Or.inl (h'.trans h''))
      · exact Or.inr (Or.inr (Or.inl (h'.trans h'')))
      · exact Or.inr (Or.inr (Or.inr (h'.trans h'')))
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
  · obtain ⟨d', hd', hud'⟩ := hmissT u a hua ha
    exact ⟨d', hd', hud'⟩
  · obtain ⟨d', hd', hvd'⟩ := hmissT v b hvb hb
    exact ⟨d', hd', hvd'⟩
  · refine ⟨p₂, q₂, M₂, L₂ - 1, hP₂, hM₂, hp₂0, hend₂, fun l hl hlM h' =>
      haft₂ l (by omega) hlM (hS'T h'), ?_⟩
    intro i hiF hi hci
    have hπT : c₂ i = π → (ends i).1 ∈ T := by
      intro hπ
      by_contra h1
      exact hcolF i hiF hi (hπout₂ i hi hπ h1)
    have hnin : ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) := by
      rintro ⟨h1, h2⟩
      exact hcolF i hiF hi ((hIn i hi h1 h2).trans hci)
    obtain ⟨l, hl, hlM, hql⟩ := he₃ i hi hci hπT hnin
    exact ⟨l, by omega, hlM, hql⟩
  · exact (Finset.ssubset_iff_of_subset hSS').mpr ⟨p L, hx'S', hx'S⟩
theorem A3State.false [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (huv : u ≠ v) (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : A3State ends s e α₀ δ j z π F₁ F₂ a₁ a₂ u v c S α) : False := by
  suffices key : ∀ N, ∀ (c : ι → Fin k) (S : Finset V) (α : Fin k),
      Fintype.card V - S.card ≤ N → ¬ A3State ends s e α₀ δ j z π F₁ F₂ a₁ a₂ u v c S α from
    key _ c S α le_rfl h
  intro N
  induction N with
  | zero =>
    intro c S α hN hS
    obtain ⟨c', S', α', hS', hlt⟩ :=
      hS.step hloop hdeg hno he hNB hEU hjn huv hR₁ hR₂ hdisj
    have h1 := Finset.card_lt_card hlt
    have h2 := Finset.card_le_univ S'
    omega
  | succ N ih =>
    intro c S α hN hS
    obtain ⟨c', S', α', hS', hlt⟩ :=
      hS.step hloop hdeg hno he hNB hEU hjn huv hR₁ hR₂ hdisj
    have h1 := Finset.card_lt_card hlt
    exact ih c' S' α' (by omega) hS'
end M_GoldbergSeymour_StageA3Iter

section M_GoldbergSeymour_StageA3Init
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
theorem kempeSwap_eq_left_of_mem {c : ι → Fin k} {a b : Fin k} {C : Set V} {i : ι}
    (h1 : (ends i).1 ∈ C) (h : kempeSwap ends c a b C i = a) : c i = b := by
  by_cases hcol : c i = a ∨ c i = b
  · rw [kempeSwap_mem_or hcol, if_pos h1, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
    exact h
  · rw [kempeSwap_of_not hcol] at h
    exact absurd (Or.inl h) hcol
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ} {z : V} {π : Fin k} {F₁ F₂ : Finset ι}
  {a₁ a₂ u v : V}
variable [ElemCloHyp ends s k e]
set_option maxHeartbeats 1000000 in
theorem A3State.init [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjN : j ≤ N)
    (hNn : N ≤ n) {c : ι → Fin k} (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N) {α' β : Fin k} {E : ℕ → V} {Eg : ℕ → ι}
    {ME : ℕ} (hE : IsExit ends s c α' β (stage ends s c e α₀ δ N) E Eg ME)
    (hα' : Misses ends s c (E 0) α')
    (hnoβ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w β)
    (hxj1 : 1 ≤ j → E 0 ∉ stage ends s c e α₀ δ (j - 1)) {r : ℕ}
    (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hxmin : ∀ m < r, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ j) m)
    (hzS : z ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hzπ : Misses ends s c z π)
    (hπα' : π ≠ α')
    (ha₁ : a₁ ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (ha₂ : a₂ ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (huT : u ∉ stage ends s c e α₀ δ N) (hvT : v ∉ stage ends s c e α₀ δ N)
    (hcolF : ∀ i ∈ F₁ ∪ F₂, i ∈ s →
      Allowed ends s c (layer ends s c (Wset ends s c e α₀ δ j) r) β (c i))
    (hinF : ∀ i ∈ F₁ ∪ F₂, i ∈ s → (ends i).1 ∈ stage ends s c e α₀ δ N →
      (ends i).2 ∈ stage ends s c e α₀ δ N → c i ≠ α')
    (houtF : ∀ i ∈ F₁ ∪ F₂, i ∈ s →
      ¬ ((ends i).1 ∈ stage ends s c e α₀ δ N ∧ (ends i).2 ∈ stage ends s c e α₀ δ N) →
      c i ≠ π)
    (huMiss : ∃ a, Allowed ends s c (layer ends s c (Wset ends s c e α₀ δ j) r) β a ∧
      Misses ends s c u a)
    (hvMiss : ∃ b, Allowed ends s c (layer ends s c (Wset ends s c e α₀ δ j) r) β b ∧
      Misses ends s c v b) :
    ∃ (c' : ι → Fin k) (S : Finset V) (α : Fin k),
      A3State ends s e α₀ δ j z π F₁ F₂ a₁ a₂ u v c' S α := by
  set W := Wset ends s c e α₀ δ j with hWdef
  set T := stage ends s c e α₀ δ N with hTdef
  set S₀ := layer ends s c W r with hS₀def
  have hS₀j : S₀ ⊆ stage ends s c e α₀ δ j := layer_Wset_subset_stage j r
  have hS₀T : S₀ ⊆ T := hS₀j.trans (stage_mono hjN)
  have hcl : Closed ends s c T := stage_closed N
  have hel : Elementary ends s c T :=
    elementary_stage hloop hdeg hno he hNB hc hadm hNn
  have hxT : E 0 ∈ T := hE.start
  have hzT : z ∈ T := hS₀T hzS
  have hα'β : α' ≠ β := fun h' => hnoβ _ hxT (h' ▸ hα')
  have hπβ : π ≠ β := fun h' => hnoβ _ hzT (h' ▸ hzπ)

  have hK₀ : KempeClosed ends s c α' π {w | w ∉ T} := hcl.kempeClosed_compl hxT hzT hα' hzπ
  set c₀ := kempeSwap ends c α' π {w | w ∉ T} with hc₀def
  have hc₀ : ProperOn ends s c₀ := hc.kempeSwap hK₀
  have hA₀ : AgreeAt ends s c c₀ T := agreeAt_kempeSwap_of_disjoint hK₀ (fun v hv h => h hv)
  have hE₀ : IsExit ends s c₀ π β T E Eg ME := hE.swap_out hcl hxT hα' hzT hzπ hα'β hπβ
  have hcl₀ : Closed ends s c₀ T := hA₀.closed_iff.mp hcl
  have hel₀ : Elementary ends s c₀ T := hA₀.elementary_iff.mp hel
  have hzπ₀ : Misses ends s c₀ z π := (hA₀.misses_iff hzT π).mp hzπ
  have hnoβ₀ : ∀ w ∈ T, ¬ Misses ends s c₀ w β :=
    fun w hw h' => hnoβ w hw ((hA₀.misses_iff hw β).mpr h')
  have hα'₀ : Misses ends s c₀ (E 0) α' := (hA₀.misses_iff hxT α').mp hα'

  obtain ⟨c₂, hc₂p, hAt₂, hIn₂, hxβ₂, hnoα'₂, huniq₂, -, hJ1, hE1T, hcol₂, hπout₂, hmiss₂,
    hxsame₂, -⟩ := exit_swap_two hc₀ hloop hcl₀ hel₀ hzT hzπ₀ hπβ hα'β hπα'.symm hnoβ₀ hE₀ hα'₀

  have hsame₂ : ∀ w ∈ T, ∀ d, d ≠ α' → d ≠ β →
      (Misses ends s c₂ w d ↔ Misses ends s c w d) := by
    intro w hw d h1 h2
    rw [hA₀.misses_iff hw d]
    by_cases hwx : w = E 0
    · subst hwx; exact hxsame₂ d h1 h2
    · exact (hAt₂.misses_iff (mem_erase.mpr ⟨hwx, hw⟩) d).symm
  have hzπ₂ : Misses ends s c₂ z π := (hsame₂ z hzT π hπα' hπβ).mpr hzπ
  have hπuniq₂ : ∀ w ∈ T, Misses ends s c₂ w π → w = z := by
    intro w hw hwπ
    by_contra hwz
    exact hel w hw z hzT hwz π ((hsame₂ w hw π hπα' hπβ).mp hwπ) hzπ

  obtain ⟨c₃, p₂, q₂, M₂, L₂, hc₃p, hA₃, hP₂, hM₂, hp₂0, hend₂, hL₂1, hL₂M, -, -, haft₂,
    hcol₃, hmiss₃, he₃, -⟩ :=
    new_chain_swap hc₂p hloop hπα' hzT hzπ₂ hπuniq₂ hnoα'₂ huniq₂ hJ1 hxT hE1T
  have hsame : ∀ w ∈ T, ∀ d, d ≠ α' → d ≠ β →
      (Misses ends s c₃ w d ↔ Misses ends s c w d) := fun w hw d h1 h2 =>
    (hA₃.misses_iff hw d).symm.trans (hsame₂ w hw d h1 h2)
  have hAt : AgreeAt ends s c c₃ (T.erase (E 0)) :=
    (hA₀.trans hAt₂ _ (erase_subset _ _) Subset.rfl).trans hA₃ _ Subset.rfl (erase_subset _ _)
  have hIn : AgreeIn ends s c c₃ T := (hA₀.agreeIn.trans hIn₂).trans hA₃.agreeIn
  have hxβ₃ : Misses ends s c₃ (E 0) β := (hA₃.misses_iff hxT β).mp hxβ₂

  have hxj : E 0 ∈ stage ends s c e α₀ δ j := hS₀j hxr
  have hYsub : 1 ≤ j → stage ends s c e α₀ δ (j - 1) ⊆ T.erase (E 0) := fun hj1 w hw =>
    mem_erase.mpr ⟨fun h' => hxj1 hj1 (h' ▸ hw),
      stage_mono ((Nat.sub_le j 1).trans hjN) hw⟩
  have hInj : AgreeIn ends s c c₃ (stage ends s c e α₀ δ j) := fun i hi h1 h2 =>
    hIn i hi (stage_mono hjN h1) (stage_mono hjN h2)
  have hS : layer ends s c₃ (Wset ends s c₃ e α₀ δ j) r = S₀ := by
    have hr : 1 ≤ r → AgreeAt ends s c c₃ (layer ends s c W (r - 1)) := fun hr0 =>
      hAt.mono fun w hw => mem_erase.mpr ⟨fun h' => hxmin (r - 1) (by omega) (h' ▸ hw),
        hS₀T (layer_mono W (Nat.sub_le r 1) hw)⟩
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      rcases Nat.eq_zero_or_pos r with hr0 | hr0
      · subst hr0; rfl
      · exact layer_congr (hr hr0) r (by omega)
    · obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
      rcases Nat.eq_zero_or_pos r with hr0 | hr0
      · subst hr0
        exact wset_eq_of_agree hc hloop hc₃p hαE h7 hEU (hYsub hj1) hAt hInj
      · exact layer_wset_eq_of_agree hc hloop hc₃p hαE h7 hEU (hYsub hj1) hAt hInj (hr hr0) r
          (by omega)

  have hallowed : ∀ d, (Allowed ends s c S₀ β d ∨ d = π ∨ d = α' ∨ d = β) →
      Allowed ends s c₃ S₀ α' d := by
    rintro d (hA | rfl | rfl | rfl)
    · rcases hA with rfl | ⟨w, hw, hwd⟩
      · exact Or.inr ⟨E 0, hxr, hxβ₃⟩
      · by_cases hd : d = α'
        · exact Or.inl hd
        · have hdβ : d ≠ β := fun h' => hnoβ w (hS₀T hw) (h' ▸ hwd)
          exact Or.inr ⟨w, hw, (hsame w (hS₀T hw) d hd hdβ).mpr hwd⟩
    · exact Or.inr ⟨z, hzS, (hsame z hzT _ hπα' hπβ).mpr hzπ⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨E 0, hxr, hxβ₃⟩
  have hmissT : ∀ x d, Misses ends s c x d → Allowed ends s c S₀ β d →
      ∃ d', Allowed ends s c₃ S₀ α' d' ∧ Misses ends s c₃ x d' := by
    intro x d hxd hd
    obtain ⟨d₀, hd₀, hx₀⟩ := Misses.kempeSwap_exists hK₀ hxd
    obtain ⟨d₁, hd₁, hx₁⟩ := hmiss₂ x d₀ hx₀
    obtain ⟨d₂, hd₂, hx₂⟩ := hmiss₃ x d₁ hx₁
    refine ⟨d₂, hallowed d₂ ?_, hx₂⟩
    rcases hd₂ with h2 | h2 | h2
    · rcases hd₁ with h1 | h1 | h1 | h1
      · rcases hd₀ with h0 | h0 | h0
        · exact Or.inl (by rw [h2, h1, h0]; exact hd)
        · exact Or.inr (Or.inr (Or.inl (h2.trans (h1.trans h0))))
        · exact Or.inr (Or.inl (h2.trans (h1.trans h0)))
      · exact Or.inr (Or.inl (h2.trans h1))
      · exact Or.inr (Or.inr (Or.inl (h2.trans h1)))
      · exact Or.inr (Or.inr (Or.inr (h2.trans h1)))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h2))

  have hadm₃ : Adm ends s e c₃ α₀ j := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · exact Or.inl hj0
    obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
    have hends : endsSet ends e ⊆ T.erase (E 0) :=
      (endsSet_subset_stage (j - 1)).trans (hYsub hj1)
    have hαE₃ : MissEnd ends s c₃ e α₀ := by
      rcases hαE with h' | h'
      · exact Or.inl ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
      · exact Or.inr ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
    have hbase : clo ends s c₃ (endsSet ends e) = clo ends s c (endsSet ends e) :=
      clo_congr (stage_closed 0) (endsSet_subset_stage 0)
        (hAt.mono ((stage_mono (Nat.zero_le _)).trans (hYsub hj1)))
    exact Or.inr ⟨hαE₃, hbase ▸ h7⟩
  refine ⟨c₃, layer ends s c₃ (Wset ends s c₃ e α₀ δ j) r, α', ⟨hc₃p, hadm₃,
    ⟨r, rfl⟩, hS ▸ hzS, (hsame z hzT _ hπα' hπβ).mpr hzπ, hπα', hS ▸ ha₁, hS ▸ ha₂,
    hS ▸ fun h' => huT (hS₀T h'), hS ▸ fun h' => hvT (hS₀T h'), ?_, ?_, ?_, ?_⟩⟩
  · rw [hS]
    intro i hiF hi
    apply hallowed
    rcases hcol₃ i with h3 | h3 | h3
    · rcases hcol₂ i with h2 | h2 | h2 | h2
      · rcases kempeSwap_col_cases (ends := ends) (c := c) (a := α') (b := π)
          (C := {w | w ∉ T}) i with h0 | h0 | h0
        · have h0' : c₀ i = c i := h0
          exact Or.inl (by rw [h3, h2, h0']; exact hcolF i hiF hi)
        · exact Or.inr (Or.inr (Or.inl (h3.trans (h2.trans h0))))
        · exact Or.inr (Or.inl (h3.trans (h2.trans h0)))
      · exact Or.inr (Or.inl (h3.trans h2))
      · exact Or.inr (Or.inr (Or.inl (h3.trans h2)))
      · exact Or.inr (Or.inr (Or.inr (h3.trans h2)))
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl h3))
  · rw [hS]
    obtain ⟨a, ha, hua⟩ := huMiss
    exact hmissT u a hua ha
  · rw [hS]
    obtain ⟨b, hb, hvb⟩ := hvMiss
    exact hmissT v b hvb hb
  · refine ⟨p₂, q₂, M₂, L₂ - 1, hP₂, hM₂, hp₂0, hend₂, fun l hl hlM h' =>
      haft₂ l (by omega) hlM (hS₀T (hS ▸ h')), ?_⟩
    intro i hiF hi hci
    have hπT : c₂ i = π → (ends i).1 ∈ T := by
      intro hπ
      by_contra h1
      have h0 : c₀ i = α' := hπout₂ i hi hπ h1
      have hcπ : c i = π := kempeSwap_eq_left_of_mem (show (ends i).1 ∈ {w | w ∉ T} from h1) h0
      exact houtF i hiF hi (fun h12 => h1 h12.1) hcπ
    have hnin : ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) := by
      rintro ⟨h1, h2⟩
      exact hinF i hiF hi h1 h2 ((hIn i hi h1 h2).trans hci)
    obtain ⟨l, hl, hlM, hql⟩ := he₃ i hi hci hπT hnin
    exact ⟨l, by omega, hlM, hql⟩
end M_GoldbergSeymour_StageA3Init

section M_GoldbergSeymour_StageA3Ear
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
theorem Reaches.mono {F G : Finset ι} {a u : V} (h : Reaches ends s F a u) (hFG : F ⊆ G) :
    Reaches ends s G a u := fun X ha hu => by
  obtain ⟨i, hiF, hi, hb⟩ := h X ha hu
  exact ⟨i, hFG hiF, hi, hb⟩
theorem Reaches.trans {F G : Finset ι} {a b u : V} (h₁ : Reaches ends s F a b)
    (h₂ : Reaches ends s G b u) : Reaches ends s (F ∪ G) a u := fun X ha hu => by
  by_cases hb : b ∈ X
  · exact (h₂.mono subset_union_right) X hb hu
  · exact (h₁.mono subset_union_left) X ha hb
theorem Reaches.symm {F : Finset ι} {a u : V} (h : Reaches ends s F a u) :
    Reaches ends s F u a := fun X hu ha => by
  obtain ⟨i, hiF, hi, hb⟩ := h (univ \ X) (by simpa using ha) (by simpa using hu)
  refine ⟨i, hiF, hi, ?_⟩
  unfold IsBoundary at hb ⊢
  simp only [mem_sdiff, mem_univ, true_and] at hb
  tauto
theorem IsChainPath.reaches_seg {a b : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) {lo hi : ℕ} (hlh : lo ≤ hi) (hhm : hi ≤ m) :
    Reaches ends s ((Icc (lo + 1) hi).image g) (x lo) (x hi) := by
  intro X hlo hhi
  have hex : ∃ n, lo ≤ n ∧ x n ∉ X := ⟨hi, hlh, hhi⟩
  obtain ⟨n, ⟨hln, hn⟩, hmin⟩ : ∃ n, (lo ≤ n ∧ x n ∉ X) ∧ ∀ n' < n, ¬ (lo ≤ n' ∧ x n' ∉ X) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n' h => Nat.find_min hex h⟩
  have hnhi : n ≤ hi := by
    by_contra h
    exact hmin hi (by omega) ⟨hlh, hhi⟩
  have hlon : lo < n := by
    rcases Nat.lt_or_ge lo n with h | h
    · exact h
    · exact absurd (show n = lo by omega ▸ hlo) hn
  have hprev : x (n - 1) ∈ X := by
    by_contra h
    exact hmin (n - 1) (by omega) ⟨by omega, h⟩
  refine ⟨g n, mem_image.mpr ⟨n, mem_Icc.mpr ⟨by omega, hnhi⟩, rfl⟩,
    hP.mem n (by omega) (by omega), ?_⟩
  rcases hP.joins n (by omega) (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inr ⟨by rw [e1]; exact hn, by rw [e2]; exact hprev⟩
  · exact Or.inl ⟨by rw [e1]; exact hprev, by rw [e2]; exact hn⟩
theorem IsChainPath.mem_start_of_kempeClosed {a b : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) {C : Set V} (hC : KempeClosed ends s c a b C) :
    ∀ l ≤ m, x l ∈ C → x 0 ∈ C := by
  intro l
  induction l with
  | zero => exact fun _ h => h
  | succ l ih =>
    intro hl h
    apply ih (by omega)
    have hJ := hP.joins (l + 1) (by omega) hl
    have hK := hC _ (hP.mem (l + 1) (by omega) hl) (hP.col (l + 1) (by omega) hl)
    simp only [Nat.add_sub_cancel] at hJ
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2] at hK; exact hK.mp h
    · rw [e1, e2] at hK; exact hK.mpr h
theorem IsChainPath.edge_end_before {a b : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) {l : ℕ} (h1 : 1 ≤ l) (hl : l ≤ m) :
    ((ends (g l)).1 = x (l - 1) ∨ (ends (g l)).2 = x (l - 1)) ∧
      ((ends (g l)).1 = x l ∨ (ends (g l)).2 = x l) := by
  rcases hP.joins l h1 hl with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨Or.inr e2, Or.inl e1⟩
  · exact ⟨Or.inl e1, Or.inr e2⟩
theorem IsChainPath.ends_mem {a b : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) {l : ℕ} (h1 : 1 ≤ l) (hl : l ≤ m) :
    (ends (g l)).1 ∈ pathSet x m ∧ (ends (g l)).2 ∈ pathSet x m := by
  rcases hP.joins l h1 hl with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨⟨l, hl, e1.symm⟩, ⟨l - 1, by omega, e2.symm⟩⟩
  · exact ⟨⟨l - 1, by omega, e1.symm⟩, ⟨l, hl, e2.symm⟩⟩
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ} {z : V} {π : Fin k}
variable [ElemCloHyp ends s k e]
theorem ear_exit_core [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjN : j ≤ N)
    (hNn : N ≤ n) (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N) {α' β a : Fin k}
    {E : ℕ → V} {Eg : ℕ → ι} {ME : ℕ}
    (hE : IsExit ends s c α' β (stage ends s c e α₀ δ N) E Eg ME)
    (hα' : Misses ends s c (E 0) α')
    (hnoβ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w β)
    (hxj1 : 1 ≤ j → E 0 ∉ stage ends s c e α₀ δ (j - 1)) {r : ℕ}
    (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hxmin : ∀ m < r, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ j) m)
    (hzS : z ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hzπ : Misses ends s c z π)
    (hπα' : π ≠ α') (hπa : π ≠ a)
    (ha : ∃ w ∈ layer ends s c (Wset ends s c e α₀ δ j) r, Misses ends s c w a)
    {y u v : V} (hy : y ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (huT : u ∉ stage ends s c e α₀ δ N) (hvT : v ∉ stage ends s c e α₀ δ N) (huv : u ≠ v)
    {F₁ F₂ : Finset ι} (hR₁ : Reaches ends s F₁ (E 0) u) (hR₂ : Reaches ends s F₂ y v)
    (hdisj : Disjoint F₁ F₂)
    (hFcol : ∀ i ∈ F₁ ∪ F₂, i ∈ s → (c i = α' ∨ c i = β ∨ c i = a) ∧
      ((ends i).1 ∉ stage ends s c e α₀ δ N ∨ (ends i).2 ∉ stage ends s c e α₀ δ N))
    (hu : Misses ends s c u a ∨ Misses ends s c u β ∨ Misses ends s c u α')
    (hv : Misses ends s c v a ∨ Misses ends s c v β ∨ Misses ends s c v α') : False := by
  set S₀ := layer ends s c (Wset ends s c e α₀ δ j) r
  have hπβ : π ≠ β := fun h' =>
    hnoβ z ((layer_Wset_subset_stage j r).trans (stage_mono hjN) hzS) (h' ▸ hzπ)
  have hallow : ∀ d, (d = α' ∨ d = β ∨ d = a) → Allowed ends s c S₀ β d := by
    rintro d (rfl | rfl | rfl)
    · exact Or.inr ⟨E 0, hxr, hα'⟩
    · exact Or.inl rfl
    · exact Or.inr ha
  have hmiss : ∀ w, (Misses ends s c w a ∨ Misses ends s c w β ∨ Misses ends s c w α') →
      ∃ d, Allowed ends s c S₀ β d ∧ Misses ends s c w d := by
    rintro w (h | h | h)
    · exact ⟨a, hallow a (Or.inr (Or.inr rfl)), h⟩
    · exact ⟨β, hallow β (Or.inr (Or.inl rfl)), h⟩
    · exact ⟨α', hallow α' (Or.inl rfl), h⟩
  obtain ⟨c', S, α, hst⟩ := A3State.init (F₁ := F₁) (F₂ := F₂) (a₁ := E 0) (a₂ := y) hloop hdeg
    hno he hNB hEU hjN hNn hc hadm hE hα' hnoβ hxj1 hxr hxmin hzS hzπ hπα' hxr hy huT hvT
    (fun i hiF hi => hallow _ (hFcol i hiF hi).1)
    (fun i hiF hi h1 h2 h' => by
      rcases (hFcol i hiF hi).2 with h | h
      · exact h h1
      · exact h h2)
    (fun i hiF hi _ h' => by
      rcases (hFcol i hiF hi).1 with h | h | h
      · exact hπα' (h'.symm.trans h)
      · exact hπβ (h'.symm.trans h)
      · exact hπa (h'.symm.trans h))
    (hmiss u hu) (hmiss v hv)
  exact hst.false hloop hdeg hno he hNB hEU (hjN.trans hNn) huv hR₁ hR₂ hdisj
end M_GoldbergSeymour_StageA3Ear

section M_GoldbergSeymour_StageA3EarPaths
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ} {z : V} {π : Fin k}
variable [ElemCloHyp ends s k e]
set_option maxHeartbeats 1000000 in
theorem ear_exit_false [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjN : j ≤ N)
    (hNn : N ≤ n) (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N) {α' β a b : Fin k}
    {E : ℕ → V} {Eg : ℕ → ι} {ME : ℕ}
    (hE : IsExit ends s c α' β (stage ends s c e α₀ δ N) E Eg ME)
    (hα' : Misses ends s c (E 0) α')
    (hnoβ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w β)
    (hxj1 : 1 ≤ j → E 0 ∉ stage ends s c e α₀ δ (j - 1)) {r : ℕ}
    (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hxmin : ∀ m < r, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ j) m)
    (hzS : z ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hzπ : Misses ends s c z π)
    (hπα' : π ≠ α') (hπa : π ≠ a)
    (ha : ∃ w ∈ layer ends s c (Wset ends s c e α₀ δ j) r, Misses ends s c w a)
    {y : V} (hy : y ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hyx : y ≠ E 0)
    {D : ℕ → V} {Dg : ℕ → ι} {MD l₂ : ℕ} (hD : IsChainPath ends s c α' β D Dg MD)
    (hD0 : D 0 = y) (hl₂ : l₂ ≤ MD)
    (hDout : ∀ l, 1 ≤ l → l ≤ l₂ → D l ∉ stage ends s c e α₀ δ N)
    {P : ℕ → V} {Q : ℕ → ι} {MP : ℕ} (hP : IsChainPath ends s c a b P Q MP)
    (hb : b = α' ∨ b = β) (hP0 : MissAB ends s c a b (P 0)) (hPM : MissAB ends s c a b (P MP))
    (hPout : ∀ l ≤ MP, P l ∉ stage ends s c e α₀ δ N)
    {l₁ m₁ m₂ : ℕ} (hl₁ : l₁ ≤ ME) (hm₁ : m₁ ≤ MP) (hm₂ : m₂ ≤ MP) (hEP : E l₁ = P m₁)
    (hEfirst : ∀ l < l₁, E l ∉ pathSet P MP) (hDP : D l₂ = P m₂)
    (hDfirst : ∀ l < l₂, D l ∉ pathSet P MP) : False := by
  set T := stage ends s c e α₀ δ N with hTdef
  have hS₀T : layer ends s c (Wset ends s c e α₀ δ j) r ⊆ T :=
    (layer_Wset_subset_stage j r).trans (stage_mono hjN)

  have hKE : KempeClosed ends s c α' β (pathSet E ME) :=
    hE.path.kempeClosed hc hE.one_le (Or.inl hα') hE.last
  have hDE : ∀ l ≤ MD, D l ∉ pathSet E ME := by
    intro l hl h
    have h0 := hD.mem_start_of_kempeClosed hKE l hl h
    rw [hD0] at h0
    obtain ⟨l', hl', hl'y⟩ := mem_pathSet.mp h0
    rcases Nat.eq_zero_or_pos l' with rfl | hpos
    · exact hyx hl'y.symm
    · exact hE.out l' hpos hl' (hl'y ▸ hS₀T hy)
  have hm12 : m₁ ≠ m₂ := by
    intro h
    apply hDE l₂ hl₂
    rw [hDP, ← h, ← hEP]
    exact ⟨l₁, hl₁, rfl⟩

  have hEnD : ∀ l, 1 ≤ l → l ≤ l₁ → ∀ l', 1 ≤ l' → l' ≤ l₂ → Eg l ≠ Dg l' := by
    intro l h1 h2 l' h1' h2' heq
    have hm := hE.path.ends_mem h1 (h2.trans hl₁)
    rw [heq] at hm
    rcases (hD.edge_end_before h1' (h2'.trans hl₂)).2 with h | h
    · exact hDE l' (h2'.trans hl₂) (h ▸ hm.1)
    · exact hDE l' (h2'.trans hl₂) (h ▸ hm.2)
  have hEnP : ∀ l, 1 ≤ l → l ≤ l₁ → ∀ m, 1 ≤ m → m ≤ MP → Eg l ≠ Q m := by
    intro l h1 h2 m h1' h2' heq
    have hm := hP.ends_mem h1' h2'
    rw [← heq] at hm
    rcases (hE.path.edge_end_before h1 (h2.trans hl₁)).1 with h | h
    · exact hEfirst (l - 1) (by omega) (h ▸ hm.1)
    · exact hEfirst (l - 1) (by omega) (h ▸ hm.2)
  have hDnP : ∀ l, 1 ≤ l → l ≤ l₂ → ∀ m, 1 ≤ m → m ≤ MP → Dg l ≠ Q m := by
    intro l h1 h2 m h1' h2' heq
    have hm := hP.ends_mem h1' h2'
    rw [← heq] at hm
    rcases (hD.edge_end_before h1 (h2.trans hl₂)).1 with h | h
    · exact hDfirst (l - 1) (by omega) (h ▸ hm.1)
    · exact hDfirst (l - 1) (by omega) (h ▸ hm.2)

  have hcolE : ∀ l, 1 ≤ l → l ≤ l₁ → (c (Eg l) = α' ∨ c (Eg l) = β ∨ c (Eg l) = a) ∧
      ((ends (Eg l)).1 ∉ T ∨ (ends (Eg l)).2 ∉ T) := by
    intro l h1 h2
    refine ⟨?_, ?_⟩
    · rcases hE.path.col l h1 (h2.trans hl₁) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hout := hE.out l h1 (h2.trans hl₁)
      rcases (hE.path.edge_end_before h1 (h2.trans hl₁)).2 with h | h
      · exact Or.inl (h ▸ hout)
      · exact Or.inr (h ▸ hout)
  have hcolD : ∀ l, 1 ≤ l → l ≤ l₂ → (c (Dg l) = α' ∨ c (Dg l) = β ∨ c (Dg l) = a) ∧
      ((ends (Dg l)).1 ∉ T ∨ (ends (Dg l)).2 ∉ T) := by
    intro l h1 h2
    refine ⟨?_, ?_⟩
    · rcases hD.col l h1 (h2.trans hl₂) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hout := hDout l h1 h2
      rcases (hD.edge_end_before h1 (h2.trans hl₂)).2 with h | h
      · exact Or.inl (h ▸ hout)
      · exact Or.inr (h ▸ hout)
  have hcolP : ∀ m, 1 ≤ m → m ≤ MP → (c (Q m) = α' ∨ c (Q m) = β ∨ c (Q m) = a) ∧
      ((ends (Q m)).1 ∉ T ∨ (ends (Q m)).2 ∉ T) := by
    intro m h1 h2
    refine ⟨?_, ?_⟩
    · rcases hP.col m h1 h2 with h | h
      · exact Or.inr (Or.inr h)
      · rcases hb with rfl | rfl
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · have hout := hPout m h2
      rcases (hP.edge_end_before h1 h2).2 with h | h
      · exact Or.inl (h ▸ hout)
      · exact Or.inr (h ▸ hout)
  have hmissP : ∀ w, MissAB ends s c a b w →
      (Misses ends s c w a ∨ Misses ends s c w β ∨ Misses ends s c w α') := by
    intro w hw
    rcases hw with h | h
    · exact Or.inl h
    · rcases hb with rfl | rfl
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  set FE := (Icc (0 + 1) l₁).image Eg with hFE
  set FD := (Icc (0 + 1) l₂).image Dg with hFD
  have hRE : Reaches ends s FE (E 0) (P m₁) := hEP ▸ hE.path.reaches_seg (Nat.zero_le _) hl₁
  have hRD : Reaches ends s FD y (P m₂) := hD0 ▸ hDP ▸ hD.reaches_seg (Nat.zero_le _) hl₂

  have finish : ∀ (G₁ G₂ : Finset ℕ) (u v : V), (∀ m ∈ G₁, 1 ≤ m ∧ m ≤ MP) →
      (∀ m ∈ G₂, 1 ≤ m ∧ m ≤ MP) → (∀ m ∈ G₁, ∀ m' ∈ G₂, m ≠ m') →
      Reaches ends s (G₁.image Q) (P m₁) u → Reaches ends s (G₂.image Q) (P m₂) v →
      u ≠ v → u ∉ T → v ∉ T → MissAB ends s c a b u → MissAB ends s c a b v → False := by
    intro G₁ G₂ u v hG₁ hG₂ hG hR₁ hR₂ huv huT hvT hu hv
    refine ear_exit_core (F₁ := FE ∪ G₁.image Q) (F₂ := FD ∪ G₂.image Q) hloop hdeg hno he hNB
      hEU hjN hNn hc hadm hE hα' hnoβ hxj1 hxr hxmin hzS hzπ hπα' hπa ha hy huT hvT huv
      (hRE.trans hR₁) (hRD.trans hR₂) ?_ ?_ (hmissP u hu) (hmissP v hv)
    · rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      rw [mem_union, hFE, mem_image] at hi₁
      rw [mem_union, hFD, mem_image] at hi₂
      rcases hi₁ with ⟨l, hl, rfl⟩ | hi₁ <;> rcases hi₂ with ⟨l', hl', h'⟩ | hi₂
      · rw [mem_Icc] at hl hl'
        exact hEnD l hl.1 hl.2 l' hl'.1 hl'.2 h'.symm
      · obtain ⟨m, hm, h'⟩ := mem_image.mp hi₂
        rw [mem_Icc] at hl
        exact hEnP l hl.1 hl.2 m (hG₂ m hm).1 (hG₂ m hm).2 h'.symm
      · obtain ⟨m, hm, rfl⟩ := mem_image.mp hi₁
        rw [mem_Icc] at hl'
        exact hDnP l' hl'.1 hl'.2 m (hG₁ m hm).1 (hG₁ m hm).2 h'
      · obtain ⟨m, hm, rfl⟩ := mem_image.mp hi₁
        obtain ⟨m', hm', h'⟩ := mem_image.mp hi₂
        exact hG m hm m' hm' (hP.edge_inj (hG₁ m hm).1 (hG₁ m hm).2 (hG₂ m' hm').1
          (hG₂ m' hm').2 h'.symm)
    · intro i hiF _
      simp only [hFE, hFD, mem_union, mem_image, mem_Icc] at hiF
      rcases hiF with (⟨l, hl, rfl⟩ | ⟨m, hm, rfl⟩) | (⟨l, hl, rfl⟩ | ⟨m, hm, rfl⟩)
      · exact hcolE l hl.1 hl.2
      · exact hcolP m (hG₁ m hm).1 (hG₁ m hm).2
      · exact hcolD l hl.1 hl.2
      · exact hcolP m (hG₂ m hm).1 (hG₂ m hm).2
  have hP0M : P 0 ≠ P MP := fun h => by
    have := hP.inj 0 (Nat.zero_le _) MP le_rfl h
    omega
  rcases Nat.lt_or_gt_of_ne hm12 with hlt | hlt
  · refine finish (Icc (0 + 1) m₁) (Icc (m₂ + 1) MP) (P 0) (P MP) ?_ ?_ ?_
      (hP.reaches_seg (Nat.zero_le _) hm₁).symm (hP.reaches_seg hm₂ le_rfl) hP0M
      (hPout 0 (Nat.zero_le _)) (hPout MP le_rfl) hP0 hPM
    · intro m hm; rw [mem_Icc] at hm; omega
    · intro m hm; rw [mem_Icc] at hm; omega
    · intro m hm m' hm'; rw [mem_Icc] at hm hm'; omega
  · refine finish (Icc (m₁ + 1) MP) (Icc (0 + 1) m₂) (P MP) (P 0) ?_ ?_ ?_
      (hP.reaches_seg hm₁ le_rfl) (hP.reaches_seg (Nat.zero_le _) hm₂).symm hP0M.symm
      (hPout MP le_rfl) (hPout 0 (Nat.zero_le _)) hPM hP0
    · intro m hm; rw [mem_Icc] at hm; omega
    · intro m hm; rw [mem_Icc] at hm; omega
    · intro m hm m' hm'; rw [mem_Icc] at hm hm'; omega
end M_GoldbergSeymour_StageA3EarPaths

section M_GoldbergSeymour_StageSwapOut
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {T : Finset V} {p q : Fin k}
theorem kempeSwap_out_apply (hcl : Closed ends s c T) {u w : V} (hu : u ∈ T) (hw : w ∈ T)
    (hup : Misses ends s c u p) (hwq : Misses ends s c w q) {i : ι} (hi : i ∈ s)
    (h : (ends i).1 ∉ T ∨ (ends i).2 ∉ T) :
    ShannonColouring.kempeSwap ends c p q {v | v ∉ T} i = Equiv.swap p q (c i) := by
  by_cases hcol : c i = p ∨ c i = q
  · have hK := hcl.kempeClosed_compl hu hw hup hwq i hi hcol
    have h1 : (ends i).1 ∈ {v | v ∉ T} := by
      rcases h with h | h
      · exact h
      · exact hK.mpr h
    rw [kempeSwap_mem_or hcol, if_pos h1]
  · rw [kempeSwap_of_not hcol]
    push Not at hcol
    exact (Equiv.swap_apply_of_ne_of_ne hcol.1 hcol.2).symm
theorem Misses.swap_out (hcl : Closed ends s c T) {u w : V} (hu : u ∈ T) (hw : w ∈ T)
    (hup : Misses ends s c u p) (hwq : Misses ends s c w q) {x : V} (hx : x ∉ T) {d : Fin k}
    (h : Misses ends s c x d) :
    Misses ends s (ShannonColouring.kempeSwap ends c p q {v | v ∉ T}) x (Equiv.swap p q d) := by
  have hK := hcl.kempeClosed_compl hu hw hup hwq
  have := Misses.kempeSwap_image hK h
  rwa [if_pos (show x ∈ {v | v ∉ T} from hx)] at this
theorem MissAB.swap_out (hcl : Closed ends s c T) {u w : V} (hu : u ∈ T) (hw : w ∈ T)
    (hup : Misses ends s c u p) (hwq : Misses ends s c w q) {x : V} (hx : x ∉ T) {a b : Fin k}
    (h : MissAB ends s c a b x) :
    MissAB ends s (ShannonColouring.kempeSwap ends c p q {v | v ∉ T}) (Equiv.swap p q a) (Equiv.swap p q b) x := by
  rcases h with h | h
  · exact Or.inl (Misses.swap_out hcl hu hw hup hwq hx h)
  · exact Or.inr (Misses.swap_out hcl hu hw hup hwq hx h)
theorem IsChainPath.swap_out (hcl : Closed ends s c T) {u w : V} (hu : u ∈ T) (hw : w ∈ T)
    (hup : Misses ends s c u p) (hwq : Misses ends s c w q) {a b : Fin k} {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c a b x g m)
    (hout : ∀ l, 1 ≤ l → l ≤ m → (ends (g l)).1 ∉ T ∨ (ends (g l)).2 ∉ T) :
    IsChainPath ends s (ShannonColouring.kempeSwap ends c p q {v | v ∉ T}) (Equiv.swap p q a) (Equiv.swap p q b)
      x g m := by
  refine ⟨hP.inj, hP.mem, fun l h1 h2 => ?_, hP.joins⟩
  rw [kempeSwap_out_apply hcl hu hw hup hwq (hP.mem l h1 h2) (hout l h1 h2)]
  rcases hP.col l h1 h2 with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h])
theorem IsChainPath.out_of_tail {a b : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) (h : ∀ l, 1 ≤ l → l ≤ m → x l ∉ T) :
    ∀ l, 1 ≤ l → l ≤ m → (ends (g l)).1 ∉ T ∨ (ends (g l)).2 ∉ T := by
  intro l h1 h2
  rcases hP.joins l h1 h2 with ⟨e1, -⟩ | ⟨-, e2⟩
  · exact Or.inl (e1 ▸ h l h1 h2)
  · exact Or.inr (e2 ▸ h l h1 h2)
theorem IsExit.swap_out' (hcl : Closed ends s c T) {u w : V} (hu : u ∈ T) (hw : w ∈ T)
    (hup : Misses ends s c u p) (hwq : Misses ends s c w q) {a b : Fin k} {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hE : IsExit ends s c a b T x g m) :
    IsExit ends s (ShannonColouring.kempeSwap ends c p q {v | v ∉ T}) (Equiv.swap p q a) (Equiv.swap p q b) T
      x g m :=
  ⟨hE.one_le, hE.path.swap_out hcl hu hw hup hwq (hE.path.out_of_tail hE.out), hE.start, hE.out,
    hE.last.swap_out hcl hu hw hup hwq (hE.out m hE.one_le le_rfl)⟩
end M_GoldbergSeymour_StageSwapOut

section M_GoldbergSeymour_StageA3Pos
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable [ElemCloHyp ends s k e]
theorem stage_eq_of_agree_adm (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} {N : ℕ} (hadm : Adm ends s e c α₀ N)
    (hEU : ∀ i < N, ExitUniq ends s e k i)
    (hY : AgreeAt ends s c c' (stage ends s c e α₀ δ N)) :
    ∀ i ≤ N, stage ends s c' e α₀ δ i = stage ends s c e α₀ δ i := by
  rcases hadm with rfl | ⟨hα, h7⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact clo_congr (stage_closed 0) (endsSet_subset_stage 0) hY
  · exact stage_eq_of_agree hc hloop hα h7 hEU hY
theorem layer_eq_of_agreeT (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {N : ℕ} (hadm : Adm ends s e c α₀ N)
    (hEU : ∀ i < N, ExitUniq ends s e k i)
    (hY : AgreeAt ends s c c' (stage ends s c e α₀ δ N)) {j : ℕ} (hjN : j ≤ N) (r : ℕ) :
    layer ends s c' (Wset ends s c' e α₀ δ j) r = layer ends s c (Wset ends s c e α₀ δ j) r := by
  have hr : AgreeAt ends s c c' (layer ends s c (Wset ends s c e α₀ δ j) r) :=
    hY.mono ((layer_Wset_subset_stage j r).trans (stage_mono hjN))
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · exact layer_congr hr r (Nat.le_succ r)
  · obtain ⟨hα, h7⟩ := hadm.resolve_left (by omega)
    exact layer_wset_eq_of_agree hc hloop hc' hα h7 (fun i hi => hEU i (by omega))
      (stage_mono (by omega : j - 1 ≤ N)) hY (hY.mono (stage_mono hjN)).agreeIn hr r
      (Nat.le_succ r)
theorem exit_start_eq (hc : ProperOn ends s c) {N : ℕ} (hEU : ExitUniq ends s e k N)
    (hadm : Adm ends s e c α₀ N) {γ δ' : Fin k}
    (hγ : ∃ z ∈ stage ends s c e α₀ δ N, Misses ends s c z γ) {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι}
    {m₁ m₂ : ℕ} (hE₁ : IsExit ends s c γ δ' (stage ends s c e α₀ δ N) x₁ g₁ m₁)
    (hE₂ : IsExit ends s c γ δ' (stage ends s c e α₀ δ N) x₂ g₂ m₂) : x₁ 0 = x₂ 0 :=
  ((hE₁.eq_of_eq_end hc hE₂ (hEU c α₀ δ hc hadm γ δ' hγ _ _ _ _ _ _ hE₁ hE₂)).2 0
    (Nat.zero_le _)).1
theorem exists_missing_avoid [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s) {X : Finset V}
    (hel : Elementary ends s c X) (hends : endsSet ends e ⊆ X) (p q : Fin k) :
    ∃ d, d ≠ p ∧ d ≠ q ∧ ∃ w ∈ X, Misses ends s c w d := by
  have hu : (ends e).1 ∈ X := hends (by simp [endsSet])
  have hv : (ends e).2 ∈ X := hends (by simp [endsSet])
  obtain ⟨d₁, hd₁, hd₁p⟩ := exists_misses_ne hdeg he c (x := (ends e).1) (Or.inl rfl) p
  by_cases h1 : d₁ = q
  · subst h1
    obtain ⟨d₂, hd₂, hd₂q⟩ := exists_misses_ne hdeg he c (x := (ends e).1) (Or.inl rfl) d₁
    by_cases h2 : d₂ = p
    · subst h2
      obtain ⟨d₃, hd₃, hd₃p⟩ := exists_misses_ne hdeg he c (x := (ends e).2) (Or.inr rfl) d₂
      refine ⟨d₃, hd₃p, fun h => ?_, _, hv, hd₃⟩
      subst h
      exact hel _ hu _ hv (hloop e) _ hd₁ hd₃
    · exact ⟨d₂, h2, hd₂q, _, hu, hd₂⟩
  · exact ⟨d₁, hd₁p, h1, _, hu, hd₁⟩
end M_GoldbergSeymour_StageA3Pos

section M_GoldbergSeymour_StageA3Core
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable [ElemCloHyp ends s k e]
theorem Adm.of_agreeAt {c' : ι → Fin k} {N : ℕ} (hadm : Adm ends s e c α₀ N)
    (hA : AgreeAt ends s c c' (stage ends s c e α₀ δ N)) : Adm ends s e c' α₀ N := by
  rcases hadm with h | ⟨hα, h7⟩
  · exact Or.inl h
  have hends : endsSet ends e ⊆ stage ends s c e α₀ δ N := endsSet_subset_stage N
  refine Or.inr ⟨?_, ?_⟩
  · rcases hα with h | h
    · exact Or.inl ((hA.misses_iff (hends (by simp [endsSet])) α₀).mp h)
    · exact Or.inr ((hA.misses_iff (hends (by simp [endsSet])) α₀).mp h)
  · rw [clo_congr (stage_closed 0) (endsSet_subset_stage 0)
      (hA.mono (stage_mono (Nat.zero_le N)))]
    exact h7
theorem endsSet_subset_Wset (j : ℕ) : endsSet ends e ⊆ Wset ends s c e α₀ δ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact Subset.rfl
  · exact (endsSet_subset_stage (j - 1)).trans (stage_pred_subset_Wset hj)
set_option maxHeartbeats 4000000 in
theorem a3_tail [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hNn : N ≤ n) (hEUall : ∀ i ≤ N, ExitUniq ends s e k i)
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N) {γ δ' α β : Fin k}
    (hγ : ∃ z ∈ stage ends s c e α₀ δ N, Misses ends s c z γ)
    (hnoδ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w δ')
    (hαT : ∃ w ∈ stage ends s c e α₀ δ N, Misses ends s c w α) (hαγ : α ≠ γ)
    {P : ℕ → V} {Q : ℕ → ι} {MP : ℕ} (hP : IsChainPath ends s c α β P Q MP)
    (hP0 : MissAB ends s c α β (P 0)) (hPM : MissAB ends s c α β (P MP))
    (hPout : ∀ l ≤ MP, P l ∉ stage ends s c e α₀ δ N) (hβ : β = γ ∨ β = δ')
    {E : ℕ → V} {Eg : ℕ → ι} {ME : ℕ}
    (hE : IsExit ends s c γ δ' (stage ends s c e α₀ δ N) E Eg ME) {y : V} (hxy : E 0 ≠ y)
    {jx rx : ℕ} (hjx : jx ≤ N) (hxj1 : 1 ≤ jx → E 0 ∉ stage ends s c e α₀ δ (jx - 1))
    (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ jx) rx)
    (hxmin : ∀ m < rx, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ jx) m)
    (hy : y ∈ layer ends s c (Wset ends s c e α₀ δ jx) rx)
    {l₁ m₁ : ℕ} (hl₁ : l₁ ≤ ME) (hm₁ : m₁ ≤ MP) (hEP : E l₁ = P m₁)
    (hEfirst : ∀ l < l₁, E l ∉ pathSet P MP)
    {D : ℕ → V} {Dg : ℕ → ι} {l₂ m₂ : ℕ} (hD : IsChainPath ends s c γ δ' D Dg l₂) (hD0 : D 0 = y)
    (hDout : ∀ l, 1 ≤ l → l ≤ l₂ → D l ∉ stage ends s c e α₀ δ N) (hm₂ : m₂ ≤ MP)
    (hDP : D l₂ = P m₂) (hDfirst : ∀ l < l₂, D l ∉ pathSet P MP) : False := by
  set T := stage ends s c e α₀ δ N with hTdef
  set S₀ := layer ends s c (Wset ends s c e α₀ δ jx) rx with hS₀def
  have hcl : Closed ends s c T := stage_closed N
  have hel : Elementary ends s c T := elementary_stage hloop hdeg hno he hNB hc hadm hNn
  have hS₀T : S₀ ⊆ T := (layer_Wset_subset_stage jx rx).trans (stage_mono hjx)
  have helS : Elementary ends s c S₀ := fun a ha b hb => hel a (hS₀T ha) b (hS₀T hb)
  have hendsS : endsSet ends e ⊆ S₀ := (endsSet_subset_Wset jx).trans (subset_layer _ rx)
  have hxT : E 0 ∈ T := hE.start
  obtain ⟨z, hzT, hzγ⟩ := hγ
  have hγδ : γ ≠ δ' := fun h => hnoδ z hzT (h ▸ hzγ)
  obtain ⟨γ', hxγ'⟩ := exists_misses hdeg s c (E 0)
  have hγ'δ : γ' ≠ δ' := fun h => hnoδ _ hxT (h ▸ hxγ')
  have hPout' : ∀ l, 1 ≤ l → l ≤ MP → P l ∉ T := fun l _ h2 => hPout l h2

  set c₁ := kempeSwap ends c γ γ' {w | w ∉ T} with hc₁def
  have hK₁ : KempeClosed ends s c γ γ' {w | w ∉ T} := hcl.kempeClosed_compl hzT hxT hzγ hxγ'
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hA₁ : AgreeAt ends s c c₁ T := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hcl₁ : Closed ends s c₁ T := hA₁.closed_iff.mp hcl
  set σ₁ := Equiv.swap γ γ' with hσ₁
  have hσ₁γ : σ₁ γ = γ' := Equiv.swap_apply_left _ _
  have hσ₁δ : σ₁ δ' = δ' := Equiv.swap_apply_of_ne_of_ne hγδ.symm hγ'δ.symm
  have hE₁ := hE.swap_out' hcl hzT hxT hzγ hxγ'
  rw [hσ₁γ, hσ₁δ] at hE₁
  have hD₁ := hD.swap_out hcl hzT hxT hzγ hxγ' (hD.out_of_tail hDout)
  rw [← hσ₁, hσ₁γ, hσ₁δ] at hD₁
  have hP₁ := hP.swap_out hcl hzT hxT hzγ hxγ' (hP.out_of_tail hPout')
  have hP0₁ := hP0.swap_out hcl hzT hxT hzγ hxγ' (hPout 0 (Nat.zero_le _))
  have hPM₁ := hPM.swap_out hcl hzT hxT hzγ hxγ' (hPout MP le_rfl)
  set a₁ := σ₁ α with ha₁def
  set b₁ := σ₁ β with hb₁def
  have ha₁γ' : a₁ ≠ γ' := by
    rw [← hσ₁γ]; exact fun h => hαγ (σ₁.injective h)
  have hb₁ : b₁ = γ' ∨ b₁ = δ' := by
    rcases hβ with h | h
    · left; rw [hb₁def, h, hσ₁γ]
    · right; rw [hb₁def, h, hσ₁δ]
  have ha₁T : ∃ w ∈ T, Misses ends s c₁ w a₁ := by
    obtain ⟨w, hwT, hwα⟩ := hαT
    by_cases hαγ' : α = γ'
    · refine ⟨z, hzT, (hA₁.misses_iff hzT _).mp ?_⟩
      rw [ha₁def, hαγ', hσ₁, Equiv.swap_apply_right]; exact hzγ
    · refine ⟨w, hwT, (hA₁.misses_iff hwT _).mp ?_⟩
      rw [ha₁def, hσ₁, Equiv.swap_apply_of_ne_of_ne hαγ hαγ']; exact hwα

  obtain ⟨α', hα'γ', hα'S, ha₁α'⟩ : ∃ α', α' ≠ γ' ∧ (∃ w ∈ S₀, Misses ends s c w α') ∧
      ((∃ w ∈ S₀, Misses ends s c w a₁) → α' = a₁) := by
    by_cases h : ∃ w ∈ S₀, Misses ends s c w a₁
    · exact ⟨a₁, ha₁γ', h, fun _ => rfl⟩
    · obtain ⟨d, hd, -, hdS⟩ := exists_missing_avoid hloop hdeg he helS hendsS γ' γ'
      exact ⟨d, hd, hdS, fun h' => absurd h' h⟩
  obtain ⟨wα, hwαS, hwα⟩ := hα'S
  have hwα₁ : Misses ends s c₁ wα α' := (hA₁.misses_iff (hS₀T hwαS) _).mp hwα
  obtain ⟨wa, hwaT, hwa⟩ := ha₁T

  set c₂ := kempeSwap ends c₁ a₁ α' {w | w ∉ T} with hc₂def
  have hK₂ : KempeClosed ends s c₁ a₁ α' {w | w ∉ T} :=
    hcl₁.kempeClosed_compl hwaT (hS₀T hwαS) hwa hwα₁
  have hc₂ : ProperOn ends s c₂ := hc₁.kempeSwap hK₂
  have hA₂ : AgreeAt ends s c c₂ T :=
    hA₁.trans (agreeAt_kempeSwap_of_disjoint hK₂ (fun v hv h => h hv)) T Subset.rfl Subset.rfl
  have hnoδ₁ : ∀ w ∈ T, ¬ Misses ends s c₁ w δ' :=
    fun w hw h => hnoδ w hw ((hA₁.misses_iff hw δ').mpr h)
  set σ₂ := Equiv.swap a₁ α' with hσ₂
  have ha₁δ : a₁ ≠ δ' := fun h => hnoδ₁ wa hwaT (h ▸ hwa)
  have hα'δ : α' ≠ δ' := fun h => hnoδ wα (hS₀T hwαS) (h ▸ hwα)
  have hσ₂γ : σ₂ γ' = γ' := Equiv.swap_apply_of_ne_of_ne ha₁γ'.symm hα'γ'.symm
  have hσ₂δ : σ₂ δ' = δ' := Equiv.swap_apply_of_ne_of_ne ha₁δ.symm hα'δ.symm
  have hσ₂a : σ₂ a₁ = α' := Equiv.swap_apply_left _ _
  have hE₂ := hE₁.swap_out' hcl₁ hwaT (hS₀T hwαS) hwa hwα₁
  rw [← hσ₂, hσ₂γ, hσ₂δ] at hE₂
  have hD₂ := hD₁.swap_out hcl₁ hwaT (hS₀T hwαS) hwa hwα₁ (hD₁.out_of_tail hDout)
  rw [← hσ₂, hσ₂γ, hσ₂δ] at hD₂
  have hP₂ := hP₁.swap_out hcl₁ hwaT (hS₀T hwαS) hwa hwα₁ (hP₁.out_of_tail hPout')
  have hP0₂ := hP0₁.swap_out hcl₁ hwaT (hS₀T hwαS) hwa hwα₁ (hPout 0 (Nat.zero_le _))
  have hPM₂ := hPM₁.swap_out hcl₁ hwaT (hS₀T hwαS) hwa hwα₁ (hPout MP le_rfl)
  rw [hσ₂a] at hP₂ hP0₂ hPM₂
  have hb₂ : σ₂ b₁ = γ' ∨ σ₂ b₁ = δ' := by
    rcases hb₁ with h | h
    · left; rw [h, hσ₂γ]
    · right; rw [h, hσ₂δ]

  obtain ⟨π, hπγ', hπα', z', hz'S, hz'π⟩ := exists_missing_avoid hloop hdeg he helS hendsS γ' α'

  have hEU : ∀ i < N, ExitUniq ends s e k i := fun i hi => hEUall i hi.le
  have hst : ∀ i ≤ N, stage ends s c₂ e α₀ δ i = stage ends s c e α₀ δ i :=
    stage_eq_of_agree_adm hc hloop hadm hEU hA₂
  have hT₂ : stage ends s c₂ e α₀ δ N = T := hst N le_rfl
  have hL : ∀ m, layer ends s c₂ (Wset ends s c₂ e α₀ δ jx) m =
      layer ends s c (Wset ends s c e α₀ δ jx) m :=
    fun m => layer_eq_of_agreeT hc hloop hc₂ hadm hEU hA₂ hjx m
  have hadm₂ : Adm ends s e c₂ α₀ N := hadm.of_agreeAt hA₂
  have hmiss₂ : ∀ w ∈ T, ∀ d, Misses ends s c w d → Misses ends s c₂ w d :=
    fun w hw d h => (hA₂.misses_iff hw d).mp h
  refine ear_exit_false (c := c₂) (z := z') (π := π) (j := jx) (N := N) (δ := δ) (α₀ := α₀)
    (e := e) hloop hdeg hno he hNB (fun i hi => hEUall i (by omega)) hjx hNn hc₂ hadm₂
    (by rw [hT₂]; exact hE₂) (hmiss₂ _ hxT _ hxγ')
    (by rw [hT₂]; exact fun w hw h => hnoδ w hw ((hA₂.misses_iff hw δ').mpr h))
    (fun h1 => by rw [hst _ (by omega)]; exact hxj1 h1)
    (by rw [hL]; exact hxr) (fun m hm => by rw [hL]; exact hxmin m hm)
    (by rw [hL]; exact hz'S) (hmiss₂ _ (hS₀T hz'S) _ hz'π) hπγ' hπα'
    ⟨wα, by rw [hL]; exact hwαS, hmiss₂ _ (hS₀T hwαS) _ hwα⟩
    (by rw [hL]; exact hy) (Ne.symm hxy) hD₂ hD0 le_rfl
    (by rw [hT₂]; exact hDout) hP₂ hb₂ hP0₂ hPM₂ (by rw [hT₂]; exact hPout)
    hl₁ hm₁ hm₂ hEP hEfirst hDP hDfirst
end M_GoldbergSeymour_StageA3Core

section M_GoldbergSeymour_PathWalk
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
structure IsWalk (ends : ι → V × V) (s : Finset ι) (x : ℕ → V) (g : ℕ → ι) (m : ℕ) : Prop where
  mem : ∀ l, 1 ≤ l → l ≤ m → g l ∈ s
  joins : ∀ l, 1 ≤ l → l ≤ m → Joins ends (g l) (x l) (x (l - 1))
theorem IsChainPath.isWalk {a b : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) : IsWalk ends s x g m :=
  ⟨hP.mem, hP.joins⟩
noncomputable def segE (g : ℕ → ι) (lo hi : ℕ) : Finset ι := (Icc (lo + 1) hi).image g
theorem mem_segE {g : ℕ → ι} {lo hi : ℕ} {i : ι} :
    i ∈ segE g lo hi ↔ ∃ l, lo + 1 ≤ l ∧ l ≤ hi ∧ g l = i := by
  simp [segE, and_assoc]
theorem IsWalk.reaches_seg {x : ℕ → V} {g : ℕ → ι} {m : ℕ} [Fintype V]
    (hW : IsWalk ends s x g m) {lo hi : ℕ} (hlh : lo ≤ hi) (hhm : hi ≤ m) :
    Reaches ends s (segE g lo hi) (x lo) (x hi) := by
  intro X hlo hhi
  have hex : ∃ n, lo ≤ n ∧ x n ∉ X := ⟨hi, hlh, hhi⟩
  obtain ⟨n, ⟨hln, hn⟩, hmin⟩ : ∃ n, (lo ≤ n ∧ x n ∉ X) ∧ ∀ n' < n, ¬ (lo ≤ n' ∧ x n' ∉ X) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n' h => Nat.find_min hex h⟩
  have hnhi : n ≤ hi := by
    by_contra h
    exact hmin hi (by omega) ⟨hlh, hhi⟩
  have hlon : lo < n := by
    rcases Nat.lt_or_ge lo n with h | h
    · exact h
    · exact absurd (show n = lo by omega ▸ hlo) hn
  have hprev : x (n - 1) ∈ X := by
    by_contra h
    exact hmin (n - 1) (by omega) ⟨by omega, h⟩
  refine ⟨g n, mem_segE.mpr ⟨n, by omega, hnhi, rfl⟩, hW.mem n (by omega) (by omega), ?_⟩
  rcases hW.joins n (by omega) (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inr ⟨by rw [e1]; exact hn, by rw [e2]; exact hprev⟩
  · exact Or.inl ⟨by rw [e1]; exact hprev, by rw [e2]; exact hn⟩
theorem IsWalk.ends_at {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hW : IsWalk ends s x g m) {l : ℕ}
    (h1 : 1 ≤ l) (hl : l ≤ m) :
    ((ends (g l)).1 = x (l - 1) ∧ (ends (g l)).2 = x l) ∨
      ((ends (g l)).1 = x l ∧ (ends (g l)).2 = x (l - 1)) := by
  rcases hW.joins l h1 hl with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inr ⟨e1, e2⟩
  · exact Or.inl ⟨e1, e2⟩
theorem IsWalk.rev {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hW : IsWalk ends s x g m) :
    IsWalk ends s (fun l => x (m - l)) (fun l => g (m + 1 - l)) m := by
  refine ⟨fun l h1 hl => hW.mem _ (by omega) (by omega), fun l h1 hl => ?_⟩
  have hJ := hW.joins (m + 1 - l) (by omega) (by omega)
  have e1 : m + 1 - l - 1 = m - l := by omega
  have e2 : m + 1 - l = m - (l - 1) := by omega
  rw [e1] at hJ
  show Joins ends (g (m + 1 - l)) (x (m - l)) (x (m - (l - 1)))
  rw [← e2]
  exact hJ.symm
theorem IsWalk.append {x y : ℕ → V} {g h : ℕ → ι} {m n : ℕ} (hW : IsWalk ends s x g m)
    (hW' : IsWalk ends s y h n) (hxy : x m = y 0) :
    IsWalk ends s (fun l => if l ≤ m then x l else y (l - m))
      (fun l => if l ≤ m then g l else h (l - m)) (m + n) := by
  refine ⟨fun l h1 hl => ?_, fun l h1 hl => ?_⟩
  · by_cases hlm : l ≤ m
    · rw [if_pos hlm]; exact hW.mem l h1 hlm
    · rw [if_neg hlm]; exact hW'.mem (l - m) (by omega) (by omega)
  · by_cases hlm : l ≤ m
    · have hl1 : l - 1 ≤ m := by omega
      rw [if_pos hlm, if_pos hlm, if_pos hl1]; exact hW.joins l h1 hlm
    · have hJ := hW'.joins (l - m) (by omega) (by omega)
      show Joins ends (if l ≤ m then g l else h (l - m)) (if l ≤ m then x l else y (l - m))
        (if l - 1 ≤ m then x (l - 1) else y (l - 1 - m))
      rw [if_neg hlm, if_neg hlm]
      by_cases hl1 : l - 1 ≤ m
      · have hl1' : l - 1 = m := by omega
        rw [if_pos hl1]
        rw [hl1', hxy]
        have : l - m - 1 = 0 := by omega
        rw [this] at hJ
        exact hJ
      · rw [if_neg hl1]
        have : l - 1 - m = l - m - 1 := by omega
        rw [this]
        exact hJ
end M_GoldbergSeymour_PathWalk

section M_GoldbergSeymour_PathSplice
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι}
omit [Fintype V] in
theorem IsWalk.end_cases {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hW : IsWalk ends s x g m) {l : ℕ}
    (h1 : 1 ≤ l) (hl : l ≤ m) {y : V} (hy : (ends (g l)).1 = y ∨ (ends (g l)).2 = y) :
    y = x (l - 1) ∨ y = x l := by
  rcases hW.ends_at h1 hl with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hy with h | h
  · exact Or.inl (h ▸ e1)
  · exact Or.inr (h ▸ e2)
  · exact Or.inr (h ▸ e1)
  · exact Or.inl (h ▸ e2)
omit [Fintype V] in
theorem IsWalk.end_right {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hW : IsWalk ends s x g m) {l : ℕ}
    (h1 : 1 ≤ l) (hl : l ≤ m) : (ends (g l)).1 = x l ∨ (ends (g l)).2 = x l := by
  rcases hW.ends_at h1 hl with ⟨_, e2⟩ | ⟨e1, _⟩
  · exact Or.inr e2
  · exact Or.inl e1
omit [Fintype V] in
theorem IsWalk.end_left {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hW : IsWalk ends s x g m) {l : ℕ}
    (h1 : 1 ≤ l) (hl : l ≤ m) : (ends (g l)).1 = x (l - 1) ∨ (ends (g l)).2 = x (l - 1) := by
  rcases hW.ends_at h1 hl with ⟨e1, _⟩ | ⟨_, e2⟩
  · exact Or.inl e1
  · exact Or.inr e2
theorem walk_tail {p : ℕ → V} {q : ℕ → ι} {M Lx : ℕ} (hP : IsWalk ends s p q M) (hLM : Lx ≤ M)
    {T : Finset V} (hout : ∀ n, Lx < n → n ≤ M → p n ∉ T) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hW : IsWalk ends s x g m) (h0 : x 0 ∈ T) (hm : x m ∉ T)
    (hbd : ∀ l, 1 ≤ l → l ≤ m → IsBoundary ends T (g l) → ∃ l', 1 ≤ l' ∧ l' ≤ M ∧ q l' = g l) :
    ∃ t n, t ≤ m ∧ n ≤ Lx ∧ x t = p n ∧ (∀ l, t < l → l ≤ m → x l ∉ T) ∧
      (∀ l, t < l → l ≤ m → ∀ n' ≤ Lx, x l ≠ p n') := by

  set tl := Nat.findGreatest (fun t => x t ∈ T) m with htl
  have htlT : x tl ∈ T := Nat.findGreatest_spec (P := fun t => x t ∈ T) (Nat.zero_le m) h0
  have htlm : tl ≤ m := Nat.findGreatest_le m
  have hafter : ∀ l, tl < l → l ≤ m → x l ∉ T := fun l h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  have htlm' : tl < m := by
    rcases Nat.lt_or_ge tl m with h | h
    · exact h
    · exact absurd (show tl = m by omega ▸ htlT) hm

  have hb : IsBoundary ends T (g (tl + 1)) := by
    have hJ := hW.joins (tl + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hJ
    have h1 := hafter (tl + 1) (by omega) (by omega)
    unfold IsBoundary
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, htlT⟩
    · left; rw [e1, e2]; exact ⟨htlT, h1⟩
  obtain ⟨l', hl'1, hl'M, hq⟩ := hbd (tl + 1) (by omega) (by omega) hb
  have hend : (ends (q l')).1 = x tl ∨ (ends (q l')).2 = x tl := by
    rw [hq]; simpa using hW.end_left (l := tl + 1) (by omega) (by omega)
  have hA : ∃ n ≤ Lx, x tl = p n := by
    rcases hP.end_cases hl'1 hl'M hend with h | h
    · refine ⟨l' - 1, ?_, h⟩
      by_contra hc
      exact hout (l' - 1) (by omega) (by omega) (h ▸ htlT)
    · refine ⟨l', ?_, h⟩
      by_contra hc
      exact hout l' (by omega) hl'M (h ▸ htlT)

  set ts := Nat.findGreatest (fun t => ∃ n ≤ Lx, x t = p n) m with hts
  have htsA : ∃ n ≤ Lx, x ts = p n :=
    Nat.findGreatest_spec (P := fun t => ∃ n ≤ Lx, x t = p n) htlm hA
  have htsm : ts ≤ m := Nat.findGreatest_le m
  have htlts : tl ≤ ts := Nat.le_findGreatest htlm hA
  obtain ⟨n, hn, hxn⟩ := htsA
  refine ⟨ts, n, htsm, hn, hxn, fun l h1 h2 => hafter l (by omega) h2, fun l h1 h2 n' hn' h => ?_⟩
  exact Nat.findGreatest_is_greatest (P := fun t => ∃ n ≤ Lx, x t = p n) h1 h2 ⟨n', hn', h⟩
theorem splice_two {p : ℕ → V} {q : ℕ → ι} {M Lx : ℕ} (hP : IsWalk ends s p q M)
    (hqinj : ∀ a b, 1 ≤ a → a ≤ M → 1 ≤ b → b ≤ M → q a = q b → a = b) (hLM : Lx ≤ M)
    {T : Finset V} (hout : ∀ n, Lx < n → n ≤ M → p n ∉ T) {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι}
    {m₁ m₂ : ℕ} (hW₁ : IsWalk ends s x₁ g₁ m₁) (hW₂ : IsWalk ends s x₂ g₂ m₂)
    (h₁0 : x₁ 0 ∈ T) (h₁m : x₁ m₁ ∉ T) (h₂0 : x₂ 0 ∈ T) (h₂m : x₂ m₂ ∉ T)
    (hbd₁ : ∀ l, 1 ≤ l → l ≤ m₁ → IsBoundary ends T (g₁ l) → ∃ l', 1 ≤ l' ∧ l' ≤ M ∧ q l' = g₁ l)
    (hbd₂ : ∀ l, 1 ≤ l → l ≤ m₂ → IsBoundary ends T (g₂ l) → ∃ l', 1 ≤ l' ∧ l' ≤ M ∧ q l' = g₂ l)
    (hdisj : ∀ l₁ l₂, 1 ≤ l₁ → l₁ ≤ m₁ → 1 ≤ l₂ → l₂ ≤ m₂ → g₁ l₁ ≠ g₂ l₂) :
    ∃ (F₅ F₆ : Finset ι) (e₅ e₆ : V), Reaches ends s F₅ (p 0) e₅ ∧ Reaches ends s F₆ (p Lx) e₆ ∧
      Disjoint F₅ F₆ ∧ ((e₅ = x₁ m₁ ∧ e₆ = x₂ m₂) ∨ (e₅ = x₂ m₂ ∧ e₆ = x₁ m₁)) ∧
      ∀ i ∈ F₅ ∪ F₆, (∃ l, 1 ≤ l ∧ l ≤ Lx ∧ q l = i) ∨
        (((∃ l, 1 ≤ l ∧ l ≤ m₁ ∧ g₁ l = i) ∨ (∃ l, 1 ≤ l ∧ l ≤ m₂ ∧ g₂ l = i)) ∧
          ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T)) := by
  obtain ⟨t₁, n₁, ht₁, hn₁, hx₁, hT₁, hN₁⟩ := walk_tail hP hLM hout hW₁ h₁0 h₁m hbd₁
  obtain ⟨t₂, n₂, ht₂, hn₂, hx₂, hT₂, hN₂⟩ := walk_tail hP hLM hout hW₂ h₂0 h₂m hbd₂

  have tailNot : ∀ {x : ℕ → V} {g : ℕ → ι} {m t : ℕ}, IsWalk ends s x g m →
      (∀ l, t < l → l ≤ m → ∀ n' ≤ Lx, x l ≠ p n') →
      ∀ l, t < l → l ≤ m → ∀ l', 1 ≤ l' → l' ≤ Lx → g l ≠ q l' := by
    intro x g m t hW hN l hl hlm l' hl'1 hl'L heq
    have h := hW.end_right (l := l) (by omega) hlm
    rw [heq] at h
    rcases hP.end_cases hl'1 (by omega) h with h' | h'
    · exact hN l hl hlm (l' - 1) (by omega) h'
    · exact hN l hl hlm l' hl'L h'

  have tailOut : ∀ {x : ℕ → V} {g : ℕ → ι} {m t : ℕ}, IsWalk ends s x g m →
      (∀ l, t < l → l ≤ m → x l ∉ T) → ∀ l, t < l → l ≤ m →
        ¬ ((ends (g l)).1 ∈ T ∧ (ends (g l)).2 ∈ T) := by
    intro x g m t hW hT' l hl hlm ⟨h1, h2⟩
    rcases hW.end_right (l := l) (by omega) hlm with h | h
    · exact hT' l hl hlm (h ▸ h1)
    · exact hT' l hl hlm (h ▸ h2)
  have hR₁ : Reaches ends s (segE g₁ t₁ m₁) (p n₁) (x₁ m₁) := hx₁ ▸ hW₁.reaches_seg ht₁ le_rfl
  have hR₂ : Reaches ends s (segE g₂ t₂ m₂) (p n₂) (x₂ m₂) := hx₂ ▸ hW₂.reaches_seg ht₂ le_rfl

  have assemble : ∀ (xa xb : ℕ → V) (ga gb : ℕ → ι) (ma mb ta tb na nb : ℕ),
      IsWalk ends s xa ga ma → IsWalk ends s xb gb mb → na ≤ nb → nb ≤ Lx →
      (∀ l, ta < l → l ≤ ma → ∀ n' ≤ Lx, xa l ≠ p n') →
      (∀ l, tb < l → l ≤ mb → ∀ n' ≤ Lx, xb l ≠ p n') →
      (∀ l, ta < l → l ≤ ma → xa l ∉ T) → (∀ l, tb < l → l ≤ mb → xb l ∉ T) →
      (∀ la lb, 1 ≤ la → la ≤ ma → 1 ≤ lb → lb ≤ mb → ga la ≠ gb lb) →
      Reaches ends s (segE ga ta ma) (p na) (xa ma) →
      Reaches ends s (segE gb tb mb) (p nb) (xb mb) →
      Reaches ends s (segE q 0 na ∪ segE ga ta ma) (p 0) (xa ma) ∧
        Reaches ends s (segE q nb Lx ∪ segE gb tb mb) (p Lx) (xb mb) ∧
        Disjoint (segE q 0 na ∪ segE ga ta ma) (segE q nb Lx ∪ segE gb tb mb) ∧
        ∀ i ∈ (segE q 0 na ∪ segE ga ta ma) ∪ (segE q nb Lx ∪ segE gb tb mb),
          (∃ l, 1 ≤ l ∧ l ≤ Lx ∧ q l = i) ∨
            (((∃ l, 1 ≤ l ∧ l ≤ ma ∧ ga l = i) ∨ (∃ l, 1 ≤ l ∧ l ≤ mb ∧ gb l = i)) ∧
              ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T)) := by
    intro xa xb ga gb ma mb ta tb na nb hWa hWb hab hbL hNa hNb hTa hTb hdab hRa hRb
    refine ⟨(hP.reaches_seg (Nat.zero_le _) (by omega)).trans hRa,
      ((hP.reaches_seg hbL hLM).symm).trans hRb, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro i hi hi'
      rw [mem_union, mem_segE, mem_segE] at hi hi'
      rcases hi with ⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩ <;>
        rcases hi' with ⟨l', hl1', hl2', h'⟩ | ⟨l', hl1', hl2', h'⟩
      · have := hqinj l' l (by omega) (by omega) (by omega) (by omega) h'
        omega
      · exact tailNot hWb hNb l' (by omega) hl2' l (by omega) (by omega) h'
      · exact tailNot hWa hNa l (by omega) hl2 l' (by omega) (by omega) h'.symm
      · exact hdab l l' (by omega) hl2 (by omega) hl2' h'.symm
    · intro i hi
      simp only [mem_union, mem_segE] at hi
      rcases hi with (⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩) |
          (⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩)
      · exact Or.inl ⟨l, by omega, by omega, rfl⟩
      · exact Or.inr ⟨Or.inl ⟨l, by omega, hl2, rfl⟩, tailOut hWa hTa l (by omega) hl2⟩
      · exact Or.inl ⟨l, by omega, hl2, rfl⟩
      · exact Or.inr ⟨Or.inr ⟨l, by omega, hl2, rfl⟩, tailOut hWb hTb l (by omega) hl2⟩
  rcases le_total n₁ n₂ with h12 | h21
  · obtain ⟨hA, hB, hD, hC⟩ := assemble x₁ x₂ g₁ g₂ m₁ m₂ t₁ t₂ n₁ n₂ hW₁ hW₂ h12 hn₂ hN₁ hN₂
      hT₁ hT₂ hdisj hR₁ hR₂
    exact ⟨_, _, _, _, hA, hB, hD, Or.inl ⟨rfl, rfl⟩, hC⟩
  · obtain ⟨hA, hB, hD, hC⟩ := assemble x₂ x₁ g₂ g₁ m₂ m₁ t₂ t₁ n₂ n₁ hW₂ hW₁ h21 hn₁ hN₂ hN₁
      hT₂ hT₁ (fun la lb h1 h2 h3 h4 h => hdisj lb la h3 h4 h1 h2 h.symm) hR₂ hR₁
    refine ⟨_, _, _, _, hA, hB, hD, Or.inr ⟨rfl, rfl⟩, fun i hi => ?_⟩
    rcases hC i hi with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, h'⟩
end M_GoldbergSeymour_PathSplice

section M_GoldbergSeymour_PathSplice2
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι}
omit [DecidableEq V] in
theorem IsWalk.seg {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hW : IsWalk ends s x g m) {lo hi : ℕ}
    (hlh : lo ≤ hi) (hhm : hi ≤ m) :
    IsWalk ends s (fun l => x (lo + l)) (fun l => g (lo + l)) (hi - lo) := by
  refine ⟨fun l h1 hl => hW.mem _ (by omega) (by omega), fun l h1 hl => ?_⟩
  have hJ := hW.joins (lo + l) (by omega) (by omega)
  have e : lo + l - 1 = lo + (l - 1) := by omega
  rw [e] at hJ
  exact hJ
def EdgesIn (f : ℕ → ι) (n : ℕ) (E : Set ι) : Prop := ∀ a, 1 ≤ a → a ≤ n → f a ∈ E
theorem EdgesIn.rev {f : ℕ → ι} {n : ℕ} {E : Set ι} (h : EdgesIn f n E) :
    EdgesIn (fun l => f (n + 1 - l)) n E := fun a h1 h2 => h _ (by omega) (by omega)
theorem EdgesIn.append {f g : ℕ → ι} {m n : ℕ} {E F : Set ι} (hf : EdgesIn f m E)
    (hg : EdgesIn g n F) :
    EdgesIn (fun l => if l ≤ m then f l else g (l - m)) (m + n) (E ∪ F) := by
  intro a h1 h2
  by_cases ha : a ≤ m
  · simp only [ha, if_true]; exact Or.inl (hf a h1 ha)
  · simp only [ha, if_false]; exact Or.inr (hg (a - m) (by omega) (by omega))
theorem EdgesIn.seg {g : ℕ → ι} {lo hi : ℕ} :
    EdgesIn (fun l => g (lo + l)) (hi - lo) {i | ∃ l, lo < l ∧ l ≤ hi ∧ g l = i} :=
  fun a h1 h2 => ⟨lo + a, by omega, by omega, rfl⟩
theorem EdgesIn.disj {f₁ f₂ : ℕ → ι} {n₁ n₂ : ℕ} {E₁ E₂ : Set ι} (h₁ : EdgesIn f₁ n₁ E₁)
    (h₂ : EdgesIn f₂ n₂ E₂) (hE : ∀ i ∈ E₁, i ∉ E₂) :
    ∀ a b, 1 ≤ a → a ≤ n₁ → 1 ≤ b → b ≤ n₂ → f₁ a ≠ f₂ b := fun a b ha1 ha2 hb1 hb2 h =>
  hE _ (h₁ a ha1 ha2) (h ▸ h₂ b hb1 hb2)
theorem EdgesIn.mono {f : ℕ → ι} {n : ℕ} {E F : Set ι} (h : EdgesIn f n E) (hEF : E ⊆ F) :
    EdgesIn f n F := fun a h1 h2 => hEF (h a h1 h2)
theorem splice_first_meet {p : ℕ → V} {q : ℕ → ι} {M : ℕ} (hP : IsWalk ends s p q M)
    (hqinj : ∀ a b, 1 ≤ a → a ≤ M → 1 ≤ b → b ≤ M → q a = q b → a = b) {lb lw ly : ℕ}
    (h1 : lb ≤ lw) (h2 : lw ≤ ly) (h3 : ly ≤ M) {X : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hX : IsWalk ends s X g m) (hXm : X m = p lw) :
    ∃ (Y₁ Y₂ : ℕ → V) (f₁ f₂ : ℕ → ι) (n₁ n₂ : ℕ), IsWalk ends s Y₁ f₁ n₁ ∧
      IsWalk ends s Y₂ f₂ n₂ ∧ ((Y₁ 0 = p lb ∧ Y₂ 0 = p ly) ∨ (Y₁ 0 = p ly ∧ Y₂ 0 = p lb)) ∧
      Y₁ n₁ = p lw ∧ Y₂ n₂ = X 0 ∧
      (∀ a b, 1 ≤ a → a ≤ n₁ → 1 ≤ b → b ≤ n₂ → f₁ a ≠ f₂ b) ∧
      EdgesIn f₁ n₁ ({i | ∃ l, lb < l ∧ l ≤ ly ∧ q l = i} ∪ {i | ∃ l, 0 < l ∧ l ≤ m ∧ g l = i}) ∧
      EdgesIn f₂ n₂ ({i | ∃ l, lb < l ∧ l ≤ ly ∧ q l = i} ∪ {i | ∃ l, 0 < l ∧ l ≤ m ∧ g l = i}) := by
  have hex : ∃ t, t ≤ m ∧ ∃ k, lb ≤ k ∧ k ≤ ly ∧ X t = p k := ⟨m, le_rfl, lw, h1, h2, hXm⟩
  set t₀ := Nat.find hex with ht₀
  obtain ⟨ht₀m, k₀, hk₀1, hk₀2, hXk⟩ := Nat.find_spec hex
  have hfirst : ∀ t < t₀, ∀ k, lb ≤ k → k ≤ ly → X t ≠ p k := fun t ht k hk1 hk2 h =>
    Nat.find_min hex ht ⟨by omega, k, hk1, hk2, h⟩

  have hR : IsWalk ends s (fun l => X (t₀ - l)) (fun l => g (t₀ + 1 - l)) t₀ :=
    (IsWalk.mk (fun l h1 hl => hX.mem l h1 (by omega)) (fun l h1 hl => hX.joins l h1 (by omega))).rev
  have hRE : EdgesIn (fun l => g (t₀ + 1 - l)) t₀ {i | ∃ l, 0 < l ∧ l ≤ t₀ ∧ g l = i} :=
    EdgesIn.rev (fun a h1 h2 => ⟨a, by omega, h2, rfl⟩)

  have hXq : ∀ i ∈ {i | ∃ l, 0 < l ∧ l ≤ t₀ ∧ g l = i},
      ∀ lo hi, lb ≤ lo → hi ≤ ly → i ∉ {i | ∃ l, lo < l ∧ l ≤ hi ∧ q l = i} := by
    rintro i ⟨l, hl1, hl2, rfl⟩ lo hi hlo hhi ⟨l', hl'1, hl'2, heq⟩
    have hend := hX.end_left (l := l) (by omega) (by omega)
    rw [← heq] at hend
    rcases hP.end_cases (l := l') (by omega) (by omega) hend with h | h
    · exact hfirst (l - 1) (by omega) (l' - 1) (by omega) (by omega) h
    · exact hfirst (l - 1) (by omega) l' (by omega) (by omega) h
  have hqq : ∀ lo hi lo' hi', hi ≤ lo' → ∀ i ∈ {i | ∃ l, lo < l ∧ l ≤ hi ∧ q l = i},
      hi' ≤ M → i ∉ {i | ∃ l, lo' < l ∧ l ≤ hi' ∧ q l = i} := by
    rintro lo hi lo' hi' hle i ⟨l, hl1, hl2, rfl⟩ hM ⟨l', hl'1, hl'2, heq⟩
    have := hqinj l' l (by omega) (by omega) (by omega) (by omega) heq
    omega
  have hsub : ∀ lo hi, lb ≤ lo → hi ≤ ly → {i | ∃ l, lo < l ∧ l ≤ hi ∧ q l = i} ⊆
      {i | ∃ l, lb < l ∧ l ≤ ly ∧ q l = i} ∪ {i | ∃ l, 0 < l ∧ l ≤ m ∧ g l = i} := by
    rintro lo hi hlo hhi i ⟨l, hl1, hl2, rfl⟩
    exact Or.inl ⟨l, by omega, by omega, rfl⟩
  have hsubX : {i | ∃ l, 0 < l ∧ l ≤ t₀ ∧ g l = i} ⊆
      {i | ∃ l, lb < l ∧ l ≤ ly ∧ q l = i} ∪ {i | ∃ l, 0 < l ∧ l ≤ m ∧ g l = i} := by
    rintro i ⟨l, hl1, hl2, rfl⟩
    exact Or.inr ⟨l, hl1, by omega, rfl⟩
  rcases le_or_gt k₀ lw with hk | hk
  ·
    have hA := (hP.seg h2 h3).rev
    have hxy : (fun l => p (lb + l)) (k₀ - lb) = (fun l => X (t₀ - l)) 0 := by
      simp only [Nat.sub_zero]; rw [Nat.add_sub_cancel' hk₀1, hXk]
    have hB := (hP.seg hk₀1 (by omega)).append hR hxy
    have hAE := (EdgesIn.seg (g := q) (lo := lw) (hi := ly)).rev
    have hBE := (EdgesIn.seg (g := q) (lo := lb) (hi := k₀)).append hRE
    refine ⟨_, _, _, _, _, _, hA, hB, Or.inr ⟨?_, ?_⟩, ?_, ?_, hAE.disj hBE ?_,
      hAE.mono (hsub lw ly (by omega) le_rfl), hBE.mono (Set.union_subset (hsub lb k₀ le_rfl hk₀2)
        hsubX)⟩
    · simp only [Nat.sub_zero]; rw [Nat.add_sub_cancel' h2]
    · rw [if_pos (Nat.zero_le _), Nat.add_zero]
    · simp only [Nat.sub_self, Nat.add_zero]
    · split_ifs with hc
      · have h0 : t₀ = 0 := by omega
        rw [show lb + (k₀ - lb + t₀) = k₀ by omega, ← hXk]; exact congrArg X h0
      · rw [show t₀ - (k₀ - lb + t₀ - (k₀ - lb)) = 0 by omega]
    · rintro i hi (hi' | hi')
      · exact hqq lb k₀ lw ly hk i hi' h3 hi
      · exact hXq i hi' lw ly (by omega) le_rfl hi
  ·
    have hA := hP.seg h1 (by omega)
    have hxy : (fun l => (fun l => p (k₀ + l)) (ly - k₀ - l)) (ly - k₀) =
        (fun l => X (t₀ - l)) 0 := by
      simp only [Nat.sub_self, Nat.add_zero, Nat.sub_zero]; exact hXk.symm
    have hB := (hP.seg hk₀2 h3).rev.append hR hxy
    have hAE := EdgesIn.seg (g := q) (lo := lb) (hi := lw)
    have hBE := (EdgesIn.seg (g := q) (lo := k₀) (hi := ly)).rev.append hRE
    refine ⟨_, _, _, _, _, _, hA, hB, Or.inl ⟨?_, ?_⟩, ?_, ?_, hAE.disj hBE ?_,
      hAE.mono (hsub lb lw le_rfl h2), hBE.mono (Set.union_subset (hsub k₀ ly hk₀1 le_rfl)
        hsubX)⟩
    · simp
    · rw [if_pos (Nat.zero_le _), Nat.sub_zero, Nat.add_sub_cancel' hk₀2]
    · show p (lb + (lw - lb)) = p lw
      rw [Nat.add_sub_cancel' h1]
    · split_ifs with hc
      · have h0 : t₀ = 0 := by omega
        rw [show k₀ + (ly - k₀ - (ly - k₀ + t₀)) = k₀ by omega, ← hXk]; exact congrArg X h0
      · rw [show t₀ - (ly - k₀ + t₀ - (ly - k₀)) = 0 by omega]
    · rintro i hi (hi' | hi')
      · exact hqq lb lw k₀ ly hk.le i hi h3 hi'
      · exact hXq i hi' lb lw le_rfl h2 hi
end M_GoldbergSeymour_PathSplice2

section M_GoldbergSeymour_LevelA46Geom
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] {ends : ι → V × V} {s : Finset ι}
omit [DecidableEq V] in
theorem IsWalk.edge_inj {p : ℕ → V} {q : ℕ → ι} {M : ℕ} (hP : IsWalk ends s p q M)
    (hinj : ∀ a ≤ M, ∀ b ≤ M, p a = p b → a = b) {l n : ℕ} (hl1 : 1 ≤ l) (hlM : l ≤ M)
    (hn1 : 1 ≤ n) (hnM : n ≤ M) (h : q l = q n) : l = n := by
  have hJl := hP.joins l hl1 hlM
  have hJn := hP.joins n hn1 hnM
  rw [h] at hJl
  rcases hJl with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hJn with ⟨f1, f2⟩ | ⟨f1, f2⟩
  · exact hinj l hlM n hnM (e1.symm.trans f1)
  · have := hinj l hlM (n - 1) (by omega) (e1.symm.trans f1)
    have := hinj (l - 1) (by omega) n hnM (e2.symm.trans f2)
    omega
  · have := hinj (l - 1) (by omega) n hnM (e1.symm.trans f1)
    have := hinj l hlM (n - 1) (by omega) (e2.symm.trans f2)
    omega
  · exact hinj l hlM n hnM (e2.symm.trans f2)
theorem jing_three {E D P : ℕ → V} {Eg Dg Pq : ℕ → ι} {ME MD MP : ℕ}
    (hEw : IsWalk ends s E Eg ME) (hDw : IsWalk ends s D Dg MD) (hPw : IsWalk ends s P Pq MP)
    (hPinj : ∀ a ≤ MP, ∀ b ≤ MP, P a = P b → a = b) {l₁ l₂ m₁ m₂ : ℕ} (hl₁ : l₁ ≤ ME)
    (hl₂ : l₂ ≤ MD) (hm12 : m₁ < m₂) (hm₂ : m₂ ≤ MP) (hEP : E l₁ = P m₁) (hDP : D l₂ = P m₂)
    (hEfirst : ∀ l < l₁, ∀ t ≤ MP, E l ≠ P t) (hDfirst : ∀ l < l₂, ∀ t ≤ MP, D l ≠ P t)
    (hDE : ∀ a ≤ l₁, ∀ b ≤ l₂, E a ≠ D b) :
    ∃ (xu xv : ℕ → V) (gu gv : ℕ → ι) (mu mv : ℕ), IsWalk ends s xu gu mu ∧
      IsWalk ends s xv gv mv ∧ xu 0 = E 0 ∧ xu mu = P 0 ∧ xv 0 = D 0 ∧ xv mv = P MP ∧
      EdgesIn gu mu ({i | ∃ l, 0 < l ∧ l ≤ l₁ ∧ Eg l = i} ∪ {i | ∃ t, 0 < t ∧ t ≤ m₁ ∧ Pq t = i}) ∧
      EdgesIn gv mv ({i | ∃ l, 0 < l ∧ l ≤ l₂ ∧ Dg l = i} ∪ {i | ∃ t, m₂ < t ∧ t ≤ MP ∧ Pq t = i}) ∧
      ∀ i ∈ ({i | ∃ l, 0 < l ∧ l ≤ l₁ ∧ Eg l = i} ∪ {i | ∃ t, 0 < t ∧ t ≤ m₁ ∧ Pq t = i} : Set ι),
        i ∉ ({i | ∃ l, 0 < l ∧ l ≤ l₂ ∧ Dg l = i} ∪
          {i | ∃ t, m₂ < t ∧ t ≤ MP ∧ Pq t = i} : Set ι) := by
  have hxy₁ : (fun l => E (0 + l)) (l₁ - 0) = (fun l => (fun l => P (0 + l)) (m₁ - 0 - l)) 0 := by
    simp only [Nat.zero_add, Nat.sub_zero]; exact hEP
  have hxy₂ : (fun l => D (0 + l)) (l₂ - 0) = (fun l => P (m₂ + l)) 0 := by
    simp only [Nat.zero_add, Nat.sub_zero, Nat.add_zero]; exact hDP
  have hW₁ := (hEw.seg (Nat.zero_le l₁) hl₁).append (hPw.seg (Nat.zero_le m₁) (by omega)).rev hxy₁
  have hW₂ := (hDw.seg (Nat.zero_le l₂) hl₂).append (hPw.seg hm₂ le_rfl) hxy₂
  have hE₁ := (EdgesIn.seg (g := Eg) (lo := 0) (hi := l₁)).append
    (EdgesIn.seg (g := Pq) (lo := 0) (hi := m₁)).rev
  have hE₂ := (EdgesIn.seg (g := Dg) (lo := 0) (hi := l₂)).append
    (EdgesIn.seg (g := Pq) (lo := m₂) (hi := MP))
  refine ⟨_, _, _, _, _, _, hW₁, hW₂, ?_, ?_, ?_, ?_, hE₁, hE₂, ?_⟩
  · simp
  · simp only [Nat.sub_zero, Nat.zero_add]
    split_ifs with hc
    · rw [show l₁ + m₁ = l₁ by omega, hEP, show m₁ = 0 by omega]
    · rw [show m₁ - (l₁ + m₁ - l₁) = 0 by omega]
  · simp
  · simp only [Nat.sub_zero, Nat.zero_add]
    split_ifs with hc
    · rw [show l₂ + (MP - m₂) = l₂ by omega, hDP]; congr 1; omega
    · congr 1; omega
  · rintro i (⟨l, hl0, hl1, rfl⟩ | ⟨t, ht0, ht1, rfl⟩) (⟨l', hl0', hl1', h'⟩ | ⟨t', ht0', ht1', h'⟩)
    · have hend := hEw.end_right (l := l) (by omega) (by omega)
      rw [← h'] at hend
      rcases hDw.end_cases (l := l') (by omega) (by omega) hend with h'' | h''
      · exact hDE l hl1 (l' - 1) (by omega) h''
      · exact hDE l hl1 l' hl1' h''
    · have hend := hEw.end_left (l := l) (by omega) (by omega)
      rw [← h'] at hend
      rcases hPw.end_cases (l := t') (by omega) ht1' hend with h'' | h''
      · exact hEfirst (l - 1) (by omega) (t' - 1) (by omega) h''
      · exact hEfirst (l - 1) (by omega) t' ht1' h''
    · have hend := hDw.end_left (l := l') (by omega) (by omega)
      rw [h'] at hend
      rcases hPw.end_cases (l := t) (by omega) (by omega) hend with h'' | h''
      · exact hDfirst (l' - 1) (by omega) (t - 1) (by omega) h''
      · exact hDfirst (l' - 1) (by omega) t (by omega) h''
    · have := hPw.edge_inj hPinj (by omega : 1 ≤ t) (by omega) (by omega : 1 ≤ t') ht1' h'.symm
      omega
end M_GoldbergSeymour_LevelA46Geom

section M_GoldbergSeymour_StageLevelsSwap
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable [ElemCloHyp ends s k e]
def SameOn (ends : ι → V × V) (s : Finset ι) (c c' : ι → Fin k) (a b : Fin k) : Prop :=
  ∀ i ∈ s, (c i = a ∨ c i = b ∨ c' i = a ∨ c' i = b) → c i = c' i
variable {c' : ι → Fin k} {a b : Fin k}
theorem SameOn.symm (h : SameOn ends s c c' a b) : SameOn ends s c' c a b :=
  fun i hi hcol => (h i hi (by tauto)).symm
theorem SameOn.misses_iff (h : SameOn ends s c c' a b) (v : V) {d : Fin k} (hd : d = a ∨ d = b) :
    Misses ends s c v d ↔ Misses ends s c' v d := by
  constructor
  · intro hm i hi hI hci
    have heq := h i hi (by rcases hd with rfl | rfl <;> tauto)
    exact hm i hi hI (heq.trans hci)
  · intro hm i hi hI hci
    have heq := h i hi (by rcases hd with rfl | rfl <;> tauto)
    exact hm i hi hI (heq.symm.trans hci)
theorem SameOn.missAB (h : SameOn ends s c c' a b) {v : V} (hv : MissAB ends s c a b v) :
    MissAB ends s c' a b v := by
  rcases hv with hv | hv
  · exact Or.inl ((h.misses_iff v (Or.inl rfl)).mp hv)
  · exact Or.inr ((h.misses_iff v (Or.inr rfl)).mp hv)
theorem IsChainPath.of_sameOn (h : SameOn ends s c c' a b) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) : IsChainPath ends s c' a b x g m where
  inj := hP.inj
  mem := hP.mem
  col l h1 h2 := by
    have hcol := hP.col l h1 h2
    rw [← h _ (hP.mem l h1 h2) (by tauto)]; exact hcol
  joins := hP.joins
theorem IsExit.of_sameOn (h : SameOn ends s c c' a b) {X : Finset V} {x : ℕ → V} {g : ℕ → ι}
    {m : ℕ} (hE : IsExit ends s c a b X x g m) : IsExit ends s c' a b X x g m :=
  ⟨hE.one_le, hE.path.of_sameOn h, hE.start, hE.out, h.missAB hE.last⟩
theorem sameOn_kempeSwap {α γ : Fin k} (C : Set V) (ha : a ≠ α) (ha' : a ≠ γ) (hb : b ≠ α)
    (hb' : b ≠ γ) : SameOn ends s c (kempeSwap ends c α γ C) a b := by
  intro i _ hcol
  by_cases hc : c i = α ∨ c i = γ
  · exfalso
    have hnew : kempeSwap ends c α γ C i = α ∨ kempeSwap ends c α γ C i = γ := by
      rw [kempeSwap_mem_or hc]
      split_ifs
      · rcases hc with h | h
        · right; rw [h, Equiv.swap_apply_left]
        · left; rw [h, Equiv.swap_apply_right]
      · exact hc
    rcases hc with h | h <;> rcases hnew with h2 | h2 <;> rcases hcol with h3 | h3 | h3 | h3 <;>
      simp_all
  · push Not at hc
    exact (kempeSwap_eq_of_ne hc.1 hc.2).symm
variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
end M_GoldbergSeymour_StageLevelsSwap

section M_GoldbergSeymour_LevelExitBasic
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable [ElemCloHyp ends s k e]
theorem IsExit.of_subset {α β : Fin k} {X Y : Finset V} (hXY : X ⊆ Y) {x : ℕ → V} {g : ℕ → ι}
    {m : ℕ} (hE : IsExit ends s c α β Y x g m) (h0 : x 0 ∈ X) : IsExit ends s c α β X x g m :=
  ⟨hE.one_le, hE.path, h0, fun l h1 h2 h => hE.out l h1 h2 (hXY h), hE.last⟩
variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
end M_GoldbergSeymour_LevelExitBasic

section M_GoldbergSeymour_LevelA3Frz
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
theorem two_alpha_boundary_frz {c : ι → Fin k} {T S : Finset V} (hcl : Closed ends s c T)
    (hel : Elementary ends s c T) (hST : S ⊆ T) {α a b : Fin k} {F₁ F₂ : Finset ι}
    {a₁ a₂ u v : V} (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S)
    (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hbcol : ∀ i ∈ F₁ ∪ F₂, i ∈ s → IsBoundary ends T i → Allowed ends s c S α (c i))
    (huS : u ∉ S) (hvS : v ∉ S) (huv : u ≠ v) (ha : u ∈ T → Allowed ends s c S α a)
    (hb : v ∈ T → Allowed ends s c S α b) (hua : Misses ends s c u a)
    (hvb : Misses ends s c v b) :
    u ∉ T ∧ v ∉ T ∧ (∀ w ∈ T, ¬ Misses ends s c w α) ∧
      (∃ i ∈ F₁, i ∈ s ∧ IsBoundary ends T i ∧ c i = α) ∧
      (∃ i ∈ F₂, i ∈ s ∧ IsBoundary ends T i ∧ c i = α) := by
  have hbd : ∀ i ∈ F₁ ∪ F₂, i ∈ s → IsBoundary ends T i → c i = α := fun i hiF hi hb =>
    Allowed.eq_of_boundary hcl hST hi hb (hbcol i hiF hi hb)
  have hnob : (∃ w ∈ T, Misses ends s c w α) → ∀ i ∈ F₁ ∪ F₂, i ∈ s → ¬ IsBoundary ends T i := by
    rintro ⟨w, hw, hwα⟩ i hiF hi hb
    exact hcl i hi hb w hw (by rw [hbd i hiF hi hb]; exact hwα)
  have hin₁ : (∃ w ∈ T, Misses ends s c w α) → u ∈ T := by
    intro h
    by_contra huT
    obtain ⟨i, hiF, hi, hb⟩ := hR₁ T (hST ha₁) huT
    exact hnob h i (mem_union_left _ hiF) hi hb
  have hin₂ : (∃ w ∈ T, Misses ends s c w α) → v ∈ T := by
    intro h
    by_contra hvT
    obtain ⟨i, hiF, hi, hb⟩ := hR₂ T (hST ha₂) hvT
    exact hnob h i (mem_union_right _ hiF) hi hb
  have hnoα : ∀ w ∈ T, ¬ Misses ends s c w α := by
    intro w hw hwα
    have hu := hin₁ ⟨w, hw, hwα⟩
    have hv := hin₂ ⟨w, hw, hwα⟩
    exact ends_allowed_false hel hST hu hv huS hvS huv (ha hu) (hb hv) hua hvb
  have huT : u ∉ T := fun hu =>
    hnoα u hu ((ha hu).misses_alpha hel hST hu huS hua)
  have hvT : v ∉ T := fun hv =>
    hnoα v hv ((hb hv).misses_alpha hel hST hv hvS hvb)
  obtain ⟨i₁, hiF₁, hi₁, hb₁⟩ := hR₁ T (hST ha₁) huT
  obtain ⟨i₂, hiF₂, hi₂, hb₂⟩ := hR₂ T (hST ha₂) hvT
  exact ⟨huT, hvT, hnoα, ⟨i₁, hiF₁, hi₁, hb₁, hbd i₁ (mem_union_left _ hiF₁) hi₁ hb₁⟩,
    ⟨i₂, hiF₂, hi₂, hb₂, hbd i₂ (mem_union_right _ hiF₂) hi₂ hb₂⟩⟩
def FrozenOn (ends : ι → V × V) (s : Finset ι) (c c' : ι → Fin k) (Fz : Finset (Fin k)) :
    Prop :=
  ∀ i ∈ s, (c i ∈ Fz ∨ c' i ∈ Fz) → c i = c' i
theorem FrozenOn.refl (c : ι → Fin k) (Fz : Finset (Fin k)) : FrozenOn ends s c c Fz :=
  fun _ _ _ => rfl
theorem FrozenOn.trans {c c₁ c₂ : ι → Fin k} {Fz : Finset (Fin k)} (h₁ : FrozenOn ends s c c₁ Fz)
    (h₂ : FrozenOn ends s c₁ c₂ Fz) : FrozenOn ends s c c₂ Fz := by
  intro i hi hcol
  rcases hcol with h | h
  · have e1 := h₁ i hi (Or.inl h)
    exact e1.trans (h₂ i hi (Or.inl (e1 ▸ h)))
  · have e2 := h₂ i hi (Or.inr h)
    exact (h₁ i hi (Or.inr (e2 ▸ h))).trans e2
theorem FrozenOn.misses_iff {c c' : ι → Fin k} {Fz : Finset (Fin k)} (h : FrozenOn ends s c c' Fz)
    (x : V) {d : Fin k} (hd : d ∈ Fz) : Misses ends s c x d ↔ Misses ends s c' x d := by
  constructor
  · intro hm i hi hI hci
    exact hm i hi hI ((h i hi (Or.inr (hci ▸ hd))).trans hci)
  · intro hm i hi hI hci
    exact hm i hi hI ((h i hi (Or.inl (hci ▸ hd))).symm.trans hci)
def FrzExitIn (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (π α : Fin k) (z : V)
    (T S' : Finset V) : Prop :=
  ∀ (p' : ℕ → V) (q' : ℕ → ι) (M' L' : ℕ), IsChainPath ends s c π α p' q' M' → p' 0 = z →
    1 ≤ M' → MissAB ends s c π α (p' M') → L' ≤ M' → p' L' ∈ T →
    (∀ n', L' < n' → n' ≤ M' → p' n' ∉ T) → p' L' ∈ S'
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {j : ℕ}
  {z : V} {π : Fin k} {H F₁ F₂ : Finset ι} {a₁ a₂ u v ω : V} {ε : Fin k} {Fm : Finset (Fin k)} {Ω : Prop}
  {c₀ : ι → Fin k}
variable [ElemCloHyp ends s k e]
end M_GoldbergSeymour_LevelA3Frz

section M_GoldbergSeymour_StageFrz
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
def FrzStopS (ends : ι → V × V) (s : Finset ι) (e : ι) (α₀ : Fin k) (δ : ℕ → Fin k) (j : ℕ)
    (c : ι → Fin k) (π α : Fin k) (z : V) (H : Finset ι) (S : Finset V) (ε : Fin k) : Prop :=
  ∀ (p : ℕ → V) (q : ℕ → ι) (M lx Lx r' : ℕ), IsChainPath ends s c π α p q M →
    p 0 = z → lx < Lx → Lx < M → (∀ l, lx < l → l ≤ M → p l ∉ S) →
    (∀ i ∈ H, i ∈ s → c i = α → ∃ l, lx < l ∧ l ≤ M ∧ q l = i) →
    (∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x α) →
    p Lx ∈ stage ends s c e α₀ δ j →
    (∀ n', Lx < n' → n' ≤ M → p n' ∉ stage ends s c e α₀ δ j) →
    IsExit ends s c π α (stage ends s c e α₀ δ j) (fun n' => p (Lx + n'))
      (fun n' => q (Lx + n')) (M - Lx) →
    p Lx ∈ layer ends s c (Wset ends s c e α₀ δ j) r' →
    (∀ m < r', p Lx ∉ layer ends s c (Wset ends s c e α₀ δ j) m) →
    (∃ x ∈ layer ends s c (Wset ends s c e α₀ δ j) r', Misses ends s c x ε) → False
structure FrzStateS (ends : ι → V × V) (s : Finset ι) (e : ι) (α₀ : Fin k) (δ : ℕ → Fin k)
    (j : ℕ) (z : V) (π : Fin k) (H : Finset ι) (a₁ a₂ u v ω : V) (ε : Fin k)
    (Fm : Finset (Fin k)) (Ω : Prop) (c₀ : ι → Fin k) (c : ι → Fin k) (S : Finset V) (α : Fin k) :
    Prop where
  proper : ProperOn ends s c
  adm : Adm ends s e c α₀ j
  pre : ∃ r, S = layer ends s c (Wset ends s c e α₀ δ j) r
  zS : z ∈ S
  zπ : Misses ends s c z π
  πα : π ≠ α
  a₁S : a₁ ∈ S
  a₂S : a₂ ∈ S
  uS : u ∉ S
  vS : v ∉ S
  col : ∀ i ∈ H, i ∈ s → Allowed ends s c S α (c i) ∨ c i = ε
  uMiss : ∃ a, (Allowed ends s c S α a ∨ a = ε) ∧ Misses ends s c u a
  vMiss : ∃ b, (Allowed ends s c S α b ∨ b = ε) ∧ Misses ends s c v b
  chainE : ∃ (p : ℕ → V) (q : ℕ → ι) (M lx : ℕ), IsChainPath ends s c π α p q M ∧ 1 ≤ M ∧
    p 0 = z ∧ MissAB ends s c π α (p M) ∧ (∀ l, lx < l → l ≤ M → p l ∉ S) ∧
    (∀ i ∈ H, i ∈ s → c i = α → ∃ l, lx < l ∧ l ≤ M ∧ q l = i)
  αε : α ≠ ε
  αFm : α ∉ Fm
  FmS : ∀ d ∈ Fm, ∃ r ∈ S, Misses ends s c r d
  frozen : FrozenOn ends s c₀ c (insert ε Fm)
  ωS : ω ∉ S
  ωMiss : ∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c ω d ∧ (Ω → d ≠ α ∧ d ≠ π) ∧
    (¬ Ω → d ≠ ε)
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}
  {z : V} {π : Fin k} {H F₁ F₂ : Finset ι} {a₁ a₂ u v ω : V} {ε : Fin k} {Fm : Finset (Fin k)}
  {Ω : Prop} {c₀ : ι → Fin k}
variable [ElemCloHyp ends s k e]
set_option maxHeartbeats 3000000 in
theorem FrzStateS.advance [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (hπε : π ≠ ε) (hπFm : π ∉ Fm) {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm Ω c₀ c S α)
    (hnoα : ∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x α)
    (hstop : FrzStopS ends s e α₀ δ j c π α z H S ε)
    {i₁ i₂ : ι} (hi₁F : i₁ ∈ H) (hi₂F : i₂ ∈ H)
    (hi₁s : i₁ ∈ s) (hi₂s : i₂ ∈ s) (hb₁ : IsBoundary ends (stage ends s c e α₀ δ j) i₁)
    (hb₂ : IsBoundary ends (stage ends s c e α₀ δ j) i₂) (hc₁ : c i₁ = α)
    (hc₂ : c i₂ = α) (hne12 : i₁ ≠ i₂) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm Ω c₀ c' S' α' ∧ S ⊂ S' ∧
        S' ⊆ stage ends s c e α₀ δ j ∧
        FrzExitIn ends s c π α z (stage ends s c e α₀ δ j) S' := by
  obtain ⟨hc, hadm, ⟨r, hSeq⟩, hzS, hzπ, hπα, ha₁, ha₂, huS, hvS, hcol, ⟨a, ha, hua⟩,
    ⟨b, hb, hvb⟩, ⟨p, q, M, lx, hP, hM, hp0, hpM, havoid, hFe⟩, hαε, hαFm, hFmS, hfrz, hωS,
    ⟨dω, hdω, hωd, hΩ, hΩn⟩⟩ := h
  set W := Wset ends s c e α₀ δ j with hWdef
  set T := stage ends s c e α₀ δ j with hTdef
  have hST : S ⊆ T := hSeq ▸ layer_Wset_subset_stage j r
  have hcl : Closed ends s c T := stage_closed j
  have hel : Elementary ends s c T := elementary_stage hloop hdeg hno he hNB hc hadm hjn
  have hzT : z ∈ T := hST hzS
  obtain ⟨l₁, hl₁, hl₁M, hq₁⟩ := hFe i₁ hi₁F hi₁s hc₁
  obtain ⟨l₂, hl₂, hl₂M, hq₂⟩ := hFe i₂ hi₂F hi₂s hc₂
  obtain ⟨Lx, hlxL, hLM, hpLT, hlast, hE⟩ :=
    exists_exit_after hel hP hM (hp0 ▸ hzT) (hp0 ▸ hzπ) hpM hnoα hl₁ hl₁M hl₂ hl₂M
      (hq₁ ▸ hb₁) (hq₂ ▸ hb₂) (by rw [hq₁, hq₂]; exact hne12)
  have hx'S : p Lx ∉ S := havoid Lx hlxL hLM.le
  have hzx' : z ≠ p Lx := fun h' => hx'S (h' ▸ hzS)
  obtain ⟨α', hα'⟩ := exists_misses hdeg s c (p Lx)
  have hα'π : α' ≠ π := fun h' => hel _ hpLT z hzT hzx'.symm α' hα' (h' ▸ hzπ)
  have hα'α : α' ≠ α := fun h' => hnoα _ hpLT (h' ▸ hα')
  have hα'Fm : α' ∉ Fm := fun h' => by
    obtain ⟨rd, hrS, hrd⟩ := hFmS α' h'
    exact hel _ hpLT rd (hST hrS) (fun h'' => hx'S (h'' ▸ hrS)) α' hα' hrd

  have hexr : ∃ m, p Lx ∈ layer ends s c W m := by
    have := hpLT
    rw [hTdef, stage_eq_clo_Wset] at this
    exact ⟨_, this⟩
  obtain ⟨r', hr', hmin⟩ :
      ∃ r', p Lx ∈ layer ends s c W r' ∧ ∀ m < r', p Lx ∉ layer ends s c W m :=
    ⟨Nat.find hexr, Nat.find_spec hexr, fun m hm => Nat.find_min hexr hm⟩
  have hinε : ∀ y, y ∉ S → (∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c y d) →
      y ∈ T → Misses ends s c y ε := by
    rintro y hyS ⟨d, hd, hyd⟩ hyT
    rcases hd with (rfl | ⟨w', hw', hw'd⟩) | rfl
    · exact absurd hyd (hnoα y hyT)
    · exact (hel y hyT w' (hST hw') (fun h' => hyS (h' ▸ hw')) d hyd hw'd).elim
    · exact hyd
  have hnotin : ∀ y, y ∉ S → (∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c y d) →
      y ∉ layer ends s c W r' := fun y hyS hm hy =>
    hstop p q M lx Lx r' hP hp0 hlxL hLM havoid hFe hnoα hpLT hlast hE hr' hmin
      ⟨y, hy, hinε y hyS hm (layer_Wset_subset_stage j r' hy)⟩
  have hα'ε : α' ≠ ε := fun h' =>
    hstop p q M lx Lx r' hP hp0 hlxL hLM havoid hFe hnoα hpLT hlast hE hr' hmin
      ⟨p Lx, hr', h' ▸ hα'⟩
  have hωS' : ω ∉ layer ends s c W r' := hnotin ω hωS ⟨dω, hdω, hωd⟩
  have huS' : u ∉ layer ends s c W r' := hnotin u huS ⟨a, ha, hua⟩
  have hvS' : v ∉ layer ends s c W r' := hnotin v hvS ⟨b, hb, hvb⟩

  obtain ⟨c₂, hc₂p, hAt₂, hIn₂, hx'α₂, hnoα'₂, huniq₂, -, hJ1, hE1T, hcol₂, hπout₂, hmiss₂,
    hx'same₂, hchg₂⟩ := exit_swap_two hc hloop hcl hel hzT hzπ hπα hα'α hα'π hnoα hE hα'
  have hAt₂' : AgreeAt ends s c c₂ (T.erase (p Lx)) := hAt₂
  have hzE : z ∈ T.erase (p Lx) := mem_erase.mpr ⟨hzx', hzT⟩
  have hzπ₂ : Misses ends s c₂ z π := (hAt₂'.misses_iff hzE π).mp hzπ
  have hπuniq₂ : ∀ w ∈ T, Misses ends s c₂ w π → w = z := by
    intro w hw hwπ
    by_cases hwx : w = p Lx
    · subst hwx
      have := (hx'same₂ π hα'π.symm hπα).mp hwπ
      exact absurd (hel _ hpLT z hzT hzx'.symm π this hzπ) id
    · have hwπ' := (hAt₂'.misses_iff (mem_erase.mpr ⟨hwx, hw⟩) π).mpr hwπ
      by_contra hwz
      exact hel w hw z hzT hwz π hwπ' hzπ

  obtain ⟨c₃, p₂, q₂, M₂, L₂, hc₃p, hA₃, hP₂, hM₂, hp₂0, hend₂, hL₂1, hL₂M, -, -, haft₂,
    hcol₃, hmiss₃, he₃, hchg₃⟩ :=
    new_chain_swap hc₂p hloop hα'π.symm hzT hzπ₂ hπuniq₂ hnoα'₂ huniq₂ hJ1 hpLT hE1T
  have hAt : AgreeAt ends s c c₃ (T.erase (p Lx)) :=
    hAt₂'.trans hA₃ _ Subset.rfl (erase_subset _ _)
  have hIn : AgreeIn ends s c c₃ T := hIn₂.trans hA₃.agreeIn
  have hx'α₃ : Misses ends s c₃ (p Lx) α := (hA₃.misses_iff hpLT α).mp hx'α₂

  have notFz : ∀ x : Fin k, (x = π ∨ x = α' ∨ x = α) → x ∉ insert ε Fm := by
    rintro x (rfl | rfl | rfl) hx <;> rcases mem_insert.mp hx with h' | h'
    · exact hπε h'
    · exact hπFm h'
    · exact hα'ε h'
    · exact hα'Fm h'
    · exact hαε h'
    · exact hαFm h'
  have hfr₂ : FrozenOn ends s c c₂ (insert ε Fm) := by
    intro i hi hcolI
    by_contra hne
    obtain ⟨hc1, hc2, -⟩ := hchg₂ i hi (Ne.symm hne)
    rcases hcolI with h' | h'
    · exact notFz _ hc1 h'
    · exact notFz _ hc2 h'
  have hfr₃ : FrozenOn ends s c₂ c₃ (insert ε Fm) := by
    intro i hi hcolI
    by_contra hne
    obtain ⟨hc1, hc2⟩ := hchg₃ i hi (Ne.symm hne)
    rcases hcolI with h' | h'
    · exact notFz _ (hc1.imp_right Or.inl) h'
    · exact notFz _ (hc2.imp_right Or.inl) h'
  have hfr : FrozenOn ends s c c₃ (insert ε Fm) := hfr₂.trans hfr₃

  have hrr' : r < r' := by
    by_contra hle
    push Not at hle
    exact hx'S (hSeq ▸ layer_mono W hle hr')
  have hWS : W ⊆ S := hSeq ▸ subset_layer W r
  have hYsub : 1 ≤ j → stage ends s c e α₀ δ (j - 1) ⊆ T.erase (p Lx) := by
    intro hj1 w hw
    have hwS : w ∈ S := hWS (stage_pred_subset_Wset hj1 hw)
    exact mem_erase.mpr ⟨fun h' => hx'S (h' ▸ hwS), hST hwS⟩
  have hr : AgreeAt ends s c c₃ (layer ends s c W (r' - 1)) := hAt.mono fun w hw =>
    mem_erase.mpr ⟨fun h' => hmin (r' - 1) (by omega) (h' ▸ hw),
      layer_Wset_subset_stage j (r' - 1) hw⟩
  set S' := layer ends s c₃ (Wset ends s c₃ e α₀ δ j) r' with hS'def
  have hS' : S' = layer ends s c W r' := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      exact layer_congr hr r' (by omega)
    · obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
      exact layer_wset_eq_of_agree hc hloop hc₃p hαE h7 hEU (hYsub hj1) hAt hIn hr r' (by omega)
  have hSS' : S ⊆ S' := hS' ▸ hSeq ▸ layer_mono W hrr'.le
  have hS'T : S' ⊆ T := hS' ▸ layer_Wset_subset_stage j r'
  have hx'S' : p Lx ∈ S' := hS' ▸ hr'

  have hallowed : ∀ d, (Allowed ends s c S α d ∨ d = π ∨ d = α' ∨ d = α) →
      Allowed ends s c₃ S' α' d := by
    rintro d (hA | rfl | rfl | rfl)
    · rcases hA with rfl | ⟨w, hw, hwd⟩
      · exact Or.inr ⟨p Lx, hx'S', hx'α₃⟩
      · have hwE : w ∈ T.erase (p Lx) := mem_erase.mpr ⟨fun h' => hx'S (h' ▸ hw), hST hw⟩
        exact Or.inr ⟨w, hSS' hw, (hAt.misses_iff hwE d).mp hwd⟩
    · exact Or.inr ⟨z, hSS' hzS, (hAt.misses_iff hzE _).mp hzπ⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨p Lx, hx'S', hx'α₃⟩
  have hcolF : ∀ i ∈ H, i ∈ s → c i ≠ α' := by
    intro i hiF hi hci
    rcases hcol i hiF hi with (h' | ⟨w, hw, hwd⟩) | h'
    · exact hα'α (hci.symm.trans h')
    · exact hel w (hST hw) (p Lx) hpLT (fun h' => hx'S (h' ▸ hw)) α' (hci ▸ hwd) hα'
    · exact hα'ε (hci.symm.trans h')
  have hmissT₀ : ∀ x d, Misses ends s c x d → Allowed ends s c S α d →
      ∃ d', Allowed ends s c₃ S' α' d' ∧ Misses ends s c₃ x d' := by
    intro x d hxd hd
    obtain ⟨d₁, hd₁, hx₁⟩ := hmiss₂ x d hxd
    obtain ⟨d₂, hd₂, hx₂⟩ := hmiss₃ x d₁ hx₁
    refine ⟨d₂, hallowed d₂ ?_, hx₂⟩
    rcases hd₂ with h2 | h2 | h2
    · rcases hd₁ with h1 | h1 | h1 | h1
      · exact Or.inl (by rw [h2, h1]; exact hd)
      · exact Or.inr (Or.inl (h2.trans h1))
      · exact Or.inr (Or.inr (Or.inl (h2.trans h1)))
      · exact Or.inr (Or.inr (Or.inr (h2.trans h1)))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h2))
  have hmissT : ∀ x d, Misses ends s c x d → (Allowed ends s c S α d ∨ d = ε) →
      ∃ d', (Allowed ends s c₃ S' α' d' ∨ d' = ε) ∧ Misses ends s c₃ x d' := by
    rintro x d hxd (hd | rfl)
    · obtain ⟨d', hd', h'⟩ := hmissT₀ x d hxd hd
      exact ⟨d', Or.inl hd', h'⟩
    · exact ⟨d, Or.inr rfl, (hfr.misses_iff x (mem_insert_self _ _)).mp hxd⟩

  have hfrd : ∀ d, d ≠ π → d ≠ α' → d ≠ α → FrozenOn ends s c c₃ {d} := by
    intro d h1 h2 h3
    have nz : ∀ x : Fin k, (x = π ∨ x = α' ∨ x = α) → x ∉ ({d} : Finset (Fin k)) := by
      rintro x (rfl | rfl | rfl) hx <;> rw [mem_singleton] at hx
      · exact h1 hx.symm
      · exact h2 hx.symm
      · exact h3 hx.symm
    have f2 : FrozenOn ends s c c₂ {d} := by
      intro i hi hcolI
      by_contra hne
      obtain ⟨hc1, hc2, -⟩ := hchg₂ i hi (Ne.symm hne)
      rcases hcolI with h' | h'
      · exact nz _ hc1 h'
      · exact nz _ hc2 h'
    have f3 : FrozenOn ends s c₂ c₃ {d} := by
      intro i hi hcolI
      by_contra hne
      obtain ⟨hc1, hc2⟩ := hchg₃ i hi (Ne.symm hne)
      rcases hcolI with h' | h'
      · exact nz _ (hc1.imp_right Or.inl) h'
      · exact nz _ (hc2.imp_right Or.inl) h'
    exact f2.trans f3

  have hadm₃ : Adm ends s e c₃ α₀ j := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · exact Or.inl hj0
    obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
    have hst0 : stage ends s c e α₀ δ 0 ⊆ T.erase (p Lx) :=
      (stage_mono (Nat.zero_le _)).trans (hYsub hj1)
    have hends : endsSet ends e ⊆ T.erase (p Lx) := (endsSet_subset_stage 0).trans hst0
    have hαE₃ : MissEnd ends s c₃ e α₀ := by
      rcases hαE with h' | h'
      · exact Or.inl ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
      · exact Or.inr ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
    have hbase : clo ends s c₃ (endsSet ends e) = clo ends s c (endsSet ends e) :=
      clo_congr (stage_closed 0) (endsSet_subset_stage 0) (hAt.mono hst0)
    exact Or.inr ⟨hαE₃, hbase ▸ h7⟩
  refine ⟨c₃, S', α', ⟨hc₃p, hadm₃, ⟨r', rfl⟩, hSS' hzS,
    (hAt.misses_iff hzE π).mp hzπ, hα'π.symm, hSS' ha₁, hSS' ha₂, hS' ▸ huS', hS' ▸ hvS',
    ?_, ?_, ?_, ?_, hα'ε, hα'Fm, ?_, hfrz.trans hfr, hS' ▸ hωS', ?_⟩, ?_⟩
  · intro i hiF hi
    rcases hcol₃ i with h' | h' | h'
    · rcases hcol₂ i with h'' | h'' | h'' | h''
      · rcases hcol i hiF hi with hA | hE'
        · exact Or.inl (hallowed _ (Or.inl (by rw [h', h'']; exact hA)))
        · exact Or.inr (by rw [h', h'']; exact hE')
      · exact Or.inl (hallowed _ (Or.inr (Or.inl (h'.trans h''))))
      · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inl (h'.trans h'')))))
      · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inr (h'.trans h'')))))
    · exact Or.inl (hallowed _ (Or.inr (Or.inl h')))
    · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inl h'))))
  · exact hmissT u a hua ha
  · exact hmissT v b hvb hb
  · refine ⟨p₂, q₂, M₂, L₂ - 1, hP₂, hM₂, hp₂0, hend₂, fun l hl hlM h' =>
      haft₂ l (by omega) hlM (hS'T h'), ?_⟩
    intro i hiF hi hci
    have hπT : c₂ i = π → (ends i).1 ∈ T := by
      intro hπ
      by_contra h1
      exact hcolF i hiF hi (hπout₂ i hi hπ h1)
    have hnin : ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) := by
      rintro ⟨h1, h2⟩
      exact hcolF i hiF hi ((hIn i hi h1 h2).trans hci)
    obtain ⟨l, hl, hlM, hql⟩ := he₃ i hi hci hπT hnin
    exact ⟨l, by omega, hlM, hql⟩
  · intro d hd
    obtain ⟨rd, hrS, hrd⟩ := hFmS d hd
    have hrE : rd ∈ T.erase (p Lx) := mem_erase.mpr ⟨fun h' => hx'S (h' ▸ hrS), hST hrS⟩
    exact ⟨rd, hSS' hrS, (hAt.misses_iff hrE d).mp hrd⟩
  · by_cases hΩ' : Ω
    · obtain ⟨hdα, hdπ⟩ := hΩ hΩ'
      rcases hdω with (rfl | ⟨y, hy, hyd⟩) | rfl
      · exact absurd rfl hdα
      · have hdα' : dω ≠ α' := fun h' =>
          hel _ hpLT y (hST hy) (fun h'' => hx'S (h'' ▸ hy)) α' hα' (h' ▸ hyd)
        have hF := hfrd dω hdπ hdα' hdα
        exact ⟨dω, Or.inl (Or.inr ⟨y, hSS' hy, (hF.misses_iff y (mem_singleton_self _)).mp hyd⟩),
          (hF.misses_iff ω (mem_singleton_self _)).mp hωd, fun _ => ⟨hdα', hdπ⟩,
          fun h'' => absurd hΩ' h''⟩
      · exact ⟨dω, Or.inr rfl, (hfr.misses_iff ω (mem_insert_self _ _)).mp hωd,
          fun _ => ⟨fun h' => hα'ε h'.symm, fun h' => hπε h'.symm⟩, fun h'' => absurd hΩ' h''⟩
    · have hdA : Allowed ends s c S α dω := hdω.resolve_right (hΩn hΩ')
      obtain ⟨d', hd', h'⟩ := hmissT₀ ω dω hωd hdA
      refine ⟨d', Or.inl hd', h', fun h'' => absurd h'' hΩ', fun _ hd'ε => ?_⟩
      rcases hd' with h1 | ⟨y, hy, hyd⟩
      · exact hα'ε (h1.symm.trans hd'ε)
      · have hyε : Misses ends s c y ε :=
          (hfr.misses_iff y (mem_insert_self _ _)).mpr (hd'ε ▸ hyd)
        exact hstop p q M lx Lx r' hP hp0 hlxL hLM havoid hFe hnoα hpLT hlast hE hr' hmin
          ⟨y, hS' ▸ hy, hyε⟩
  · refine ⟨(Finset.ssubset_iff_of_subset hSS').mpr ⟨p Lx, hx'S', hx'S⟩, hS'T, ?_⟩
    intro p' q' M' L' hP' hp'0 hM' hend' hL'M hL'T hL'last
    obtain ⟨hMM, hpp⟩ := hP.eq_of_start_miss hc hP' (hp0.trans hp'0.symm) (hp0 ▸ hzπ) hM hM'
      hpM hend'
    have hLL : L' = Lx := by
      rcases lt_trichotomy L' Lx with hlt | heq | hgt
      · exact absurd (by rw [← hpp Lx hLM.le]; exact hpLT) (hL'last Lx hlt (by omega))
      · exact heq
      · exact absurd (by rw [hpp L' (by omega)]; exact hL'T) (hlast L' hgt (by omega))
    rw [hLL, ← hpp Lx hLM.le]
    exact hx'S'
end M_GoldbergSeymour_StageFrz

section M_GoldbergSeymour_StageFrzFinal
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}
  {z : V} {π : Fin k} {H : Finset ι} {a₁ a₂ u v ω : V} {ε : Fin k}
  {Fm : Finset (Fin k)} {Ω : Prop} {c₀ : ι → Fin k}
variable [ElemCloHyp ends s k e]
set_option maxHeartbeats 4000000 in
theorem FrzStateS.final [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm Ω c₀ c S α)
    {p : ℕ → V} {q : ℕ → ι} {M lx Lx r' : ℕ} (hP : IsChainPath ends s c π α p q M)
    (hp0 : p 0 = z) (hlxL : lx < Lx) (hLM : Lx < M)
    (havoid : ∀ l, lx < l → l ≤ M → p l ∉ S)
    (hFe : ∀ i ∈ H, i ∈ s → c i = α → ∃ l, lx < l ∧ l ≤ M ∧ q l = i)
    (hnoα : ∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x α)
    (hpLT : p Lx ∈ stage ends s c e α₀ δ j)
    (hlast : ∀ n', Lx < n' → n' ≤ M → p n' ∉ stage ends s c e α₀ δ j)
    (hE : IsExit ends s c π α (stage ends s c e α₀ δ j) (fun n' => p (Lx + n'))
      (fun n' => q (Lx + n')) (M - Lx))
    (hr' : p Lx ∈ layer ends s c (Wset ends s c e α₀ δ j) r')
    (hmin : ∀ m < r', p Lx ∉ layer ends s c (Wset ends s c e α₀ δ j) m)
    (hεS' : ∃ x ∈ layer ends s c (Wset ends s c e α₀ δ j) r', Misses ends s c x ε)
    (hεin : ∀ i ∈ H, i ∈ s → c i = ε →
      (ends i).1 ∈ stage ends s c e α₀ δ j ∧ (ends i).2 ∈ stage ends s c e α₀ δ j)
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ} (hW₁ : IsWalk ends s x₁ g₁ m₁)
    (hW₂ : IsWalk ends s x₂ g₂ m₂)
    (h₁0 : x₁ 0 ∈ stage ends s c e α₀ δ j) (h₁m : x₁ m₁ ∉ stage ends s c e α₀ δ j)
    (h₂0 : x₂ 0 ∈ stage ends s c e α₀ δ j) (h₂m : x₂ m₂ ∉ stage ends s c e α₀ δ j)
    (hg₁H : ∀ l, 1 ≤ l → l ≤ m₁ → g₁ l ∈ H) (hg₂H : ∀ l, 1 ≤ l → l ≤ m₂ → g₂ l ∈ H)
    (hdisj : ∀ l₁ l₂, 1 ≤ l₁ → l₁ ≤ m₁ → 1 ≤ l₂ → l₂ ≤ m₂ → g₁ l₁ ≠ g₂ l₂)
    (hne : x₁ m₁ ≠ x₂ m₂)
    (hm₁ : ∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c (x₁ m₁) d)
    (hm₂ : ∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c (x₂ m₂) d) : False := by
  set W := Wset ends s c e α₀ δ j with hWdef
  set T := stage ends s c e α₀ δ j with hTdef
  obtain ⟨r, hSeq⟩ := h.pre
  have hc := h.proper
  have hadm := h.adm
  have hST : S ⊆ T := hSeq ▸ layer_Wset_subset_stage j r
  have hcl : Closed ends s c T := stage_closed j
  have hel : Elementary ends s c T := elementary_stage hloop hdeg hno he hNB hc hadm hjn
  have hWS : W ⊆ S := hSeq ▸ subset_layer W r
  have hzS := h.zS
  have hzT : z ∈ T := hST hzS
  have hzπ := h.zπ
  have hx'S : p Lx ∉ S := havoid Lx hlxL hLM.le

  have hrr' : r < r' := by
    by_contra hle
    push Not at hle
    exact hx'S (hSeq ▸ layer_mono W hle hr')
  set S' := layer ends s c W r' with hS'def
  have hSS' : S ⊆ S' := hSeq ▸ layer_mono W hrr'.le
  have hS'T : S' ⊆ T := layer_Wset_subset_stage j r'

  have hbd : ∀ {x : ℕ → V} {g : ℕ → ι} {m : ℕ}, (∀ l, 1 ≤ l → l ≤ m → g l ∈ H) →
      IsWalk ends s x g m → ∀ l, 1 ≤ l → l ≤ m → IsBoundary ends T (g l) →
        ∃ l', 1 ≤ l' ∧ l' ≤ M ∧ q l' = g l := by
    intro x g m hgH hW l h1 hlm hb
    have hi := hW.mem l h1 hlm
    have hcα : c (g l) = α := by
      rcases h.col _ (hgH l h1 hlm) hi with hA | hεc
      · exact Allowed.eq_of_boundary hcl hST hi hb hA
      · exfalso
        obtain ⟨x0, hx0, hx0ε⟩ := hεS'
        exact hcl _ hi hb x0 (hS'T hx0) (by rw [hεc]; exact hx0ε)
    obtain ⟨l', hl', hl'M, hq⟩ := hFe _ (hgH l h1 hlm) hi hcα
    exact ⟨l', by omega, hl'M, hq⟩
  obtain ⟨F₅, F₆, e₅, e₆, hR₅, hR₆, hD, hends, hF⟩ :=
    splice_two hP.isWalk (fun a b ha1 ha2 hb1 hb2 hab => hP.edge_inj ha1 ha2 hb1 hb2 hab) hLM.le
      (T := T) hlast hW₁ hW₂ h₁0 h₁m h₂0 h₂m (hbd hg₁H hW₁) (hbd hg₂H hW₂) hdisj
  have he₅T : e₅ ∉ T := by rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have he₆T : e₆ ∉ T := by rcases hends with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  have he56 : e₅ ≠ e₆ := by
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact hne.symm
  have hm₅ : ∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c e₅ d := by
    rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have hm₆ : ∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c e₆ d := by
    rcases hends with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption

  have hcolF : ∀ i ∈ F₅ ∪ F₆, i ∈ s → ((c i = π ∨ c i = α) ∧ ∃ l, 1 ≤ l ∧ l ≤ Lx ∧ q l = i) ∨
      (Allowed ends s c S α (c i) ∧ ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T)) := by
    intro i hiF hi
    rcases hF i hiF with ⟨l, hl1, hl2, rfl⟩ | ⟨hw, hnot⟩
    · exact Or.inl ⟨hP.col l hl1 (by omega), l, hl1, hl2, rfl⟩
    · refine Or.inr ⟨?_, hnot⟩
      have hiH : i ∈ H := by
        rcases hw with ⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩
        · exact hg₁H l hl1 hl2
        · exact hg₂H l hl1 hl2
      rcases h.col i hiH hi with hA | hεc
      · exact hA
      · exact absurd (hεin i hiH hi hεc) hnot

  obtain ⟨α', hα'⟩ := exists_misses hdeg s c (p Lx)
  have hzx' : z ≠ p Lx := fun h' => hx'S (h' ▸ hzS)
  have hα'π : α' ≠ π := fun h' => hel _ hpLT z hzT hzx'.symm α' hα' (h' ▸ hzπ)
  have hα'α : α' ≠ α := fun h' => hnoα _ hpLT (h' ▸ hα')
  have hα'S : ∀ y ∈ S, ¬ Misses ends s c y α' := fun y hy hyα =>
    hel _ hpLT y (hST hy) (fun h' => hx'S (h' ▸ hy)) α' hα' hyα
  have hK : KempeClosed ends s c π α' {v | v ∉ T} := hcl.kempeClosed_compl hzT hpLT hzπ hα'
  set φ := kempeSwap ends c π α' {v | v ∉ T} with hφdef
  have hφp : ProperOn ends s φ := hc.kempeSwap hK
  have hA : AgreeAt ends s c φ T := agreeAt_kempeSwap_of_disjoint hK (fun v hv h => h hv)
  have hIn : AgreeIn ends s c φ T := hA.agreeIn
  have hcl' : Closed ends s φ T := hA.closed_iff.mp hcl
  have hel' : Elementary ends s φ T := hA.elementary_iff.mp hel

  have hstall : ∀ i ≤ j, stage ends s φ e α₀ δ i = stage ends s c e α₀ δ i :=
    stage_eq_of_agree_adm hc hloop hadm hEU hA
  have hst : stage ends s φ e α₀ δ j = T := hstall j le_rfl
  have hadm' : Adm ends s e φ α₀ j := hadm.of_agreeAt hA
  have hlay : ∀ m ≤ r' + 1, layer ends s φ (Wset ends s φ e α₀ δ j) m = layer ends s c W m := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      exact layer_congr (hA.mono (layer_Wset_subset_stage 0 r'))
    · obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
      exact layer_wset_eq_of_agree hc hloop hφp hαE h7 hEU (stage_mono (Nat.sub_le j 1)) hA hIn
        (hA.mono (layer_Wset_subset_stage j r'))
  have hS'φ : layer ends s φ (Wset ends s φ e α₀ δ j) r' = S' := hlay r' (by omega)

  have hE' : IsExit ends s φ α' α T (fun n' => p (Lx + n')) (fun n' => q (Lx + n')) (M - Lx) := by
    have := hE.swap_out' hcl hzT hpLT hzπ hα'
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h.πα.symm hα'α.symm] at this
  have hxj1 : 1 ≤ j → p Lx ∉ stage ends s φ e α₀ δ (j - 1) := fun hj1 h' => by
    rw [hstall (j - 1) (by omega)] at h'
    exact hx'S (hWS (stage_pred_subset_Wset hj1 h'))
  have hxr' : p Lx ∈ layer ends s φ (Wset ends s φ e α₀ δ j) r' := by rw [hS'φ]; exact hr'
  have hxmin' : ∀ m < r', p Lx ∉ layer ends s φ (Wset ends s φ e α₀ δ j) m := fun m hm => by
    rw [hlay m (by omega)]; exact hmin m hm
  have hzS' : z ∈ layer ends s φ (Wset ends s φ e α₀ δ j) r' := by rw [hS'φ]; exact hSS' hzS
  have hzπ' : Misses ends s φ z π := (hA.misses_iff hzT π).mp hzπ
  have hα'φ : Misses ends s φ (p Lx) α' := (hA.misses_iff hpLT α').mp hα'
  have hnoα' : ∀ x ∈ T, ¬ Misses ends s φ x α := fun x hx h' =>
    hnoα x hx ((hA.misses_iff hx α).mpr h')

  have hAll : ∀ d, (d = π ∨ d = α' ∨ d = α ∨ ∃ y ∈ S', Misses ends s c y d) →
      Allowed ends s φ (layer ends s φ (Wset ends s φ e α₀ δ j) r') α d := by
    rw [hS'φ]
    rintro d (rfl | rfl | rfl | ⟨y, hy, hyd⟩)
    · exact Or.inr ⟨z, hSS' hzS, hzπ'⟩
    · exact Or.inr ⟨p Lx, hr', hα'φ⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hy, (hA.misses_iff (hS'T hy) d).mp hyd⟩
  have hAllS : ∀ d, Allowed ends s c S α d → (d = α ∨ ∃ y ∈ S', Misses ends s c y d) := by
    rintro d (rfl | ⟨y, hy, hyd⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hSS' hy, hyd⟩

  have hπout : ∀ i ∈ s, c i = π → ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) → φ i = α' := by
    intro i hi hci hnot
    have h1 : (ends i).1 ∉ T := by
      intro h1
      have h2 : (ends i).2 ∉ T := fun h2 => hnot ⟨h1, h2⟩
      exact hcl i hi (Or.inl ⟨h1, h2⟩) z hzT (by rw [hci]; exact hzπ)
    rw [hφdef, kempeSwap_mem_or (Or.inl hci), if_pos (show (ends i).1 ∈ {v | v ∉ T} from h1), hci,
      Equiv.swap_apply_left]
  have hmissφ : ∀ x, x ∉ T → (∃ d, (Allowed ends s c S α d ∨ d = ε) ∧ Misses ends s c x d) →
      ∃ a, Allowed ends s φ (layer ends s φ (Wset ends s φ e α₀ δ j) r') α a ∧ Misses ends s φ x a := by
    rintro x hxT ⟨d, hd, hxd⟩
    have hxC : x ∈ {v | v ∉ T} := hxT
    refine ⟨Equiv.swap π α' d, ?_, (misses_kempeSwap_of_mem_iff hK hxC _).mpr
      (by rw [Equiv.swap_apply_self]; exact hxd)⟩
    by_cases h1 : d = π
    · rw [h1, Equiv.swap_apply_left]; exact hAll _ (Or.inr (Or.inl rfl))
    by_cases h2 : d = α'
    · rw [h2, Equiv.swap_apply_right]; exact hAll _ (Or.inl rfl)
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    apply hAll
    rcases hd with hA' | rfl
    · rcases hAllS _ hA' with h'' | h''
      · exact Or.inr (Or.inr (Or.inl h''))
      · exact Or.inr (Or.inr (Or.inr h''))
    · obtain ⟨x0, hx0, hx0ε⟩ := hεS'
      exact Or.inr (Or.inr (Or.inr ⟨x0, hx0, hx0ε⟩))
  have hF1 : ∀ i ∈ F₅ ∪ F₆, i ∈ s → Allowed ends s φ (layer ends s φ (Wset ends s φ e α₀ δ j) r') α (φ i) := by
    intro i hiF hi
    have hcases : φ i = c i ∨ φ i = π ∨ φ i = α' := kempeSwap_col_cases i
    rcases hcases with h' | h' | h'
    · rw [h']
      apply hAll
      rcases hcolF i hiF hi with ⟨hc' | hc', -⟩ | ⟨hA', -⟩
      · exact Or.inl hc'
      · exact Or.inr (Or.inr (Or.inl hc'))
      · rcases hAllS _ hA' with h'' | h''
        · exact Or.inr (Or.inr (Or.inl h''))
        · exact Or.inr (Or.inr (Or.inr h''))
    · rw [h']; exact hAll _ (Or.inl rfl)
    · rw [h']; exact hAll _ (Or.inr (Or.inl rfl))
  have hF2 : ∀ i ∈ F₅ ∪ F₆, i ∈ s → (ends i).1 ∈ T → (ends i).2 ∈ T → φ i ≠ α' := by
    intro i hiF hi h1 h2
    rw [← hIn i hi h1 h2]
    rcases hcolF i hiF hi with ⟨hc' | hc', -⟩ | ⟨-, hnot⟩
    · rw [hc']; exact hα'π.symm
    · rw [hc']; exact hα'α.symm
    · exact absurd ⟨h1, h2⟩ hnot
  have hF3 : ∀ i ∈ F₅ ∪ F₆, i ∈ s → ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) → φ i ≠ π := by
    intro i hiF hi hnot hφπ
    have hpair : φ i = c i ∨ φ i = Equiv.swap π α' (c i) := kempeSwap_mem_pair
    rcases hpair with h' | h'
    · have hci : c i = π := h'.symm.trans hφπ
      rw [hπout i hi hci hnot] at hφπ
      exact hα'π hφπ
    · have hci : c i = α' := by
        rw [h'] at hφπ
        have := congrArg (Equiv.swap π α') hφπ
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      rcases hcolF i hiF hi with ⟨hc' | hc', -⟩ | ⟨hA', -⟩
      · exact hα'π (hci.symm.trans hc')
      · exact hα'α (hci.symm.trans hc')
      · rcases hA' with h'' | ⟨y, hy, hyd⟩
        · exact hα'α (hci.symm.trans h'')
        · exact hα'S y hy (hci ▸ hyd)
  obtain ⟨c', S'', α'', hst''⟩ := A3State.init (F₁ := F₅) (F₂ := F₆) (a₁ := p 0)
    (a₂ := p Lx) (u := e₅) (v := e₆) (z := z) (π := π) (N := j) hloop hdeg hno he hNB hEU le_rfl
    hjn hφp hadm' (by rw [hst]; exact hE') hα'φ (by rw [hst]; exact hnoα') hxj1 hxr' hxmin' hzS'
    hzπ' hα'π.symm (by rw [hp0]; exact hzS') hxr' (by rw [hst]; exact he₅T)
    (by rw [hst]; exact he₆T) hF1 (by rw [hst]; exact hF2) (by rw [hst]; exact hF3)
    (hmissφ e₅ he₅T hm₅) (hmissφ e₆ he₆T hm₆)
  exact hst''.false hloop hdeg hno he hNB hEU hjn he56 hR₅ hR₆ hD
end M_GoldbergSeymour_StageFrzFinal

section M_GoldbergSeymour_LevelA46Phase1
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
theorem IsChainPath.of_frozen {c₀ c : ι → Fin k} {Fz : Finset (Fin k)}
    (hF : FrozenOn ends s c₀ c Fz) {a b : Fin k} (ha : a ∈ Fz) (hb : b ∈ Fz) {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c₀ a b x g m) : IsChainPath ends s c a b x g m where
  inj := hP.inj
  mem := hP.mem
  col l h1 h2 := by
    have hcol := hP.col l h1 h2
    have hin : c₀ (g l) ∈ Fz := by rcases hcol with h | h <;> rw [h] <;> assumption
    rw [← hF _ (hP.mem l h1 h2) (Or.inl hin)]
    exact hcol
  joins := hP.joins
theorem MissAB.of_frozen {c₀ c : ι → Fin k} {Fz : Finset (Fin k)}
    (hF : FrozenOn ends s c₀ c Fz) {a b : Fin k} (ha : a ∈ Fz) (hb : b ∈ Fz) {v : V}
    (h : MissAB ends s c₀ a b v) : MissAB ends s c a b v := by
  rcases h with h | h
  · exact Or.inl ((hF.misses_iff v ha).mp h)
  · exact Or.inr ((hF.misses_iff v hb).mp h)
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {j : ℕ}
  {z : V} {π : Fin k} {H F₁ F₂ : Finset ι} {a₁ a₂ u v ω : V} {ε τ : Fin k}
  {Fm : Finset (Fin k)} {c₀ : ι → Fin k} {p₁ : ℕ → V} {q₁ : ℕ → ι} {M₁ lw : ℕ}
variable [ElemCloHyp ends s k e]
end M_GoldbergSeymour_LevelA46Phase1

section M_GoldbergSeymour_StageFrzPhases
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}
  {z : V} {π : Fin k} {H F₁ F₂ G₁ G₂ : Finset ι} {a₁ a₂ b₁ b₂ u v ω : V} {ε τ : Fin k}
  {Fm : Finset (Fin k)} {Ω : Prop} {c₀ : ι → Fin k} {p₁ : ℕ → V} {q₁ : ℕ → ι} {M₁ lw : ℕ}
variable [ElemCloHyp ends s k e]
theorem FrzStateS.step [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (huv : u ≠ v) (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) (hFH : F₁ ∪ F₂ ⊆ H) (hπε : π ≠ ε) (hπFm : π ∉ Fm)
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (hcont : ∀ i ∈ F₁ ∪ F₂, i ∈ s → c i = ε →
      ¬ IsBoundary ends (stage ends s c e α₀ δ j) i)
    (hεT : ∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x ε)
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm Ω c₀ c S α) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm Ω c₀ c' S' α' ∧ S ⊂ S' ∧
        S' ⊆ stage ends s c e α₀ δ j ∧
        FrzExitIn ends s c π α z (stage ends s c e α₀ δ j) S' := by
  obtain ⟨r, hSeq⟩ := h.pre
  have hST : S ⊆ stage ends s c e α₀ δ j := hSeq ▸ layer_Wset_subset_stage j r
  have hel : Elementary ends s c (stage ends s c e α₀ δ j) :=
    elementary_stage hloop hdeg hno he hNB h.proper h.adm hjn
  obtain ⟨a, ha, hua⟩ := h.uMiss
  obtain ⟨b, hb, hvb⟩ := h.vMiss
  obtain ⟨huT, hvT, hnoα, ⟨i₁, hi₁F, hi₁s, hb₁, hc₁⟩, ⟨i₂, hi₂F, hi₂s, hb₂, hc₂⟩⟩ :=
    two_alpha_boundary_frz (stage_closed j) hel hST h.a₁S h.a₂S hR₁ hR₂
      (fun i hiF hi hbd => (h.col i (hFH hiF) hi).resolve_right fun hε => hcont i hiF hi hε hbd)
      h.uS h.vS huv (fun hu => ha.resolve_right fun hε => hεT u hu (hε ▸ hua))
      (fun hv => hb.resolve_right fun hε => hεT v hv (hε ▸ hvb)) hua hvb
  exact h.advance hloop hdeg hno he hNB hEU hjn hπε hπFm hnoα
    (fun _ _ _ _ _ r' _ _ _ _ _ _ _ _ _ _ _ _ ⟨x, hx, hxε⟩ =>
      hεT x (layer_Wset_subset_stage j r' hx) hxε)
    (hFH (mem_union_left _ hi₁F)) (hFH (mem_union_right _ hi₂F)) hi₁s hi₂s hb₁ hb₂ hc₁ hc₂
    (fun h12 => Finset.disjoint_left.mp hdisj hi₁F (h12 ▸ hi₂F))
theorem FrzStateS.run1 [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (huv : u ≠ v) (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) (hFH : F₁ ∪ F₂ ⊆ H) (hπε : π ≠ ε) (hπFm : π ∉ Fm)
    (hP₁ : IsChainPath ends s c₀ τ ε p₁ q₁ M₁)
    (hηH : ∀ i ∈ H, i ∈ s → c₀ i = ε → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = i)
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c₀ c S α)
    (hInv : ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c₀ c' S' α' ∧
      (∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S') ∧ S ⊆ S' ∧
      ¬ ((∀ x ∈ stage ends s c' e α₀ δ j, ¬ Misses ends s c' x ε) ∧
        ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c' e α₀ δ j) := by
  suffices key : ∀ N, ∀ (c : ι → Fin k) (S : Finset V) (α : Fin k),
      Fintype.card V - S.card ≤ N →
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c₀ c S α →
      (∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S) →
      ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
        FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c₀ c' S' α' ∧
        (∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S') ∧ S ⊆ S' ∧
        ¬ ((∀ x ∈ stage ends s c' e α₀ δ j, ¬ Misses ends s c' x ε) ∧
          ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c' e α₀ δ j) from
    key _ c S α le_rfl h hInv
  have hcontOf : ∀ (c : ι → Fin k) (S : Finset V) (α : Fin k),
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c₀ c S α →
      (∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c e α₀ δ j) →
      ∀ i ∈ F₁ ∪ F₂, i ∈ s → c i = ε → ¬ IsBoundary ends (stage ends s c e α₀ δ j) i := by
    intro c S α hS hC2 i hiF hi hci
    have hc₀ : c₀ i = ε :=
      (hS.frozen i hi (Or.inr (by rw [hci]; exact mem_insert_self _ _))).trans hci
    obtain ⟨l, hl, hlM, rfl⟩ := hηH _ (hFH hiF) hi hc₀
    have hn : ∀ y, (y = p₁ l ∨ y = p₁ (l - 1)) → y ∉ stage ends s c e α₀ δ j := by
      rintro y (rfl | rfl)
      · exact hC2 l (by omega) hlM
      · exact hC2 (l - 1) (by omega) (by omega)
    have hn1 : (ends (q₁ l)).1 ∉ stage ends s c e α₀ δ j := hn _ (by
      rcases hP₁.joins l (by omega) hlM with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact Or.inl e1
      · exact Or.inr e1)
    have hn2 : (ends (q₁ l)).2 ∉ stage ends s c e α₀ δ j := hn _ (by
      rcases hP₁.joins l (by omega) hlM with ⟨-, e2⟩ | ⟨-, e2⟩
      · exact Or.inr e2
      · exact Or.inl e2)
    exact fun hb => hb.elim (fun h' => hn1 h'.1) (fun h' => hn2 h'.2)
  intro N
  induction N with
  | zero =>
    intro c S α hN hS hI
    by_cases hC : (∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x ε) ∧
        ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c e α₀ δ j
    · exfalso
      obtain ⟨c', S', α', -, hlt, -⟩ := hS.step hloop hdeg hno he hNB hEU hjn huv hR₁ hR₂ hdisj
        hFH hπε hπFm (hcontOf c S α hS hC.2) hC.1
      have h3 := Finset.card_lt_card hlt
      have h4 := Finset.card_le_univ S'
      omega
    · exact ⟨c, S, α, hS, hI, Subset.rfl, hC⟩
  | succ N ih =>
    intro c S α hN hS hI
    by_cases hC : (∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x ε) ∧
        ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c e α₀ δ j
    · obtain ⟨c', S', α', hS', hlt, hS'T, -⟩ := hS.step hloop hdeg hno he hNB hEU hjn huv hR₁
        hR₂ hdisj hFH hπε hπFm (hcontOf c S α hS hC.2) hC.1
      have h3 := Finset.card_lt_card hlt
      obtain ⟨c'', S'', α'', hS'', hI'', hsub, hC''⟩ := ih c' S' α' (by omega) hS'
        (fun l h1 h2 h' => hC.2 l h1 h2 (hS'T h'))
      exact ⟨c'', S'', α'', hS'', hI'', hlt.subset.trans hsub, hC''⟩
    · exact ⟨c, S, α, hS, hI, Subset.rfl, hC⟩
theorem FrzStateS.phase1_eta [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hjn : j ≤ n)
    (huv : u ≠ v) (huω : u ≠ ω) (hvω : v ≠ ω)
    (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v) (hFH : F₁ ∪ F₂ ⊆ H)
    (hτFm : τ ∈ Fm) (hP₁ : IsChainPath ends s c₀ τ ε p₁ q₁ M₁) (hlw : lw ≤ M₁)
    (hω : p₁ lw = ω) (hr₀τ : Misses ends s c₀ (p₁ 0) τ)
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c₀ c S α)
    (hr₀S : p₁ 0 ∈ S)
    (hx : ∃ x ∈ stage ends s c e α₀ δ j, Misses ends s c x ε) : False := by
  set T := stage ends s c e α₀ δ j with hTdef
  obtain ⟨r, hSeq⟩ := h.pre
  have hST : S ⊆ T := hSeq ▸ layer_Wset_subset_stage j r
  have hcl : Closed ends s c T := stage_closed j
  have hel : Elementary ends s c T := elementary_stage hloop hdeg hno he hNB h.proper h.adm hjn
  obtain ⟨x, hxT, hxε⟩ := hx
  have hτz : τ ∈ insert ε Fm := mem_insert_of_mem hτFm
  have hεz : ε ∈ insert ε Fm := mem_insert_self _ _
  have hP₁c := hP₁.of_frozen h.frozen hτz hεz
  have hr₀τ' : Misses ends s c (p₁ 0) τ := (h.frozen.misses_iff _ hτz).mp hr₀τ
  have hK : KempeClosed ends s c τ ε {y | y ∈ T} := hcl.kempeClosed (hST hr₀S) hxT hr₀τ' hxε
  have hωT : ω ∈ T := hω ▸ (hP₁c.mem_iff_of_closed hK lw hlw).mpr (hST hr₀S)
  obtain ⟨d, hd, hωd, -, hne⟩ := h.ωMiss
  have hdα : d = α := by
    rcases hd with (h1 | ⟨y, hy, hyd⟩) | h1
    · exact h1
    · exact (hel ω hωT y (hST hy) (fun h' => h.ωS (h' ▸ hy)) d hωd hyd).elim
    · exact absurd h1 (hne not_false)
  have hωα : Misses ends s c ω α := hdα ▸ hωd
  have hin : ∀ (Fx : Finset ι) (ax y : V), Fx ⊆ H → ax ∈ S → Reaches ends s Fx ax y → y ∈ T := by
    intro Fx ax y hFx hax hR
    by_contra hyT
    obtain ⟨i, hiF, hi, hbi⟩ := hR T (hST hax) hyT
    rcases h.col i (hFx hiF) hi with hA | hεc
    · exact hcl i hi hbi ω hωT (by rw [Allowed.eq_of_boundary hcl hST hi hbi hA]; exact hωα)
    · exact hcl i hi hbi x hxT (by rw [hεc]; exact hxε)
  have huT := hin F₁ a₁ u (subset_union_left.trans hFH) h.a₁S hR₁
  have hvT := hin F₂ a₂ v (subset_union_right.trans hFH) h.a₂S hR₂
  have hmε : ∀ y, y ∈ T → y ∉ S → y ≠ ω →
      (∃ a, (Allowed ends s c S α a ∨ a = ε) ∧ Misses ends s c y a) → Misses ends s c y ε := by
    rintro y hyT hyS hyω ⟨a, ha, hya⟩
    rcases ha with (rfl | ⟨y', hy', hy'a⟩) | rfl
    · exact (hel y hyT ω hωT hyω a hya hωα).elim
    · exact (hel y hyT y' (hST hy') (fun h' => hyS (h' ▸ hy')) a hya hy'a).elim
    · exact hya
  exact hel u huT v hvT huv ε (hmε u huT h.uS huω h.uMiss) (hmε v hvT h.vS hvω h.vMiss)
set_option maxHeartbeats 1600000 in
theorem FrzStateS.step2 [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (huv : u ≠ v) (huω : u ≠ ω) (hvω : v ≠ ω)
    (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) (hFH : F₁ ∪ F₂ ⊆ H)
    (hG₁ : Reaches ends s G₁ b₁ ω) (hG₂ : Reaches ends s G₂ b₂ ω)
    (hdisjG : Disjoint G₁ G₂) (hGH : G₁ ∪ G₂ ⊆ H)
    (hGε : ∀ i ∈ G₁ ∪ G₂, i ∈ s → c₀ i ≠ ε)
    (hπε : π ≠ ε) (hπFm : π ∉ Fm) {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm True c₀ c S α)
    (hb₁ : b₁ ∈ stage ends s c e α₀ δ j) (hb₂ : b₂ ∈ stage ends s c e α₀ δ j)
    (hstop : FrzStopS ends s e α₀ δ j c π α z H S ε) :
    ∃ (c' : ι → Fin k) (S' : Finset V) (α' : Fin k),
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm True c₀ c' S' α' ∧ S ⊂ S' ∧
        S' ⊆ stage ends s c e α₀ δ j ∧
        FrzExitIn ends s c π α z (stage ends s c e α₀ δ j) S' := by
  set T := stage ends s c e α₀ δ j with hTdef
  obtain ⟨r, hSeq⟩ := h.pre
  have hST : S ⊆ T := hSeq ▸ layer_Wset_subset_stage j r
  have hcl : Closed ends s c T := stage_closed j
  have hel : Elementary ends s c T := elementary_stage hloop hdeg hno he hNB h.proper h.adm hjn
  obtain ⟨dω, hdω, hωd, hΩ, -⟩ := h.ωMiss
  obtain ⟨hdα, -⟩ := hΩ trivial
  obtain ⟨a, ha, hua⟩ := h.uMiss
  obtain ⟨b, hb, hvb⟩ := h.vMiss
  have hGε' : ∀ i ∈ G₁ ∪ G₂, i ∈ s → c i ≠ ε := by
    intro i hiG hi hci
    have := h.frozen i hi (Or.inr (by rw [hci]; exact mem_insert_self _ _))
    exact hGε i hiG hi (this.trans hci)
  have hωε : ω ∈ T → Misses ends s c ω ε := by
    intro hωT
    rcases hdω with (rfl | ⟨y, hy, hyd⟩) | rfl
    · exact absurd rfl hdα
    · exact (hel ω hωT y (hST hy) (fun h' => h.ωS (h' ▸ hy)) dω hωd hyd).elim
    · exact hωd
  have hin : ∀ y d, y ∉ S → (Allowed ends s c S α d ∨ d = ε) → Misses ends s c y d → y ∈ T →
      Misses ends s c y α ∨ Misses ends s c y ε := by
    intro y d hyS hd hyd hyT
    rcases hd with (rfl | ⟨y', hy', hy'd⟩) | rfl
    · exact Or.inl hyd
    · exact (hel y hyT y' (hST hy') (fun h' => hyS (h' ▸ hy')) d hyd hy'd).elim
    · exact Or.inr hyd
  have hbd : ∀ i ∈ H, i ∈ s → IsBoundary ends T i → c i = α ∨ c i = ε := by
    intro i hiH hi hbd
    rcases h.col i hiH hi with hA | hE
    · exact Or.inl (Allowed.eq_of_boundary hcl hST hi hbd hA)
    · exact Or.inr hE
  have hbG : ∀ i ∈ G₁ ∪ G₂, i ∈ s → IsBoundary ends T i → c i = α := fun i hiG hi hbd' =>
    (hbd i (hGH hiG) hi hbd').resolve_right (hGε' i hiG hi)
  have hnoα : ∀ x ∈ T, ¬ Misses ends s c x α := by
    intro x₀ hx₀ hx₀α
    have hωT : ω ∈ T := by
      by_contra hωT
      obtain ⟨i, hiG, hi, hbi⟩ := hG₁ T hb₁ hωT
      exact hcl i hi hbi x₀ hx₀ (by rw [hbG i (mem_union_left _ hiG) hi hbi]; exact hx₀α)
    have hωε' := hωε hωT
    have hinT : ∀ (Fx : Finset ι) (ax y : V), Fx ⊆ H → ax ∈ S → Reaches ends s Fx ax y →
        y ∈ T := by
      intro Fx ax y hFx hax hR
      by_contra hyT
      obtain ⟨i, hiF, hi, hbi⟩ := hR T (hST hax) hyT
      rcases hbd i (hFx hiF) hi hbi with hc' | hc'
      · exact hcl i hi hbi x₀ hx₀ (by rw [hc']; exact hx₀α)
      · exact hcl i hi hbi ω hωT (by rw [hc']; exact hωε')
    have huT := hinT F₁ a₁ u (subset_union_left.trans hFH) h.a₁S hR₁
    have hvT := hinT F₂ a₂ v (subset_union_right.trans hFH) h.a₂S hR₂
    have huα : Misses ends s c u α := (hin u a h.uS ha hua huT).resolve_right
      fun h' => hel u huT ω hωT huω ε h' hωε'
    have hvα : Misses ends s c v α := (hin v b h.vS hb hvb hvT).resolve_right
      fun h' => hel v hvT ω hωT hvω ε h' hωε'
    exact hel u huT v hvT huv α huα hvα
  by_cases hωT : ω ∈ T
  · have hωε' := hωε hωT
    have hout : ∀ y d, y ∉ S → y ≠ ω → (Allowed ends s c S α d ∨ d = ε) →
        Misses ends s c y d → y ∉ T := by
      intro y d hyS hyω hd hyd hyT
      rcases hin y d hyS hd hyd hyT with h' | h'
      · exact hnoα y hyT h'
      · exact hel y hyT ω hωT hyω ε h' hωε'
    have huT := hout u a h.uS huω ha hua
    have hvT := hout v b h.vS hvω hb hvb
    have hcF : ∀ i ∈ F₁ ∪ F₂, i ∈ s → IsBoundary ends T i → c i = α := fun i hiF hi hbi =>
      (hbd i (hFH hiF) hi hbi).resolve_right fun hc' =>
        hcl i hi hbi ω hωT (by rw [hc']; exact hωε')
    obtain ⟨i₁, hi₁F, hi₁s, hb₁'⟩ := hR₁ T (hST h.a₁S) huT
    obtain ⟨i₂, hi₂F, hi₂s, hb₂'⟩ := hR₂ T (hST h.a₂S) hvT
    exact h.advance hloop hdeg hno he hNB hEU hjn hπε hπFm hnoα hstop
      (hFH (mem_union_left _ hi₁F)) (hFH (mem_union_right _ hi₂F)) hi₁s hi₂s hb₁' hb₂'
      (hcF i₁ (mem_union_left _ hi₁F) hi₁s hb₁') (hcF i₂ (mem_union_right _ hi₂F) hi₂s hb₂')
      (fun h12 => Finset.disjoint_left.mp hdisj hi₁F (h12 ▸ hi₂F))
  · obtain ⟨i₁, hi₁G, hi₁s, hb₁'⟩ := hG₁ T hb₁ hωT
    obtain ⟨i₂, hi₂G, hi₂s, hb₂'⟩ := hG₂ T hb₂ hωT
    exact h.advance hloop hdeg hno he hNB hEU hjn hπε hπFm hnoα hstop
      (hGH (mem_union_left _ hi₁G)) (hGH (mem_union_right _ hi₂G)) hi₁s hi₂s hb₁' hb₂'
      (hbG i₁ (mem_union_left _ hi₁G) hi₁s hb₁') (hbG i₂ (mem_union_right _ hi₂G) hi₂s hb₂')
      (fun h12 => Finset.disjoint_left.mp hdisjG hi₁G (h12 ▸ hi₂G))
theorem FrzStateS.run2 [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (huv : u ≠ v) (huω : u ≠ ω) (hvω : v ≠ ω)
    (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) (hFH : F₁ ∪ F₂ ⊆ H)
    (hG₁ : Reaches ends s G₁ b₁ ω) (hG₂ : Reaches ends s G₂ b₂ ω)
    (hdisjG : Disjoint G₁ G₂) (hGH : G₁ ∪ G₂ ⊆ H)
    (hGε : ∀ i ∈ G₁ ∪ G₂, i ∈ s → c₀ i ≠ ε) (hπε : π ≠ ε) (hπFm : π ∉ Fm)
    (Good : (ι → Fin k) → Finset V → Fin k → Prop)
    (hGood : ∀ c S α, FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm True c₀ c S α →
      Good c S α → (b₁ ∈ stage ends s c e α₀ δ j ∧ b₂ ∈ stage ends s c e α₀ δ j) ∧
        FrzStopS ends s e α₀ δ j c π α z H S ε)
    (hGoodS : ∀ c S α c' S' α',
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm True c₀ c S α → Good c S α →
      S ⊂ S' → S' ⊆ stage ends s c e α₀ δ j →
      FrzExitIn ends s c π α z (stage ends s c e α₀ δ j) S' → Good c' S' α')
    {c : ι → Fin k} {S : Finset V} {α : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm True c₀ c S α)
    (hG : Good c S α) : False := by
  suffices key : ∀ N, ∀ (c : ι → Fin k) (S : Finset V) (α : Fin k),
      Fintype.card V - S.card ≤ N →
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm True c₀ c S α → Good c S α → False
    from key _ c S α le_rfl h hG
  intro N
  induction N with
  | zero =>
    intro c S α hN hS hG
    obtain ⟨⟨hb₁, hb₂⟩, hst⟩ := hGood c S α hS hG
    obtain ⟨c', S', α', -, hlt, -⟩ := hS.step2 hloop hdeg hno he hNB hEU hjn huv
      huω hvω hR₁ hR₂ hdisj hFH hG₁ hG₂ hdisjG hGH hGε hπε hπFm hb₁ hb₂ hst
    have h3 := Finset.card_lt_card hlt
    have h4 := Finset.card_le_univ S'
    omega
  | succ N ih =>
    intro c S α hN hS hG
    obtain ⟨⟨hb₁, hb₂⟩, hst⟩ := hGood c S α hS hG
    obtain ⟨c', S', α', hS', hlt, hS'T, hex⟩ := hS.step2 hloop hdeg hno he hNB hEU hjn huv
      huω hvω hR₁ hR₂ hdisj hFH hG₁ hG₂ hdisjG hGH hGε hπε hπFm hb₁ hb₂ hst
    have h3 := Finset.card_lt_card hlt
    exact ih c' S' α' (by omega) hS' (hGoodS c S α c' S' α' hS hG hlt hS'T hex)
end M_GoldbergSeymour_StageFrzPhases

section M_GoldbergSeymour_StageA46Phase2
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}
  {z : V} {π τ η : Fin k} {H F₁ F₂ : Finset ι} {a₁ a₂ u v ω : V}
  {Fm : Finset (Fin k)} {c₀ : ι → Fin k} {p₁ : ℕ → V} {q₁ : ℕ → ι} {M₁ lw : ℕ}
variable [ElemCloHyp ends s k e]
set_option maxHeartbeats 4000000 in
theorem FrzStateS.phase2_false [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjn : j ≤ n)
    (hτη : τ ≠ η) (hπη : π ≠ η) (hπFm : π ∉ Fm)
    {c : ι → Fin k} {S : Finset V} {αi : Fin k}
    (h : FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω η Fm False c₀ c S αi)
    (hτFm : τ ∈ Fm)
    (hP₁ : IsChainPath ends s c₀ τ η p₁ q₁ M₁) (hM₁ : 1 ≤ M₁)
    (hend₁ : MissAB ends s c₀ τ η (p₁ M₁)) (hr₀ : Misses ends s c₀ (p₁ 0) τ)
    (hr₀S : p₁ 0 ∈ S) (hlw : lw ≤ M₁) (hω : p₁ lw = ω)
    (hInv : ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S)
    (hηT : ∀ x ∈ stage ends s c e α₀ δ j, ¬ Misses ends s c x η)
    (hmeet : ∃ l, lw ≤ l ∧ l ≤ M₁ ∧ p₁ l ∈ stage ends s c e α₀ δ j)
    (hηH : ∀ i ∈ H, i ∈ s → c₀ i = η → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = i)
    (huv : u ≠ v) (huω : u ≠ ω) (hvω : v ≠ ω)
    (hR₁ : Reaches ends s F₁ a₁ u) (hR₂ : Reaches ends s F₂ a₂ v)
    (hdisj : Disjoint F₁ F₂) (hFH : F₁ ∪ F₂ ⊆ H)
    {xu xv xpu xpv : ℕ → V} {gu gv gpu gpv : ℕ → ι} {mu mv mpu mpv : ℕ}
    (hXu : IsWalk ends s xu gu mu) (hXv : IsWalk ends s xv gv mv)
    (hXu0 : xu 0 = a₁) (hXum : xu mu = u) (hXv0 : xv 0 = a₂) (hXvm : xv mv = v)
    (hXuH : EdgesIn gu mu H) (hXvH : EdgesIn gv mv H)
    (hXuv : ∀ a b, 1 ≤ a → a ≤ mu → 1 ≤ b → b ≤ mv → gu a ≠ gv b)
    (hXpu : IsWalk ends s xpu gpu mpu) (hXpv : IsWalk ends s xpv gpv mpv)
    (hXpu0 : xpu 0 = u) (hXpum : xpu mpu = ω) (hXpv0 : xpv 0 = v) (hXpvm : xpv mpv = ω)
    (hXpuH : EdgesIn gpu mpu H) (hXpvH : EdgesIn gpv mpv H) : False := by
  set T₁ := stage ends s c e α₀ δ j with hT₁def
  obtain ⟨r, hSeq⟩ := h.pre
  have hST : S ⊆ T₁ := hSeq ▸ layer_Wset_subset_stage j r
  have hc := h.proper
  have hel₁ : Elementary ends s c T₁ := elementary_stage hloop hdeg hno he hNB hc h.adm hjn

  have hτz : τ ∈ insert η Fm := mem_insert_of_mem hτFm
  have hηz : η ∈ insert η Fm := mem_insert_self _ _
  have hP₁c : IsChainPath ends s c τ η p₁ q₁ M₁ := hP₁.of_frozen h.frozen hτz hηz
  have hend₁c : MissAB ends s c τ η (p₁ M₁) := hend₁.of_frozen h.frozen hτz hηz
  have hr₀c : Misses ends s c (p₁ 0) τ := (h.frozen.misses_iff _ hτz).mp hr₀
  have hqinj : ∀ a b, 1 ≤ a → a ≤ M₁ → 1 ≤ b → b ≤ M₁ → q₁ a = q₁ b → a = b :=
    fun a b ha1 ha2 hb1 hb2 hab => hP₁c.edge_inj ha1 ha2 hb1 hb2 hab

  set lb := Nat.findGreatest (fun l => p₁ l ∈ S) M₁ with hlbdef
  have hlbS : p₁ lb ∈ S := Nat.findGreatest_spec (P := fun l => p₁ l ∈ S) (Nat.zero_le _) hr₀S
  have hlbM : lb ≤ M₁ := Nat.findGreatest_le M₁
  have hafterS : ∀ l, lb < l → l ≤ M₁ → p₁ l ∉ S := fun l h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  have hlblw : lb < lw := by
    by_contra hc'
    exact hInv lb (by omega) hlbM hlbS
  obtain ⟨l₀, hl₀1, hl₀2, hl₀T⟩ := hmeet
  set ly := Nat.findGreatest (fun l => p₁ l ∈ T₁) M₁ with hlydef
  have hlyT : p₁ ly ∈ T₁ := Nat.findGreatest_spec (P := fun l => p₁ l ∈ T₁) hl₀2 hl₀T
  have hlyM : ly ≤ M₁ := Nat.findGreatest_le M₁
  have hlwly : lw ≤ ly := le_trans hl₀1 (Nat.le_findGreatest hl₀2 hl₀T)
  have hafterT : ∀ l, ly < l → l ≤ M₁ → p₁ l ∉ T₁ := fun l h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2

  have hαiτ : αi ≠ τ := fun h' => h.αFm (h' ▸ hτFm)
  have hαiη : αi ≠ η := h.αε
  have hπτ : π ≠ τ := fun h' => hπFm (h' ▸ hτFm)
  have hsegcol : ∀ i ∈ segE q₁ lb ly, c i = τ ∨ c i = η := by
    intro i hi
    obtain ⟨l, hl1, hl2, rfl⟩ := mem_segE.mp hi
    exact hP₁c.col l (by omega) (by omega)

  have hG₁ : Reaches ends s (segE q₁ lb lw) (p₁ lb) ω :=
    hω ▸ hP₁c.isWalk.reaches_seg hlblw.le hlw
  have hG₂ : Reaches ends s (segE q₁ lw ly) (p₁ ly) ω :=
    hω ▸ (hP₁c.isWalk.reaches_seg hlwly hlyM).symm
  have hdisjG : Disjoint (segE q₁ lb lw) (segE q₁ lw ly) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨l, hl1, hl2, rfl⟩ := mem_segE.mp h1
    obtain ⟨l', hl1', hl2', h'⟩ := mem_segE.mp h2
    have := hqinj l' l (by omega) (by omega) (by omega) (by omega) h'
    omega
  have hGH : segE q₁ lb lw ∪ segE q₁ lw ly ⊆ H ∪ segE q₁ lb ly := by
    intro i hi
    apply mem_union_right
    rcases mem_union.mp hi with h' | h' <;> obtain ⟨l, hl1, hl2, rfl⟩ := mem_segE.mp h' <;>
      exact mem_segE.mpr ⟨l, by omega, by omega, rfl⟩
  have hGε : ∀ i ∈ segE q₁ lb lw ∪ segE q₁ lw ly, i ∈ s → c i ≠ αi := by
    intro i hi _ hci
    have : i ∈ segE q₁ lb ly := by
      rcases mem_union.mp hi with h' | h' <;> obtain ⟨l, hl1, hl2, rfl⟩ := mem_segE.mp h' <;>
        exact mem_segE.mpr ⟨l, by omega, by omega, rfl⟩
    rcases hsegcol i this with h' | h'
    · exact hαiτ (hci.symm.trans h')
    · exact hαiη (hci.symm.trans h')
  have hmap : ∀ d, (Allowed ends s c S αi d ∨ d = η) → (Allowed ends s c S η d ∨ d = αi) := by
    rintro d ((h' | ⟨y, hy, hyd⟩) | h')
    · exact Or.inr h'
    · exact Or.inl (Or.inr ⟨y, hy, hyd⟩)
    · exact Or.inl (Or.inl h')

  have h₂ : FrzStateS ends s e α₀ δ j (p₁ 0) τ (H ∪ segE q₁ lb ly) a₁ a₂ u v ω αi {π} True
      c c S η := by
    refine ⟨hc, h.adm, h.pre, hr₀S, hr₀c, hτη, h.a₁S, h.a₂S,
      h.uS, h.vS, ?_, ?_, ?_, ?_, hαiη.symm, fun h' => hπη (mem_singleton.mp h').symm, ?_,
      FrozenOn.refl _ _, h.ωS, ?_⟩
    · intro i hi hi'
      rcases mem_union.mp hi with hH | hseg
      · exact hmap _ (h.col i hH hi')
      · rcases hsegcol i hseg with h' | h'
        · exact Or.inl (Or.inr ⟨p₁ 0, hr₀S, h' ▸ hr₀c⟩)
        · exact Or.inl (Or.inl h')
    · obtain ⟨a, ha, hua⟩ := h.uMiss
      exact ⟨a, hmap a ha, hua⟩
    · obtain ⟨b, hb, hvb⟩ := h.vMiss
      exact ⟨b, hmap b hb, hvb⟩
    · refine ⟨p₁, q₁, M₁, lb, hP₁c, hM₁, rfl, hend₁c, hafterS, ?_⟩
      · intro i hi hi' hci
        rcases mem_union.mp hi with hH | hseg
        · have hc₀ : c₀ i = η := (h.frozen i hi' (Or.inr (by rw [hci]; exact hηz))).trans hci
          obtain ⟨l, hl, hlM, hq⟩ := hηH i hH hi' hc₀
          exact ⟨l, by omega, hlM, hq⟩
        · obtain ⟨l, hl1, hl2, hq⟩ := mem_segE.mp hseg
          exact ⟨l, by omega, by omega, hq⟩
    · intro d hd
      rw [mem_singleton] at hd
      exact ⟨z, h.zS, hd ▸ h.zπ⟩
    · obtain ⟨d, hd, hωd, -, hne⟩ := h.ωMiss
      have hdη : d ≠ η := hne not_false
      have hdτ : d ≠ τ := by
        intro hdτ
        have hωτ : Misses ends s c (p₁ lw) τ := by rw [hω, ← hdτ]; exact hωd
        rcases Nat.lt_or_ge lw M₁ with hlt | hge
        · exact hP₁c.not_missAB hc (by omega : 1 ≤ lw) (by omega) (Or.inl hωτ)
        · have hωT : p₁ lw ∈ T₁ := by
            have : lw = ly := by omega
            rw [this]; exact hlyT
          exact hel₁ _ hωT (p₁ 0) (hST hr₀S) (fun h' => h.ωS (hω ▸ h' ▸ hr₀S)) τ hωτ hr₀c
      rcases hd with (hA | ⟨y, hy, hyd⟩) | hE
      · exact ⟨d, Or.inr hA, hωd, fun _ => ⟨hdη, hdτ⟩, fun h' => absurd trivial h'⟩
      · exact ⟨d, Or.inl (Or.inr ⟨y, hy, hyd⟩), hωd, fun _ => ⟨hdη, hdτ⟩,
          fun h' => absurd trivial h'⟩
      · exact absurd hE hdη

  refine h₂.run2 hloop hdeg hno he hNB hEU hjn huv huω hvω hR₁ hR₂ hdisj
    (hFH.trans subset_union_left) hG₁ hG₂ hdisjG hGH hGε hαiτ.symm
    (fun h' => hπτ (mem_singleton.mp h').symm)
    (fun c' S' α' => S ⊆ S' ∧ (p₁ ly ∈ S' ∨ (c' = c ∧ α' = η))) ?_ ?_ ⟨Subset.rfl, Or.inr ⟨rfl, rfl⟩⟩
  ·
    rintro c' S' α' hst' ⟨hSS', hy⟩
    obtain ⟨r₂, hSeq₂⟩ := hst'.pre
    have hS'T' : S' ⊆ stage ends s c' e α₀ δ j := hSeq₂ ▸ layer_Wset_subset_stage j r₂
    have hlyT' : p₁ ly ∈ stage ends s c' e α₀ δ j := by
      rcases hy with hy | ⟨rfl, -⟩
      · exact hS'T' hy
      · exact hlyT
    refine ⟨⟨hS'T' (hSS' hlbS), hlyT'⟩, ?_⟩
    intro p q M lx Lx r' hP hp0 hlxL hLM havoid hFe hnoα hpLT hlast hE hr' hmin hεS'
    have hel' : Elementary ends s c' (stage ends s c' e α₀ δ j) :=
      elementary_stage hloop hdeg hno he hNB hst'.proper hst'.adm hjn
    have hcl' : Closed ends s c' (stage ends s c' e α₀ δ j) := stage_closed j

    have hεin : ∀ i ∈ H ∪ segE q₁ lb ly, i ∈ s → c' i = αi →
        (ends i).1 ∈ stage ends s c' e α₀ δ j ∧ (ends i).2 ∈ stage ends s c' e α₀ δ j := by
      intro i hiH hi hci
      have hcc : c i = αi :=
        (hst'.frozen i hi (Or.inr (by rw [hci]; exact mem_insert_self _ _))).trans hci
      have hiH₁ : i ∈ H := by
        rcases mem_union.mp hiH with h' | h'
        · exact h'
        · rcases hsegcol i h' with h'' | h''
          · exact absurd (hcc.symm.trans h'') hαiτ
          · exact absurd (hcc.symm.trans h'') hαiη
      obtain ⟨pC, qC, MC, lxC, hPC, hMC, hpC0, hpCM, -, hFeC⟩ := h.chainE
      obtain ⟨l, hl, hlM, rfl⟩ := hFeC i hiH₁ hi hcc
      have hFz : π ∈ insert αi ({π} : Finset (Fin k)) := mem_insert_of_mem (mem_singleton_self _)
      have hFz' : αi ∈ insert αi ({π} : Finset (Fin k)) := mem_insert_self _ _
      have hPC' := hPC.of_frozen hst'.frozen hFz hFz'
      obtain ⟨x₀, hx₀, hx₀ε⟩ := hεS'
      have hzπ' : Misses ends s c' z π := (hst'.frozen.misses_iff z hFz).mp h.zπ
      have hzT' : z ∈ stage ends s c' e α₀ δ j := hS'T' (hSS' h.zS)
      have hK : KempeClosed ends s c' π αi {y | y ∈ stage ends s c' e α₀ δ j} :=
        hcl'.kempeClosed hzT' (layer_Wset_subset_stage j r' hx₀) hzπ' hx₀ε
      have hall : ∀ l' ≤ MC, pC l' ∈ stage ends s c' e α₀ δ j := fun l' hl' =>
        (hPC'.mem_iff_of_closed hK l' hl').mpr (by rw [hpC0]; exact hzT')
      rcases hPC.joins l (by omega) hlM with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact ⟨by rw [e1]; exact hall l hlM, by rw [e2]; exact hall (l - 1) (by omega)⟩
      · exact ⟨by rw [e1]; exact hall (l - 1) (by omega), by rw [e2]; exact hall l hlM⟩

    have hinε : ∀ y, y ∉ S' → (∃ d, (Allowed ends s c' S' α' d ∨ d = αi) ∧
        Misses ends s c' y d) → y ∈ stage ends s c' e α₀ δ j → Misses ends s c' y αi := by
      rintro y hyS ⟨d, hd, hyd⟩ hyT
      rcases hd with (rfl | ⟨y', hy', hy'd⟩) | rfl
      · exact absurd hyd (hnoα y hyT)
      · exact (hel' y hyT y' (hS'T' hy') (fun h' => hyS (h' ▸ hy')) d hyd hy'd).elim
      · exact hyd
    have huM := hst'.uMiss
    have hvM := hst'.vMiss
    obtain ⟨dω, hdω, hωd, -⟩ := hst'.ωMiss
    have hωM : ∃ d, (Allowed ends s c' S' α' d ∨ d = αi) ∧ Misses ends s c' ω d := ⟨dω, hdω, hωd⟩
    have hεu : u ∈ stage ends s c' e α₀ δ j → Misses ends s c' u αi := hinε u hst'.uS huM
    have hεv : v ∈ stage ends s c' e α₀ δ j → Misses ends s c' v αi := hinε v hst'.vS hvM
    have hεω : ω ∈ stage ends s c' e α₀ δ j → Misses ends s c' ω αi := hinε ω hst'.ωS hωM
    have hlbT' : p₁ lb ∈ stage ends s c' e α₀ δ j := hS'T' (hSS' hlbS)
    by_cases huT : u ∈ stage ends s c' e α₀ δ j
    · have hvT : v ∉ stage ends s c' e α₀ δ j := fun hv =>
        hel' u huT v hv huv αi (hεu huT) (hεv hv)
      have hωT : ω ∉ stage ends s c' e α₀ δ j := fun hw =>
        hel' u huT ω hw huω αi (hεu huT) (hεω hw)
      obtain ⟨Y₁, Y₂, f₁, f₂, n₁, n₂, hY₁, hY₂, hst0, hY₁e, hY₂e, hdis, hE₁, hE₂⟩ :=
        splice_first_meet hP₁c.isWalk hqinj hlblw.le hlwly hlyM hXpv (hXpvm.trans hω.symm)
      have h0₁ : Y₁ 0 ∈ stage ends s c' e α₀ δ j := by
        rcases hst0 with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] <;> assumption
      have h0₂ : Y₂ 0 ∈ stage ends s c' e α₀ δ j := by
        rcases hst0 with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h'] <;> assumption
      have hEd : ∀ {f : ℕ → ι} {m : ℕ}, EdgesIn f m ({i | ∃ l, lb < l ∧ l ≤ ly ∧ q₁ l = i} ∪
          {i | ∃ l, 0 < l ∧ l ≤ mpv ∧ gpv l = i}) → ∀ l, 1 ≤ l → l ≤ m →
            f l ∈ H ∪ segE q₁ lb ly := by
        intro f m hf l h1 h2
        rcases hf l h1 h2 with ⟨l', hl1, hl2, hq⟩ | ⟨l', hl1, hl2, hq⟩
        · exact mem_union_right _ (mem_segE.mpr ⟨l', by omega, hl2, hq⟩)
        · exact mem_union_left _ (hq ▸ hXpvH l' hl1 hl2)
      exact hst'.final hloop hdeg hno he hNB hEU hjn hP hp0 hlxL hLM havoid hFe
        hnoα hpLT hlast hE hr' hmin hεS' hεin hY₁ hY₂ h0₁
        (by rw [hY₁e, hω]; exact hωT) h0₂ (by rw [hY₂e, hXpv0]; exact hvT) (hEd hE₁) (hEd hE₂) hdis
        (by rw [hY₁e, hY₂e, hω, hXpv0]; exact hvω.symm) (by rw [hY₁e, hω]; exact hωM)
        (by rw [hY₂e, hXpv0]; exact hvM)
    by_cases hvT : v ∈ stage ends s c' e α₀ δ j
    · have hωT : ω ∉ stage ends s c' e α₀ δ j := fun hw =>
        hel' v hvT ω hw hvω αi (hεv hvT) (hεω hw)
      obtain ⟨Y₁, Y₂, f₁, f₂, n₁, n₂, hY₁, hY₂, hst0, hY₁e, hY₂e, hdis, hE₁, hE₂⟩ :=
        splice_first_meet hP₁c.isWalk hqinj hlblw.le hlwly hlyM hXpu (hXpum.trans hω.symm)
      have h0₁ : Y₁ 0 ∈ stage ends s c' e α₀ δ j := by
        rcases hst0 with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] <;> assumption
      have h0₂ : Y₂ 0 ∈ stage ends s c' e α₀ δ j := by
        rcases hst0 with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h'] <;> assumption
      have hEd : ∀ {f : ℕ → ι} {m : ℕ}, EdgesIn f m ({i | ∃ l, lb < l ∧ l ≤ ly ∧ q₁ l = i} ∪
          {i | ∃ l, 0 < l ∧ l ≤ mpu ∧ gpu l = i}) → ∀ l, 1 ≤ l → l ≤ m →
            f l ∈ H ∪ segE q₁ lb ly := by
        intro f m hf l h1 h2
        rcases hf l h1 h2 with ⟨l', hl1, hl2, hq⟩ | ⟨l', hl1, hl2, hq⟩
        · exact mem_union_right _ (mem_segE.mpr ⟨l', by omega, hl2, hq⟩)
        · exact mem_union_left _ (hq ▸ hXpuH l' hl1 hl2)
      exact hst'.final hloop hdeg hno he hNB hEU hjn hP hp0 hlxL hLM havoid hFe
        hnoα hpLT hlast hE hr' hmin hεS' hεin hY₁ hY₂ h0₁
        (by rw [hY₁e, hω]; exact hωT) h0₂ (by rw [hY₂e, hXpu0]; exact huT) (hEd hE₁) (hEd hE₂)
        hdis (by rw [hY₁e, hY₂e, hω, hXpu0]; exact huω.symm) (by rw [hY₁e, hω]; exact hωM)
        (by rw [hY₂e, hXpu0]; exact huM)
    · exact hst'.final hloop hdeg hno he hNB hEU hjn hP hp0 hlxL hLM havoid hFe
        hnoα hpLT hlast hE hr' hmin hεS' hεin hXu hXv
        (by rw [hXu0]; exact hS'T' (hSS' h.a₁S)) (by rw [hXum]; exact huT)
        (by rw [hXv0]; exact hS'T' (hSS' h.a₂S)) (by rw [hXvm]; exact hvT)
        (fun l h1 h2 => mem_union_left _ (hXuH l h1 h2))
        (fun l h1 h2 => mem_union_left _ (hXvH l h1 h2)) hXuv
        (by rw [hXum, hXvm]; exact huv) (by rw [hXum]; exact huM) (by rw [hXvm]; exact hvM)
  · rintro c' S' α' c'' S'' α'' hst' ⟨hSS', hy⟩ hlt hS''T hex
    refine ⟨hSS'.trans hlt.subset, ?_⟩
    rcases hy with hy | ⟨rfl, rfl⟩
    · exact Or.inl (hlt.subset hy)
    · exact Or.inl (hex p₁ q₁ M₁ ly hP₁c rfl hM₁ hend₁c hlyM hlyT hafterT)
end M_GoldbergSeymour_StageA46Phase2

section M_GoldbergSeymour_StageFrzInit
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ} {z : V} {π : Fin k} {H : Finset ι}
  {a₁ a₂ u v ω : V} {ε : Fin k} {Fm : Finset (Fin k)}
variable [ElemCloHyp ends s k e]
set_option maxHeartbeats 1000000 in
theorem FrzStateS.init [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjN : j ≤ N)
    (hNn : N ≤ n) {c : ι → Fin k} (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N) {α' β : Fin k} {E : ℕ → V} {Eg : ℕ → ι}
    {ME : ℕ} (hE : IsExit ends s c α' β (stage ends s c e α₀ δ N) E Eg ME)
    (hα' : Misses ends s c (E 0) α')
    (hnoβ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w β)
    (hxj1 : 1 ≤ j → E 0 ∉ stage ends s c e α₀ δ (j - 1)) {r : ℕ}
    (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hxmin : ∀ m < r, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ j) m)
    (hzS : z ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hzπ : Misses ends s c z π)
    (hπα' : π ≠ α')
    (ha₁ : a₁ ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (ha₂ : a₂ ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (huT : u ∉ stage ends s c e α₀ δ N) (hvT : v ∉ stage ends s c e α₀ δ N)
    (hcolF : ∀ i ∈ H, i ∈ s →
      Allowed ends s c (layer ends s c (Wset ends s c e α₀ δ j) r) β (c i) ∨ c i = ε)
    (hinF : ∀ i ∈ H, i ∈ s → (ends i).1 ∈ stage ends s c e α₀ δ N →
      (ends i).2 ∈ stage ends s c e α₀ δ N → c i ≠ α')
    (houtF : ∀ i ∈ H, i ∈ s →
      ¬ ((ends i).1 ∈ stage ends s c e α₀ δ N ∧ (ends i).2 ∈ stage ends s c e α₀ δ N) →
      c i ≠ π)
    (huMiss : ∃ a, (Allowed ends s c (layer ends s c (Wset ends s c e α₀ δ j) r) β a ∨ a = ε) ∧
      Misses ends s c u a)
    (hvMiss : ∃ b, (Allowed ends s c (layer ends s c (Wset ends s c e α₀ δ j) r) β b ∨ b = ε) ∧
      Misses ends s c v b)
    (hωS : ω ∉ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hεS : ∀ x ∈ layer ends s c (Wset ends s c e α₀ δ j) r, ¬ Misses ends s c x ε)
    (hωMiss : ∃ d, Allowed ends s c (layer ends s c (Wset ends s c e α₀ δ j) r) β d ∧
      Misses ends s c ω d)
    (hπε : π ≠ ε) (hπFm : π ∉ Fm) (hα'ε : α' ≠ ε) (hα'Fm : α' ∉ Fm) (hβε : β ≠ ε)
    (hβFm : β ∉ Fm)
    (hFmS : ∀ d ∈ Fm, ∃ r' ∈ layer ends s c (Wset ends s c e α₀ δ j) r, Misses ends s c r' d) :
    ∃ (c' : ι → Fin k) (S : Finset V) (α : Fin k),
      FrzStateS ends s e α₀ δ j z π H a₁ a₂ u v ω ε Fm False c c' S α ∧
        S = layer ends s c (Wset ends s c e α₀ δ j) r := by
  set W := Wset ends s c e α₀ δ j with hWdef
  set T := stage ends s c e α₀ δ N with hTdef
  set S₀ := layer ends s c W r with hS₀def
  have hS₀j : S₀ ⊆ stage ends s c e α₀ δ j := layer_Wset_subset_stage j r
  have hS₀T : S₀ ⊆ T := hS₀j.trans (stage_mono hjN)
  have hcl : Closed ends s c T := stage_closed N
  have hel : Elementary ends s c T :=
    elementary_stage hloop hdeg hno he hNB hc hadm hNn
  have hxT : E 0 ∈ T := hE.start
  have hzT : z ∈ T := hS₀T hzS
  have hα'β : α' ≠ β := fun h' => hnoβ _ hxT (h' ▸ hα')
  have hπβ : π ≠ β := fun h' => hnoβ _ hzT (h' ▸ hzπ)

  have hK₀ : KempeClosed ends s c α' π {w | w ∉ T} := hcl.kempeClosed_compl hxT hzT hα' hzπ
  set c₀ := kempeSwap ends c α' π {w | w ∉ T} with hc₀def
  have hc₀ : ProperOn ends s c₀ := hc.kempeSwap hK₀
  have hA₀ : AgreeAt ends s c c₀ T := agreeAt_kempeSwap_of_disjoint hK₀ (fun v hv h => h hv)
  have hE₀ : IsExit ends s c₀ π β T E Eg ME := hE.swap_out hcl hxT hα' hzT hzπ hα'β hπβ
  have hcl₀ : Closed ends s c₀ T := hA₀.closed_iff.mp hcl
  have hel₀ : Elementary ends s c₀ T := hA₀.elementary_iff.mp hel
  have hzπ₀ : Misses ends s c₀ z π := (hA₀.misses_iff hzT π).mp hzπ
  have hnoβ₀ : ∀ w ∈ T, ¬ Misses ends s c₀ w β :=
    fun w hw h' => hnoβ w hw ((hA₀.misses_iff hw β).mpr h')
  have hα'₀ : Misses ends s c₀ (E 0) α' := (hA₀.misses_iff hxT α').mp hα'

  obtain ⟨c₂, hc₂p, hAt₂, hIn₂, hxβ₂, hnoα'₂, huniq₂, -, hJ1, hE1T, hcol₂, hπout₂, hmiss₂,
    hxsame₂, hchg₂⟩ := exit_swap_two hc₀ hloop hcl₀ hel₀ hzT hzπ₀ hπβ hα'β hπα'.symm hnoβ₀ hE₀ hα'₀

  have hsame₂ : ∀ w ∈ T, ∀ d, d ≠ α' → d ≠ β →
      (Misses ends s c₂ w d ↔ Misses ends s c w d) := by
    intro w hw d h1 h2
    rw [hA₀.misses_iff hw d]
    by_cases hwx : w = E 0
    · subst hwx; exact hxsame₂ d h1 h2
    · exact (hAt₂.misses_iff (mem_erase.mpr ⟨hwx, hw⟩) d).symm
  have hzπ₂ : Misses ends s c₂ z π := (hsame₂ z hzT π hπα' hπβ).mpr hzπ
  have hπuniq₂ : ∀ w ∈ T, Misses ends s c₂ w π → w = z := by
    intro w hw hwπ
    by_contra hwz
    exact hel w hw z hzT hwz π ((hsame₂ w hw π hπα' hπβ).mp hwπ) hzπ

  obtain ⟨c₃, p₂, q₂, M₂, L₂, hc₃p, hA₃, hP₂, hM₂, hp₂0, hend₂, hL₂1, hL₂M, -, -, haft₂,
    hcol₃, hmiss₃, he₃, hchg₃⟩ :=
    new_chain_swap hc₂p hloop hπα' hzT hzπ₂ hπuniq₂ hnoα'₂ huniq₂ hJ1 hxT hE1T
  have notFz : ∀ x : Fin k, (x = π ∨ x = α' ∨ x = β) → x ∉ insert ε Fm := by
    rintro x (rfl | rfl | rfl) hx <;> rcases mem_insert.mp hx with h' | h'
    · exact hπε h'
    · exact hπFm h'
    · exact hα'ε h'
    · exact hα'Fm h'
    · exact hβε h'
    · exact hβFm h'
  have hfr₀ : FrozenOn ends s c c₀ (insert ε Fm) := by
    intro i hi hcolI
    by_contra hne
    obtain ⟨hc1, hc2, -⟩ := kempeSwap_ne_cases (Ne.symm hne)
    rcases hcolI with h' | h'
    · exact notFz _ (hc1.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inl h)) h'
    · exact notFz _ (hc2.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inl h)) h'
  have hfr₂ : FrozenOn ends s c₀ c₂ (insert ε Fm) := by
    intro i hi hcolI
    by_contra hne
    obtain ⟨hc1, hc2, -⟩ := hchg₂ i hi (Ne.symm hne)
    rcases hcolI with h' | h'
    · exact notFz _ hc1 h'
    · exact notFz _ hc2 h'
  have hfr₃ : FrozenOn ends s c₂ c₃ (insert ε Fm) := by
    intro i hi hcolI
    by_contra hne
    obtain ⟨hc1, hc2⟩ := hchg₃ i hi (Ne.symm hne)
    rcases hcolI with h' | h'
    · exact notFz _ (hc1.imp_right Or.inl) h'
    · exact notFz _ (hc2.imp_right Or.inl) h'
  have hfr : FrozenOn ends s c c₃ (insert ε Fm) := (hfr₀.trans hfr₂).trans hfr₃
  have hsame : ∀ w ∈ T, ∀ d, d ≠ α' → d ≠ β →
      (Misses ends s c₃ w d ↔ Misses ends s c w d) := fun w hw d h1 h2 =>
    (hA₃.misses_iff hw d).symm.trans (hsame₂ w hw d h1 h2)
  have hAt : AgreeAt ends s c c₃ (T.erase (E 0)) :=
    (hA₀.trans hAt₂ _ (erase_subset _ _) Subset.rfl).trans hA₃ _ Subset.rfl (erase_subset _ _)
  have hIn : AgreeIn ends s c c₃ T := (hA₀.agreeIn.trans hIn₂).trans hA₃.agreeIn
  have hxβ₃ : Misses ends s c₃ (E 0) β := (hA₃.misses_iff hxT β).mp hxβ₂

  have hxj : E 0 ∈ stage ends s c e α₀ δ j := hS₀j hxr
  have hYsub : 1 ≤ j → stage ends s c e α₀ δ (j - 1) ⊆ T.erase (E 0) := fun hj1 w hw =>
    mem_erase.mpr ⟨fun h' => hxj1 hj1 (h' ▸ hw),
      stage_mono ((Nat.sub_le j 1).trans hjN) hw⟩
  have hInj : AgreeIn ends s c c₃ (stage ends s c e α₀ δ j) := fun i hi h1 h2 =>
    hIn i hi (stage_mono hjN h1) (stage_mono hjN h2)
  have hS : layer ends s c₃ (Wset ends s c₃ e α₀ δ j) r = S₀ := by
    have hr : 1 ≤ r → AgreeAt ends s c c₃ (layer ends s c W (r - 1)) := fun hr0 =>
      hAt.mono fun w hw => mem_erase.mpr ⟨fun h' => hxmin (r - 1) (by omega) (h' ▸ hw),
        hS₀T (layer_mono W (Nat.sub_le r 1) hw)⟩
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      rcases Nat.eq_zero_or_pos r with hr0 | hr0
      · subst hr0; rfl
      · exact layer_congr (hr hr0) r (by omega)
    · obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
      rcases Nat.eq_zero_or_pos r with hr0 | hr0
      · subst hr0
        exact wset_eq_of_agree hc hloop hc₃p hαE h7 hEU (hYsub hj1) hAt hInj
      · exact layer_wset_eq_of_agree hc hloop hc₃p hαE h7 hEU (hYsub hj1) hAt hInj (hr hr0) r
          (by omega)

  have hallowed : ∀ d, (Allowed ends s c S₀ β d ∨ d = π ∨ d = α' ∨ d = β) →
      Allowed ends s c₃ S₀ α' d := by
    rintro d (hA | rfl | rfl | rfl)
    · rcases hA with rfl | ⟨w, hw, hwd⟩
      · exact Or.inr ⟨E 0, hxr, hxβ₃⟩
      · by_cases hd : d = α'
        · exact Or.inl hd
        · have hdβ : d ≠ β := fun h' => hnoβ w (hS₀T hw) (h' ▸ hwd)
          exact Or.inr ⟨w, hw, (hsame w (hS₀T hw) d hd hdβ).mpr hwd⟩
    · exact Or.inr ⟨z, hzS, (hsame z hzT _ hπα' hπβ).mpr hzπ⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨E 0, hxr, hxβ₃⟩
  have hmissT₀ : ∀ x d, Misses ends s c x d → Allowed ends s c S₀ β d →
      ∃ d', Allowed ends s c₃ S₀ α' d' ∧ Misses ends s c₃ x d' := by
    intro x d hxd hd
    obtain ⟨d₀, hd₀, hx₀⟩ := Misses.kempeSwap_exists hK₀ hxd
    obtain ⟨d₁, hd₁, hx₁⟩ := hmiss₂ x d₀ hx₀
    obtain ⟨d₂, hd₂, hx₂⟩ := hmiss₃ x d₁ hx₁
    refine ⟨d₂, hallowed d₂ ?_, hx₂⟩
    rcases hd₂ with h2 | h2 | h2
    · rcases hd₁ with h1 | h1 | h1 | h1
      · rcases hd₀ with h0 | h0 | h0
        · exact Or.inl (by rw [h2, h1, h0]; exact hd)
        · exact Or.inr (Or.inr (Or.inl (h2.trans (h1.trans h0))))
        · exact Or.inr (Or.inl (h2.trans (h1.trans h0)))
      · exact Or.inr (Or.inl (h2.trans h1))
      · exact Or.inr (Or.inr (Or.inl (h2.trans h1)))
      · exact Or.inr (Or.inr (Or.inr (h2.trans h1)))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h2))
  have hmissT : ∀ x d, Misses ends s c x d → (Allowed ends s c S₀ β d ∨ d = ε) →
      ∃ d', (Allowed ends s c₃ S₀ α' d' ∨ d' = ε) ∧ Misses ends s c₃ x d' := by
    rintro x d hxd (hd | rfl)
    · obtain ⟨d', hd', h'⟩ := hmissT₀ x d hxd hd
      exact ⟨d', Or.inl hd', h'⟩
    · exact ⟨d, Or.inr rfl, (hfr.misses_iff x (mem_insert_self _ _)).mp hxd⟩

  have hadm₃ : Adm ends s e c₃ α₀ j := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · exact Or.inl hj0
    obtain ⟨hαE, h7⟩ := hadm.resolve_left (by omega)
    have hends : endsSet ends e ⊆ T.erase (E 0) :=
      (endsSet_subset_stage (j - 1)).trans (hYsub hj1)
    have hαE₃ : MissEnd ends s c₃ e α₀ := by
      rcases hαE with h' | h'
      · exact Or.inl ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
      · exact Or.inr ((hAt.misses_iff (hends (by simp [endsSet])) α₀).mp h')
    have hbase : clo ends s c₃ (endsSet ends e) = clo ends s c (endsSet ends e) :=
      clo_congr (stage_closed 0) (endsSet_subset_stage 0)
        (hAt.mono ((stage_mono (Nat.zero_le _)).trans (hYsub hj1)))
    exact Or.inr ⟨hαE₃, hbase ▸ h7⟩
  refine ⟨c₃, layer ends s c₃ (Wset ends s c₃ e α₀ δ j) r, α', ⟨hc₃p, hadm₃,
    ⟨r, rfl⟩, hS ▸ hzS, (hsame z hzT _ hπα' hπβ).mpr hzπ, hπα', hS ▸ ha₁, hS ▸ ha₂,
    hS ▸ fun h' => huT (hS₀T h'), hS ▸ fun h' => hvT (hS₀T h'), ?_, ?_, ?_, ?_, hα'ε, hα'Fm,
    ?_, hfr, hS ▸ hωS, ?_⟩, hS⟩
  · rw [hS]
    intro i hiF hi
    rcases hcol₃ i with h3 | h3 | h3
    · rcases hcol₂ i with h2 | h2 | h2 | h2
      · rcases kempeSwap_col_cases (ends := ends) (c := c) (a := α') (b := π)
          (C := {w | w ∉ T}) i with h0 | h0 | h0
        · have h0' : c₀ i = c i := h0
          rcases hcolF i hiF hi with hA | hE'
          · exact Or.inl (hallowed _ (Or.inl (by rw [h3, h2, h0']; exact hA)))
          · exact Or.inr (by rw [h3, h2, h0']; exact hE')
        · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inl (h3.trans (h2.trans h0))))))
        · exact Or.inl (hallowed _ (Or.inr (Or.inl (h3.trans (h2.trans h0)))))
      · exact Or.inl (hallowed _ (Or.inr (Or.inl (h3.trans h2))))
      · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inl (h3.trans h2)))))
      · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inr (h3.trans h2)))))
    · exact Or.inl (hallowed _ (Or.inr (Or.inl h3)))
    · exact Or.inl (hallowed _ (Or.inr (Or.inr (Or.inl h3))))
  · rw [hS]
    obtain ⟨a, ha, hua⟩ := huMiss
    exact hmissT u a hua ha
  · rw [hS]
    obtain ⟨b, hb, hvb⟩ := hvMiss
    exact hmissT v b hvb hb
  · refine ⟨p₂, q₂, M₂, L₂ - 1, hP₂, hM₂, hp₂0, hend₂, fun l hl hlM h' =>
      haft₂ l (by omega) hlM (hS₀T (hS ▸ h')), ?_⟩
    intro i hiF hi hci
    have hπT : c₂ i = π → (ends i).1 ∈ T := by
      intro hπ
      by_contra h1
      have h0 : c₀ i = α' := hπout₂ i hi hπ h1
      have hcπ : c i = π := kempeSwap_eq_left_of_mem (show (ends i).1 ∈ {w | w ∉ T} from h1) h0
      exact houtF i hiF hi (fun h12 => h1 h12.1) hcπ
    have hnin : ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) := by
      rintro ⟨h1, h2⟩
      exact hinF i hiF hi h1 h2 ((hIn i hi h1 h2).trans hci)
    obtain ⟨l, hl, hlM, hql⟩ := he₃ i hi hci hπT hnin
    exact ⟨l, by omega, hlM, hql⟩

  · intro d hd
    obtain ⟨r', hr', hr'd⟩ := hFmS d hd
    exact ⟨r', hS ▸ hr', (hfr.misses_iff r' (mem_insert_of_mem hd)).mp hr'd⟩
  · rw [hS]
    obtain ⟨d, hd, hωd⟩ := hωMiss
    obtain ⟨d', hd', h'⟩ := hmissT₀ ω d hωd hd
    refine ⟨d', Or.inl hd', h', False.elim, fun _ hd'ε => ?_⟩
    rcases hd' with h1 | ⟨y, hy, hyd⟩
    · exact hα'ε (h1.symm.trans hd'ε)
    · exact hεS y hy ((hfr.misses_iff y (mem_insert_self _ _)).mpr (hd'ε ▸ hyd))
end M_GoldbergSeymour_StageFrzInit

section M_GoldbergSeymour_StageA46
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {j : ℕ}
variable [ElemCloHyp ends s k e]
set_option maxHeartbeats 4000000 in
theorem lemma46S_core [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjN : j ≤ N)
    (hNn : N ≤ n) {c : ι → Fin k} (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N)
    {α β : Fin k} {E : ℕ → V} {Eg : ℕ → ι} {ME : ℕ} (hE : IsExit ends s c α β (stage ends s c e α₀ δ N) E Eg ME)
    (hα : Misses ends s c (E 0) α) (hnoβ : ∀ x ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c x β)
    (hxj1 : 1 ≤ j → E 0 ∉ stage ends s c e α₀ δ (j - 1)) {r : ℕ} (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hxmin : ∀ m < r, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ j) m)
    {π τ η : Fin k} {z : V} (hzS : z ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hzπ : Misses ends s c z π)
    (hπα : π ≠ α) (hπβ : π ≠ β) (hπτ : π ≠ τ) (hπη : π ≠ η) (hατ : α ≠ τ) (hαη : α ≠ η)
    (hβτ : β ≠ τ) (hβη : β ≠ η) (hτη : τ ≠ η)
    (hηS : ∀ x ∈ layer ends s c (Wset ends s c e α₀ δ j) r, ¬ Misses ends s c x η)
    {D : ℕ → V} {Dg : ℕ → ι} {MD l₂ : ℕ} (hD : IsChainPath ends s c α β D Dg MD)
    (hD0 : D 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hDx : D 0 ≠ E 0) (hl₂ : l₂ ≤ MD)
    (hDout : ∀ l, 1 ≤ l → l ≤ l₂ → D l ∉ stage ends s c e α₀ δ N)
    {P : ℕ → V} {Pq : ℕ → ι} {MP mω : ℕ} (hPw : IsWalk ends s P Pq MP)
    (hPinj : ∀ a ≤ MP, ∀ b ≤ MP, P a = P b → a = b) (hPout : ∀ t ≤ MP, P t ∉ stage ends s c e α₀ δ N)
    (hPcol : ∀ t, 1 ≤ t → t ≤ MP → c (Pq t) = τ ∨ c (Pq t) = η ∨ c (Pq t) = β)
    (h0ω : 0 < mω) (hωM : mω < MP) (hωβ : Misses ends s c (P mω) β)
    (hu : Misses ends s c (P 0) η ∨ Misses ends s c (P 0) τ ∨ Misses ends s c (P 0) β)
    (hv : Misses ends s c (P MP) η ∨ Misses ends s c (P MP) τ ∨ Misses ends s c (P MP) β)
    {l₁ m₁ m₂ : ℕ} (hl₁ : l₁ ≤ ME) (hm12 : m₁ < m₂) (hm₂ : m₂ ≤ MP) (hEP : E l₁ = P m₁)
    (hDP : D l₂ = P m₂) (hEfirst : ∀ l < l₁, ∀ t ≤ MP, E l ≠ P t)
    (hDfirst : ∀ l < l₂, ∀ t ≤ MP, D l ≠ P t)
    {p₁ : ℕ → V} {q₁ : ℕ → ι} {M₁ lw : ℕ} (hP₁ : IsChainPath ends s c τ η p₁ q₁ M₁)
    (hM₁ : 1 ≤ M₁) (hend₁ : MissAB ends s c τ η (p₁ M₁))
    (hr₀ : p₁ 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hr₀τ : Misses ends s c (p₁ 0) τ)
    (hlw : lw ≤ M₁) (hω : p₁ lw = P mω) (hP₁out : ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c e α₀ δ N)
    (hηP : ∀ t, 1 ≤ t → t ≤ MP → c (Pq t) = η → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = Pq t) :
    False := by
  set T := stage ends s c e α₀ δ N with hTdef
  set W := Wset ends s c e α₀ δ j with hWdef
  set S₀ := layer ends s c W r with hS₀def
  have hS₀T : S₀ ⊆ T := (layer_Wset_subset_stage j r).trans (stage_mono hjN)
  have hxT : E 0 ∈ T := hE.start

  have hKE : KempeClosed ends s c α β (pathSet E ME) :=
    hE.path.kempeClosed hc hE.one_le (Or.inl hα) hE.last
  have hDE : ∀ a ≤ l₁, ∀ b ≤ l₂, E a ≠ D b := by
    intro a ha b hb h
    have h0 := hD.mem_start_of_kempeClosed hKE b (hb.trans hl₂) ⟨a, by omega, h⟩
    obtain ⟨l', hl', hl'y⟩ := mem_pathSet.mp h0
    rcases Nat.eq_zero_or_pos l' with rfl | hpos
    · exact hDx hl'y.symm
    · exact hE.out l' hpos hl' (hl'y ▸ hS₀T hD0)

  obtain ⟨xu, xv, gu, gv, mu, mv, hXu, hXv, hXu0, hXum, hXv0, hXvm, hXuE, hXvE, hXdis⟩ :=
    jing_three hE.path.isWalk hD.isWalk hPw hPinj hl₁ hl₂ hm12 hm₂ hEP hDP hEfirst hDfirst hDE
  set H := segE Pq 0 MP ∪ segE Eg 0 l₁ ∪ segE Dg 0 l₂ with hHdef
  set F₁ := segE Eg 0 l₁ ∪ segE Pq 0 m₁ with hF₁def
  set F₂ := segE Dg 0 l₂ ∪ segE Pq m₂ MP with hF₂def
  have hA₁ : ∀ i ∈ F₁, i ∈ ({i | ∃ l, 0 < l ∧ l ≤ l₁ ∧ Eg l = i} ∪
      {i | ∃ t, 0 < t ∧ t ≤ m₁ ∧ Pq t = i} : Set ι) := by
    intro i hi
    rcases mem_union.mp hi with h' | h' <;> obtain ⟨l, hl1, hl2, rfl⟩ := mem_segE.mp h'
    · exact Or.inl ⟨l, by omega, hl2, rfl⟩
    · exact Or.inr ⟨l, by omega, hl2, rfl⟩
  have hA₂ : ∀ i ∈ F₂, i ∈ ({i | ∃ l, 0 < l ∧ l ≤ l₂ ∧ Dg l = i} ∪
      {i | ∃ t, m₂ < t ∧ t ≤ MP ∧ Pq t = i} : Set ι) := by
    intro i hi
    rcases mem_union.mp hi with h' | h' <;> obtain ⟨l, hl1, hl2, rfl⟩ := mem_segE.mp h'
    · exact Or.inl ⟨l, by omega, hl2, rfl⟩
    · exact Or.inr ⟨l, by omega, hl2, rfl⟩
  have hdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact hXdis i (hA₁ i h1) (hA₂ i h2)
  have hR₁ : Reaches ends s F₁ (E 0) (P 0) := by
    have h1 := hE.path.isWalk.reaches_seg (Nat.zero_le l₁) hl₁
    have h2 := (hPw.reaches_seg (Nat.zero_le m₁) (by omega)).symm
    rw [← hEP] at h2
    exact h1.trans h2
  have hR₂ : Reaches ends s F₂ (D 0) (P MP) := by
    have h1 := hD.isWalk.reaches_seg (Nat.zero_le l₂) hl₂
    have h2 := hPw.reaches_seg hm₂ le_rfl
    rw [← hDP] at h2
    exact h1.trans h2
  have hFH : F₁ ∪ F₂ ⊆ H := by
    intro i hi
    simp only [hHdef, hF₁def, hF₂def, mem_union, mem_segE] at hi ⊢
    rcases hi with (⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩) | (⟨l, hl1, hl2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩)
    · exact Or.inl (Or.inr ⟨l, hl1, hl2, rfl⟩)
    · exact Or.inl (Or.inl ⟨l, hl1, by omega, rfl⟩)
    · exact Or.inr ⟨l, hl1, hl2, rfl⟩
    · exact Or.inl (Or.inl ⟨l, by omega, hl2, rfl⟩)
  have hPH : ∀ t, 1 ≤ t → t ≤ MP → Pq t ∈ H := fun t h1 h2 =>
    mem_union_left _ (mem_union_left _ (mem_segE.mpr ⟨t, by omega, h2, rfl⟩))
  have hEH : ∀ l, 1 ≤ l → l ≤ l₁ → Eg l ∈ H := fun l h1 h2 =>
    mem_union_left _ (mem_union_right _ (mem_segE.mpr ⟨l, by omega, h2, rfl⟩))
  have hDH : ∀ l, 1 ≤ l → l ≤ l₂ → Dg l ∈ H := fun l h1 h2 =>
    mem_union_right _ (mem_segE.mpr ⟨l, by omega, h2, rfl⟩)

  have hHcol : ∀ i ∈ H, i ∈ s → (c i = τ ∨ c i = η ∨ c i = β ∨ c i = α) ∧
      ¬ ((ends i).1 ∈ T ∧ (ends i).2 ∈ T) := by
    intro i hi hi'
    simp only [hHdef, mem_union, mem_segE] at hi
    rcases hi with (⟨t, ht1, ht2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩) | ⟨l, hl1, hl2, rfl⟩
    · refine ⟨?_, fun hin => ?_⟩
      · rcases hPcol t (by omega) ht2 with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
      · rcases hPw.end_right (l := t) (by omega) ht2 with h' | h'
        · exact hPout t ht2 (by rw [← h']; exact hin.1)
        · exact hPout t ht2 (by rw [← h']; exact hin.2)
    · refine ⟨?_, fun hin => ?_⟩
      · rcases hE.path.col l (by omega) (by omega) with h' | h'
        · exact Or.inr (Or.inr (Or.inr h'))
        · exact Or.inr (Or.inr (Or.inl h'))
      · rcases hE.path.isWalk.end_right (l := l) (by omega) (by omega) with h' | h'
        · exact hE.out l (by omega) (by omega) (by rw [← h']; exact hin.1)
        · exact hE.out l (by omega) (by omega) (by rw [← h']; exact hin.2)
    · refine ⟨?_, fun hin => ?_⟩
      · rcases hD.col l (by omega) (by omega) with h' | h'
        · exact Or.inr (Or.inr (Or.inr h'))
        · exact Or.inr (Or.inr (Or.inl h'))
      · rcases hD.isWalk.end_right (l := l) (by omega) (by omega) with h' | h'
        · exact hDout l (by omega) hl2 (by rw [← h']; exact hin.1)
        · exact hDout l (by omega) hl2 (by rw [← h']; exact hin.2)
  have hallow : ∀ d, (d = τ ∨ d = η ∨ d = β ∨ d = α) →
      Allowed ends s c S₀ β d ∨ d = η := by
    rintro d (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inr ⟨p₁ 0, hr₀, hr₀τ⟩)
    · exact Or.inr rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨E 0, hxr, hα⟩)
  have hendM : ∀ y, (Misses ends s c y η ∨ Misses ends s c y τ ∨ Misses ends s c y β) →
      ∃ a, (Allowed ends s c S₀ β a ∨ a = η) ∧ Misses ends s c y a := by
    rintro y (h' | h' | h')
    · exact ⟨η, Or.inr rfl, h'⟩
    · exact ⟨τ, Or.inl (Or.inr ⟨p₁ 0, hr₀, hr₀τ⟩), h'⟩
    · exact ⟨β, Or.inl (Or.inl rfl), h'⟩
  set Fm : Finset (Fin k) := {τ} with hFmdef
  have hτFm : τ ∈ Fm := mem_singleton_self _
  have hnotFm : ∀ d, d ≠ τ → d ∉ Fm := fun d h1 hd => h1 (mem_singleton.mp hd)

  obtain ⟨c₁, S₁, α₁, h₁, hS₁⟩ := FrzStateS.init (H := H) (u := P 0) (v := P MP) (ω := P mω)
    (a₁ := E 0) (a₂ := D 0) (ε := η) (Fm := Fm) (z := z) (π := π) hloop hdeg hno he hNB hEU hjN
    hNn hc hadm hE hα hnoβ hxj1 hxr hxmin hzS hzπ hπα hxr hD0
    (hPout 0 (Nat.zero_le _)) (hPout MP le_rfl)
    (fun i hi hi' => hallow _ (hHcol i hi hi').1)
    (fun i hi hi' h1 h2 => absurd ⟨h1, h2⟩ (hHcol i hi hi').2)
    (fun i hi hi' _ hcπ => by
      rcases (hHcol i hi hi').1 with h' | h' | h' | h' <;> rw [hcπ] at h'
      · exact hπτ h'
      · exact hπη h'
      · exact hπβ h'
      · exact hπα h')
    (hendM _ hu) (hendM _ hv) (fun h' => hPout mω hωM.le (hS₀T h')) hηS
    ⟨β, Or.inl rfl, hωβ⟩ hπη (hnotFm π hπτ) hαη (hnotFm α hατ) hβη (hnotFm β hβτ)
    (by
      intro d hd
      rw [mem_singleton.mp hd]; exact ⟨p₁ 0, hr₀, hr₀τ⟩)

  have hηH : ∀ i ∈ H, i ∈ s → c i = η → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = i := by
    intro i hi hi' hci
    simp only [hHdef, mem_union, mem_segE] at hi
    rcases hi with (⟨t, ht1, ht2, rfl⟩ | ⟨l, hl1, hl2, rfl⟩) | ⟨l, hl1, hl2, rfl⟩
    · exact hηP t (by omega) ht2 hci
    · rcases hE.path.col l (by omega) (by omega) with h' | h'
      · exact absurd (h'.symm.trans hci) hαη
      · exact absurd (h'.symm.trans hci) hβη
    · rcases hD.col l (by omega) (by omega) with h' | h'
      · exact absurd (h'.symm.trans hci) hαη
      · exact absurd (h'.symm.trans hci) hβη
  have huv : P 0 ≠ P MP := fun h' => by
    have := hPinj 0 (Nat.zero_le _) MP le_rfl h'
    omega
  have huω : P 0 ≠ P mω := fun h' => by
    have := hPinj 0 (Nat.zero_le _) mω hωM.le h'
    omega
  have hvω : P MP ≠ P mω := fun h' => by
    have := hPinj MP le_rfl mω hωM.le h'
    omega
  have hInv₀ : ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ S₁ := fun l h1 h2 h' =>
    hP₁out l h1 h2 (hS₀T (by rw [hS₁] at h'; exact h'))
  obtain ⟨c₂, S₂, α₂, h₂, hInv₂, hS₁₂, hnC⟩ := h₁.run1 hloop hdeg hno he hNB hEU
    (hjN.trans hNn) huv hR₁ hR₂ hdisj hFH hπη (hnotFm π hπτ) hP₁ hηH hInv₀
  have hr₀S₂ : p₁ 0 ∈ S₂ := hS₁₂ (by rw [hS₁]; exact hr₀)
  by_cases hηT : ∃ x ∈ stage ends s c₂ e α₀ δ j, Misses ends s c₂ x η
  · exact h₂.phase1_eta hloop hdeg hno he hNB (hjN.trans hNn) huv huω hvω hR₁ hR₂ hFH hτFm hP₁
      hlw hω hr₀τ hr₀S₂ hηT
  push Not at hηT
  have hmeet : ∃ l, lw ≤ l ∧ l ≤ M₁ ∧ p₁ l ∈ stage ends s c₂ e α₀ δ j := by
    by_contra hno
    push Not at hno
    exact hnC ⟨hηT, hno⟩

  have hXuH : EdgesIn gu mu H := by
    intro a h1 h2
    rcases hXuE a h1 h2 with ⟨l, hl0, hl1, hq⟩ | ⟨t', ht0, ht1, hq⟩
    · rw [← hq]; exact hEH l hl0 hl1
    · rw [← hq]; exact hPH t' ht0 (by omega)
  have hXvH : EdgesIn gv mv H := by
    intro a h1 h2
    rcases hXvE a h1 h2 with ⟨l, hl0, hl1, hq⟩ | ⟨t', ht0, ht1, hq⟩
    · rw [← hq]; exact hDH l hl0 hl1
    · rw [← hq]; exact hPH t' (by omega) ht1
  have hXpu := hPw.seg (Nat.zero_le mω) hωM.le
  have hXpv := (hPw.seg hωM.le le_rfl).rev
  exact h₂.phase2_false hloop hdeg hno he hNB hEU (hjN.trans hNn) hτη hπη (hnotFm π hπτ) hτFm
    hP₁ hM₁ hend₁ hr₀τ hr₀S₂ hlw hω hInv₂ hηT hmeet hηH huv huω hvω
    hR₁ hR₂ hdisj hFH hXu hXv hXu0 hXum hXv0 hXvm hXuH hXvH
    (fun a b h1 h2 h3 h4 h' => hXdis _ (hXuE a h1 h2) (h' ▸ hXvE b h3 h4))
    hXpu hXpv (by simp) (by simp) (by show P (mω + (MP - mω - 0)) = P MP; congr 1; omega)
    (by show P (mω + (MP - mω - (MP - mω))) = P mω; congr 1; omega)
    (fun a h1 h2 => hPH (0 + a) (by omega) (by omega))
    (fun a h1 h2 => hPH (mω + (MP - mω + 1 - a)) (by omega) (by omega))
theorem lemma46S [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hEU : ∀ i < j, ExitUniq ends s e k i) (hjN : j ≤ N)
    (hNn : N ≤ n) {c : ι → Fin k} (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N)
    {α β : Fin k} {E : ℕ → V} {Eg : ℕ → ι} {ME : ℕ} (hE : IsExit ends s c α β (stage ends s c e α₀ δ N) E Eg ME)
    (hα : Misses ends s c (E 0) α) (hnoβ : ∀ x ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c x β)
    (hxj1 : 1 ≤ j → E 0 ∉ stage ends s c e α₀ δ (j - 1)) {r : ℕ} (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hxmin : ∀ m < r, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ j) m)
    {π τ η : Fin k} {z : V} (hzS : z ∈ layer ends s c (Wset ends s c e α₀ δ j) r)
    (hzπ : Misses ends s c z π)
    (hπα : π ≠ α) (hπβ : π ≠ β) (hπτ : π ≠ τ) (hπη : π ≠ η) (hατ : α ≠ τ) (hαη : α ≠ η)
    (hβτ : β ≠ τ) (hβη : β ≠ η) (hτη : τ ≠ η)
    (hηS : ∀ x ∈ layer ends s c (Wset ends s c e α₀ δ j) r, ¬ Misses ends s c x η)
    {D : ℕ → V} {Dg : ℕ → ι} {MD l₂ : ℕ} (hD : IsChainPath ends s c α β D Dg MD)
    (hD0 : D 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hDx : D 0 ≠ E 0) (hl₂ : l₂ ≤ MD)
    (hDout : ∀ l, 1 ≤ l → l ≤ l₂ → D l ∉ stage ends s c e α₀ δ N)
    {P : ℕ → V} {Pq : ℕ → ι} {MP mω : ℕ} (hPw : IsWalk ends s P Pq MP)
    (hPinj : ∀ a ≤ MP, ∀ b ≤ MP, P a = P b → a = b) (hPout : ∀ t ≤ MP, P t ∉ stage ends s c e α₀ δ N)
    (hPcol : ∀ t, 1 ≤ t → t ≤ MP → c (Pq t) = τ ∨ c (Pq t) = η ∨ c (Pq t) = β)
    (h0ω : 0 < mω) (hωM : mω < MP) (hωβ : Misses ends s c (P mω) β)
    (hu : Misses ends s c (P 0) η ∨ Misses ends s c (P 0) τ ∨ Misses ends s c (P 0) β)
    (hv : Misses ends s c (P MP) η ∨ Misses ends s c (P MP) τ ∨ Misses ends s c (P MP) β)
    {l₁ m₁ m₂ : ℕ} (hl₁ : l₁ ≤ ME) (hm12 : m₁ ≠ m₂) (hm₁ : m₁ ≤ MP) (hm₂ : m₂ ≤ MP) (hEP : E l₁ = P m₁)
    (hDP : D l₂ = P m₂) (hEfirst : ∀ l < l₁, ∀ t ≤ MP, E l ≠ P t)
    (hDfirst : ∀ l < l₂, ∀ t ≤ MP, D l ≠ P t)
    {p₁ : ℕ → V} {q₁ : ℕ → ι} {M₁ lw : ℕ} (hP₁ : IsChainPath ends s c τ η p₁ q₁ M₁)
    (hM₁ : 1 ≤ M₁) (hend₁ : MissAB ends s c τ η (p₁ M₁))
    (hr₀ : p₁ 0 ∈ layer ends s c (Wset ends s c e α₀ δ j) r) (hr₀τ : Misses ends s c (p₁ 0) τ)
    (hlw : lw ≤ M₁) (hω : p₁ lw = P mω) (hP₁out : ∀ l, lw ≤ l → l ≤ M₁ → p₁ l ∉ stage ends s c e α₀ δ N)
    (hηP : ∀ t, 1 ≤ t → t ≤ MP → c (Pq t) = η → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = Pq t) :
    False := by
  rcases Nat.lt_or_gt_of_ne hm12 with hlt | hgt
  · exact lemma46S_core hloop hdeg hno he hNB hEU hjN hNn hc hadm hE hα hnoβ hxj1 hxr hxmin hzS
      hzπ hπα hπβ hπτ hπη hατ hαη hβτ hβη hτη hηS hD hD0 hDx hl₂ hDout hPw hPinj hPout hPcol h0ω
      hωM hωβ hu hv hl₁ hlt hm₂ hEP hDP hEfirst hDfirst hP₁ hM₁ hend₁ hr₀ hr₀τ hlw hω hP₁out hηP
  ·
    refine lemma46S_core (P := fun t => P (MP - t)) (Pq := fun t => Pq (MP + 1 - t)) (MP := MP)
      (mω := MP - mω) (m₁ := MP - m₁) (m₂ := MP - m₂) hloop hdeg hno he hNB hEU hjN hNn hc hadm
      hE hα hnoβ hxj1 hxr hxmin hzS hzπ hπα hπβ hπτ hπη hατ hαη hβτ hβη hτη hηS hD hD0 hDx hl₂
      hDout hPw.rev
      (fun a ha b hb h' => by have := hPinj _ (Nat.sub_le _ _) _ (Nat.sub_le _ _) h'; omega)
      (fun t' ht => hPout _ (Nat.sub_le _ _))
      (fun t' h1 h2 => hPcol _ (by omega) (by omega)) (by omega) (by omega)
      (by rw [show MP - (MP - mω) = mω by omega]; exact hωβ)
      (by simpa using hv) (by simpa using hu) hl₁ (by omega) (Nat.sub_le _ _)
      (by rw [show MP - (MP - m₁) = m₁ by omega]; exact hEP)
      (by rw [show MP - (MP - m₂) = m₂ by omega]; exact hDP)
      (fun l hl t' ht => hEfirst l hl _ (Nat.sub_le _ _))
      (fun l hl t' ht => hDfirst l hl _ (Nat.sub_le _ _)) hP₁ hM₁ hend₁ hr₀ hr₀τ hlw
      (by rw [show MP - (MP - mω) = mω by omega]; exact hω) hP₁out
      (fun t' h1 h2 hη => hηP _ (by omega) (by omega) hη)
end M_GoldbergSeymour_StageA46

section M_GoldbergSeymour_Claim7Pre
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable [ElemCloHyp ends s k e]
set_option maxHeartbeats 1000000 in
theorem a3_meets_core (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {N : ℕ} (hEUN : ExitUniq ends s e k N)
    (hadm : Adm ends s e c α₀ N) (hadm' : Adm ends s e c' α₀ N)
    (hTT : stage ends s c' e α₀ δ N = stage ends s c e α₀ δ N)
    (hAg : AgreeAt ends s c c' (stage ends s c e α₀ δ N)) {γ δ' : Fin k}
    (hγ : ∃ z ∈ stage ends s c e α₀ δ N, Misses ends s c z γ)
    (hnoδ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w δ')
    {P : ℕ → V} {MP : ℕ} (hPout : ∀ l ≤ MP, P l ∉ stage ends s c e α₀ δ N)
    (hdiff : ∀ i ∈ s, c' i ≠ c i → (ends i).1 ∈ pathSet P MP ∧ (ends i).2 ∈ pathSet P MP)
    {E E' : ℕ → V} {Eg Eg' : ℕ → ι} {ME ME' : ℕ}
    (hE : IsExit ends s c γ δ' (stage ends s c e α₀ δ N) E Eg ME)
    (hE' : IsExit ends s c' γ δ' (stage ends s c e α₀ δ N) E' Eg' ME') (hxy : E 0 ≠ E' 0) :
    (∃ l₁ m₁, l₁ ≤ ME ∧ m₁ ≤ MP ∧ E l₁ = P m₁) ∧
    (∃ (D : ℕ → V) (Dg : ℕ → ι) (l₂ m₂ : ℕ), IsChainPath ends s c γ δ' D Dg l₂ ∧ D 0 = E' 0 ∧
      (∀ l, 1 ≤ l → l ≤ l₂ → D l ∉ stage ends s c e α₀ δ N) ∧ m₂ ≤ MP ∧ D l₂ = P m₂) := by
  set T := stage ends s c e α₀ δ N with hTdef
  have hcl : Closed ends s c T := stage_closed N
  have hcl' : Closed ends s c' T := hAg.closed_iff.mp hcl
  obtain ⟨z, hzT, hzγ⟩ := hγ
  have hzγ' : Misses ends s c' z γ := (hAg.misses_iff hzT γ).mp hzγ
  have hγδ : γ ≠ δ' := fun h => hnoδ z hzT (h ▸ hzγ)
  have hTP : ∀ v ∈ T, v ∉ pathSet P MP := by
    rintro v hv ⟨l, hl, rfl⟩
    exact hPout l hl hv
  have hedge : ∀ i ∈ s, ((ends i).1 ∉ pathSet P MP ∨ (ends i).2 ∉ pathSet P MP) → c i = c' i := by
    intro i hi h
    by_contra hne
    obtain ⟨h1, h2⟩ := hdiff i hi (Ne.symm hne)
    rcases h with h | h
    · exact h h1
    · exact h h2
  have hvert : ∀ v, v ∉ pathSet P MP → AgreeAt ends s c c' {v} := by
    intro v hv i hi w hw hinc
    rw [mem_singleton] at hw
    subst hw
    apply hedge i hi
    rcases hinc with h | h
    · exact Or.inl (h ▸ hv)
    · exact Or.inr (h ▸ hv)
  have hpathc' : ∀ {a b : Fin k} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}, IsChainPath ends s c a b x g m →
      (∀ l ≤ m, x l ∉ pathSet P MP) → IsChainPath ends s c' a b x g m := by
    intro a b x g m hX hoff
    refine hX.of_eq fun l h1 h2 => hedge _ (hX.mem l h1 h2) ?_
    rcases hX.joins l h1 h2 with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact Or.inl (e1 ▸ hoff l h2)
    · exact Or.inl (e1 ▸ hoff (l - 1) (by omega))
  have hEU' : ∀ {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ},
      IsExit ends s c' γ δ' T x₁ g₁ m₁ → IsExit ends s c' γ δ' T x₂ g₂ m₂ → x₁ 0 = x₂ 0 := by
    intro x₁ x₂ g₁ g₂ m₁ m₂ h₁ h₂
    rw [← hTT] at h₁ h₂
    exact exit_start_eq hc' hEUN hadm' ⟨z, hTT ▸ hzT, hzγ'⟩ h₁ h₂

  have hmeetE : ∃ l, l ≤ ME ∧ E l ∈ pathSet P MP := by
    by_contra hno
    push Not at hno
    have hE₁ : IsExit ends s c' γ δ' T E Eg ME :=
      ⟨hE.one_le, hpathc' hE.path hno, hE.start, hE.out,
        by
          have h := hE.last
          rcases h with h | h
          · exact Or.inl (((hvert _ (hno ME le_rfl)).misses_iff (mem_singleton_self _) _).mp h)
          · exact Or.inr (((hvert _ (hno ME le_rfl)).misses_iff (mem_singleton_self _) _).mp h)⟩
    exact hxy (hEU' hE₁ hE')
  obtain ⟨l₁, hl₁, hl₁P⟩ := hmeetE
  obtain ⟨m₁, hm₁, hm₁eq⟩ := mem_pathSet.mp hl₁P

  have hyT : E' 0 ∈ T := hE'.start
  have hJ1 := hE'.path.joins 1 le_rfl hE'.one_le
  simp only [Nat.sub_self] at hJ1
  have hi₀ : Eg' 1 ∈ s := hE'.path.mem 1 le_rfl hE'.one_le
  have hcol' : c' (Eg' 1) = δ' := hE'.first_colour hcl' ⟨z, hzT, hzγ'⟩
  have hcol : c (Eg' 1) = δ' := by
    rw [hedge _ hi₀ (by
      rcases hJ1 with ⟨-, e2⟩ | ⟨e1, -⟩
      · exact Or.inr (e2 ▸ hTP _ hyT)
      · exact Or.inl (e1 ▸ hTP _ hyT))]
    exact hcol'
  have hb : IsBoundary ends T (Eg' 1) := by
    have h1 := hE'.out 1 le_rfl hE'.one_le
    unfold IsBoundary
    rcases hJ1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, hyT⟩
    · left; rw [e1, e2]; exact ⟨hyT, h1⟩
  have hγX : ∀ i ∈ s, IsBoundary ends T i → c i ≠ γ := fun i hi hbi h =>
    hcl i hi hbi z hzT (h ▸ hzγ)
  obtain ⟨D, Dg, MD, hD, hMD, hD0, hDg1, hret | hex⟩ :=
    exit_or_return hc hloop hγδ hγX hyT hi₀ hb hJ1.incident_right hcol
  swap
  · exact absurd (hD0.symm.trans (exit_start_eq hc hEUN hadm ⟨z, hzT, hzγ⟩ hex hE)) (Ne.symm hxy)
  obtain ⟨hDMT, hDint⟩ := hret

  have hunch : (∀ l, 1 ≤ l → l ≤ MD → c (Dg l) = c' (Dg l)) → False := by
    intro hall
    have hDc' := hD.of_eq hall
    have hag := hDc'.agree_of_first hc' hE'.path hD0 (fun _ _ => hDg1)
    rcases Nat.lt_or_ge ME' MD with hlt | hle
    · have := (hag ME' hlt.le le_rfl).1
      exact hDc'.not_missAB hc' hE'.one_le (by omega) (this ▸ hE'.last)
    · have := (hag MD le_rfl hle).1
      exact hE'.out MD hMD hle (this ▸ hDMT)

  have hmeetD : ∃ l, l ≤ MD ∧ D l ∈ pathSet P MP := by
    by_contra hno
    push Not at hno
    exact hunch fun l h1 h2 => hedge _ (hD.mem l h1 h2) (by
      rcases hD.joins l h1 h2 with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact Or.inl (e1 ▸ hno l h2)
      · exact Or.inl (e1 ▸ hno (l - 1) (by omega)))
  obtain ⟨l₂, ⟨hl₂, hl₂P⟩, hl₂min⟩ : ∃ l, (l ≤ MD ∧ D l ∈ pathSet P MP) ∧
      ∀ l' < l, ¬ (l' ≤ MD ∧ D l' ∈ pathSet P MP) :=
    ⟨Nat.find hmeetD, Nat.find_spec hmeetD, fun l' h => Nat.find_min hmeetD h⟩
  obtain ⟨m₂, hm₂, hm₂eq⟩ := mem_pathSet.mp hl₂P
  have hl₂M : l₂ < MD := by
    rcases Nat.lt_or_ge l₂ MD with h | h
    · exact h
    · obtain rfl : l₂ = MD := by omega
      exact absurd hl₂P (hTP _ hDMT)
  exact ⟨⟨l₁, m₁, hl₁, hm₁, hm₁eq.symm⟩,
    ⟨D, Dg, l₂, m₂, hD.mono hl₂M.le, hD0, fun l h1 h2 => hDint l (by omega) (by omega), hm₂,
      hm₂eq.symm⟩⟩
theorem chain_through (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {a b : Fin k} (hab : a ≠ b) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) (hm1 : 1 ≤ m) (hend : MissAB ends s c a b (x m))
    (h0 : ¬ MissAB ends s c a b (x 0)) :
    ∃ (X : ℕ → V) (G : ℕ → ι) (MX : ℕ), IsChainPath ends s c a b X G MX ∧ m < MX ∧
      (∀ l ≤ m, X l = x (m - l)) ∧ MissAB ends s c a b (X 0) ∧ MissAB ends s c a b (X MX) := by
  have hR := hP.reverse
  have hi₀ : g m ∈ s := hP.mem m hm1 le_rfl
  have hJ := hP.joins m hm1 le_rfl
  obtain ⟨X, G, MX, hMX1, hX, hX0, hG1, hmax⟩ :=
    exists_maxChainPath_from (c := c) (α := a) (β := b) hloop hi₀ hJ.incident_left
      (hP.col m hm1 le_rfl)
  have hRm0 : (fun n => x (m - n)) 0 = x m := by simp
  have hag := hX.agree_of_first hc hR (by rw [hX0]; simp) (fun _ _ => by rw [hG1]; simp)
  have hXend : MissAB ends s c a b (X MX) := by
    apply hX.end_missAB_of hc hloop hab hMX1 _ hmax
    intro i hi hcolI hJi hne
    rw [hX0] at hJi
    rcases hend with h | h
    · have hcg : c (G 1) = b := by
        rw [hG1]
        rcases hP.col m hm1 le_rfl with h' | h'
        · exact absurd h' (h _ hi₀ hJ.incident_left)
        · exact h'
      rcases hcolI with h' | h'
      · exact h _ hi hJi.incident_left h'
      · exact hne (h'.trans hcg.symm)
    · have hcg : c (G 1) = a := by
        rw [hG1]
        rcases hP.col m hm1 le_rfl with h' | h'
        · exact h'
        · exact absurd h' (h _ hi₀ hJ.incident_left)
      rcases hcolI with h' | h'
      · exact hne (h'.trans hcg.symm)
      · exact h _ hi hJi.incident_left h'
  have hlen : m < MX := by
    rcases Nat.lt_or_ge m MX with h | h
    · exact h
    · exfalso
      have hXm : X MX = x (m - MX) := (hag MX le_rfl h).1
      rcases Nat.eq_or_lt_of_le h with heq | hlt
      · subst heq
        rw [Nat.sub_self] at hXm
        exact h0 (hXm ▸ hXend)
      · exact hP.not_missAB hc (l := m - MX) (by omega) (by omega) (hXm ▸ hXend)
  refine ⟨X, G, MX, hX, hlen, fun l hl => (hag l (by omega) hl).1, hX0 ▸ hend, hXend⟩
end M_GoldbergSeymour_Claim7Pre

section M_GoldbergSeymour_ColClosed
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {T : Finset V} {p q : Fin k}
omit [Fintype V] in
theorem kempeClosed_compl_of_colClosed (hp : ∀ g ∈ s, IsBoundary ends T g → c g ≠ p)
    (hq : ∀ g ∈ s, IsBoundary ends T g → c g ≠ q) :
    KempeClosed ends s c p q {v | v ∉ T} := by
  intro i hi hcol
  show (ends i).1 ∉ T ↔ (ends i).2 ∉ T
  by_contra hne
  have hb : IsBoundary ends T i := by
    unfold IsBoundary
    by_cases h1 : (ends i).1 ∈ T <;> by_cases h2 : (ends i).2 ∈ T
    · exact absurd (iff_of_false (not_not.mpr h1) (not_not.mpr h2)) hne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (iff_of_true h1 h2) hne
  rcases hcol with h | h
  · exact hp i hi hb h
  · exact hq i hi hb h
omit [Fintype V] in
theorem IsExit.first_colour_of {α β : Fin k} {X : Finset V} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hE : IsExit ends s c α β X x g m) (hα : ∀ g ∈ s, IsBoundary ends X g → c g ≠ α) :
    c (g 1) = β := by
  have hJ := hE.path.joins 1 le_rfl hE.one_le
  have hb : IsBoundary ends X (g 1) := by
    have h1 : x 1 ∉ X := hE.out 1 le_rfl hE.one_le
    have h0 : x 0 ∈ X := hE.start
    unfold IsBoundary
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, h0⟩
    · left; rw [e1, e2]; exact ⟨h0, h1⟩
  rcases hE.path.col 1 le_rfl hE.one_le with h | h
  · exact absurd h (hα _ (hE.path.mem 1 le_rfl hE.one_le) hb)
  · exact h
theorem IsExit.swap_compl {X : Finset V} {α β μ : Fin k}
    (hC₁ : KempeClosed ends s c α μ {u | u ∉ X})
    (hα : ∀ g ∈ s, IsBoundary ends X g → c g ≠ α) (hαβ : α ≠ β) (hμβ : μ ≠ β) {x : ℕ → V}
    {g : ℕ → ι} {m : ℕ} (hE : IsExit ends s c α β X x g m) :
    IsExit ends s (ShannonColouring.kempeSwap ends c α μ {u | u ∉ X}) μ β X x g m := by
  have hfirst := hE.first_colour_of hα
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
        rw [show ShannonColouring.kempeSwap ends c α μ {u | u ∉ X} (g l) = _ from
          kempeSwap_mem_or (Or.inl h), if_pos hout, h, Equiv.swap_apply_left]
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
end M_GoldbergSeymour_ColClosed

section M_GoldbergSeymour_Claim7B
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable [ElemCloHyp ends s k e]
set_option maxHeartbeats 8000000 in
theorem claim7_subB [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEUall : ∀ i ≤ n, ExitUniq ends s e k i)
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ n)
    {z₀ : V} (hz₀ : z₀ ∈ stage ends s c e α₀ δ n) (hz₀α : Misses ends s c z₀ α₀)
    (hαδ : α₀ ≠ δ n) {Lm : Finset V} (helL : Elementary ends s c Lm)
    (hT₀L : stage ends s c e α₀ δ n ⊆ Lm)
    (hnoδT : ∀ x ∈ stage ends s c e α₀ δ n, ¬ Misses ends s c x (δ n)) {α : Fin k}
    (hα₀α : α₀ ≠ α) {x₃ : ℕ → V} {g₃ : ℕ → ι} {m₃ : ℕ}
    (hE₃ : IsExit ends s c α (δ n) Lm x₃ g₃ m₃) (hx₃0T : x₃ 0 ∉ stage ends s c e α₀ δ n)
    {γ' : Fin k} (hγ'e : Misses ends s c (ends e).1 γ') (hγ'α₀ : γ' ≠ α₀)
    {γ : Fin k} (hγ : Misses ends s c (x₃ 0) γ)
    (hclα : ∀ g ∈ s, IsBoundary ends Lm g → c g ≠ α)
    (hclγ : ∀ g ∈ s, IsBoundary ends Lm g → c g ≠ γ)
    (hclγ' : ∀ g ∈ s, IsBoundary ends Lm g → c g ≠ γ')
    {X : ℕ → V} {G : ℕ → ι} {MX : ℕ}
    (hX : IsChainPath ends s (kempeSwap ends c α γ' {u | u ∉ Lm}) γ' (δ n) X G MX)
    (hmX : m₃ < MX) (hXx : ∀ l ≤ m₃, X l = x₃ (m₃ - l))
    (hXM : MissAB ends s (kempeSwap ends c α γ' {u | u ∉ Lm}) γ' (δ n) (X MX))
    (hXout : ∀ l ≤ MX, X l ∉ stage ends s c e α₀ δ n)
    {E : ℕ → V} {Eg : ℕ → ι} {ME : ℕ}
    (hE : IsExit ends s (kempeSwap ends c α γ {u | u ∉ Lm}) α₀ (δ n) (stage ends s c e α₀ δ n)
      E Eg ME)
    {y : ℕ → V} {h : ℕ → ι} {M' : ℕ}
    (hY : IsExit ends s (kempeSwap ends (kempeSwap ends c α γ {u | u ∉ Lm}) γ (δ n)
      (pathSet x₃ m₃)) α₀ (δ n) (stage ends s c e α₀ δ n) y h M')
    (hv : E 0 ≠ y 0) {j₁ r₁ : ℕ} (hj₁ : j₁ ≤ n)
    (hr₁ : y 0 ∈ layer ends s c (Wset ends s c e α₀ δ j₁) r₁)
    (hmin₁j : 1 ≤ j₁ → y 0 ∉ stage ends s c e α₀ δ (j₁ - 1))
    (hmin₁r : ∀ r' < r₁, y 0 ∉ layer ends s c (Wset ends s c e α₀ δ j₁) r')
    (hB : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j₁) r₁) : False := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hEU : ∀ i < n, ExitUniq ends s e k i := fun i hi => hEUall i hi.le
  have hx₃0L : x₃ 0 ∈ Lm := hE₃.start
  have hxeT : (ends e).1 ∈ T₀ := endsSet_subset_stage n (by simp [endsSet])
  have hxeL : (ends e).1 ∈ Lm := hT₀L hxeT
  have hx₃e : x₃ 0 ≠ (ends e).1 := fun h' => hx₃0T (h' ▸ hxeT)
  have hv1T : y 0 ∈ T₀ := hY.start
  have hv2T : E 0 ∈ T₀ := hE.start
  have hfirst₃ : c (g₃ 1) = δ n := hE₃.first_colour_of hclα
  have hfjJ := hE₃.path.joins 1 le_rfl hE₃.one_le
  simp only [Nat.sub_self] at hfjJ
  have hx₃1L : x₃ 1 ∉ Lm := hE₃.out 1 le_rfl hE₃.one_le
  have hb₃ : IsBoundary ends Lm (g₃ 1) := by
    unfold IsBoundary
    rcases hfjJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨hx₃1L, hx₃0L⟩
    · left; rw [e1, e2]; exact ⟨hx₃0L, hx₃1L⟩
  have hg₃1 : g₃ 1 ∈ s := hE₃.path.mem 1 le_rfl hE₃.one_le
  have hnoδx : ¬ Misses ends s c (x₃ 0) (δ n) := fun hm' =>
    hm' _ hg₃1 hfjJ.incident_right hfirst₃
  have hαδn : α ≠ δ n := fun h' => hclα _ hg₃1 hb₃ (hfirst₃.trans h'.symm)
  have hγδn : γ ≠ δ n := fun h' => hnoδx (h' ▸ hγ)
  have hγ'δn : γ' ≠ δ n := fun h' => hnoδT _ hxeT (h' ▸ hγ'e)
  have hγα₀ : γ ≠ α₀ := fun h' =>
    helL _ hx₃0L z₀ (hT₀L hz₀) (fun h'' => hx₃0T (h'' ▸ hz₀)) γ hγ (h' ▸ hz₀α)
  have hγ'γ : γ' ≠ γ := fun h' => helL _ hxeL _ hx₃0L hx₃e.symm γ' hγ'e (h' ▸ hγ)

  have hK₁ : KempeClosed ends s c α γ {u | u ∉ Lm} := kempeClosed_compl_of_colClosed hclα hclγ
  set c₁ := kempeSwap ends c α γ {u | u ∉ Lm} with hc₁def
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hA₁ : AgreeAt ends s c c₁ Lm := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hE₃' : IsExit ends s c₁ γ (δ n) Lm x₃ g₃ m₃ :=
    hE₃.swap_compl hK₁ hclα hαδn hγδn
  have hγ₁ : Misses ends s c₁ (x₃ 0) γ := (hA₁.misses_iff hx₃0L γ).mp hγ
  have hK : KempeClosed ends s c₁ γ (δ n) (pathSet x₃ m₃) :=
    hE₃'.path.kempeClosed hc₁ hE₃'.one_le (Or.inl hγ₁) hE₃'.last
  set σ := kempeSwap ends c₁ γ (δ n) (pathSet x₃ m₃) with hσdef
  have hσ : ProperOn ends s σ := hc₁.kempeSwap hK
  have hx₃T : ∀ v ∈ T₀, v ∉ pathSet x₃ m₃ := by
    rintro v hv ⟨l, hl, rfl⟩
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact hx₃0T hv
    · exact hE₃.out l hpos hl (hT₀L hv)
  have hAσ : AgreeAt ends s c₁ σ T₀ := agreeAt_kempeSwap_of_disjoint hK hx₃T
  have hA₁T : AgreeAt ends s c c₁ T₀ := hA₁.mono hT₀L
  have hAcσ : AgreeAt ends s c σ T₀ := hA₁T.trans hAσ T₀ Subset.rfl Subset.rfl
  have hdiff : ∀ i ∈ s, σ i ≠ c₁ i →
      (ends i).1 ∈ pathSet x₃ m₃ ∧ (ends i).2 ∈ pathSet x₃ m₃ := by
    intro i hi hne
    obtain ⟨hcol, -, h1⟩ := kempeSwap_ne_cases hne
    exact ⟨h1, (hK i hi hcol).mp h1⟩

  obtain ⟨α', hα', hα'γ'⟩ : ∃ α', Misses ends s c (y 0) α' ∧ α' ≠ γ' := by
    by_cases hye : y 0 = (ends e).1
    · rw [hye]; exact exists_misses_ne hdeg he c (Or.inl rfl) γ'
    · obtain ⟨a, ha⟩ := exists_misses hdeg s c (y 0)
      exact ⟨a, ha, fun h' => helL _ (hT₀L hv1T) _ hxeL hye a ha (h' ▸ hγ'e)⟩
  have hα'γ : α' ≠ γ := fun h' =>
    helL _ (hT₀L hv1T) _ hx₃0L (fun h'' => hx₃0T (h'' ▸ hv1T)) α' hα' (h' ▸ hγ)
  have hα'δn : α' ≠ δ n := fun h' => hnoδT _ hv1T (h' ▸ hα')

  have hclσ : Closed ends s σ T₀ := hAcσ.closed_iff.mp (stage_closed n)
  have hz₀σ : Misses ends s σ z₀ α₀ := (hAcσ.misses_iff hz₀ α₀).mp hz₀α
  have hα'σ : Misses ends s σ (y 0) α' := (hAcσ.misses_iff hv1T α').mp hα'
  have hKν : KempeClosed ends s σ α₀ α' {u | u ∉ T₀} :=
    hclσ.kempeClosed_compl hz₀ hv1T hz₀σ hα'σ
  set ν := kempeSwap ends σ α₀ α' {u | u ∉ T₀} with hνdef
  have hν : ProperOn ends s ν := hσ.kempeSwap hKν
  have hAν : AgreeAt ends s σ ν T₀ := agreeAt_kempeSwap_of_disjoint hKν (fun v hv h => h hv)
  have hνσ : ∀ i, ∀ d, d ≠ α₀ → d ≠ α' → (ν i = d ↔ σ i = d) := by
    intro i d h1 h2
    constructor
    · intro hi
      by_contra hne
      have hne' : ν i ≠ σ i := fun h' => hne (h' ▸ hi)
      obtain ⟨-, hc2, -⟩ := kempeSwap_ne_cases hne'
      rcases hc2 with h' | h'
      · exact h1 (hi.symm.trans h')
      · exact h2 (hi.symm.trans h')
    · intro hi
      have : ν i = σ i :=
        kempeSwap_eq_of_ne (fun h' => h1 (hi.symm.trans h')) (fun h' => h2 (hi.symm.trans h'))
      exact this.trans hi
  have hmν : ∀ v d, d ≠ α₀ → d ≠ α' → (Misses ends s ν v d ↔ Misses ends s σ v d) :=
    fun v d h1 h2 => misses_kempeSwap_of_ne_iff hKν v h1 h2
  have hmσoff : ∀ v, v ∉ pathSet x₃ m₃ → ∀ d, (Misses ends s σ v d ↔ Misses ends s c₁ v d) := by
    intro v hv d
    rw [misses_kempeSwap_iff hK, if_neg hv]
  have hmσbj : ∀ d, (Misses ends s σ (x₃ 0) d ↔
      Misses ends s c₁ (x₃ 0) (Equiv.swap γ (δ n) d)) := by
    intro d
    rw [misses_kempeSwap_iff hK, if_pos (show x₃ 0 ∈ pathSet x₃ m₃ from ⟨0, Nat.zero_le _, rfl⟩)]
  have hLoff : ∀ v ∈ Lm, v ≠ x₃ 0 → v ∉ pathSet x₃ m₃ := by
    rintro v hv hne ⟨l, hl, rfl⟩
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact hne rfl
    · exact hE₃.out l hpos hl hv

  have hγ'ν : ∀ v ∈ Lm, Misses ends s ν v γ' → v = (ends e).1 := by
    intro v hv hm
    rw [hmν v γ' hγ'α₀ hα'γ'.symm] at hm
    by_cases hvb : v = x₃ 0
    · subst hvb
      rw [hmσbj, Equiv.swap_apply_of_ne_of_ne hγ'γ hγ'δn] at hm
      exact (helL _ hx₃0L _ hxeL hx₃e γ' ((hA₁.misses_iff hx₃0L γ').mpr hm) hγ'e).elim
    · rw [hmσoff v (hLoff v hv hvb)] at hm
      by_contra hne
      exact helL _ hv _ hxeL hne γ' ((hA₁.misses_iff hv γ').mpr hm) hγ'e
  have hγν : ∀ v ∈ Lm, ¬ Misses ends s ν v γ := by
    intro v hv hm
    rw [hmν v γ hγα₀ hα'γ.symm] at hm
    by_cases hvb : v = x₃ 0
    · subst hvb
      rw [hmσbj, Equiv.swap_apply_left] at hm
      exact hnoδx ((hA₁.misses_iff hx₃0L _).mpr hm)
    · rw [hmσoff v (hLoff v hv hvb)] at hm
      exact helL _ hv _ hx₃0L hvb γ ((hA₁.misses_iff hv γ).mpr hm) hγ

  have hfj : ∀ i ∈ s, IsBoundary ends Lm i → (ν i = γ' ∨ ν i = γ) → i = g₃ 1 := by
    intro i hi hb hcol
    have hσcol : σ i = γ' ∨ σ i = γ := by
      rcases hcol with h' | h'
      · exact Or.inl ((hνσ i γ' hγ'α₀ hα'γ'.symm).mp h')
      · exact Or.inr ((hνσ i γ hγα₀ hα'γ.symm).mp h')
    by_cases hch : σ i = c₁ i
    · rw [hch] at hσcol
      have hcc : c₁ i = c i := by
        by_contra hne
        obtain ⟨hc1, -, -⟩ := kempeSwap_ne_cases hne
        rcases hc1 with h' | h'
        · exact hclα i hi hb h'
        · exact hclγ i hi hb h'
      rw [hcc] at hσcol
      rcases hσcol with h' | h'
      · exact (hclγ' i hi hb h').elim
      · exact (hclγ i hi hb h').elim
    · obtain ⟨h1, h2⟩ := hdiff i hi hch
      obtain ⟨hcol₁, -, -⟩ := kempeSwap_ne_cases hch
      have hinc : Incident ends i (x₃ 0) := by
        unfold IsBoundary at hb
        rcases hb with ⟨hin, -⟩ | ⟨-, hin⟩
        · obtain ⟨l, hl, hl'⟩ := h1
          have hl0 : l = 0 := by
            by_contra hl0
            exact hE₃.out l (by omega) hl (hl' ▸ hin)
          subst hl0
          exact Or.inl hl'.symm
        · obtain ⟨l, hl, hl'⟩ := h2
          have hl0 : l = 0 := by
            by_contra hl0
            exact hE₃.out l (by omega) hl (hl' ▸ hin)
          subst hl0
          exact Or.inr hl'.symm
      rcases hE₃'.path.eq_of_incident hc₁ hE₃'.one_le (Or.inl hγ₁) hE₃'.last hi hcol₁
        (Nat.zero_le _) hinc with ⟨h0, -⟩ | ⟨-, h'⟩
      · omega
      · exact h'
  have hfjν : ν (g₃ 1) = γ := by
    have h1 : c₁ (g₃ 1) = δ n := by
      have : c₁ (g₃ 1) = c (g₃ 1) :=
        kempeSwap_eq_of_ne (by rw [hfirst₃]; exact hαδn.symm) (by rw [hfirst₃]; exact hγδn.symm)
      exact this.trans hfirst₃
    have h2 : σ (g₃ 1) = γ := by
      show kempeSwap ends c₁ γ (δ n) (pathSet x₃ m₃) (g₃ 1) = γ
      rw [kempeSwap_mem_or (Or.inr h1), if_pos (hE₃.path.ends_mem le_rfl hE₃.one_le).1, h1,
        Equiv.swap_apply_right]
    exact (hνσ _ γ hγα₀ hα'γ.symm).mpr h2

  have hxeν : Misses ends s ν (ends e).1 γ' :=
    (hmν _ γ' hγ'α₀ hα'γ'.symm).mpr ((hAcσ.misses_iff hxeT γ').mp hγ'e)
  have hxnb := hγν _ hxeL
  unfold Misses at hxnb
  push Not at hxnb
  obtain ⟨i₀, hi₀, hinc₀, hcol₀⟩ := hxnb
  obtain ⟨p₁, q₁, M₁, hM₁, hP₁, hp₁0, hq₁1, hmax⟩ :=
    exists_maxChainPath_from (c := ν) (α := γ') (β := γ) hloop hi₀ hinc₀ (Or.inr hcol₀)
  have hend₁ : MissAB ends s ν γ' γ (p₁ M₁) := by
    apply hP₁.end_missAB_of hν hloop hγ'γ hM₁ _ hmax
    intro i hi hcolI hJi hne
    rw [hp₁0] at hJi
    rw [hq₁1, hcol₀] at hne
    rcases hcolI with h' | h'
    · exact hxeν _ hi hJi.incident_left h'
    · exact hne h'
  have hendL : p₁ M₁ ∉ Lm := by
    intro hin
    rcases hend₁ with h' | h'
    · have h1 := hγ'ν _ hin h'
      have := hP₁.inj M₁ le_rfl 0 (Nat.zero_le _) (h1.trans hp₁0.symm)
      omega
    · exact hγν _ hin h'
  set lw := Nat.findGreatest (fun l => p₁ l ∈ Lm) M₁ with hlwdef
  have hlwL : p₁ lw ∈ Lm :=
    Nat.findGreatest_spec (P := fun l => p₁ l ∈ Lm) (Nat.zero_le _) (hp₁0 ▸ hxeL)
  have hlwM : lw ≤ M₁ := Nat.findGreatest_le M₁
  have hafter : ∀ l, lw < l → l ≤ M₁ → p₁ l ∉ Lm := fun l h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  have hlwlt : lw < M₁ := by
    rcases Nat.lt_or_ge lw M₁ with h' | h'
    · exact h'
    · exact absurd (show lw = M₁ by omega ▸ hlwL) hendL
  have hJw := hP₁.joins (lw + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hJw
  have hbw : IsBoundary ends Lm (q₁ (lw + 1)) := by
    have h1 := hafter (lw + 1) (by omega) (by omega)
    unfold IsBoundary
    rcases hJw with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, hlwL⟩
    · left; rw [e1, e2]; exact ⟨hlwL, h1⟩
  have hqw : q₁ (lw + 1) = g₃ 1 :=
    hfj _ (hP₁.mem _ (by omega) (by omega)) hbw (hP₁.col _ (by omega) (by omega))
  have hpw : p₁ lw = x₃ 0 ∧ p₁ (lw + 1) = x₃ 1 := by
    rw [hqw] at hJw
    rcases hJw with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hfjJ with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · exact ⟨e2.symm.trans f2, e1.symm.trans f1⟩
    · exact absurd hlwL (by rw [e2.symm.trans f2]; exact hx₃1L)
    · exact absurd hlwL (by rw [e1.symm.trans f1]; exact hx₃1L)
    · exact ⟨e1.symm.trans f1, e2.symm.trans f2⟩
  have hbefore : ∀ l ≤ lw, p₁ l ∈ Lm := by
    by_contra hno
    push Not at hno
    have hex : ∃ l, l ≤ lw ∧ p₁ l ∉ Lm := hno
    obtain ⟨hl'1, hl'2⟩ := Nat.find_spec hex
    have hl'0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0, hp₁0] at hl'2
      exact hl'2 hxeL
    have hprev : p₁ (Nat.find hex - 1) ∈ Lm := by
      by_contra h'
      exact Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) ⟨by omega, h'⟩
    have hJ' := hP₁.joins (Nat.find hex) (by omega) (by omega)
    have hb' : IsBoundary ends Lm (q₁ (Nat.find hex)) := by
      unfold IsBoundary
      rcases hJ' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · right; rw [e1, e2]; exact ⟨hl'2, hprev⟩
      · left; rw [e1, e2]; exact ⟨hprev, hl'2⟩
    have h1 := hfj _ (hP₁.mem _ (by omega) (by omega)) hb' (hP₁.col _ (by omega) (by omega))
    have := hP₁.edge_inj (by omega : 1 ≤ Nat.find hex) (by omega) (by omega : 1 ≤ lw + 1)
      (by omega) (h1.trans hqw.symm)
    omega

  set C : Set V := {v | v ∉ Lm ∧ v ∉ chain ends s ν γ' γ (x₃ 1)} with hCdef
  have hKC : KempeClosed ends s ν γ' γ C := by
    intro i hi hcol
    have hch := chain_closed hloop s ν γ' γ (x₃ 1) i hi hcol
    have key : ∀ a b : V, ((ends i).1 = a ∧ (ends i).2 = b ∨ (ends i).1 = b ∧ (ends i).2 = a) →
        (a ∈ chain ends s ν γ' γ (x₃ 1) ↔ b ∈ chain ends s ν γ' γ (x₃ 1)) → a ∈ C → b ∈ C := by
      rintro a b hab hiff ⟨haL, hach⟩
      refine ⟨fun hbL => ?_, fun hb => hach (hiff.mpr hb)⟩
      have hbd : IsBoundary ends Lm i := by
        unfold IsBoundary
        rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · right; rw [e1, e2]; exact ⟨haL, hbL⟩
        · left; rw [e1, e2]; exact ⟨hbL, haL⟩
      have hig := hfj i hi hbd hcol
      have ha : a = x₃ 1 := by
        rw [hig] at hab
        rcases hab with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hfjJ with ⟨f1, f2⟩ | ⟨f1, f2⟩
        · exact e1.symm.trans f1
        · exact absurd hbL (by rw [e2.symm.trans f2]; exact hx₃1L)
        · exact absurd hbL (by rw [e1.symm.trans f1]; exact hx₃1L)
        · exact e2.symm.trans f2
      exact hach (by rw [ha]; exact mem_chain_self s ν γ' γ (x₃ 1))
    exact ⟨key _ _ (Or.inl ⟨rfl, rfl⟩) hch, key _ _ (Or.inr ⟨rfl, rfl⟩) hch.symm⟩
  set μ₂ := kempeSwap ends ν γ' γ C with hμ₂def
  have hμ₂ : ProperOn ends s μ₂ := hν.kempeSwap hKC
  have hAμ₂ : AgreeAt ends s ν μ₂ Lm := agreeAt_kempeSwap_of_disjoint hKC (fun v hv h => h.1 hv)
  have hmμ₂ := fun (v : V) (d : Fin k) => misses_kempeSwap_iff hKC v d
  have hmμ₂δ : ∀ v, (Misses ends s μ₂ v (δ n) ↔ Misses ends s ν v (δ n)) :=
    fun v => misses_kempeSwap_of_ne_iff hKC v hγ'δn.symm hγδn.symm
  have hLC : ∀ v ∈ Lm, v ∉ C := fun v hv h => h.1 hv

  have hp₁C : ∀ l ≤ M₁, p₁ l ∉ C := by
    rintro l hl ⟨hL, hch⟩
    rcases Nat.lt_or_ge lw l with h' | h'
    · apply hch
      have r1 := hP₁.reachable (lw + 1) (by omega)
      have r2 := hP₁.reachable l hl
      rw [hpw.2] at r1
      exact r1.symm.trans r2
    · exact hL (hbefore l h')
  have hP₁μ : IsChainPath ends s μ₂ γ' γ p₁ q₁ M₁ := hP₁.of_eq fun l h1 h2 => by
    symm
    apply kempeSwap_of_first_notMem
    rcases hP₁.joins l h1 h2 with ⟨e1, -⟩ | ⟨e1, -⟩
    · rw [e1]; exact hp₁C l h2
    · rw [e1]; exact hp₁C (l - 1) (by omega)
  have hend₁μ : MissAB ends s μ₂ γ' γ (p₁ M₁) := by
    rcases hend₁ with h' | h'
    · exact Or.inl (by rw [hmμ₂, if_neg (hp₁C M₁ le_rfl)]; exact h')
    · exact Or.inr (by rw [hmμ₂, if_neg (hp₁C M₁ le_rfl)]; exact h')

  have hAcμ : AgreeAt ends s c μ₂ T₀ :=
    (hAcσ.trans hAν T₀ Subset.rfl Subset.rfl).trans hAμ₂ T₀ Subset.rfl hT₀L
  have hstμ : ∀ i ≤ n, stage ends s μ₂ e α₀ δ i = stage ends s c e α₀ δ i :=
    stage_eq_of_agree_adm hc hloop hadm hEU hAcμ
  have hLμ : ∀ j ≤ n, ∀ r, layer ends s μ₂ (Wset ends s μ₂ e α₀ δ j) r =
      layer ends s c (Wset ends s c e α₀ δ j) r :=
    fun j hj r => layer_eq_of_agreeT hc hloop hμ₂ hadm hEU hAcμ hj r
  have hadmμ : Adm ends s e μ₂ α₀ j₁ := by
    rcases hadm.of_agreeAt hAcμ with h0 | h'
    · exact Or.inl (by omega)
    · exact Or.inr h'
  have hsub : stage ends s c e α₀ δ j₁ ⊆ T₀ := stage_mono hj₁
  have hS₁T : layer ends s c (Wset ends s c e α₀ δ j₁) r₁ ⊆ T₀ :=
    (layer_Wset_subset_stage j₁ r₁).trans hsub
  have hmT : ∀ v ∈ T₀, ∀ d, (Misses ends s c v d ↔ Misses ends s μ₂ v d) :=
    fun v hv d => hAcμ.misses_iff hv d

  have hKγ' : KempeClosed ends s c α γ' {u | u ∉ Lm} := kempeClosed_compl_of_colClosed hclα hclγ'
  have hσν : ∀ i d, d ≠ α₀ → d ≠ α' → σ i = d → ν i = d := fun i d a b hh =>
    (hνσ i d a b).mpr hh
  have hσc : ∀ i d, c₁ i = d → (d = γ ∨ d = δ n) → (σ i = γ ∨ σ i = δ n) := by
    intro i d hd hdd
    have hcases : σ i = c₁ i ∨ σ i = γ ∨ σ i = δ n := kempeSwap_col_cases i
    rcases hcases with h' | h' | h'
    · rw [h', hd]; exact hdd
    · exact Or.inl h'
    · exact Or.inr h'
  have hedge : ∀ i ∈ s, (kempeSwap ends c α γ' {u | u ∉ Lm} i = γ' ∨
      kempeSwap ends c α γ' {u | u ∉ Lm} i = δ n) →
      (ν i = γ' ∧ (ends i).1 ∈ Lm ∧ (ends i).2 ∈ Lm) ∨
      (ν i = γ ∧ (((ends i).1 ∉ Lm ∧ (ends i).2 ∉ Lm) ∨ i = g₃ 1)) ∨ ν i = δ n := by
    intro i hi hκcol
    rcases hκcol with hκ | hκ
    · by_cases hin : (ends i).1 ∈ Lm
      · have hci : c i = γ' := by
          have : kempeSwap ends c α γ' {u | u ∉ Lm} i = c i :=
            kempeSwap_of_first_notMem (fun h' => h' hin)
          exact this.symm.trans hκ
        have hin2 : (ends i).2 ∈ Lm := by
          by_contra hout
          exact hclγ' i hi (Or.inl ⟨hin, hout⟩) hci
        have hc₁i : c₁ i = γ' := by
          have : c₁ i = c i := kempeSwap_of_first_notMem (fun h' => h' hin)
          exact this.trans hci
        have hσi : σ i = γ' := by
          have : σ i = c₁ i :=
            kempeSwap_eq_of_ne (by rw [hc₁i]; exact hγ'γ) (by rw [hc₁i]; exact hγ'δn)
          exact this.trans hc₁i
        exact Or.inl ⟨hσν i γ' hγ'α₀ hα'γ'.symm hσi, hin, hin2⟩
      · have hci : c i = α := by
          by_cases hcol : c i = α ∨ c i = γ'
          · have hk : kempeSwap ends c α γ' {u | u ∉ Lm} i = Equiv.swap α γ' (c i) := by
              rw [kempeSwap_mem_or hcol, if_pos (show (ends i).1 ∈ {u | u ∉ Lm} from hin)]
            rw [hk] at hκ
            have := congrArg (Equiv.swap α γ') hκ
            rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
          · have hk : kempeSwap ends c α γ' {u | u ∉ Lm} i = c i := kempeSwap_of_not hcol
            exact absurd (Or.inr (hk.symm.trans hκ)) hcol
        have hin2 : (ends i).2 ∉ Lm := by
          intro h2in
          exact hclα i hi (Or.inr ⟨hin, h2in⟩) hci
        have hc₁i : c₁ i = γ := by
          show kempeSwap ends c α γ {u | u ∉ Lm} i = γ
          rw [kempeSwap_mem_or (Or.inl hci), if_pos (show (ends i).1 ∈ {u | u ∉ Lm} from hin),
            hci, Equiv.swap_apply_left]
        rcases hσc i γ hc₁i (Or.inl rfl) with h' | h'
        · exact Or.inr (Or.inl ⟨hσν i γ hγα₀ hα'γ.symm h', Or.inl ⟨hin, hin2⟩⟩)
        · exact Or.inr (Or.inr (hσν i (δ n) hαδ.symm hα'δn.symm h'))
    · have hci : c i = δ n := by
        by_contra hne
        have hne' : kempeSwap ends c α γ' {u | u ∉ Lm} i ≠ c i := fun h' =>
          hne (h'.symm.trans hκ)
        obtain ⟨-, hc2, -⟩ := kempeSwap_ne_cases hne'
        rcases hc2 with h' | h'
        · exact hαδn (h'.symm.trans hκ)
        · exact hγ'δn (h'.symm.trans hκ)
      have hc₁i : c₁ i = δ n := by
        have : c₁ i = c i :=
          kempeSwap_eq_of_ne (by rw [hci]; exact hαδn.symm) (by rw [hci]; exact hγδn.symm)
        exact this.trans hci
      by_cases hch : σ i = c₁ i
      · exact Or.inr (Or.inr (hσν i (δ n) hαδ.symm hα'δn.symm (hch.trans hc₁i)))
      · obtain ⟨hp1, hp2⟩ := hdiff i hi hch
        have hσi : σ i = γ := by
          rcases hσc i (δ n) hc₁i (Or.inr rfl) with h' | h'
          · exact h'
          · exact absurd (h'.trans hc₁i.symm) hch
        refine Or.inr (Or.inl ⟨hσν i γ hγα₀ hα'γ.symm hσi, ?_⟩)
        have hfromL : ∀ a : V, a ∈ pathSet x₃ m₃ → a ∈ Lm → Incident ends i a → i = g₃ 1 := by
          rintro a ⟨t, ht, ht'⟩ haL hinc
          have ht0 : t = 0 := by
            by_contra h0
            exact hE₃.out t (by omega) ht (ht' ▸ haL)
          subst ht0
          rw [← ht'] at hinc
          rcases hE₃'.path.eq_of_incident hc₁ hE₃'.one_le (Or.inl hγ₁) hE₃'.last hi
            (Or.inr hc₁i) (Nat.zero_le _) hinc with ⟨h0, -⟩ | ⟨-, h'⟩
          · omega
          · exact h'
        by_cases hin1 : (ends i).1 ∈ Lm
        · exact Or.inr (hfromL _ hp1 hin1 (Or.inl rfl))
        · by_cases hin2 : (ends i).2 ∈ Lm
          · exact Or.inr (hfromL _ hp2 hin2 (Or.inr rfl))
          · exact Or.inl ⟨hin1, hin2⟩
  have hXcol : ∀ l, 1 ≤ l → l ≤ MX →
      (ν (G l) = γ' ∧ (ends (G l)).1 ∈ Lm ∧ (ends (G l)).2 ∈ Lm) ∨
      (ν (G l) = γ ∧ (((ends (G l)).1 ∉ Lm ∧ (ends (G l)).2 ∉ Lm) ∨ G l = g₃ 1)) ∨
      ν (G l) = δ n := fun l h1 h2 => hedge _ (hX.mem l h1 h2) (hX.col l h1 h2)
  have hPcolμ : ∀ t, 1 ≤ t → t ≤ MX →
      μ₂ (G t) = γ' ∨ μ₂ (G t) = γ ∨ μ₂ (G t) = δ n := by
    intro t h1 h2
    have hcases : μ₂ (G t) = ν (G t) ∨ μ₂ (G t) = γ' ∨ μ₂ (G t) = γ := kempeSwap_col_cases (G t)
    rcases hcases with h' | h' | h'
    · rcases hXcol t h1 h2 with ⟨hh, -⟩ | ⟨hh, -⟩ | hh
      · exact Or.inl (h'.trans hh)
      · exact Or.inr (Or.inl (h'.trans hh))
      · exact Or.inr (Or.inr (h'.trans hh))
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  have hp₁K : KempeClosed ends s ν γ' γ (pathSet p₁ M₁) :=
    hP₁.kempeClosed hν hM₁ (Or.inl (hp₁0 ▸ hxeν)) hend₁
  have hηP : ∀ t, 1 ≤ t → t ≤ MX → μ₂ (G t) = γ → ∃ l, lw < l ∧ l ≤ M₁ ∧ q₁ l = G t := by
    intro t h1 h2 hcol
    have hi := hX.mem t h1 h2
    by_cases hch : μ₂ (G t) = ν (G t)
    · rw [hch] at hcol
      have hnC : (ends (G t)).1 ∉ C := by
        intro hin
        have hsw : μ₂ (G t) = Equiv.swap γ' γ (ν (G t)) := by
          show kempeSwap ends ν γ' γ C (G t) = _
          rw [kempeSwap_mem_or (Or.inr hcol), if_pos hin]
        rw [hch, hcol, Equiv.swap_apply_right] at hsw
        exact hγ'γ hsw.symm
      rcases hXcol t h1 h2 with ⟨hh, -⟩ | ⟨-, hh⟩ | hh
      · exact absurd (hh.symm.trans hcol) hγ'γ
      · rcases hh with ⟨ho1, ho2⟩ | hg
        · have hch1 : (ends (G t)).1 ∈ chain ends s ν γ' γ (x₃ 1) := by
            by_contra h'
            exact hnC ⟨ho1, h'⟩
          have hx1P : x₃ 1 ∈ pathSet p₁ M₁ := ⟨lw + 1, by omega, hpw.2⟩
          obtain ⟨a, ha, ha'⟩ := chain_subset_of_kempeClosed hp₁K hx1P hch1
          have hinc : Incident ends (G t) (p₁ a) := Or.inl ha'.symm
          rcases hP₁.eq_of_incident hν hM₁ (Or.inl (hp₁0 ▸ hxeν)) hend₁ hi (Or.inr hcol) ha hinc
            with ⟨ha1, hq⟩ | ⟨ha1, hq⟩
          · refine ⟨a, ?_, ha, hq.symm⟩
            by_contra hle
            push Not at hle
            exact ho1 (by rw [← ha']; exact hbefore a hle)
          · refine ⟨a + 1, ?_, ha1, hq.symm⟩
            by_contra hle
            push Not at hle
            exact ho1 (by rw [← ha']; exact hbefore a (by omega))
        · exact ⟨lw + 1, by omega, by omega, hqw.trans hg.symm⟩
      · exact absurd (hh.symm.trans hcol) hγδn.symm
    · obtain ⟨hc1, -, hin⟩ := kempeSwap_ne_cases hch
      rcases hXcol t h1 h2 with ⟨hh, hL1, -⟩ | ⟨hh, -⟩ | hh
      · exact (hin.1 hL1).elim
      · have hsw : μ₂ (G t) = Equiv.swap γ' γ (ν (G t)) := by
          show kempeSwap ends ν γ' γ C (G t) = _
          rw [kempeSwap_mem_or (Or.inr hh), if_pos hin]
        rw [hh, Equiv.swap_apply_right] at hsw
        exact (hγ'γ (hsw.symm.trans hcol)).elim
      · rcases hc1 with h' | h'
        · exact (hγ'δn (h'.symm.trans hh)).elim
        · exact (hγδn (h'.symm.trans hh)).elim

  have hSν : SameOn ends s ν μ₂ α' (δ n) :=
    sameOn_kempeSwap _ hα'γ' hα'γ hγ'δn.symm hγδn.symm
  have hYν : IsExit ends s ν α' (δ n) T₀ y h M' :=
    hY.swap_out hclσ hz₀ hz₀σ hv1T hα'σ hαδ hα'δn
  have hYμ : IsExit ends s μ₂ α' (δ n) T₀ y h M' := hYν.of_sameOn hSν
  have hα'μ : Misses ends s μ₂ (y 0) α' := (hmT _ hv1T α').mp hα'
  have hstσc : stage ends s σ e α₀ δ n = T₀ :=
    stage_eq_of_agree_adm hc hloop hadm hEU hAcσ n le_rfl
  have hadmσ : Adm ends s e σ α₀ n := hadm.of_agreeAt hAcσ
  have hst₁ : stage ends s c₁ e α₀ δ n = T₀ :=
    stage_eq_of_agree_adm hc hloop hadm hEU hA₁T n le_rfl
  have hadm₁ : Adm ends s e c₁ α₀ n := hadm.of_agreeAt hA₁T
  have hnoδσ : ∀ w ∈ T₀, ¬ Misses ends s σ w (δ n) := fun w hw h' =>
    hnoδT w hw ((hAcσ.misses_iff hw _).mpr h')
  obtain ⟨⟨l₁, m₁', hl₁, hm₁', hyx₃⟩, ⟨D, Dg, l₂, m₂', hD, hD0, hDout, hm₂', hDx₃⟩⟩ :=
    a3_meets_core (c := σ) (c' := c₁) hσ hloop hc₁ (hEUall n le_rfl) hadmσ hadm₁
      (by rw [hstσc, hst₁]) (by rw [hstσc]; exact hAσ.symm) ⟨z₀, by rw [hstσc]; exact hz₀, hz₀σ⟩
      (by rw [hstσc]; exact hnoδσ) (P := x₃) (MP := m₃)
      (by rw [hstσc]; exact fun l hl h' => hx₃T _ h' ⟨l, hl, rfl⟩)
      (fun i hi hne => hdiff i hi (Ne.symm hne)) (by rw [hstσc]; exact hY)
      (by rw [hstσc]; exact hE) (Ne.symm hv)
  rw [hstσc] at hDout
  have hDν : IsChainPath ends s ν α' (δ n) D Dg l₂ := by
    have := hD.swap_out hclσ hz₀ hv1T hz₀σ hα'σ (hD.out_of_tail hDout)
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hαδ.symm hα'δn.symm] at this
  have hDμ : IsChainPath ends s μ₂ α' (δ n) D Dg l₂ := hDν.of_sameOn hSν

  have hx₃X : ∀ t ≤ m₃, x₃ t ∈ pathSet X MX := fun t ht =>
    ⟨m₃ - t, by omega, by rw [hXx (m₃ - t) (by omega)]; congr 1; omega⟩
  have hmeetY : ∃ l, l ≤ M' ∧ y l ∈ pathSet X MX := ⟨l₁, hl₁, hyx₃ ▸ hx₃X m₁' hm₁'⟩
  have hmeetD : ∃ l, l ≤ l₂ ∧ D l ∈ pathSet X MX := ⟨l₂, le_rfl, hDx₃ ▸ hx₃X m₂' hm₂'⟩
  obtain ⟨a₁, ⟨ha₁, ha₁P⟩, ha₁min⟩ : ∃ l, (l ≤ M' ∧ y l ∈ pathSet X MX) ∧
      ∀ l' < l, ¬ (l' ≤ M' ∧ y l' ∈ pathSet X MX) :=
    ⟨Nat.find hmeetY, Nat.find_spec hmeetY, fun l' h => Nat.find_min hmeetY h⟩
  obtain ⟨b₁, hb₁, hb₁eq⟩ := mem_pathSet.mp ha₁P
  obtain ⟨a₂, ⟨ha₂, ha₂P⟩, ha₂min⟩ : ∃ l, (l ≤ l₂ ∧ D l ∈ pathSet X MX) ∧
      ∀ l' < l, ¬ (l' ≤ l₂ ∧ D l' ∈ pathSet X MX) :=
    ⟨Nat.find hmeetD, Nat.find_spec hmeetD, fun l' h => Nat.find_min hmeetD h⟩
  obtain ⟨b₂, hb₂, hb₂eq⟩ := mem_pathSet.mp ha₂P
  have hb12 : b₁ ≠ b₂ := by
    intro hbb
    have hyD : y a₁ = D a₂ := hb₁eq.symm.trans (by rw [hbb]; exact hb₂eq)
    have hKy : KempeClosed ends s μ₂ α' (δ n) (pathSet y M') :=
      hYμ.path.kempeClosed hμ₂ hYμ.one_le (Or.inl hα'μ) hYμ.last
    have h0 := (hDμ.mono ha₂).mem_start_of_kempeClosed hKy a₂ le_rfl ⟨a₁, ha₁, hyD⟩
    rw [hD0] at h0
    obtain ⟨t, ht, ht'⟩ := mem_pathSet.mp h0
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · exact hv ht'.symm
    · exact hYμ.out t hpos ht (ht' ▸ hv2T)

  have helS : Elementary ends s c (layer ends s c (Wset ends s c e α₀ δ j₁) r₁) :=
    fun a ha b hb => helL a (hT₀L (hS₁T ha)) b (hT₀L (hS₁T hb))
  have hendsS : endsSet ends e ⊆ layer ends s c (Wset ends s c e α₀ δ j₁) r₁ :=
    (endsSet_subset_Wset j₁).trans (subset_layer _ r₁)
  obtain ⟨π, hπγ', hπα', z', hz'S, hz'π⟩ := exists_missing_avoid hloop hdeg he helS hendsS γ' α'
  have hπδ : π ≠ δ n := fun h' => hnoδT z' (hS₁T hz'S) (h' ▸ hz'π)
  have hπγ : π ≠ γ := fun h' =>
    helL _ (hT₀L (hS₁T hz'S)) _ hx₃0L (fun h'' => hx₃0T (h'' ▸ hS₁T hz'S)) π hz'π (h' ▸ hγ)

  have hendμ : ∀ v, (Misses ends s ν v γ ∨ Misses ends s ν v γ' ∨ Misses ends s ν v (δ n)) →
      (Misses ends s μ₂ v γ ∨ Misses ends s μ₂ v γ' ∨ Misses ends s μ₂ v (δ n)) := by
    rintro v (h' | h' | h')
    · by_cases hvC : v ∈ C
      · exact Or.inr (Or.inl (by rw [hmμ₂, if_pos hvC, Equiv.swap_apply_left]; exact h'))
      · exact Or.inl (by rw [hmμ₂, if_neg hvC]; exact h')
    · by_cases hvC : v ∈ C
      · exact Or.inl (by rw [hmμ₂, if_pos hvC, Equiv.swap_apply_right]; exact h')
      · exact Or.inr (Or.inl (by rw [hmμ₂, if_neg hvC]; exact h'))
    · exact Or.inr (Or.inr ((hmμ₂δ v).mpr h'))
  have hmνσ3 : ∀ v, (Misses ends s σ v γ ∨ Misses ends s σ v γ' ∨ Misses ends s σ v (δ n)) →
      (Misses ends s ν v γ ∨ Misses ends s ν v γ' ∨ Misses ends s ν v (δ n)) := by
    rintro v (h' | h' | h')
    · exact Or.inl ((hmν v γ hγα₀ hα'γ.symm).mpr h')
    · exact Or.inr (Or.inl ((hmν v γ' hγ'α₀ hα'γ'.symm).mpr h'))
    · exact Or.inr (Or.inr ((hmν v (δ n) hαδ.symm hα'δn.symm).mpr h'))
  have hX0 : X 0 = x₃ m₃ := by
    have := hXx 0 (Nat.zero_le _)
    simpa using this
  have hXm₃ : X m₃ = x₃ 0 := by
    have := hXx m₃ le_rfl
    simpa using this
  have hu : Misses ends s μ₂ (X 0) γ ∨ Misses ends s μ₂ (X 0) γ' ∨
      Misses ends s μ₂ (X 0) (δ n) := by
    apply hendμ
    apply hmνσ3
    rw [hX0]
    have hin : x₃ m₃ ∈ pathSet x₃ m₃ := ⟨m₃, le_rfl, rfl⟩
    rcases hE₃'.last with h' | h'
    · exact Or.inr (Or.inr (by
        show Misses ends s (kempeSwap ends c₁ γ (δ n) (pathSet x₃ m₃)) (x₃ m₃) (δ n)
        rw [misses_kempeSwap_iff hK, if_pos hin, Equiv.swap_apply_right]; exact h'))
    · exact Or.inl (by
        show Misses ends s (kempeSwap ends c₁ γ (δ n) (pathSet x₃ m₃)) (x₃ m₃) γ
        rw [misses_kempeSwap_iff hK, if_pos hin, Equiv.swap_apply_left]; exact h')
  have hXMoff : X MX ∉ pathSet x₃ m₃ := by
    rintro ⟨t, ht, ht'⟩
    have := hX.inj (m₃ - t) (by omega) MX le_rfl (by
      rw [hXx (m₃ - t) (by omega), show m₃ - (m₃ - t) = t by omega]; exact ht')
    omega
  have hvend : Misses ends s μ₂ (X MX) γ ∨ Misses ends s μ₂ (X MX) γ' ∨
      Misses ends s μ₂ (X MX) (δ n) := by
    apply hendμ
    apply hmνσ3
    rcases hXM with h' | h'
    · rw [misses_kempeSwap_iff hKγ'] at h'
      by_cases hvL : X MX ∈ Lm
      · rw [if_neg (fun hh : X MX ∈ {u | u ∉ Lm} => hh hvL)] at h'
        have hxe : X MX = (ends e).1 := by
          by_contra hne
          exact helL _ hvL _ hxeL hne γ' h' hγ'e
        exact (hXout MX le_rfl (hxe ▸ hxeT)).elim
      · rw [if_pos (show X MX ∈ {u | u ∉ Lm} from hvL), Equiv.swap_apply_right] at h'
        have h1 : Misses ends s c₁ (X MX) γ := by
          show Misses ends s (kempeSwap ends c α γ {u | u ∉ Lm}) (X MX) γ
          rw [misses_kempeSwap_iff hK₁, if_pos (show X MX ∈ {u | u ∉ Lm} from hvL),
            Equiv.swap_apply_right]
          exact h'
        exact Or.inl ((hmσoff _ hXMoff γ).mpr h1)
    · have h1 : Misses ends s c (X MX) (δ n) :=
        (misses_kempeSwap_of_ne_iff hKγ' _ hαδn.symm hγ'δn.symm).mp h'
      have h2 : Misses ends s c₁ (X MX) (δ n) :=
        (misses_kempeSwap_of_ne_iff hK₁ _ hαδn.symm hγδn.symm).mpr h1
      exact Or.inr (Or.inr ((hmσoff _ hXMoff _).mpr h2))
  have hωδ : Misses ends s μ₂ (X m₃) (δ n) := by
    rw [hXm₃, hmμ₂δ, hmν _ _ hαδ.symm hα'δn.symm, hmσbj, Equiv.swap_apply_right]
    exact hγ₁

  refine lemma46S (c := μ₂) (N := j₁) (j := j₁) (α := α') (β := δ n) (τ := γ') (η := γ) (z := z')
    (π := π) (δ := δ) (α₀ := α₀) (E := y) (Eg := h) (ME := M') (D := D) (Dg := Dg) (MD := a₂)
    (l₂ := a₂) (P := X) (Pq := G) (MP := MX) (mω := m₃) (l₁ := a₁) (m₁ := b₁) (m₂ := b₂)
    (p₁ := p₁) (q₁ := q₁) (M₁ := M₁) (lw := lw) hloop hdeg hno he hNB
    (fun i hi => hEUall i (by omega)) le_rfl hj₁ hμ₂ hadmμ
    (by rw [hstμ j₁ hj₁]; exact hYμ.of_subset hsub (layer_Wset_subset_stage j₁ r₁ hr₁)) hα'μ
    (by rw [hstμ j₁ hj₁]; exact fun x hx h' =>
      hnoδT x (hsub hx) ((hmT x (hsub hx) _).mpr h'))
    (fun h1 => by rw [hstμ _ (by omega)]; exact hmin₁j h1)
    (by rw [hLμ j₁ hj₁]; exact hr₁) (fun m hm => by rw [hLμ j₁ hj₁]; exact hmin₁r m hm)
    (by rw [hLμ j₁ hj₁]; exact hz'S) ((hmT _ (hS₁T hz'S) π).mp hz'π) hπα' hπδ hπγ' hπγ hα'γ' hα'γ
    hγ'δn.symm hγδn.symm hγ'γ
    (by
      rw [hLμ j₁ hj₁]
      intro x hx hm
      have hxL := hT₀L (hS₁T hx)
      rw [hmμ₂, if_neg (hLC x hxL)] at hm
      exact hγν x hxL hm)
    (hDμ.mono ha₂) (by rw [hLμ j₁ hj₁, hD0]; exact hB) (by rw [hD0]; exact hv) le_rfl
    (by rw [hstμ j₁ hj₁]; exact fun l h1 h2 h' => hDout l h1 (by omega) (hsub h'))
    hX.isWalk hX.inj (by rw [hstμ j₁ hj₁]; exact fun t ht h' => hXout t ht (hsub h')) hPcolμ
    hE₃.one_le hmX hωδ hu hvend ha₁ hb12 hb₁ hb₂ hb₁eq.symm hb₂eq.symm
    (fun l hl t ht h' => ha₁min l hl ⟨by omega, ⟨t, ht, h'.symm⟩⟩)
    (fun l hl t ht h' => ha₂min l hl ⟨by omega, ⟨t, ht, h'.symm⟩⟩)
    hP₁μ hM₁ hend₁μ
    (by rw [hLμ j₁ hj₁, hp₁0]; exact hendsS (by simp [endsSet]))
    (by rw [hp₁0]; exact (hmT _ hxeT γ').mp hγ'e) hlwM (hpw.1.trans hXm₃.symm)
    (by
      rw [hstμ j₁ hj₁]
      intro l h1 h2 h'
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · rw [← heq, hpw.1] at h'
        exact hx₃0T (hsub h')
      · exact hafter l hlt h2 (hT₀L (hsub h')))
    hηP
end M_GoldbergSeymour_Claim7B

section M_GoldbergSeymour_Claim7
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι}
variable [ElemCloHyp ends s k e]
theorem exists_set_exit (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {T : Finset V} (hel : Elementary ends s c T) {a b : Fin k} {z₀ : V} (hz₀ : z₀ ∈ T)
    (hz₀a : Misses ends s c z₀ a) (hnob : ∀ x ∈ T, ¬ Misses ends s c x b) (hab : a ≠ b) :
    ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), IsExit ends s c a b T x g m := by
  have hnb := hnob z₀ hz₀
  unfold Misses at hnb
  push Not at hnb
  obtain ⟨i₀, hi₀, hinc, hcol⟩ := hnb
  obtain ⟨X, G, MX, hM1, hX, hX0, hG1, hmax⟩ :=
    exists_maxChainPath_from (c := c) (α := a) (β := b) hloop hi₀ hinc (Or.inr hcol)
  have hend : MissAB ends s c a b (X MX) := by
    apply hX.end_missAB_of hc hloop hab hM1 _ hmax
    intro i hi hcolI hJi hne
    rw [hX0] at hJi
    rw [hG1, hcol] at hne
    rcases hcolI with h' | h'
    · exact hz₀a _ hi hJi.incident_left h'
    · exact hne h'
  have hXT : X MX ∉ T := by
    intro hXT
    rcases hend with h' | h'
    · have hne : X MX ≠ z₀ := fun h'' => by
        have := hX.inj MX le_rfl 0 (Nat.zero_le _) (h''.trans hX0.symm)
        omega
      exact hel _ hXT z₀ hz₀ hne a h' hz₀a
    · exact hnob _ hXT h'
  obtain ⟨l, -, -, -, hex⟩ := exists_exit_suffix hX (hX0 ▸ hz₀) hXT hend
  exact ⟨_, _, _, hex⟩
set_option maxHeartbeats 4000000 in
theorem claim7_set [Fintype ι] {α₀ : Fin k} {δ : ℕ → Fin k}
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hEUall : ∀ i ≤ n, ExitUniq ends s e k i)
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ n)
    {z₀ : V} (hz₀ : z₀ ∈ stage ends s c e α₀ δ n) (hz₀α : Misses ends s c z₀ α₀)
    (hαδ : α₀ ≠ δ n) {U : Finset V} (helL : Elementary ends s c U)
    (hT₀L : stage ends s c e α₀ δ n ⊆ U)
    (hnoδT : ∀ x ∈ stage ends s c e α₀ δ n, ¬ Misses ends s c x (δ n)) {α : Fin k}
    (hα₀α : α₀ ≠ α) {x₃ : ℕ → V} {g₃ : ℕ → ι} {m₃ : ℕ}
    (hE₃ : IsExit ends s c α (δ n) U x₃ g₃ m₃) (hx₃0T : x₃ 0 ∉ stage ends s c e α₀ δ n)
    {γ' : Fin k} (hγ'e : Misses ends s c (ends e).1 γ') (hγ'α₀ : γ' ≠ α₀)
    (hav : ∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
      (kempeSwap ends c α γ' {u | u ∉ U}) γ' (δ n)).Reachable (x₃ 0) t)
    {γ : Fin k} (hγ : Misses ends s c (x₃ 0) γ)
    (hclα : ∀ g ∈ s, IsBoundary ends U g → c g ≠ α)
    (hclγ : ∀ g ∈ s, IsBoundary ends U g → c g ≠ γ)
    (hclγ' : ∀ g ∈ s, IsBoundary ends U g → c g ≠ γ')
    {y : ℕ → V} {h : ℕ → ι} {M' : ℕ}
    (hY : IsExit ends s (kempeSwap ends (kempeSwap ends c α γ {u | u ∉ U}) γ (δ n)
      (pathSet x₃ m₃)) α₀ (δ n) (stage ends s c e α₀ δ n) y h M') :
    ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
      IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0 := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hx₃0L : x₃ 0 ∈ U := hE₃.start
  have hxeT : (ends e).1 ∈ T₀ := endsSet_subset_stage n (by simp [endsSet])
  have hxeL : (ends e).1 ∈ U := hT₀L hxeT
  have hfirst₃ : c (g₃ 1) = δ n := hE₃.first_colour_of hclα
  have hb₃ : IsBoundary ends (U) (g₃ 1) := by
    have hJ := hE₃.path.joins 1 le_rfl hE₃.one_le
    simp only [Nat.sub_self] at hJ
    have h1 := hE₃.out 1 le_rfl hE₃.one_le
    unfold IsBoundary
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · right; rw [e1, e2]; exact ⟨h1, hx₃0L⟩
    · left; rw [e1, e2]; exact ⟨hx₃0L, h1⟩
  have hg₃1 : g₃ 1 ∈ s := hE₃.path.mem 1 le_rfl hE₃.one_le
  have hnoδx : ¬ Misses ends s c (x₃ 0) (δ n) := fun hm' => by
    have hJ := hE₃.path.joins 1 le_rfl hE₃.one_le
    simp only [Nat.sub_self] at hJ
    exact hm' _ hg₃1 hJ.incident_right hfirst₃
  have hαδn : α ≠ δ n := fun h' => hclα _ hg₃1 hb₃ (hfirst₃.trans h'.symm)
  have hγδn : γ ≠ δ n := fun h' => hnoδx (h' ▸ hγ)
  have hγ'δn : γ' ≠ δ n := fun h' => hnoδT _ hxeT (h' ▸ hγ'e)
  have hγα₀ : γ ≠ α₀ := fun h' =>
    helL _ hx₃0L z₀ (hT₀L hz₀) (fun h'' => hx₃0T (h'' ▸ hz₀)) γ hγ (h' ▸ hz₀α)

  have hK₁ : KempeClosed ends s c α γ {u | u ∉ U} := kempeClosed_compl_of_colClosed hclα hclγ
  set c₁ := kempeSwap ends c α γ {u | u ∉ U} with hc₁def
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hA₁ : AgreeAt ends s c c₁ (U) := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hS₁ : SameOn ends s c c₁ α₀ (δ n) :=
    sameOn_kempeSwap _ hα₀α hγα₀.symm hαδn.symm hγδn.symm
  have hE₃' : IsExit ends s c₁ γ (δ n) (U) x₃ g₃ m₃ :=
    hE₃.swap_compl hK₁ hclα hαδn hγδn
  have hγ₁ : Misses ends s c₁ (x₃ 0) γ := (hA₁.misses_iff hx₃0L γ).mp hγ
  have hK : KempeClosed ends s c₁ γ (δ n) (pathSet x₃ m₃) :=
    hE₃'.path.kempeClosed hc₁ hE₃'.one_le (Or.inl hγ₁) hE₃'.last
  set σ := kempeSwap ends c₁ γ (δ n) (pathSet x₃ m₃) with hσdef
  have hσ : ProperOn ends s σ := hc₁.kempeSwap hK
  have hx₃T : ∀ v ∈ T₀, v ∉ pathSet x₃ m₃ := by
    rintro v hv ⟨l, hl, rfl⟩
    rcases Nat.eq_zero_or_pos l with rfl | hpos
    · exact hx₃0T hv
    · exact hE₃.out l hpos hl (hT₀L hv)
  have hAσ : AgreeAt ends s c₁ σ T₀ := agreeAt_kempeSwap_of_disjoint hK hx₃T
  have hA₁T : AgreeAt ends s c c₁ T₀ := hA₁.mono hT₀L
  have hEU : ∀ i < n, ExitUniq ends s e k i := fun i hi => hEUall i hi.le
  have hst₁ : stage ends s c₁ e α₀ δ n = T₀ :=
    stage_eq_of_agree_adm hc hloop hadm hEU hA₁T n le_rfl
  have hadm₁ : Adm ends s e c₁ α₀ n := hadm.of_agreeAt hA₁T
  have hAσ' : AgreeAt ends s c₁ σ (stage ends s c₁ e α₀ δ n) := by rw [hst₁]; exact hAσ
  have hstσ : stage ends s σ e α₀ δ n = stage ends s c₁ e α₀ δ n :=
    stage_eq_of_agree_adm hc₁ hloop hadm₁ hEU hAσ' n le_rfl
  have hadmσ : Adm ends s e σ α₀ n := hadm₁.of_agreeAt hAσ'

  have helT : Elementary ends s c₁ T₀ := by
    rw [← hst₁]; exact elementary_stage hloop hdeg hno he hNB hc₁ hadm₁ le_rfl
  have hz₀α₁ : Misses ends s c₁ z₀ α₀ := (hA₁T.misses_iff hz₀ α₀).mp hz₀α
  have hnoδ₁ : ∀ x ∈ T₀, ¬ Misses ends s c₁ x (δ n) := fun x hx h' =>
    hnoδT x hx ((hA₁T.misses_iff hx _).mpr h')
  obtain ⟨E, Eg, ME, hE⟩ := exists_set_exit hc₁ hloop helT hz₀ hz₀α₁ hnoδ₁ hαδ
  by_cases hv : E 0 = y 0
  · exact ⟨E, Eg, ME, hE.of_sameOn hS₁.symm, hv⟩
  exfalso

  have hdiff : ∀ i ∈ s, σ i ≠ c₁ i →
      (ends i).1 ∈ pathSet x₃ m₃ ∧ (ends i).2 ∈ pathSet x₃ m₃ := by
    intro i hi hne
    obtain ⟨hcol, -, h1⟩ := kempeSwap_ne_cases hne
    exact ⟨h1, (hK i hi hcol).mp h1⟩
  obtain ⟨⟨l₁, m₁', hl₁, hm₁', hEx₃⟩, ⟨D, Dg, l₂, m₂', hD, hD0, hDout, hm₂', hDx₃⟩⟩ :=
    a3_meets_core hc₁ hloop hσ (hEUall n le_rfl) hadm₁ hadmσ hstσ hAσ'
      ⟨z₀, by rw [hst₁]; exact hz₀, hz₀α₁⟩ (by rw [hst₁]; exact hnoδ₁) (P := x₃) (MP := m₃)
      (by rw [hst₁]; exact fun l hl h' => hx₃T _ h' ⟨l, hl, rfl⟩) hdiff (by rw [hst₁]; exact hE)
      (by rw [hst₁]; exact hY) hv
  rw [hst₁] at hDout

  have hKγ' : KempeClosed ends s c α γ' {u | u ∉ U} :=
    kempeClosed_compl_of_colClosed hclα hclγ'
  set κ := kempeSwap ends c α γ' {u | u ∉ U} with hκdef
  have hκ : ProperOn ends s κ := hc.kempeSwap hKγ'
  have hAκ : AgreeAt ends s c κ (U) := agreeAt_kempeSwap_of_disjoint hKγ' (fun v hv h => h hv)
  have hSκ : SameOn ends s c κ α₀ (δ n) :=
    sameOn_kempeSwap _ hα₀α hγ'α₀.symm hαδn.symm hγ'δn.symm
  have hE₃κ : IsExit ends s κ γ' (δ n) (U) x₃ g₃ m₃ :=
    hE₃.swap_compl hKγ' hclα hαδn hγ'δn
  have hx₃e : x₃ 0 ≠ (ends e).1 := fun h' => hx₃0T (h' ▸ hxeT)
  have h0not : ¬ MissAB ends s κ γ' (δ n) (x₃ 0) := by
    rintro (h' | h')
    · exact helL _ hx₃0L _ hxeL hx₃e γ' ((hAκ.misses_iff hx₃0L γ').mpr h') hγ'e
    · exact hnoδx ((hAκ.misses_iff hx₃0L _).mpr h')
  obtain ⟨X, G, MX, hX, hmX, hXx, hX0, hXM⟩ :=
    chain_through hκ hloop hγ'δn hE₃κ.path hE₃κ.one_le hE₃κ.last h0not
  have hXout : ∀ l ≤ MX, X l ∉ T₀ := by
    intro l hl hXT
    have h1 := hX.reachable l hl
    have h2 := hE₃κ.path.reachable m₃ le_rfl
    have h3 : X 0 = x₃ m₃ := by
      have := hXx 0 (Nat.zero_le _)
      simpa using this
    rw [h3] at h1
    exact hav _ hXT (h2.trans h1)
  have hx₃X : ∀ t ≤ m₃, x₃ t ∈ pathSet X MX := fun t ht =>
    ⟨m₃ - t, by omega, by rw [hXx (m₃ - t) (by omega)]; congr 1; omega⟩

  obtain ⟨j₂, hj₂, r₂, hr₂, hmin₂j, hmin₂r⟩ := exists_pos (hE.start : E 0 ∈ T₀)
  obtain ⟨j₁, hj₁, r₁, hr₁, hmin₁j, hmin₁r⟩ := exists_pos (hY.start : y 0 ∈ T₀)
  have horder : y 0 ∈ layer ends s c (Wset ends s c e α₀ δ j₂) r₂ ∨
      E 0 ∈ layer ends s c (Wset ends s c e α₀ δ j₁) r₁ := by
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · left
      exact subset_layer _ r₂ (stage_pred_subset_Wset (by omega)
        (stage_mono (by omega) (layer_Wset_subset_stage j₁ r₁ hr₁)))
    · subst heq
      rcases le_total r₁ r₂ with h' | h'
      · exact Or.inl (layer_mono _ h' hr₁)
      · exact Or.inr (layer_mono _ h' hr₂)
    · right
      exact subset_layer _ r₁ (stage_pred_subset_Wset (by omega)
        (stage_mono (by omega) (layer_Wset_subset_stage j₂ r₂ hr₂)))

  have hmeetE : ∃ l, l ≤ ME ∧ E l ∈ pathSet X MX := ⟨l₁, hl₁, hEx₃ ▸ hx₃X m₁' hm₁'⟩
  have hmeetD : ∃ l, l ≤ l₂ ∧ D l ∈ pathSet X MX := ⟨l₂, le_rfl, hDx₃ ▸ hx₃X m₂' hm₂'⟩
  rcases horder with hA | hB
  ·
    obtain ⟨a₁, ⟨ha₁, ha₁P⟩, ha₁min⟩ : ∃ l, (l ≤ ME ∧ E l ∈ pathSet X MX) ∧
        ∀ l' < l, ¬ (l' ≤ ME ∧ E l' ∈ pathSet X MX) :=
      ⟨Nat.find hmeetE, Nat.find_spec hmeetE, fun l' h => Nat.find_min hmeetE h⟩
    obtain ⟨b₁, hb₁, hb₁eq⟩ := mem_pathSet.mp ha₁P
    obtain ⟨a₂, ⟨ha₂, ha₂P⟩, ha₂min⟩ : ∃ l, (l ≤ l₂ ∧ D l ∈ pathSet X MX) ∧
        ∀ l' < l, ¬ (l' ≤ l₂ ∧ D l' ∈ pathSet X MX) :=
      ⟨Nat.find hmeetD, Nat.find_spec hmeetD, fun l' h => Nat.find_min hmeetD h⟩
    obtain ⟨b₂, hb₂, hb₂eq⟩ := mem_pathSet.mp ha₂P
    have hAκT : AgreeAt ends s c κ T₀ := hAκ.mono hT₀L
    have hstκ : ∀ i ≤ n, stage ends s κ e α₀ δ i = stage ends s c e α₀ δ i :=
      stage_eq_of_agree_adm hc hloop hadm hEU hAκT
    have hLκ : ∀ j ≤ n, ∀ r, layer ends s κ (Wset ends s κ e α₀ δ j) r =
        layer ends s c (Wset ends s c e α₀ δ j) r :=
      fun j hj r => layer_eq_of_agreeT hc hloop hκ hadm hEU hAκT hj r
    have hsub : stage ends s c e α₀ δ j₂ ⊆ T₀ := stage_mono hj₂
    have hadmκ : Adm ends s e κ α₀ j₂ := by
      rcases hadm.of_agreeAt hAκT with h0 | h'
      · exact Or.inl (by omega)
      · exact Or.inr h'
    have hE2 : E 0 ∈ stage ends s c e α₀ δ j₂ := layer_Wset_subset_stage j₂ r₂ hr₂
    have hα₀2 : ∃ z' ∈ stage ends s c e α₀ δ j₂, Misses ends s c z' α₀ := by
      rcases hadm with h0 | ⟨hME, -⟩
      · have : j₂ = n := by omega
        exact ⟨z₀, this ▸ hz₀, hz₀α⟩
      · exact hME.exists_mem j₂
    obtain ⟨z', hz', hz'α⟩ := hα₀2
    refine a3_tail (c := κ) (N := j₂) (γ := α₀) (δ' := δ n) (α := γ') (β := δ n) (δ := δ)
      (α₀ := α₀) hloop hdeg hno he hNB hj₂ (fun i hi => hEUall i (by omega)) hκ hadmκ
      ⟨z', by rw [hstκ j₂ hj₂]; exact hz', (hAκ.misses_iff (hT₀L (hsub hz')) α₀).mp hz'α⟩
      (by rw [hstκ j₂ hj₂]; exact fun w hw h' =>
        hnoδT w (hsub hw) ((hAκ.misses_iff (hT₀L (hsub hw)) _).mpr h'))
      ⟨(ends e).1, endsSet_subset_stage j₂ (by simp [endsSet]),
        (hAκ.misses_iff hxeL γ').mp hγ'e⟩ hγ'α₀ hX hX0 hXM
      (by rw [hstκ j₂ hj₂]; exact fun l hl h' => hXout l hl (hsub h')) (Or.inr rfl)
      (E := E) (Eg := Eg) (ME := ME)
      (by rw [hstκ j₂ hj₂]; exact ((hE.of_sameOn hS₁.symm).of_sameOn hSκ).of_subset hsub hE2)
      (y := y 0) hv le_rfl (fun h1 => by rw [hstκ _ (by omega)]; exact hmin₂j h1)
      (by rw [hLκ j₂ hj₂]; exact hr₂) (fun r' hr' => by rw [hLκ j₂ hj₂]; exact hmin₂r r' hr')
      (by rw [hLκ j₂ hj₂]; exact hA) ha₁ hb₁ hb₁eq.symm
      (fun l hl h' => ha₁min l hl ⟨by omega, h'⟩)
      (D := D) (Dg := Dg) (l₂ := a₂) (m₂ := b₂)
      (((hD.mono ha₂).of_sameOn hS₁.symm).of_sameOn hSκ) hD0
      (by rw [hstκ j₂ hj₂]; exact fun l h1 h2 h' => hDout l h1 (by omega) (hsub h'))
      hb₂ hb₂eq.symm (fun l hl h' => ha₂min l hl ⟨by omega, h'⟩)
  ·
    exact claim7_subB hloop hdeg hno he hNB hEUall hc hadm hz₀ hz₀α hαδ helL hT₀L hnoδT hα₀α hE₃
      hx₃0T hγ'e hγ'α₀ hγ hclα hclγ hclγ' hX hmX hXx hXM hXout hE hY hv hj₁ hr₁ hmin₁j hmin₁r hB
end M_GoldbergSeymour_Claim7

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

lemma ex_iff {V ι : Type} [DecidableEq V] (u w : ι → V) (s : Finset ι) {k : ℕ} (e : ι)
    (c : ι → Fin k) (a b : Fin k) (X : Finset V) (p : ℕ → V) (m : ℕ) :
    (∃ g : ℕ → ι, IsExit (mkEnds u w) s c a b X p g m) ↔
      ((InjOn p (Iic m) ∧ ∀ l < m, ∃ i ∈ s, (u i = p l ∧ w i = p (l + 1) ∨ u i = p (l + 1) ∧ w i = p l) ∧ (c i = a ∨ c i = b)) ∧
       0 < m ∧ p 0 ∈ (X : Set V) ∧ (∀ l ∈ Ioc 0 m, p l ∉ (X : Set V)) ∧
       ((∀ i ∈ s, u i = p m ∨ w i = p m → c i ≠ a) ∨ (∀ i ∈ s, u i = p m ∨ w i = p m → c i ≠ b))) := by
  constructor
  · rintro ⟨g, hE⟩
    exact ⟨(cp_iff u w s e c a b p m).mp ⟨g, hE.path⟩, hE.one_le, hE.start,
      fun l ⟨h1, h2⟩ => hE.out l h1 h2, hE.last⟩
  · rintro ⟨hcp, hm, h0, hout, hlast⟩
    obtain ⟨g, hP⟩ := (cp_iff u w s e c a b p m).mpr hcp
    exact ⟨g, hm, hP, h0, fun l h1 h2 => hout l ⟨h1, h2⟩, hlast⟩

lemma sw_eq {V ι : Type} (u w : ι → V) {k : ℕ} (c : ι → Fin k) (a b : Fin k) (S : Set V) :
    kempeSwap (mkEnds u w) c a b S = fun i => if u i ∈ S then swap a b (c i) else c i := by
  funext i; unfold kempeSwap mkEnds
  by_cases hu : u i ∈ S
  · by_cases hc : c i = a ∨ c i = b
    · simp [hu, hc]
    · push Not at hc; simp [hu, hc, Equiv.swap_apply_of_ne_of_ne hc.1 hc.2]
  · simp [hu]

lemma pathSet_eq {V : Type} (p : ℕ → V) (m : ℕ) : pathSet p m = p '' Iic m := by
  ext x; simp [pathSet, Iic]

lemma reachable_iff {V ι : Type} [DecidableEq V] (u w : ι → V) (s : Finset ι) {k : ℕ} (e : ι)
    (c : ι → Fin k) (a b : Fin k) (v t : V) :
    (kempeGraph (mkEnds u w) s c a b).Reachable v t ↔
      ∃ q r, (InjOn q (Iic r) ∧ ∀ l < r, ∃ i ∈ s, (u i = q l ∧ w i = q (l + 1) ∨ u i = q (l + 1) ∧ w i = q l) ∧ (c i = a ∨ c i = b)) ∧
        q 0 = v ∧ q r = t := by
  constructor
  · rintro ⟨W⟩
    let P := W.toPath; have hnodup := P.2.support_nodup
    let r := P.1.length; let q : ℕ → V := fun l => P.1.getVert l
    refine ⟨q, r, ⟨fun l1 hl1 l2 hl2 heq => ?_, fun l hl => ?_⟩, P.1.getVert_zero, P.1.getVert_length⟩
    · have hl1' : l1 ≤ r := hl1; have hl2' : l2 ≤ r := hl2
      have h1 : P.1.support[l1]'(by rw [P.1.length_support]; omega) = q l1 := (P.1.getVert_eq_support_getElem hl1').symm
      have h2 : P.1.support[l2]'(by rw [P.1.length_support]; omega) = q l2 := (P.1.getVert_eq_support_getElem hl2').symm
      exact (List.Nodup.getElem_inj_iff hnodup).mp (h1.trans (heq.trans h2.symm))
    · obtain ⟨-, i, hi, hcol, hJ⟩ := P.1.adj_getVert_succ hl
      exact ⟨i, hi, hJ, hcol⟩
  · rintro ⟨q, r, hcp, rfl, rfl⟩
    obtain ⟨g, hP⟩ := (cp_iff u w s e c a b q r).mpr hcp
    exact hP.reachable r le_rfl

private theorem sol_main : OMA.R_opg_seymours_r_graph_conjecture_R4_H2_R1_H1_R1_H1_R1.H2 := by
  intro V ι _ _ u w s k e
  dsimp only
  intro hloop hdeg hno he hnb0 n c a δ U α hNB hc hadm hz hnoδ hα hTU helU p m γ' γ hEp hp0 hγ'e hγ'a hav hγ hcl y r' hEy
  have hdeg' := deg_of_lt u w hdeg
  have hno' := noExt_of_not u w s k e he hno
  have h0 : ∀ c' : ι → Fin k, ProperOn (mkEnds u w) s c' →
      Elementary (mkEnds u w) s c' (clo (mkEnds u w) s c' (endsSet (mkEnds u w) e)) := by
    intro c' hc''
    have := hnb0 c' a δ ((proper_iff u w s c').mp hc'') (Or.inl rfl) 0 le_rfl
    rw [← stage_set_eq u w s e c' a δ 0, stage_zero] at this
    exact (elem_iff u w s c' _).mpr this
  letI : ElemCloHyp (mkEnds u w) s k e := ⟨h0⟩
  have hNB' : NoBad (mkEnds u w) s e k n := by
    rw [noBad_iff u w s e n h0]
    intro c' a' δ' hc'' hadm' i hi
    rw [elem_iff, stage_set_eq u w s e c' a' δ' i]
    exact hNB c' a' δ' ((proper_iff u w s c').mp hc'') ((adm_iff u w s e c' a' n).mp hadm') i hi
  have hEUall : ∀ i ≤ n, ExitUniq (mkEnds u w) s e k i :=
    fun i hi => exitUniq_of_noBad hloop hdeg' hno' he i (hNB'.mono hi)
  have hc' := (proper_iff u w s c).mpr hc
  have hadm' := (adm_iff u w s e c a n).mpr hadm
  have hT_eq := stage_set_eq u w s e c a δ n
  obtain ⟨z₀, hz₀, hz₀a⟩ := hz
  have hz₀' : z₀ ∈ stage (mkEnds u w) s c e a δ n := by rw [← hT_eq, Finset.mem_coe] at hz₀; exact hz₀
  have hnoδ' : ∀ x ∈ stage (mkEnds u w) s c e a δ n, ¬ Misses (mkEnds u w) s c x (δ n) :=
    fun x hx => hnoδ x (by rw [← hT_eq]; exact Finset.mem_coe.mpr hx)
  have haδ : a ≠ δ n := fun heq => hnoδ' z₀ hz₀' (heq ▸ hz₀a)
  have helU' : Elementary (mkEnds u w) s c U.toFinset := by
    rw [elem_iff]; simpa using helU
  have hU_sub : stage (mkEnds u w) s c e a δ n ⊆ U.toFinset :=
    fun x hx => Set.mem_toFinset.mpr (hTU (by rw [← hT_eq]; exact Finset.mem_coe.mpr hx))
  obtain ⟨gp, hE₃⟩ : ∃ g, IsExit (mkEnds u w) s c α (δ n) U.toFinset p g m := by
    rw [ex_iff u w s e]; simpa using hEp
  have hp0' : p 0 ∉ stage (mkEnds u w) s c e a δ n := fun h => hp0 (by rw [← hT_eq]; exact Finset.mem_coe.mpr h)
  have hUc : ({v | v ∉ U.toFinset} : Set V) = Uᶜ := by ext v; simp
  have hav' : ∀ t ∈ stage (mkEnds u w) s c e a δ n, ¬ (kempeGraph (mkEnds u w) s
      (kempeSwap (mkEnds u w) c α γ' {v | v ∉ U.toFinset}) γ' (δ n)).Reachable (p 0) t := by
    intro t ht hr
    rw [reachable_iff u w s e, sw_eq, hUc] at hr
    obtain ⟨q, r, hcp, hq0, hqr⟩ := hr
    exact hav q r hcp hq0 (hqr ▸ (by rw [← hT_eq]; exact Finset.mem_coe.mpr ht))
  have hcl' : ∀ col, (∀ i ∈ s, (u i ∈ U ↔ w i ∉ U) → c i ≠ col) →
      ∀ g ∈ s, IsBoundary (mkEnds u w) U.toFinset g → c g ≠ col := by
    intro col hcol g hg hb; rw [boundary_iff] at hb; exact hcol g hg (by simpa using hb)
  obtain ⟨hyg, hY⟩ : ∃ h, IsExit (mkEnds u w) s
      (kempeSwap (mkEnds u w) (kempeSwap (mkEnds u w) c α γ {v | v ∉ U.toFinset}) γ (δ n) (pathSet p m))
      a (δ n) (stage (mkEnds u w) s c e a δ n) y h r' := by
    rw [ex_iff u w s e, sw_eq, sw_eq, hUc, pathSet_eq, hT_eq]; exact hEy
  obtain ⟨y₁, h₁, M₁, hE₁, heq0⟩ := claim7_set hloop hdeg' hno' he hNB' hEUall hc' hadm' hz₀' hz₀a haδ
    helU' hU_sub hnoδ' hα.symm hE₃ hp0' hγ'e hγ'a hav' hγ
    (hcl' α fun i hi hb => (hcl i hi hb).1)
    (hcl' γ fun i hi hb => (hcl i hi hb).2.1)
    (hcl' γ' fun i hi hb => (hcl i hi hb).2.2) hY
  refine ⟨y₁, M₁, ?_, heq0⟩
  have hEx := (ex_iff u w s e c a (δ n) (stage (mkEnds u w) s c e a δ n) y₁ M₁).mp ⟨h₁, hE₁⟩
  rwa [hT_eq] at hEx

end Bridge
end GSLeaf4

theorem OMA.solution : OMA.R_opg_seymours_r_graph_conjecture_R4_H2_R1_H1_R1_H1_R1.H2 := GSLeaf4.sol_main
