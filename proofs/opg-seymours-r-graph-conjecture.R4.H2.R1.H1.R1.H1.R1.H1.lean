import OMAReductions.R_opg_seymours_r_graph_conjecture_R4_H2_R1_H1_R1_H1_R1
import Mathlib

-- Proof of opg-seymours-r-graph-conjecture.R4.H2.R1.H1.R1.H1.R1.H1
-- Adapted from jtraverso/goldberg-seymour (commit 004254441df5) and
-- jtraverso/shannon-edge-colouring (commit d590cfeb50d8)
-- Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
-- Released under Apache 2.0 license (Apache-2.0).
-- Authors: Juan Pablo Traverso Gianini (original proof); @laurilehtinen (OMA adaptation)

namespace GSLeaf3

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
theorem prefix_total {x y : V} {jx rx jy ry : ℕ}
    (hx : x ∈ layer ends s c (Wset ends s c e α₀ δ jx) rx)
    (hy : y ∈ layer ends s c (Wset ends s c e α₀ δ jy) ry) :
    y ∈ layer ends s c (Wset ends s c e α₀ δ jx) rx ∨
      x ∈ layer ends s c (Wset ends s c e α₀ δ jy) ry := by
  have key : ∀ {a b : V} {ja ra jb rb : ℕ}, a ∈ layer ends s c (Wset ends s c e α₀ δ ja) ra →
      ja < jb → a ∈ layer ends s c (Wset ends s c e α₀ δ jb) rb := by
    intro a b ja ra jb rb ha hlt
    have h1 : a ∈ stage ends s c e α₀ δ (jb - 1) :=
      stage_mono (by omega) (layer_Wset_subset_stage ja ra ha)
    exact subset_layer _ rb (stage_pred_subset_Wset (by omega) h1)
  rcases Nat.lt_trichotomy jy jx with hlt | rfl | hlt
  · exact Or.inl (key (b := x) hy hlt)
  · rcases le_total ry rx with h | h
    · exact Or.inl (layer_mono _ h hy)
    · exact Or.inr (layer_mono _ h hx)
  · exact Or.inr (key (b := y) hx hlt)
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

section M_GoldbergSeymour_StageA3Meet
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable [ElemCloHyp ends s k e]
set_option maxHeartbeats 1000000 in
theorem a3_meets (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {N : ℕ} (hEUN : ExitUniq ends s e k N)
    (hadm : Adm ends s e c α₀ N) (hadm' : Adm ends s e c' α₀ N)
    (hTT : stage ends s c' e α₀ δ N = stage ends s c e α₀ δ N)
    (hAg : AgreeAt ends s c c' (stage ends s c e α₀ δ N)) {γ δ' α β : Fin k}
    (hγ : ∃ z ∈ stage ends s c e α₀ δ N, Misses ends s c z γ)
    (hnoδ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w δ')
    (hαT : ∃ w ∈ stage ends s c e α₀ δ N, Misses ends s c w α) (hαγ : α ≠ γ)
    {P : ℕ → V} {MP : ℕ} (hPout : ∀ l ≤ MP, P l ∉ stage ends s c e α₀ δ N)
    (hdiff : ∀ i ∈ s, c' i ≠ c i → (ends i).1 ∈ pathSet P MP ∧ (ends i).2 ∈ pathSet P MP ∧
      (c i = α ∨ c i = β))
    {E E' : ℕ → V} {Eg Eg' : ℕ → ι} {ME ME' : ℕ}
    (hE : IsExit ends s c γ δ' (stage ends s c e α₀ δ N) E Eg ME)
    (hE' : IsExit ends s c' γ δ' (stage ends s c e α₀ δ N) E' Eg' ME') (hxy : E 0 ≠ E' 0) :
    (∃ l₁ m₁, l₁ ≤ ME ∧ m₁ ≤ MP ∧ E l₁ = P m₁ ∧ ∀ l < l₁, E l ∉ pathSet P MP) ∧
    (∃ (D : ℕ → V) (Dg : ℕ → ι) (l₂ m₂ : ℕ), IsChainPath ends s c γ δ' D Dg l₂ ∧ D 0 = E' 0 ∧
      (∀ l, 1 ≤ l → l ≤ l₂ → D l ∉ stage ends s c e α₀ δ N) ∧ m₂ ≤ MP ∧ D l₂ = P m₂ ∧
      ∀ l < l₂, D l ∉ pathSet P MP) ∧
    (β = γ ∨ β = δ') := by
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
    obtain ⟨h1, h2, -⟩ := hdiff i hi (Ne.symm hne)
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
  obtain ⟨l₁, ⟨hl₁, hl₁P⟩, hl₁min⟩ : ∃ l, (l ≤ ME ∧ E l ∈ pathSet P MP) ∧
      ∀ l' < l, ¬ (l' ≤ ME ∧ E l' ∈ pathSet P MP) :=
    ⟨Nat.find hmeetE, Nat.find_spec hmeetE, fun l' h => Nat.find_min hmeetE h⟩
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
  have hl₂0 : l₂ ≠ 0 := by
    rintro rfl
    exact hTP _ (hD0 ▸ hyT) hl₂P
  have hl₂M : l₂ < MD := by
    rcases Nat.lt_or_ge l₂ MD with h | h
    · exact h
    · obtain rfl : l₂ = MD := by omega
      exact absurd hl₂P (hTP _ hDMT)
  refine ⟨⟨l₁, m₁, hl₁, hm₁, hm₁eq.symm, fun l hl h => hl₁min l hl ⟨by omega, h⟩⟩,
    ⟨D, Dg, l₂, m₂, hD.mono hl₂M.le, hD0, fun l h1 h2 => hDint l (by omega) (by omega), hm₂,
      hm₂eq.symm, fun l hl h => hl₂min l hl ⟨by omega, h⟩⟩, ?_⟩

  by_contra hβ
  push Not at hβ
  obtain ⟨w, hwT, hwα⟩ := hαT
  have hαδ : α ≠ δ' := fun h => hnoδ w hwT (h ▸ hwα)
  apply hunch
  intro l h1 h2
  by_contra hne
  obtain ⟨-, -, hab⟩ := hdiff _ (hD.mem l h1 h2) (Ne.symm hne)
  rcases hD.col l h1 h2 with h | h <;> rcases hab with h' | h'
  · exact hαγ (h'.symm.trans h)
  · exact hβ.1 (h'.symm.trans h)
  · exact hαδ (h'.symm.trans h)
  · exact hβ.2 (h'.symm.trans h)
end M_GoldbergSeymour_StageA3Meet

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
set_option maxHeartbeats 4000000 in
theorem a3_core [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hNn : N ≤ n) (hEUall : ∀ i ≤ N, ExitUniq ends s e k i)
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ N)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') (hadm' : Adm ends s e c' α₀ N)
    (hTT : stage ends s c' e α₀ δ N = stage ends s c e α₀ δ N)
    (hAg : AgreeAt ends s c c' (stage ends s c e α₀ δ N)) {γ δ' α β : Fin k}
    (hγ : ∃ z ∈ stage ends s c e α₀ δ N, Misses ends s c z γ)
    (hnoδ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w δ')
    (hαT : ∃ w ∈ stage ends s c e α₀ δ N, Misses ends s c w α) (hαγ : α ≠ γ)
    {P : ℕ → V} {Q : ℕ → ι} {MP : ℕ} (hP : IsChainPath ends s c α β P Q MP)
    (hP0 : MissAB ends s c α β (P 0)) (hPM : MissAB ends s c α β (P MP))
    (hPout : ∀ l ≤ MP, P l ∉ stage ends s c e α₀ δ N)
    (hdiff : ∀ i ∈ s, c' i ≠ c i → (ends i).1 ∈ pathSet P MP ∧ (ends i).2 ∈ pathSet P MP ∧
      (c i = α ∨ c i = β))
    {E E' : ℕ → V} {Eg Eg' : ℕ → ι} {ME ME' : ℕ}
    (hE : IsExit ends s c γ δ' (stage ends s c e α₀ δ N) E Eg ME)
    (hE' : IsExit ends s c' γ δ' (stage ends s c e α₀ δ N) E' Eg' ME') (hxy : E 0 ≠ E' 0)
    {jx rx : ℕ} (hjx : jx ≤ N) (hxj1 : 1 ≤ jx → E 0 ∉ stage ends s c e α₀ δ (jx - 1))
    (hxr : E 0 ∈ layer ends s c (Wset ends s c e α₀ δ jx) rx)
    (hxmin : ∀ m < rx, E 0 ∉ layer ends s c (Wset ends s c e α₀ δ jx) m)
    (hy : E' 0 ∈ layer ends s c (Wset ends s c e α₀ δ jx) rx) : False := by
  obtain ⟨⟨l₁, m₁, hl₁, hm₁, hEP, hEfirst⟩, ⟨D, Dg, l₂, m₂, hD, hD0, hDout, hm₂, hDP, hDfirst⟩,
    hβ⟩ := a3_meets hc hloop hc' (hEUall N le_rfl) hadm hadm' hTT hAg hγ hnoδ hαT hαγ hPout hdiff
      hE hE' hxy
  exact a3_tail hloop hdeg hno he hNB hNn hEUall hc hadm hγ hnoδ hαT hαγ hP hP0 hPM hPout hβ hE hxy
    hjx hxj1 hxr hxmin hy hl₁ hm₁ hEP hEfirst hD hD0 hDout hm₂ hDP hDfirst
end M_GoldbergSeymour_StageA3Core

section M_GoldbergSeymour_StageA3Final
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable [ElemCloHyp ends s k e]
set_option maxHeartbeats 2000000 in
theorem a3_stage [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n N : ℕ}
    (hNB : NoBad ends s e k n) (hNn : N ≤ n) (hc : ProperOn ends s c)
    (hadm : Adm ends s e c α₀ N) {γ δ' α β : Fin k}
    (hγ : ∃ z ∈ stage ends s c e α₀ δ N, Misses ends s c z γ)
    (hnoδ : ∀ w ∈ stage ends s c e α₀ δ N, ¬ Misses ends s c w δ')
    (hαT : ∃ w ∈ stage ends s c e α₀ δ N, Misses ends s c w α) (hαγ : α ≠ γ)
    {P : ℕ → V} {Q : ℕ → ι} {MP : ℕ} (hP : IsChainPath ends s c α β P Q MP) (hM1 : 1 ≤ MP)
    (hP0 : MissAB ends s c α β (P 0)) (hPM : MissAB ends s c α β (P MP))
    (hPout : ∀ l ≤ MP, P l ∉ stage ends s c e α₀ δ N)
    {E E' : ℕ → V} {Eg Eg' : ℕ → ι} {ME ME' : ℕ}
    (hE : IsExit ends s c γ δ' (stage ends s c e α₀ δ N) E Eg ME)
    (hE' : IsExit ends s (kempeSwap ends c α β (pathSet P MP)) γ δ' (stage ends s c e α₀ δ N)
      E' Eg' ME') : E 0 = E' 0 := by
  set T := stage ends s c e α₀ δ N with hTdef
  have hEUall : ∀ i ≤ N, ExitUniq ends s e k i := fun i hi =>
    exitUniq_of_noBad hloop hdeg hno he i (hNB.mono (hi.trans hNn))
  have hEU : ∀ i < N, ExitUniq ends s e k i := fun i hi => hEUall i hi.le
  have hK : KempeClosed ends s c α β (pathSet P MP) := hP.kempeClosed hc hM1 hP0 hPM
  set c' := kempeSwap ends c α β (pathSet P MP) with hc'def
  have hc' : ProperOn ends s c' := hc.kempeSwap hK
  have hTP : ∀ v ∈ T, v ∉ pathSet P MP := by
    rintro v hv ⟨l, hl, rfl⟩
    exact hPout l hl hv
  have hAg : AgreeAt ends s c c' T := agreeAt_kempeSwap_of_disjoint hK hTP
  have hadm' : Adm ends s e c' α₀ N := hadm.of_agreeAt hAg
  have hst : ∀ i ≤ N, stage ends s c' e α₀ δ i = stage ends s c e α₀ δ i :=
    stage_eq_of_agree_adm hc hloop hadm hEU hAg
  have hTT : stage ends s c' e α₀ δ N = T := hst N le_rfl
  have hL : ∀ j ≤ N, ∀ m, layer ends s c' (Wset ends s c' e α₀ δ j) m =
      layer ends s c (Wset ends s c e α₀ δ j) m :=
    fun j hj m => layer_eq_of_agreeT hc hloop hc' hadm hEU hAg hj m

  have hdiff : ∀ i ∈ s, c' i ≠ c i → (ends i).1 ∈ pathSet P MP ∧ (ends i).2 ∈ pathSet P MP ∧
      (c i = α ∨ c i = β) := by
    intro i hi hne
    by_cases hcol : c i = α ∨ c i = β
    · by_cases h1 : (ends i).1 ∈ pathSet P MP
      · exact ⟨h1, (hK i hi hcol).mp h1, hcol⟩
      · exact absurd (kempeSwap_of_first_notMem h1) hne
    · exact absurd (kempeSwap_of_not hcol) hne
  have hdiff' : ∀ i ∈ s, c i ≠ c' i → (ends i).1 ∈ pathSet P MP ∧ (ends i).2 ∈ pathSet P MP ∧
      (c' i = α ∨ c' i = β) := by
    intro i hi hne
    obtain ⟨h1, h2, hcol⟩ := hdiff i hi (Ne.symm hne)
    refine ⟨h1, h2, ?_⟩
    rw [hc'def, kempeSwap_mem_or hcol, if_pos h1]
    rcases hcol with h | h
    · right; rw [h, Equiv.swap_apply_left]
    · left; rw [h, Equiv.swap_apply_right]
  by_contra hxy

  obtain ⟨jx, hjx, rx, hxr, hxj1, hxmin⟩ := exists_pos (hE.start : E 0 ∈ T)
  obtain ⟨jy, hjy, ry, hyr, hyj1, hymin⟩ := exists_pos (hE'.start : E' 0 ∈ T)
  rcases prefix_total hxr hyr with hy | hx
  · exact a3_core hloop hdeg hno he hNB hNn hEUall hc hadm hc' hadm' hTT hAg hγ hnoδ hαT hαγ
      hP hP0 hPM hPout hdiff hE hE' hxy hjx hxj1 hxr hxmin hy
  ·
    have hmiss : ∀ w ∈ T, ∀ d, Misses ends s c w d ↔ Misses ends s c' w d :=
      fun w hw d => hAg.misses_iff hw d
    have hAg' : AgreeAt ends s c' c (stage ends s c' e α₀ δ N) := by rw [hTT]; exact hAg.symm
    obtain ⟨z, hzT, hzγ⟩ := hγ
    obtain ⟨w, hwT, hwα⟩ := hαT
    exact a3_core (c := c') (c' := c) (E := E') (E' := E) hloop hdeg hno he hNB hNn hEUall hc'
      hadm' hc hadm (by rw [hTT]) hAg'
      ⟨z, by rw [hTT]; exact hzT, (hmiss z hzT γ).mp hzγ⟩
      (by rw [hTT]; exact fun v hv h => hnoδ v hv ((hmiss v hv δ').mpr h))
      ⟨w, by rw [hTT]; exact hwT, (hmiss w hwT α).mp hwα⟩ hαγ
      (hP.kempeSwap_same _) (hP0.kempeSwap hK) (hPM.kempeSwap hK)
      (by rw [hTT]; exact hPout) hdiff' (by rw [hTT]; exact hE') (by rw [hTT]; exact hE)
      (Ne.symm hxy) hjy (fun h1 => by rw [hst _ (by omega)]; exact hyj1 h1)
      (by rw [hL jy hjy]; exact hyr) (fun m hm => by rw [hL jy hjy]; exact hymin m hm)
      (by rw [hL jy hjy]; exact hx)
end M_GoldbergSeymour_StageA3Final

section M_GoldbergSeymour_StageLevelsSwap
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable [ElemCloHyp ends s k e]
def SameOn (ends : ι → V × V) (s : Finset ι) (c c' : ι → Fin k) (a b : Fin k) : Prop :=
  ∀ i ∈ s, (c i = a ∨ c i = b ∨ c' i = a ∨ c' i = b) → c i = c' i
variable {c' : ι → Fin k} {a b : Fin k}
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

section M_GoldbergSeymour_ColClosed
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {T : Finset V} {p q : Fin k}
theorem kempeSwap_compl_apply (hK : KempeClosed ends s c p q {v | v ∉ T}) {i : ι} (hi : i ∈ s)
    (h : (ends i).1 ∉ T ∨ (ends i).2 ∉ T) :
    ShannonColouring.kempeSwap ends c p q {v | v ∉ T} i = Equiv.swap p q (c i) := by
  by_cases hcol : c i = p ∨ c i = q
  · have hKi := hK i hi hcol
    have h1 : (ends i).1 ∈ {v | v ∉ T} := by
      rcases h with h | h
      · exact h
      · exact hKi.mpr h
    rw [kempeSwap_mem_or hcol, if_pos h1]
  · rw [kempeSwap_of_not hcol]
    push Not at hcol
    exact (Equiv.swap_apply_of_ne_of_ne hcol.1 hcol.2).symm
theorem Misses.swap_compl (hK : KempeClosed ends s c p q {v | v ∉ T}) {x : V} (hx : x ∉ T)
    {d : Fin k} (h : Misses ends s c x d) :
    Misses ends s (ShannonColouring.kempeSwap ends c p q {v | v ∉ T}) x (Equiv.swap p q d) := by
  have := Misses.kempeSwap_image hK h
  rwa [if_pos (show x ∈ {v | v ∉ T} from hx)] at this
theorem MissAB.swap_compl (hK : KempeClosed ends s c p q {v | v ∉ T}) {x : V} (hx : x ∉ T)
    {a b : Fin k} (h : MissAB ends s c a b x) :
    MissAB ends s (ShannonColouring.kempeSwap ends c p q {v | v ∉ T}) (Equiv.swap p q a)
      (Equiv.swap p q b) x := by
  rcases h with h | h
  · exact Or.inl (Misses.swap_compl hK hx h)
  · exact Or.inr (Misses.swap_compl hK hx h)
theorem IsChainPath.swap_compl (hK : KempeClosed ends s c p q {v | v ∉ T}) {a b : Fin k}
    {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c a b x g m)
    (hout : ∀ l, 1 ≤ l → l ≤ m → (ends (g l)).1 ∉ T ∨ (ends (g l)).2 ∉ T) :
    IsChainPath ends s (ShannonColouring.kempeSwap ends c p q {v | v ∉ T}) (Equiv.swap p q a)
      (Equiv.swap p q b) x g m := by
  refine ⟨hP.inj, hP.mem, fun l h1 h2 => ?_, hP.joins⟩
  rw [kempeSwap_compl_apply hK (hP.mem l h1 h2) (hout l h1 h2)]
  rcases hP.col l h1 h2 with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h])
end M_GoldbergSeymour_ColClosed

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
end M_GoldbergSeymour_Claim7

section M_GoldbergSeymour_LevelA35Core
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {T : Finset V} {p q : Fin k}
variable [ElemCloHyp ends s k e]
set_option maxHeartbeats 2000000 in
theorem a35_core [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hno : NoExt ends s e k) (he : e ∉ s) {n : ℕ}
    (hNB : NoBad ends s e k n) (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ n)
    {z₀ : V} (hz₀ : z₀ ∈ stage ends s c e α₀ δ n) (hz₀α : Misses ends s c z₀ α₀)
    {U : Finset V} (hTU : stage ends s c e α₀ δ n ⊆ U)
    (hnoδT : ∀ x ∈ stage ends s c e α₀ δ n, ¬ Misses ends s c x (δ n)) {α β η : Fin k}
    (hK₁ : KempeClosed ends s c α η {v | v ∉ U}) (hαα₀ : α ≠ α₀) (hαβ : α ≠ β)
    (hαδ : α ≠ δ n) (hηβ : η ≠ β) (hηα₀ : η ≠ α₀) (hηα : η ≠ α) {w : V}
    (hwT : w ∈ stage ends s c e α₀ δ n) (hwη : Misses ends s c w η)
    {P : ℕ → V} {Q : ℕ → ι} {MP : ℕ} (hP : IsChainPath ends s c α β P Q MP) (hM1 : 1 ≤ MP)
    (hP0 : MissAB ends s c α β (P 0)) (hPM : MissAB ends s c α β (P MP))
    (hPout : ∀ l ≤ MP, P l ∉ U)
    {E E' : ℕ → V} {Eg Eg' : ℕ → ι} {ME ME' : ℕ}
    (hE : IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) E Eg ME)
    (hE' : IsExit ends s (kempeSwap ends c α β (pathSet P MP)) α₀ (δ n)
      (stage ends s c e α₀ δ n) E' Eg' ME') : E 0 = E' 0 := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hPT : ∀ l ≤ MP, P l ∉ T₀ := fun l hl h' => hPout l hl (hTU h')
  have hηδ : η ≠ δ n := fun h' => hnoδT w hwT (h' ▸ hwη)
  set c₁ := kempeSwap ends c α η {v | v ∉ U} with hc₁def
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hA₁ : AgreeAt ends s c c₁ U := agreeAt_kempeSwap_of_disjoint hK₁ (fun v hv h => h hv)
  have hA₁T : AgreeAt ends s c c₁ T₀ := hA₁.mono hTU
  have hS₁ : SameOn ends s c c₁ α₀ (δ n) :=
    sameOn_kempeSwap _ hαα₀.symm hηα₀.symm hαδ.symm hηδ.symm
  have hEUall : ∀ i ≤ n, ExitUniq ends s e k i := fun i hi =>
    exitUniq_of_noBad hloop hdeg hno he i (hNB.mono hi)
  have hst₁ : stage ends s c₁ e α₀ δ n = T₀ :=
    stage_eq_of_agree_adm hc hloop hadm (fun i hi => hEUall i hi.le) hA₁T n le_rfl
  have hadm₁ : Adm ends s e c₁ α₀ n := hadm.of_agreeAt hA₁T

  have hP₁ : IsChainPath ends s c₁ η β P Q MP := by
    have := hP.swap_compl hK₁ (hP.out_of_tail (fun l _ h2 => hPout l h2))
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hαβ.symm hηβ.symm] at this
  have hmiss₁ : ∀ x, x ∉ U → MissAB ends s c α β x → MissAB ends s c₁ η β x := by
    intro x hx hm
    have := hm.swap_compl hK₁ hx
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hαβ.symm hηβ.symm] at this

  have hcmp : ∀ i, kempeSwap ends c α β (pathSet P MP) i =
      kempeSwap ends c₁ η β (pathSet P MP) i ∨
      ((kempeSwap ends c α β (pathSet P MP) i = α ∨ kempeSwap ends c α β (pathSet P MP) i = η) ∧
        (kempeSwap ends c₁ η β (pathSet P MP) i = α ∨
          kempeSwap ends c₁ η β (pathSet P MP) i = η)) := by
    intro i
    by_cases h1 : (ends i).1 ∈ pathSet P MP
    · have h1U : (ends i).1 ∈ {v | v ∉ U} := by
        obtain ⟨l, hl, hl'⟩ := h1
        exact hl' ▸ hPout l hl
      by_cases hia : c i = α
      · left
        have hc₁i : c₁ i = η := by
          show kempeSwap ends c α η {v | v ∉ U} i = η
          rw [kempeSwap_mem_or (Or.inl hia), if_pos h1U, hia, Equiv.swap_apply_left]
        rw [kempeSwap_mem_or (Or.inl hia), if_pos h1, hia, Equiv.swap_apply_left,
          kempeSwap_mem_or (Or.inl hc₁i), if_pos h1, hc₁i, Equiv.swap_apply_left]
      by_cases hib : c i = β
      · right
        have hc₁i : c₁ i = β :=
          (kempeSwap_eq_of_ne (by rw [hib]; exact hαβ.symm) (by rw [hib]; exact hηβ.symm)).trans hib
        refine ⟨Or.inl ?_, Or.inr ?_⟩
        · rw [kempeSwap_mem_or (Or.inr hib), if_pos h1, hib, Equiv.swap_apply_right]
        · rw [kempeSwap_mem_or (Or.inr hc₁i), if_pos h1, hc₁i, Equiv.swap_apply_right]
      by_cases hie : c i = η
      · right
        have hc₁i : c₁ i = α := by
          show kempeSwap ends c α η {v | v ∉ U} i = α
          rw [kempeSwap_mem_or (Or.inr hie), if_pos h1U, hie, Equiv.swap_apply_right]
        refine ⟨Or.inr ?_, Or.inl ?_⟩
        · exact (kempeSwap_eq_of_ne hia hib).trans hie
        · exact (kempeSwap_eq_of_ne (by rw [hc₁i]; exact hηα.symm) (by rw [hc₁i]; exact hαβ)).trans
            hc₁i
      · left
        have hc₁i : c₁ i = c i := kempeSwap_eq_of_ne hia hie
        rw [kempeSwap_eq_of_ne hia hib, kempeSwap_eq_of_ne (by rw [hc₁i]; exact hie)
          (by rw [hc₁i]; exact hib), hc₁i]
    · rw [kempeSwap_of_first_notMem h1, kempeSwap_of_first_notMem h1]
      by_cases hch : c₁ i = c i
      · exact Or.inl hch.symm
      · obtain ⟨h1', h2', -⟩ := kempeSwap_ne_cases hch
        exact Or.inr ⟨h1', h2'⟩
  have hS' : SameOn ends s (kempeSwap ends c α β (pathSet P MP))
      (kempeSwap ends c₁ η β (pathSet P MP)) α₀ (δ n) := by
    intro i _ hcol
    rcases hcmp i with h' | ⟨h1, h2⟩
    · exact h'
    · exfalso
      rcases hcol with h' | h' | h' | h'
      · rcases h1 with h'' | h''
        · exact hαα₀ (h''.symm.trans h')
        · exact hηα₀ (h''.symm.trans h')
      · rcases h1 with h'' | h''
        · exact hαδ (h''.symm.trans h')
        · exact hηδ (h''.symm.trans h')
      · rcases h2 with h'' | h''
        · exact hαα₀ (h''.symm.trans h')
        · exact hηα₀ (h''.symm.trans h')
      · rcases h2 with h'' | h''
        · exact hαδ (h''.symm.trans h')
        · exact hηδ (h''.symm.trans h')
  exact a3_stage (c := c₁) (α := η) (β := β) hloop hdeg hno he hNB le_rfl hc₁ hadm₁
    ⟨z₀, by rw [hst₁]; exact hz₀, (hA₁T.misses_iff hz₀ α₀).mp hz₀α⟩
    (by rw [hst₁]; exact fun x hx h' => hnoδT x hx ((hA₁T.misses_iff hx _).mpr h'))
    ⟨w, by rw [hst₁]; exact hwT, (hA₁T.misses_iff hwT η).mp hwη⟩ hηα₀ hP₁ hM1
    (hmiss₁ _ (hPout 0 (Nat.zero_le _)) hP0) (hmiss₁ _ (hPout MP le_rfl) hPM)
    (by rw [hst₁]; exact hPT) (by rw [hst₁]; exact hE.of_sameOn hS₁)
    (by rw [hst₁]; exact hE'.of_sameOn hS')
end M_GoldbergSeymour_LevelA35Core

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

private theorem sol_main : OMA.R_opg_seymours_r_graph_conjecture_R4_H2_R1_H1_R1_H1_R1.H1 := by
  intro V ι _ _ u w s k e
  dsimp only
  intro hloop hdeg hno he hnb0 n c a δ U α hNB hc hadm hz hnoδ hα hTU β p m hcp hm hP0 hPM hPout hdisj y r' hEy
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
  have hc' := (proper_iff u w s c).mpr hc
  have hadm' := (adm_iff u w s e c a n).mpr hadm
  have hT_eq := stage_set_eq u w s e c a δ n
  have hz' : ∃ z ∈ stage (mkEnds u w) s c e a δ n, Misses (mkEnds u w) s c z a := by
    obtain ⟨z, hz1, hz2⟩ := hz; rw [← hT_eq, Finset.mem_coe] at hz1; exact ⟨z, hz1, hz2⟩
  have hnoδ' : ∀ z ∈ stage (mkEnds u w) s c e a δ n, ¬ Misses (mkEnds u w) s c z (δ n) := by
    intro z hz1; exact hnoδ z (by rw [← hT_eq]; exact Finset.mem_coe.mpr hz1)
  have haδ : a ≠ δ n := by
    obtain ⟨z, hz1, hz2⟩ := hz'; intro heq; exact hnoδ' z hz1 (heq ▸ hz2)
  have helT : Elementary (mkEnds u w) s c (stage (mkEnds u w) s c e a δ n) :=
    elementary_stage hloop hdeg' hno' he hNB' hc' hadm' le_rfl
  obtain ⟨z₀, hz₀, hz₀a⟩ := hz'
  obtain ⟨E, Eg, ME, hE⟩ := exists_set_exit hc' hloop helT hz₀ hz₀a hnoδ' haδ
  obtain ⟨Q, hP⟩ := (cp_iff u w s e c α β p m).mpr hcp
  have hU_sub : stage (mkEnds u w) s c e a δ n ⊆ U.toFinset := by
    intro x hx; exact Set.mem_toFinset.mpr (hTU (by rw [← hT_eq]; exact Finset.mem_coe.mpr hx))
  have hPout' : ∀ l ≤ m, p l ∉ U.toFinset := fun l hl h => hPout l hl (Set.mem_toFinset.mp h)
  have hEy' : ∃ h, IsExit (mkEnds u w) s (kempeSwap (mkEnds u w) c α β (pathSet p m)) a (δ n)
      (stage (mkEnds u w) s c e a δ n) y h r' := by
    rw [ex_iff u w s e, sw_eq, pathSet_eq, hT_eq]; exact hEy
  obtain ⟨hyg, hE'⟩ := hEy'
  have heq0 : E 0 = y 0 := by
    rcases hdisj with hαT | ⟨hαβ, hαδ, γ, hγa, hγα, hγβ, ⟨wγ, hwγ, hmγ⟩, hK⟩
    · have hαT' : ∃ z ∈ stage (mkEnds u w) s c e a δ n, Misses (mkEnds u w) s c z α := by
        obtain ⟨z, hz1, hz2⟩ := hαT; rw [← hT_eq, Finset.mem_coe] at hz1; exact ⟨z, hz1, hz2⟩
      exact a3_stage hloop hdeg' hno' he hNB' le_rfl hc' hadm' ⟨z₀, hz₀, hz₀a⟩ hnoδ' hαT' hα
        hP hm hP0 hPM (fun l hl h => hPout' l hl (hU_sub h)) hE hE'
    · have hwγ' : wγ ∈ stage (mkEnds u w) s c e a δ n := by
        rw [← hT_eq, Finset.mem_coe] at hwγ; exact hwγ
      have hK' : KempeClosed (mkEnds u w) s c α γ {v | v ∉ U.toFinset} := by
        intro i hi hcol; simpa [mkEnds] using hK i hi hcol
      exact a35_core hloop hdeg' hno' he hNB' hc' hadm' hz₀ hz₀a hU_sub hnoδ' hK'
        hα hαβ hαδ hγβ hγa hγα hwγ' hmγ hP hm hP0 hPM hPout' hE hE'
  refine ⟨E, ME, ?_, heq0⟩
  have hEx := (ex_iff u w s e c a (δ n) (stage (mkEnds u w) s c e a δ n) E ME).mp ⟨Eg, hE⟩
  rwa [hT_eq] at hEx

end Bridge
end GSLeaf3

theorem OMA.solution : OMA.R_opg_seymours_r_graph_conjecture_R4_H2_R1_H1_R1_H1_R1.H1 := GSLeaf3.sol_main
