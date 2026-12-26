import OMAReductions.R_opg_seymours_r_graph_conjecture_R4_H2_R1_H1_R1
import Mathlib

-- Proof of opg-seymours-r-graph-conjecture.R4.H2.R1.H1.R1.H2
-- Adapted from jtraverso/goldberg-seymour (commit 004254441df5) and
-- jtraverso/shannon-edge-colouring (commit d590cfeb50d8)
-- Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
-- Released under Apache 2.0 license (Apache-2.0).
-- Authors: Juan Pablo Traverso Gianini (original proof); @laurilehtinen (OMA adaptation)

namespace GSLeaf5

namespace ShannonColouring

section M_ShannonColouring_Defs
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
def Incident (ends : ι → V × V) (i : ι) (v : V) : Prop := (ends i).1 = v ∨ (ends i).2 = v
def degree (ends : ι → V × V) (v : V) : ℕ :=
  (Finset.univ.filter fun i => (ends i).1 = v ∨ (ends i).2 = v).card
end M_ShannonColouring_Defs

section M_ShannonColouring_PathEnds
open SimpleGraph
theorem not_three_ends_in_component {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hdeg : ∀ x, H.degree x ≤ 2) {u v w : V} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hv : H.Reachable u v) (hw : H.Reachable u w) (du : H.degree u ≤ 1)
    (dv : H.degree v ≤ 1) (dw : H.degree w ≤ 1) : False := by
  classical
  set C := H.connectedComponentMk u
  set s : Set V := C.supp
  have hcon : (H.induce s).Connected := C.connected_toSimpleGraph
  have hus : u ∈ s := rfl
  have hvs : v ∈ s := (ConnectedComponent.eq.mpr hv).symm
  have hws : w ∈ s := (ConnectedComponent.eq.mpr hw).symm
  have hnb : ∀ x : s, H.neighborSet x ⊆ s := by
    intro x y hy
    have hx : (x : V) ∈ s := x.2
    change H.connectedComponentMk y = C
    rw [← hx]
    exact (ConnectedComponent.eq.mpr (Adj.reachable hy)).symm
  have hdegeq : ∀ x : s, (H.induce s).degree x = H.degree x := fun x =>
    degree_induce_of_neighborSet_subset (hnb x)
  have h1 := hcon.card_vert_le_card_edgeSet_add_one
  have h2 := sum_degrees_eq_twice_card_edges (H.induce s)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at h1
  simp only [hdegeq] at h2
  set u' : s := ⟨u, hus⟩
  set v' : s := ⟨v, hvs⟩
  set w' : s := ⟨w, hws⟩
  have hsum : ∑ x : s, H.degree x + 3 ≤ 2 * Fintype.card s := by
    have hu1 : u' ∈ (Finset.univ : Finset s) := Finset.mem_univ _
    have hv1 : v' ∈ (Finset.univ.erase u' : Finset s) := by
      simp [u', v', Subtype.ext_iff, Ne.symm huv]
    have hw1 : w' ∈ ((Finset.univ.erase u').erase v' : Finset s) := by
      simp [u', v', w', Subtype.ext_iff, Ne.symm huw, Ne.symm hvw]
    rw [← Finset.add_sum_erase _ _ hu1, ← Finset.add_sum_erase _ _ hv1,
      ← Finset.add_sum_erase _ _ hw1]
    have hrest : ∑ x ∈ ((Finset.univ.erase u').erase v').erase w', H.degree x ≤
        2 * (((Finset.univ.erase u').erase v').erase w').card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x _ => hdeg x
    have hc : (((Finset.univ.erase u').erase v').erase w').card + 3 = Fintype.card s := by
      rw [Finset.card_erase_of_mem hw1, Finset.card_erase_of_mem hv1,
        Finset.card_erase_of_mem hu1, Finset.card_univ]
      have : 3 ≤ Fintype.card s := by
        have := Finset.card_le_univ ({u', v', w'} : Finset s)
        rw [Finset.card_insert_of_notMem (by simp [u', v', w', Subtype.ext_iff, huv, huw]),
          Finset.card_insert_of_notMem (by simp [v', w', Subtype.ext_iff, hvw]),
          Finset.card_singleton] at this
        omega
      omega
    have du' : H.degree (u' : V) ≤ 1 := du
    have dv' : H.degree (v' : V) ≤ 1 := dv
    have dw' : H.degree (w' : V) ≤ 1 := dw
    omega
  omega
end M_ShannonColouring_PathEnds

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
theorem kempeGraph_degree_le [Fintype V] {s : Finset ι} {c : ι → Fin k} (h : ProperOn ends s c)
    {α γ : Fin k} [DecidableRel (kempeGraph ends s c α γ).Adj] (x : V) (D : Finset (Fin k))
    (hD : ∀ i ∈ s, Incident ends i x → (c i = α ∨ c i = γ) → c i ∈ D) :
    (kempeGraph ends s c α γ).degree x ≤ D.card := by
  classical
  let E := s.filter fun i => Incident ends i x ∧ (c i = α ∨ c i = γ)
  let other : ι → V := fun i => if (ends i).1 = x then (ends i).2 else (ends i).1
  have hsub : (kempeGraph ends s c α γ).neighborFinset x ⊆ E.image other := by
    intro b hb
    rw [SimpleGraph.mem_neighborFinset] at hb
    obtain ⟨hxb, i, hi, hc, hends⟩ := hb
    rw [Finset.mem_image]
    refine ⟨i, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨hi, ?_, hc⟩
      simp only [Incident]
      rcases hends with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    · simp only [other]
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · simp [h1, Ne.symm hxb]
  have hinj : Set.InjOn c E := by
    intro i hi j hj hij
    simp only [E, Finset.coe_filter, Set.mem_setOf_eq] at hi hj
    by_contra hne
    exact h.ne_of_incident hi.1 hj.1 hne hi.2.1 hj.2.1 hij
  have himg : E.image c ⊆ D := by
    intro d hd
    simp only [E, Finset.mem_image, Finset.mem_filter] at hd
    obtain ⟨i, ⟨hi, hix, hc⟩, rfl⟩ := hd
    exact hD i hi hix hc
  calc (kempeGraph ends s c α γ).degree x
      = ((kempeGraph ends s c α γ).neighborFinset x).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ (E.image other).card := Finset.card_le_card hsub
    _ ≤ E.card := Finset.card_image_le
    _ = (E.image c).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ D.card := Finset.card_le_card himg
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
theorem kempeGraph_degree_le_one [Fintype V] {s : Finset ι} {c : ι → Fin k}
    (hc : ProperOn ends s c) {α β : Fin k} {x : V}
    (hx : Misses ends s c x α ∨ Misses ends s c x β) :
    (kempeGraph ends s c α β).degree x ≤ 1 := by
  rcases hx with hx | hx
  · have := kempeGraph_degree_le hc (α := α) (γ := β) x {β} (fun i hi hix hci => by
      rcases hci with h | h
      · exact absurd h (hx i hi hix)
      · exact mem_singleton.mpr h)
    simpa using this
  · have := kempeGraph_degree_le hc (α := α) (γ := β) x {α} (fun i hi hix hci => by
      rcases hci with h | h
      · exact mem_singleton.mpr h
      · exact absurd h (hx i hi hix))
    simpa using this
theorem kempeGraph_degree_le_two [Fintype V] {s : Finset ι} {c : ι → Fin k}
    (hc : ProperOn ends s c) (α β : Fin k) (x : V) :
    (kempeGraph ends s c α β).degree x ≤ 2 := by
  have := kempeGraph_degree_le hc (α := α) (γ := β) x {α, β} (fun i hi hix hci => by
    rcases hci with h | h <;> simp [h])
  exact this.trans card_le_two
theorem not_three_missing_in_chain [Fintype V] {s : Finset ι} {c : ι → Fin k}
    (hc : ProperOn ends s c) {α β : Fin k} {u v w : V} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hu : Misses ends s c u α ∨ Misses ends s c u β)
    (hv : Misses ends s c v α ∨ Misses ends s c v β)
    (hw : Misses ends s c w α ∨ Misses ends s c w β) (hvC : v ∈ chain ends s c α β u)
    (hwC : w ∈ chain ends s c α β u) : False :=
  not_three_ends_in_component (kempeGraph ends s c α β) (kempeGraph_degree_le_two hc α β)
    huv huw hvw hvC hwC (kempeGraph_degree_le_one hc hu) (kempeGraph_degree_le_one hc hv)
    (kempeGraph_degree_le_one hc hw)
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
theorem exists_chainPath {α γ : Fin k} (S : Set V) {w v : V}
    (W : (kempeGraph ends s c α γ).Walk w v) (hv : v ∈ S) (hw : w ∉ S) :
    ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), 1 ≤ m ∧ IsChainPath ends s c α γ x g m ∧ x 0 ∈ S ∧
      x m = w ∧ ∀ l, 1 ≤ l → l ≤ m → x l ∉ S := by
  induction W with
  | nil => exact absurd hv hw
  | @cons w w' v' h W' ih =>
    obtain ⟨hne, i, hi, hc, hends⟩ := h
    have hJ : Joins ends i w w' := hends
    by_cases hw' : w' ∈ S
    · refine ⟨fun n => if n = 0 then w' else w, fun _ => i, 1, le_rfl, ?_, by simp [hw'],
        by simp, ?_⟩
      · refine ⟨fun a ha b hb hab => ?_, fun _ _ _ => hi, fun _ _ _ => hc, fun l h1 h2 => ?_⟩
        · have ha' : a = 0 ∨ a = 1 := by omega
          have hb' : b = 0 ∨ b = 1 := by omega
          rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all
        · have hl : l = 1 := by omega
          subst hl; simpa using hJ
      · intro l h1 h2
        have hl : l = 1 := by omega
        subst hl; simpa using hw
    · obtain ⟨x, g, m, hm1, hP, hx0, hxm, hout⟩ := ih hv hw'
      by_cases hin : ∃ t ≤ m, x t = w
      · obtain ⟨t, ht, hxt⟩ := hin
        have ht1 : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with rfl | h
          · exact absurd (hxt ▸ hx0) hw
          · exact h
        exact ⟨x, g, t, ht1,
          ⟨fun a ha b hb => hP.inj a (ha.trans ht) b (hb.trans ht),
            fun l h1 h2 => hP.mem l h1 (h2.trans ht), fun l h1 h2 => hP.col l h1 (h2.trans ht),
            fun l h1 h2 => hP.joins l h1 (h2.trans ht)⟩,
          hx0, hxt, fun l h1 h2 => hout l h1 (h2.trans ht)⟩
      · push_neg at hin
        refine ⟨fun n => if n ≤ m then x n else w, fun n => if n ≤ m then g n else i, m + 1,
          by omega, ⟨?_, ?_, ?_, ?_⟩, by simpa using hx0, by simp, ?_⟩
        · intro a ha b hb hab
          by_cases ham : a ≤ m <;> by_cases hbm : b ≤ m
          · simp only [ham, hbm, if_true] at hab; exact hP.inj a ham b hbm hab
          · simp only [ham, hbm, if_true, if_false] at hab; exact absurd hab (hin a ham)
          · simp only [ham, hbm, if_true, if_false] at hab; exact absurd hab.symm (hin b hbm)
          · omega
        · intro l h1 h2
          by_cases hlm : l ≤ m
          · simp only [hlm, if_true]; exact hP.mem l h1 hlm
          · simp only [hlm, if_false]; exact hi
        · intro l h1 h2
          by_cases hlm : l ≤ m
          · simp only [hlm, if_true]; exact hP.col l h1 hlm
          · simp only [hlm, if_false]; exact hc
        · intro l h1 h2
          by_cases hlm : l ≤ m
          · have : l - 1 ≤ m := by omega
            simp only [hlm, this, if_true]; exact hP.joins l h1 hlm
          · have hl : l = m + 1 := by omega
            subst hl
            simp only [show ¬ (m + 1 ≤ m) by omega, if_false, Nat.add_sub_cancel, le_refl,
              if_true, hxm]
            exact hJ
        · intro l h1 h2
          by_cases hlm : l ≤ m
          · simp only [hlm, if_true]; exact hout l h1 hlm
          · simp only [hlm, if_false]; exact hw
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
theorem exists_maxChainPath [Fintype V] (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {α β : Fin k}
    {z : V} {i₀ : ι} (hi₀ : i₀ ∈ s) (hz : Incident ends i₀ z) (hcol₀ : c i₀ = α ∨ c i₀ = β) :
    ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), 1 ≤ m ∧ IsChainPath ends s c α β x g m ∧ x 0 = z ∧
      ∀ i ∈ s, (c i = α ∨ c i = β) → ∀ u, Joins ends i (x m) u → ∃ t ≤ m, x t = u := by
  let P : ℕ → Prop := fun m => ∃ (x : ℕ → V) (g : ℕ → ι), IsChainPath ends s c α β x g m ∧ x 0 = z

  have hu : ∃ u, u ≠ z ∧ Joins ends i₀ u z := by
    unfold Incident at hz
    rcases hz with h | h
    · exact ⟨(ends i₀).2, fun h' => hloop i₀ (h.trans h'.symm), Or.inr ⟨h, rfl⟩⟩
    · exact ⟨(ends i₀).1, fun h' => hloop i₀ (h'.trans h.symm), Or.inl ⟨rfl, h⟩⟩
  obtain ⟨u, huz, hJu⟩ := hu
  have P1 : P 1 := by
    refine ⟨fun n => if n = 0 then z else u, fun _ => i₀, ⟨?_, fun _ _ _ => hi₀,
      fun _ _ _ => hcol₀, ?_⟩, by simp⟩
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
  obtain ⟨x, g, hP, hx0⟩ := hM
  refine ⟨x, g, M, hM1, hP, hx0, fun i hi hcol u hJ => ?_⟩
  by_contra hnot
  push_neg at hnot
  apply hmax
  refine ⟨fun n => if n ≤ M then x n else u, fun n => if n ≤ M then g n else i, ⟨?_, ?_, ?_, ?_⟩,
    by simpa using hx0⟩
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
theorem IsChainPath.end_missAB (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {α β : Fin k} (hαβ : α ≠ β) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c α β x g m) (hm1 : 1 ≤ m) (h0 : MissAB ends s c α β (x 0))
    (hmax : ∀ i ∈ s, (c i = α ∨ c i = β) → ∀ u, Joins ends i (x m) u → ∃ t ≤ m, x t = u) :
    MissAB ends s c α β (x m) := by
  by_contra hno
  have hother : ∃ ν, (ν = α ∨ ν = β) ∧ ν ≠ c (g m) ∧ ¬ Misses ends s c (x m) ν := by
    rcases hP.col m (by omega) le_rfl with h | h
    · exact ⟨β, Or.inr rfl, by rw [h]; exact hαβ.symm, fun hm => hno (Or.inr hm)⟩
    · exact ⟨α, Or.inl rfl, by rw [h]; exact hαβ, fun hm => hno (Or.inl hm)⟩
  obtain ⟨ν, hν, hνμ, hνp⟩ := hother
  unfold Misses at hνp
  push_neg at hνp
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
    rcases h0 with h | h
    · exact three_in_two hcolI (hP.col 1 le_rfl hm1) (Or.inl rfl) hp1 (h i hi hJt.incident_left)
        (h _ (hP.mem 1 le_rfl hm1) (by simpa using hJ1.incident_right))
    · exact three_in_two hcolI (hP.col 1 le_rfl hm1) (Or.inr rfl) hp1 (h i hi hJt.incident_left)
        (h _ (hP.mem 1 le_rfl hm1) (by simpa using hJ1.incident_right))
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
variable [Fintype V] [Fintype ι]
theorem exists_other_end (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {α β : Fin k} (hαβ : α ≠ β) {z : V} (hz : MissAB ends s c α β z) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hiz : Incident ends i₀ z) (hcol₀ : c i₀ = α ∨ c i₀ = β) :
    ∃ w, w ≠ z ∧ MissAB ends s c α β w ∧ (kempeGraph ends s c α β).Reachable z w := by
  obtain ⟨x, g, m, hm1, hP, hx0, hmax⟩ := exists_maxChainPath hloop hi₀ hiz hcol₀
  refine ⟨x m, fun h => ?_, hP.end_missAB hc hloop hαβ hm1 (hx0 ▸ hz) hmax, ?_⟩
  · have := hP.inj m le_rfl 0 (Nat.zero_le _) (h.trans hx0.symm)
    omega
  · have := hP.reachable m le_rfl
    rwa [hx0] at this
theorem exists_exit_of_reachable {α β : Fin k} {X : Finset V} {w v : V}
    (hr : (kempeGraph ends s c α β).Reachable w v) (hv : v ∈ X) (hw : w ∉ X)
    (hwm : MissAB ends s c α β w) :
    ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), IsExit ends s c α β X x g m ∧ x m = w := by
  obtain ⟨W⟩ := hr
  obtain ⟨x, g, m, hm1, hP, hx0, hxm, hout⟩ := exists_chainPath {u | u ∈ X} W hv hw
  exact ⟨x, g, m, ⟨hm1, hP, hx0, hout, by rw [hxm]; exact hwm⟩, hxm⟩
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
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable [ElemCloHyp ends s k e]
theorem AgreeAt.agreeIn {c' : ι → Fin k} {W : Finset V} (h : AgreeAt ends s c c' W) :
    AgreeIn ends s c c' W := fun i hi h1 _ => h i hi _ h1 (Or.inl rfl)
theorem AgreeIn.trans {c₁ c₂ : ι → Fin k} {W : Finset V} (h₁ : AgreeIn ends s c c₁ W)
    (h₂ : AgreeIn ends s c₁ c₂ W) : AgreeIn ends s c c₂ W :=
  fun i hi a b => (h₁ i hi a b).trans (h₂ i hi a b)
end M_GoldbergSeymour_StageA3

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
end M_GoldbergSeymour_StageA3Core

section M_GoldbergSeymour_StageLevels
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable [ElemCloHyp ends s k e]
def EarStep (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α d : Fin k) (T L : Finset V)
    (v : V) : Prop :=
  ∃ (x : ℕ → V) (g : ℕ → ι) (m : ℕ), IsChainPath ends s c α d x g m ∧ x 0 ∈ T ∧ x m ∈ T ∧
    (∀ l, 0 < l → l < m → x l ∉ T) ∧ ∃ l < m, (∀ i ≤ l, x i ∈ L) ∧ x (l + 1) = v ∧ v ∉ L
def IsLevels (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α₀ : Fin k)
    (δ : ℕ → Fin k) (n : ℕ) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) : Prop :=
  L 0 = stage ends s c e α₀ δ n ∧ ∀ i < m, EarStep ends s c α₀ (δ n)
    (stage ends s c e α₀ δ n) (L i) (w i) ∧ L (i + 1) = clo ends s c (insert (w i) (L i))
variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
theorem IsLevels.mono_succ (hL : IsLevels ends s c e α₀ δ n L w m) {i : ℕ} (hi : i < m) :
    L i ⊆ L (i + 1) := by
  obtain ⟨-, hv⟩ := hL.2 i hi
  rw [hv]
  exact (subset_insert _ _).trans (subset_clo _)
theorem IsLevels.stage_subset (hL : IsLevels ends s c e α₀ δ n L w m) :
    ∀ i ≤ m, stage ends s c e α₀ δ n ⊆ L i := by
  intro i hi
  induction i with
  | zero => rw [hL.1]
  | succ i ih => exact (ih (by omega)).trans (hL.mono_succ (by omega))
theorem IsLevels.closed (hL : IsLevels ends s c e α₀ δ n L w m) {i : ℕ} (hi : i ≤ m) :
    Closed ends s c (L i) := by
  rcases i with _ | i
  · rw [hL.1]; exact stage_closed n
  · obtain ⟨-, hv⟩ := hL.2 i (by omega)
    rw [hv]; exact clo_closed _
end M_GoldbergSeymour_StageLevels

class C7Hyp {V ι : Type*} [DecidableEq V] [Fintype V]
    (ends : ι → V × V) (s : Finset ι) (k : ℕ) (e : ι) : Prop where
  c7 : ∀ {n : ℕ} {c : ι → Fin k} {α₀ : Fin k} {δ : ℕ → Fin k} {U : Finset V} {α : Fin k}
    {x₃ : ℕ → V} {g₃ : ℕ → ι} {m₃ : ℕ} {γ' γ : Fin k} {y : ℕ → V} {h : ℕ → ι} {M' : ℕ},
    NoBad ends s e k n → ShannonColouring.ProperOn ends s c → Adm ends s e c α₀ n →
    (∃ z₀ ∈ stage ends s c e α₀ δ n, ShannonColouring.Misses ends s c z₀ α₀) →
    (∀ x ∈ stage ends s c e α₀ δ n, ¬ ShannonColouring.Misses ends s c x (δ n)) →
    α ≠ α₀ → stage ends s c e α₀ δ n ⊆ U → Elementary ends s c U →
    IsExit ends s c α (δ n) U x₃ g₃ m₃ → x₃ 0 ∉ stage ends s c e α₀ δ n →
    ShannonColouring.Misses ends s c (ends e).1 γ' → γ' ≠ α₀ →
    (∀ t ∈ stage ends s c e α₀ δ n, ¬ (ShannonColouring.kempeGraph ends s
      (ShannonColouring.kempeSwap ends c α γ' {u | u ∉ U}) γ' (δ n)).Reachable (x₃ 0) t) →
    ShannonColouring.Misses ends s c (x₃ 0) γ →
    (∀ g ∈ s, IsBoundary ends U g → c g ≠ α) →
    (∀ g ∈ s, IsBoundary ends U g → c g ≠ γ) →
    (∀ g ∈ s, IsBoundary ends U g → c g ≠ γ') →
    IsExit ends s (ShannonColouring.kempeSwap ends
      (ShannonColouring.kempeSwap ends c α γ {u | u ∉ U}) γ (δ n)
      (pathSet x₃ m₃)) α₀ (δ n) (stage ends s c e α₀ δ n) y h M' →
    ∃ y₁ h₁ M₁, IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0

section M_GoldbergSeymour_StageLevelsInv
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable [ElemCloHyp ends s k e] [C7Hyp ends s k e]
theorem Joins.isBoundary {X : Finset V} {i : ι} {a b : V} (hJ : Joins ends i a b) (ha : a ∈ X)
    (hb : b ∉ X) : IsBoundary ends X i := by
  unfold IsBoundary
  rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left; rw [e1, e2]; exact ⟨ha, hb⟩
  · right; rw [e1, e2]; exact ⟨hb, ha⟩
theorem not_ear_exit (hc : ProperOn ends s c) {α d : Fin k} {T : Finset V}
    (hcl : Closed ends s c T) (hαT : ∃ z ∈ T, Misses ends s c z α)
    {x : ℕ → V} {g : ℕ → ι} {m : ℕ} (hP : IsChainPath ends s c α d x g m) (hm : 2 ≤ m)
    (h0 : x 0 ∈ T) (hmT : x m ∈ T) (hint : ∀ l, 0 < l → l < m → x l ∉ T)
    {y : ℕ → V} {h : ℕ → ι} {M : ℕ} (hE : IsExit ends s c α d T y h M) (hy0 : y 0 = x 0) :
    False := by
  obtain ⟨z, hz, hzα⟩ := hαT
  have hJ1 := hP.joins 1 le_rfl (by omega)
  have hE1 := hE.path.joins 1 le_rfl hE.one_le
  simp only [Nat.sub_self] at hJ1 hE1
  have hb1 : IsBoundary ends T (g 1) := hJ1.symm.isBoundary h0 (hint 1 (by omega) (by omega))
  have hbE : IsBoundary ends T (h 1) :=
    hE1.symm.isBoundary (hy0 ▸ h0) (hE.out 1 le_rfl hE.one_le)
  have hg1 : c (g 1) = d := by
    rcases hP.col 1 le_rfl (by omega) with h' | h'
    · exact absurd (h' ▸ hzα) (hcl _ (hP.mem 1 le_rfl (by omega)) hb1 z hz)
    · exact h'
  have hh1 : c (h 1) = d := by
    rcases hE.path.col 1 le_rfl hE.one_le with h' | h'
    · exact absurd (h' ▸ hzα) (hcl _ (hE.path.mem 1 le_rfl hE.one_le) hbE z hz)
    · exact h'
  have hgh : g 1 = h 1 := by
    by_contra hne
    exact hc _ (hP.mem 1 le_rfl (by omega)) _ (hE.path.mem 1 le_rfl hE.one_le) hne
      ⟨x 0, hJ1.symm.incident_left, by rw [← hy0]; exact hE1.symm.incident_left⟩
      (by rw [hg1, hh1])
  have agree := hP.agree_of_first hc hE.path hy0.symm (fun _ _ => hgh)
  rcases Nat.lt_or_ge M m with hMm | hMm
  · have hxy := (agree M (by omega) le_rfl).1
    exact hP.not_missAB hc hE.one_le (by omega) (hxy ▸ hE.last)
  · have hxy := (agree m le_rfl hMm).1
    exact hE.out m (by omega) hMm (hxy ▸ hmT)
variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
theorem IsLevels.mono (hL : IsLevels ends s c e α₀ δ n L w m) {i j : ℕ} (hij : i ≤ j)
    (hjm : j ≤ m) : L i ⊆ L j := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact Subset.rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (hL.mono_succ (by omega))
    · obtain rfl : i = j + 1 := by omega
      exact Subset.rfl
theorem EarStep.of_agree (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {d : Fin k} {T Li : Finset V} {v : V}
    (hv : EarStep ends s c α₀ d T Li v) (hTL : T ⊆ Li) (hcl : Closed ends s c T)
    (hcl' : Closed ends s c' T) (hAg : AgreeAt ends s c c' Li)
    (hαT : ∃ z ∈ T, Misses ends s c z α₀) (hαd : α₀ ≠ d)
    (hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ), IsExit ends s c' α₀ d T y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ), IsExit ends s c α₀ d T y₁ h₁ M₁ ∧ y₁ 0 = y 0) :
    EarStep ends s c' α₀ d T Li v := by
  obtain ⟨x, g, M, hP, h0, hM, hint, l, hlM, hseg, hxv, hvL⟩ := hv
  have hl1M : l + 1 < M := by
    rcases Nat.lt_or_ge (l + 1) M with h | h
    · exact h
    · obtain rfl : M = l + 1 := by omega
      exact absurd (hxv ▸ hTL hM) hvL
  have hcj : ∀ j, 1 ≤ j → j ≤ l + 1 → c (g j) = c' (g j) := fun j h1 h2 =>
    hAg _ (hP.mem j h1 (by omega)) _ (hseg (j - 1) (by omega))
      (hP.joins j h1 (by omega)).incident_right
  have hseg' : IsChainPath ends s c' α₀ d x g (l + 1) :=
    ⟨fun a ha b hb => hP.inj a (by omega) b (by omega), fun j h1 _ => hP.mem j h1 (by omega),
      fun j h1 h2 => by rw [← hcj j h1 h2]; exact hP.col j h1 (by omega),
      fun j h1 _ => hP.joins j h1 (by omega)⟩
  obtain ⟨z, hz, hzα⟩ := hαT
  have hzα' : Misses ends s c' z α₀ := (hAg.misses_iff (hTL hz) α₀).mp hzα
  have hαX' : ∀ i ∈ s, IsBoundary ends T i → c' i ≠ α₀ := fun i hi hb h =>
    hcl' i hi hb z hz (h ▸ hzα')
  have hJ1 := hP.joins 1 le_rfl (by omega)
  simp only [Nat.sub_self] at hJ1
  have hb1 : IsBoundary ends T (g 1) := hJ1.symm.isBoundary h0 (hint 1 (by omega) (by omega))
  have hcol' : c' (g 1) = d := by
    rcases hseg'.col 1 le_rfl (by omega) with h' | h'
    · exact absurd h' (hαX' _ (hP.mem 1 le_rfl (by omega)) hb1)
    · exact h'
  obtain ⟨y, h, M', hQ, hM'1, hy0, hh1, hcase⟩ :=
    exit_or_return (c := c') hc' hloop hαd hαX' h0 (hP.mem 1 le_rfl (by omega)) hb1
      hJ1.symm.incident_left hcol'
  have agree := hseg'.agree_of_first hc' hQ hy0.symm (fun _ _ => hh1.symm)
  rcases hcase with ⟨hyT, hyint⟩ | hE'
  · have hlM' : l + 1 ≤ M' := by
      by_contra hlt
      have hxy := (agree M' (by omega) le_rfl).1
      exact hint M' (by omega) (by omega) (hxy ▸ hyT)
    refine ⟨y, h, M', hQ, hy0 ▸ h0, hyT, hyint, l, by omega, fun j hj => ?_, ?_, hvL⟩
    · rw [← (agree j (by omega) (by omega)).1]; exact hseg j hj
    · rw [← (agree (l + 1) le_rfl hlM').1]; exact hxv
  · obtain ⟨y₁, h₁, M₁, hE₁, hy₁⟩ := hEx y h M' hE'
    exact (not_ear_exit hc hcl ⟨z, hz, hzα⟩ hP (by omega) h0 hM hint hE₁
      (hy₁.trans hy0)).elim
theorem IsLevels.of_agree (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') (hL : IsLevels ends s c e α₀ δ n L w m)
    (hst : stage ends s c' e α₀ δ n = stage ends s c e α₀ δ n)
    (hAg : AgreeAt ends s c c' (L m))
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    (hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ),
      IsExit ends s c' α₀ (δ n) (stage ends s c e α₀ δ n) y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
        IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0) :
    IsLevels ends s c' e α₀ δ n L w m := by
  refine ⟨by rw [hst, hL.1], fun i hi => ?_⟩
  obtain ⟨hv, hLv⟩ := hL.2 i hi
  have hAgi : AgreeAt ends s c c' (L i) := hAg.mono (hL.mono hi.le le_rfl)
  refine ⟨?_, ?_⟩
  · rw [hst]
    exact hv.of_agree hc hloop hc' (hL.stage_subset i hi.le) (stage_closed n)
      (by rw [← hst]; exact stage_closed n) hAgi hαT hαδ hEx
  · rw [hLv]
    exact (clo_congr (clo_closed _) (subset_clo _) (hAg.mono (hLv ▸ hL.mono hi le_rfl))).symm
theorem IsLevels.exists_pos (hL : IsLevels ends s c e α₀ δ n L w m) {v : V} (hv : v ∈ L m) :
    v ∈ stage ends s c e α₀ δ n ∨ ∃ i < m, v ∉ L i ∧ ∃ r,
      v ∈ layer ends s c (insert (w i) (L i)) r ∧
      ∀ r' < r, v ∉ layer ends s c (insert (w i) (L i)) r' := by
  by_cases h0 : v ∈ stage ends s c e α₀ δ n
  · exact Or.inl h0
  right
  have hex : ∃ j, v ∈ L j ∧ j ≤ m := ⟨m, hv, le_rfl⟩
  obtain ⟨hvj, hjm⟩ := Nat.find_spec hex
  have hj0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h, hL.1] at hvj
    exact h0 hvj
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hvi : v ∉ L i := fun h => Nat.find_min hex (show i < Nat.find hex by omega) ⟨h, by omega⟩
  obtain ⟨-, hLi⟩ := hL.2 i (by omega)
  have hvc : v ∈ clo ends s c (insert (w i) (L i)) := by rw [← hLi, ← hi]; exact hvj
  have hex' : ∃ r, v ∈ layer ends s c (insert (w i) (L i)) r := ⟨_, hvc⟩
  exact ⟨i, by omega, hvi, Nat.find hex', Nat.find_spec hex', fun r' hr' => Nat.find_min hex' hr'⟩
end M_GoldbergSeymour_StageLevelsInv

section M_GoldbergSeymour_StageLevelsSwap
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable [ElemCloHyp ends s k e] [C7Hyp ends s k e]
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
theorem IsLevels.of_sameOn (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hc' : ProperOn ends s c') (hL : IsLevels ends s c e α₀ δ n L w m)
    (hst : stage ends s c' e α₀ δ n = stage ends s c e α₀ δ n)
    (hAg : AgreeAt ends s c c' (L m))
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    (hS : SameOn ends s c c' α₀ (δ n)) : IsLevels ends s c' e α₀ δ n L w m :=
  hL.of_agree hc hloop hc' hst hAg hαT hαδ fun y h M hE => ⟨y, h, M, hE.of_sameOn hS.symm, rfl⟩
theorem IsLevels.swap_out (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hadm : Adm ends s e c α₀ n)
    (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    {α γ : Fin k} {z₁ z₂ : V} (hz₁ : z₁ ∈ L m) (hz₂ : z₂ ∈ L m) (hα : Misses ends s c z₁ α)
    (hγ : Misses ends s c z₂ γ) (h1 : α₀ ≠ α) (h2 : α₀ ≠ γ) (h3 : δ n ≠ α) (h4 : δ n ≠ γ) :
    IsLevels ends s (kempeSwap ends c α γ {u | u ∉ L m}) e α₀ δ n L w m ∧
      stage ends s (kempeSwap ends c α γ {u | u ∉ L m}) e α₀ δ n = stage ends s c e α₀ δ n := by
  have hK : KempeClosed ends s c α γ {u | u ∉ L m} :=
    (hL.closed le_rfl).kempeClosed_compl hz₁ hz₂ hα hγ
  have hAg : AgreeAt ends s c (kempeSwap ends c α γ {u | u ∉ L m}) (L m) :=
    agreeAt_kempeSwap_of_disjoint hK fun v hv h => h hv
  have hst : stage ends s (kempeSwap ends c α γ {u | u ∉ L m}) e α₀ δ n =
      stage ends s c e α₀ δ n :=
    stage_eq_of_agree_adm hc hloop hadm hEU (hAg.mono (hL.stage_subset m le_rfl)) n le_rfl
  exact ⟨hL.of_sameOn hc hloop (hc.kempeSwap hK) hst hAg hαT hαδ
    (sameOn_kempeSwap _ h1 h2 h3 h4), hst⟩
end M_GoldbergSeymour_StageLevelsSwap

section M_GoldbergSeymour_ThreeExits
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k}
theorem IsExit.last_edge {α β : Fin k} {X : Finset V} {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hE : IsExit ends s c α β X x g m) :
    g m ∈ s ∧ Incident ends (g m) (x m) ∧ (c (g m) = α ∨ c (g m) = β) :=
  ⟨hE.path.mem m hE.one_le le_rfl, (hE.path.joins m hE.one_le le_rfl).incident_left,
    hE.path.col m hE.one_le le_rfl⟩
theorem exists_third_exit [Fintype ι] (hc : ProperOn ends s c)
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2) {T : Finset V} (hcl : Closed ends s c T)
    (hel : Elementary ends s c T) {α β : Fin k} {z : V} (hz : z ∈ T) (hzα : Misses ends s c z α)
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ} (hE₁ : IsExit ends s c α β T x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β T x₂ g₂ m₂) (hne : x₁ m₁ ≠ x₂ m₂) :
    ∃ (x₃ : ℕ → V) (g₃ : ℕ → ι) (m₃ : ℕ), IsExit ends s c α β T x₃ g₃ m₃ ∧ x₃ m₃ ≠ x₁ m₁ ∧
      x₃ m₃ ≠ x₂ m₂ := by
  have hb₁ := hE₁.first_colour hcl ⟨z, hz, hzα⟩

  have hβT : ∀ v ∈ T, ¬ Misses ends s c v β := by
    intro v hv hm
    have hJ := hE₁.path.joins 1 le_rfl hE₁.one_le
    simp only [Nat.sub_self] at hJ
    have hb : IsBoundary ends T (g₁ 1) := hJ.symm.isBoundary hE₁.start (hE₁.out 1 le_rfl hE₁.one_le)
    exact hcl _ (hE₁.path.mem 1 le_rfl hE₁.one_le) hb v hv (by rw [hb₁]; exact hm)
  have hαβ : α ≠ β := fun h => hβT z hz (h ▸ hzα)

  have inT : ∀ v ∈ T, MissAB ends s c α β v → v = z := by
    intro v hv hm
    rcases hm with hm | hm
    · by_contra hvz
      exact hel v hv z hz hvz α hm hzα
    · exact absurd hm (hβT v hv)
  have ha₁ : x₁ m₁ ∉ T := hE₁.out m₁ hE₁.one_le le_rfl
  have ha₂ : x₂ m₂ ∉ T := hE₂.out m₂ hE₂.one_le le_rfl
  have hr₁ : (kempeGraph ends s c α β).Reachable (x₁ 0) (x₁ m₁) := hE₁.path.reachable m₁ le_rfl
  have hr₂ : (kempeGraph ends s c α β).Reachable (x₂ 0) (x₂ m₂) := hE₂.path.reachable m₂ le_rfl
  have hzMiss : MissAB ends s c α β z := Or.inl hzα

  have hza₁ : z ≠ x₁ m₁ := fun h => ha₁ (h ▸ hz)
  have hza₂ : z ≠ x₂ m₂ := fun h => ha₂ (h ▸ hz)
  have three : (kempeGraph ends s c α β).Reachable z (x₁ m₁) →
      (kempeGraph ends s c α β).Reachable z (x₂ m₂) → False := fun h1 h2 =>
    not_three_missing_in_chain hc hza₁ hza₂ hne hzMiss hE₁.last hE₂.last h1 h2

  have mk : ∀ {w v : V}, (kempeGraph ends s c α β).Reachable w v → v ∈ T → w ∉ T →
      MissAB ends s c α β w → w ≠ x₁ m₁ → w ≠ x₂ m₂ →
      ∃ (x₃ : ℕ → V) (g₃ : ℕ → ι) (m₃ : ℕ), IsExit ends s c α β T x₃ g₃ m₃ ∧ x₃ m₃ ≠ x₁ m₁ ∧
        x₃ m₃ ≠ x₂ m₂ := by
    intro w v hr hv hw hwm h1 h2
    obtain ⟨x, g, m, hE, hxm⟩ := exists_exit_of_reachable hr hv hw hwm
    exact ⟨x, g, m, hE, hxm ▸ h1, hxm ▸ h2⟩
  obtain ⟨hi₂, hI₂, hc₂⟩ := hE₂.last_edge
  obtain ⟨w₂, hw₂a, hw₂m, hr₂w⟩ := exists_other_end hc hloop hαβ hE₂.last hi₂ hI₂ hc₂
  by_cases hw₂T : w₂ ∈ T
  · have hw₂z : w₂ = z := inT w₂ hw₂T hw₂m
    rw [hw₂z] at hr₂w
    obtain ⟨hi₁, hI₁, hc₁⟩ := hE₁.last_edge
    obtain ⟨w₁, hw₁a, hw₁m, hr₁w⟩ := exists_other_end hc hloop hαβ hE₁.last hi₁ hI₁ hc₁
    by_cases hw₁T : w₁ ∈ T
    · have hw₁z : w₁ = z := inT w₁ hw₁T hw₁m
      rw [hw₁z] at hr₁w
      exact (three hr₁w.symm hr₂w.symm).elim
    · refine mk (hr₁w.symm.trans hr₁.symm) hE₁.start hw₁T hw₁m hw₁a (fun h => ?_)
      rw [h] at hr₁w
      exact three (hr₂w.symm.trans hr₁w.symm) hr₂w.symm
  · by_cases hw₂a₁ : w₂ = x₁ m₁
    · rw [hw₂a₁] at hr₂w

      have hzβ : ∃ i ∈ s, Incident ends i z ∧ c i = β := by
        have h := hβT z hz
        unfold Misses at h
        push Not at h
        exact h
      obtain ⟨i₀, hi₀, hI₀, hc₀⟩ := hzβ
      obtain ⟨w, hwz, hwm, hrz⟩ := exists_other_end hc hloop hαβ hzMiss hi₀ hI₀ (Or.inr hc₀)
      have hwT : w ∉ T := fun h => hwz (inT w h hwm)
      refine mk hrz.symm hz hwT hwm (fun h => ?_) (fun h => ?_)
      · rw [h] at hrz
        exact three hrz (hrz.trans hr₂w.symm)
      · rw [h] at hrz
        exact three (hrz.trans hr₂w) hrz
    · exact mk (hr₂w.symm.trans hr₂.symm) hE₂.start hw₂T hw₂m hw₂a₁ hw₂a
end M_GoldbergSeymour_ThreeExits

section M_GoldbergSeymour_LevelExitBasic
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k}
variable [ElemCloHyp ends s k e] [C7Hyp ends s k e]
theorem IsExit.notMissing_snd {α β : Fin k} {X : Finset V} (hcl : Closed ends s c X)
    (hα : ∃ v ∈ X, Misses ends s c v α) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hE : IsExit ends s c α β X x g m) : ∀ v ∈ X, ¬ Misses ends s c v β := by
  intro v hv hm
  have hb₁ := hE.first_colour hcl hα
  have hJ := hE.path.joins 1 le_rfl hE.one_le
  simp only [Nat.sub_self] at hJ
  have hb : IsBoundary ends X (g 1) := hJ.symm.isBoundary hE.start (hE.out 1 le_rfl hE.one_le)
  exact hcl _ (hE.path.mem 1 le_rfl hE.one_le) hb v hv (by rw [hb₁]; exact hm)
theorem IsExit.of_subset {α β : Fin k} {X Y : Finset V} (hXY : X ⊆ Y) {x : ℕ → V} {g : ℕ → ι}
    {m : ℕ} (hE : IsExit ends s c α β Y x g m) (h0 : x 0 ∈ X) : IsExit ends s c α β X x g m :=
  ⟨hE.one_le, hE.path, h0, fun l h1 h2 h => hE.out l h1 h2 (hXY h), hE.last⟩
variable {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
theorem level_exits_not_both_in_stage [Fintype ι] (hc : ProperOn ends s c)
    (hloop : ∀ i, (ends i).1 ≠ (ends i).2) (hdeg : ∀ v, degree ends v + 1 ≤ k)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hadm : Adm ends s e c α₀ n)
    (hEU : ∀ i < n, ExitUniq ends s e k i) (hEUn : ExitUniq ends s e k n)
    {α β : Fin k} {z : V} (hz : z ∈ L m) (hzα : Misses ends s c z α)
    {x₁ x₂ : ℕ → V} {g₁ g₂ : ℕ → ι} {m₁ m₂ : ℕ} (hE₁ : IsExit ends s c α β (L m) x₁ g₁ m₁)
    (hE₂ : IsExit ends s c α β (L m) x₂ g₂ m₂) (hne : x₁ m₁ ≠ x₂ m₂)
    (h₁ : x₁ 0 ∈ stage ends s c e α₀ δ n) (h₂ : x₂ 0 ∈ stage ends s c e α₀ δ n) : False := by
  have hcl := hL.closed le_rfl
  have hTL := hL.stage_subset m le_rfl
  have hβ := hE₁.notMissing_snd hcl ⟨z, hz, hzα⟩
  have hαβ : α ≠ β := fun h => hβ z hz (h ▸ hzα)
  set u := (ends e).1 with hudef
  have hu : u ∈ stage ends s c e α₀ δ n := endsSet_subset_stage n (by simp [endsSet, hudef])
  obtain ⟨γ, hγ⟩ := exists_misses hdeg s c u
  have hγβ : γ ≠ β := fun h => hβ u (hTL hu) (h ▸ hγ)
  have hK : KempeClosed ends s c α γ {v | v ∉ L m} := hcl.kempeClosed_compl hz (hTL hu) hzα hγ
  set c' := kempeSwap ends c α γ {v | v ∉ L m} with hc'def
  have hc' : ProperOn ends s c' := hc.kempeSwap hK
  have hAg : AgreeAt ends s c c' (L m) := agreeAt_kempeSwap_of_disjoint hK fun v hv h => h hv
  have hAgT : AgreeAt ends s c c' (stage ends s c e α₀ δ n) := hAg.mono hTL
  have hst : stage ends s c' e α₀ δ n = stage ends s c e α₀ δ n :=
    stage_eq_of_agree_adm hc hloop hadm hEU hAgT n le_rfl
  have hadm' : Adm ends s e c' α₀ n := hadm.of_agreeAt hAgT
  have hE₁' := hE₁.swap_out hcl hz hzα (hTL hu) hγ hαβ hγβ
  have hE₂' := hE₂.swap_out hcl hz hzα (hTL hu) hγ hαβ hγβ
  have hγ' : Misses ends s c' u γ := (hAg.misses_iff (hTL hu) γ).mp hγ
  have hF₁ : IsExit ends s c' γ β (stage ends s c' e α₀ δ n) x₁ g₁ m₁ := by
    rw [hst]; exact hE₁'.of_subset hTL h₁
  have hF₂ : IsExit ends s c' γ β (stage ends s c' e α₀ δ n) x₂ g₂ m₂ := by
    rw [hst]; exact hE₂'.of_subset hTL h₂
  exact hne (hEUn c' α₀ δ hc' hadm' γ β ⟨u, by rw [hst]; exact hu, hγ'⟩ _ _ _ _ _ _ hF₁ hF₂)
end M_GoldbergSeymour_LevelExitBasic

section M_GoldbergSeymour_LevelEars
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {α₀ : Fin k}
def EarsIn (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (α d : Fin k) (T Z : Finset V) :
    Prop :=
  ∀ (x : ℕ → V) (g : ℕ → ι) (M : ℕ), IsChainPath ends s c α d x g M → 1 ≤ M → x 0 ∈ T →
    x M ∈ T → (∀ l, 0 < l → l < M → x l ∉ T) → ∀ l ≤ M, x l ∈ Z
def AgreeCols (ends : ι → V × V) (s : Finset ι) (c c' : ι → Fin k) (Z : Finset V) (a b : Fin k) :
    Prop :=
  ∀ i ∈ s, (ends i).1 ∈ Z → (ends i).2 ∈ Z → (c i = a ∨ c i = b) → c i = c' i
theorem AgreeIn.cols {c' : ι → Fin k} {Z : Finset V} (h : AgreeIn ends s c c' Z) (a b : Fin k) :
    AgreeCols ends s c c' Z a b := fun i hi h1 h2 _ => h i hi h1 h2
theorem IsChainPath.of_agreeCols {c' : ι → Fin k} {Z : Finset V} {a b : Fin k}
    (hAg : AgreeCols ends s c c' Z a b) {x : ℕ → V} {g : ℕ → ι} {m : ℕ}
    (hP : IsChainPath ends s c a b x g m) (hZ : ∀ l ≤ m, x l ∈ Z) :
    IsChainPath ends s c' a b x g m where
  inj := hP.inj
  mem := hP.mem
  col l h1 h2 := by
    have hJ := hP.joins l h1 h2
    have hcol := hP.col l h1 h2
    have hci : c (g l) = c' (g l) := by
      rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact hAg _ (hP.mem l h1 h2) (e1 ▸ hZ l h2) (e2 ▸ hZ (l - 1) (by omega)) hcol
      · exact hAg _ (hP.mem l h1 h2) (e1 ▸ hZ (l - 1) (by omega)) (e2 ▸ hZ l h2) hcol
    rw [← hci]; exact hcol
  joins := hP.joins
theorem earsIn_of_closed {d : Fin k} {T Z : Finset V} (hTZ : T ⊆ Z) (hZ : Closed ends s c Z)
    {u v : V} (hu : u ∈ Z) (hv : v ∈ Z) (huα : Misses ends s c u α₀) (hvd : Misses ends s c v d) :
    EarsIn ends s c α₀ d T Z := by
  intro x g M hP _ h0 _ _ l hl
  have hK : KempeClosed ends s c α₀ d {w | w ∈ Z} := hZ.kempeClosed hu hv huα hvd
  exact (hP.mem_iff_of_closed hK l hl).mpr (hTZ h0)
theorem exitStart_of_earsIn (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    {c' : ι → Fin k} (hc' : ProperOn ends s c') {d : Fin k} {T Z : Finset V}
    (hcl : Closed ends s c T) (hcl' : Closed ends s c' T) (hαT : ∃ z ∈ T, Misses ends s c z α₀)
    (hαd : α₀ ≠ d) (hAgT : AgreeAt ends s c c' T) (hAgZ : AgreeCols ends s c c' Z α₀ d)
    (hears : EarsIn ends s c α₀ d T Z) :
    ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ), IsExit ends s c' α₀ d T y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ), IsExit ends s c α₀ d T y₁ h₁ M₁ ∧ y₁ 0 = y 0 := by
  intro y h M hE
  obtain ⟨z, hz, hzα⟩ := hαT
  have hzα' : Misses ends s c' z α₀ := (hAgT.misses_iff hz α₀).mp hzα
  have hJ1 := hE.path.joins 1 le_rfl hE.one_le
  simp only [Nat.sub_self] at hJ1
  have hb1 : IsBoundary ends T (h 1) := hJ1.symm.isBoundary hE.start (hE.out 1 le_rfl hE.one_le)
  have hmem := hE.path.mem 1 le_rfl hE.one_le
  have hcol' : c' (h 1) = d := by
    rcases hE.path.col 1 le_rfl hE.one_le with h' | h'
    · exact absurd (h' ▸ hzα') (hcl' _ hmem hb1 z hz)
    · exact h'
  have hcol : c (h 1) = d := by
    rw [hAgT _ hmem _ hE.start hJ1.symm.incident_left]; exact hcol'
  have hαX : ∀ i ∈ s, IsBoundary ends T i → c i ≠ α₀ := fun i hi hb hci =>
    hcl i hi hb z hz (hci ▸ hzα)
  obtain ⟨x, g, M', hQ, hM'1, hx0, hg1, hcase⟩ :=
    exit_or_return (c := c) hc hloop hαd hαX hE.start hmem hb1 hJ1.symm.incident_left hcol
  rcases hcase with ⟨hxT, hxint⟩ | hE₁
  · exfalso
    have hZ := hears x g M' hQ hM'1 (hx0 ▸ hE.start) hxT hxint
    have hQ' : IsChainPath ends s c' α₀ d x g M' := hQ.of_agreeCols hAgZ hZ
    have hM'2 : 2 ≤ M' := by
      by_contra hlt
      obtain rfl : M' = 1 := by omega
      have hJx := hQ.joins 1 le_rfl le_rfl
      simp only [Nat.sub_self] at hJx
      rw [hx0, hg1] at hJx
      have hxy : x 1 = y 1 := hJx.symm.eq_right hJ1.symm
      exact hE.out 1 le_rfl hE.one_le (hxy ▸ hxT)
    exact not_ear_exit hc' hcl' ⟨z, hz, hzα'⟩ hQ' hM'2 (hx0 ▸ hE.start) hxT hxint hE hx0.symm
  · exact ⟨x, g, M', hE₁, hx0⟩
variable {e : ι} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
variable [ElemCloHyp ends s k e] [C7Hyp ends s k e]
theorem IsLevels.swap_out' (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hadm : Adm ends s e c α₀ n)
    (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    {α γ : Fin k} {z₁ z₂ : V} (hz₁ : z₁ ∈ L m) (hz₂ : z₂ ∈ L m) (hα : Misses ends s c z₁ α)
    (hγ : Misses ends s c z₂ γ) (h1 : α₀ ≠ α) (h2 : α₀ ≠ γ) :
    IsLevels ends s (kempeSwap ends c α γ {u | u ∉ L m}) e α₀ δ n L w m ∧
      stage ends s (kempeSwap ends c α γ {u | u ∉ L m}) e α₀ δ n = stage ends s c e α₀ δ n := by
  by_cases hδ : ∃ v ∈ L m, Misses ends s c v (δ n)
  · obtain ⟨v, hv, hvδ⟩ := hδ
    have hTL := hL.stage_subset m le_rfl
    have hK : KempeClosed ends s c α γ {u | u ∉ L m} :=
      (hL.closed le_rfl).kempeClosed_compl hz₁ hz₂ hα hγ
    set c' := kempeSwap ends c α γ {u | u ∉ L m} with hc'def
    have hc' : ProperOn ends s c' := hc.kempeSwap hK
    have hAg : AgreeAt ends s c c' (L m) := agreeAt_kempeSwap_of_disjoint hK fun v hv h => h hv
    have hst : stage ends s c' e α₀ δ n = stage ends s c e α₀ δ n :=
      stage_eq_of_agree_adm hc hloop hadm hEU (hAg.mono hTL) n le_rfl
    obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
    refine ⟨hL.of_agree hc hloop hc' hst hAg ⟨z₀, hz₀, hz₀α⟩ hαδ ?_, hst⟩
    exact exitStart_of_earsIn hc hloop hc' (stage_closed n) (by rw [← hst]; exact stage_closed n)
      ⟨z₀, hz₀, hz₀α⟩ hαδ (hAg.mono hTL) (hAg.agreeIn.cols _ _)
      (earsIn_of_closed hTL (hL.closed le_rfl) (hTL hz₀) hv hz₀α hvδ)
  · push Not at hδ
    exact hL.swap_out hc hloop hadm hEU hαT hαδ hz₁ hz₂ hα hγ h1 h2
      (fun h => hδ z₁ hz₁ (h ▸ hα)) (fun h => hδ z₂ hz₂ (h ▸ hγ))
end M_GoldbergSeymour_LevelEars

section M_GoldbergSeymour_LevelCaseI
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V}
  {w : ℕ → V} {m : ℕ}
variable [ElemCloHyp ends s k e] [C7Hyp ends s k e]
theorem Adm.lower {j i : ℕ} (h : Adm ends s e c α₀ (j + 1)) : Adm ends s e c α₀ i :=
  Or.inr (h.resolve_left (by omega))
theorem Adm.of_agreeAt' {c' : ι → Fin k} {N M : ℕ} (hadm : Adm ends s e c α₀ N)
    (hA : AgreeAt ends s c c' (stage ends s c e α₀ δ M)) : Adm ends s e c' α₀ N := by
  rcases hadm with h | ⟨hα, h7⟩
  · exact Or.inl h
  have hends : endsSet ends e ⊆ stage ends s c e α₀ δ M := endsSet_subset_stage M
  refine Or.inr ⟨?_, ?_⟩
  · rcases hα with h | h
    · exact Or.inl ((hA.misses_iff (hends (by simp [endsSet])) α₀).mp h)
    · exact Or.inr ((hA.misses_iff (hends (by simp [endsSet])) α₀).mp h)
  · rw [clo_congr (stage_closed 0) (endsSet_subset_stage 0)
      (hA.mono (stage_mono (Nat.zero_le M)))]
    exact h7
theorem IsLevels.trunc (hL : IsLevels ends s c e α₀ δ n L w m) {m' : ℕ} (hm : m' ≤ m) :
    IsLevels ends s c e α₀ δ n L w m' :=
  ⟨hL.1, fun i hi => hL.2 i (by omega)⟩
theorem SameOn.trans {c₁ c₂ : ι → Fin k} {a b : Fin k} (h₁ : SameOn ends s c c₁ a b)
    (h₂ : SameOn ends s c₁ c₂ a b) : SameOn ends s c c₂ a b := by
  intro i hi hcol
  rcases hcol with h | h | h | h
  · have e1 := h₁ i hi (Or.inl h)
    exact e1.trans (h₂ i hi (Or.inl (e1 ▸ h)))
  · have e1 := h₁ i hi (Or.inr (Or.inl h))
    exact e1.trans (h₂ i hi (Or.inr (Or.inl (e1 ▸ h))))
  · have e2 := h₂ i hi (Or.inr (Or.inr (Or.inl h)))
    exact (h₁ i hi (Or.inr (Or.inr (Or.inl (e2.trans h))))).trans e2
  · have e2 := h₂ i hi (Or.inr (Or.inr (Or.inr h)))
    exact (h₁ i hi (Or.inr (Or.inr (Or.inr (e2.trans h))))).trans e2
set_option maxHeartbeats 1600000 in
theorem level_caseI [Fintype ι] (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hadm : Adm ends s e c α₀ (n + 1))
    (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    (hel : Elementary ends s c (L m))
    {α β : Fin k} (hα₀α : α₀ ≠ α) (hβδ : β ≠ δ n) {z : V} (hz : z ∈ L m)
    (hzα : Misses ends s c z α)
    {x₁ x₂ x₃ : ℕ → V} {g₁ g₂ g₃ : ℕ → ι} {m₁ m₂ m₃ : ℕ}
    (hE₁ : IsExit ends s c α β (L m) x₁ g₁ m₁) (hE₂ : IsExit ends s c α β (L m) x₂ g₂ m₂)
    (hE₃ : IsExit ends s c α β (L m) x₃ g₃ m₃) (h12 : x₁ m₁ ≠ x₂ m₂) (h13 : x₁ m₁ ≠ x₃ m₃)
    (h23 : x₂ m₂ ≠ x₃ m₃) {i₃ r₃ : ℕ} (hi₃ : i₃ < m) (hb₃i : x₃ 0 ∉ L i₃)
    (hb₃ : x₃ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃)
    (hb₃min : ∀ r' < r₃, x₃ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r')
    (hb₁ : x₁ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃)
    (hb₂ : x₂ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃)
    (helLev : ∀ σ' : ι → Fin k, ProperOn ends s σ' → Adm ends s e σ' α₀ (n + 1) → ∀ L' w',
      IsLevels ends s σ' e α₀ δ n L' w' (i₃ + 1) → Elementary ends s σ' (L' (i₃ + 1)))
    {γ : Fin k} (hγ : Misses ends s c (x₃ 0) γ) :
    ∃ σ : ι → Fin k, ProperOn ends s σ ∧ Adm ends s e σ α₀ (n + 1) ∧
      stage ends s σ e α₀ δ n = stage ends s c e α₀ δ n ∧
      IsLevels ends s σ e α₀ δ n
        (fun j => if j ≤ i₃ then L j else clo ends s σ (insert (w i₃) (L i₃))) w (i₃ + 1) ∧
      layer ends s σ (insert (w i₃) (L i₃)) r₃ = layer ends s c (insert (w i₃) (L i₃)) r₃ ∧
      (∀ v ∈ L m, v ≠ x₃ 0 → ∀ d, Misses ends s c v d ↔ Misses ends s σ v d) ∧
      x₃ 0 ∈ clo ends s σ (insert (w i₃) (L i₃)) ∧ Misses ends s σ (x₃ 0) β ∧ β ≠ α₀ ∧
      ∃ (y₁ y₂ y₃ : ℕ → V) (h₁ h₂ h₃ : ℕ → ι) (M₁ M₂ M₃ : ℕ),
        IsExit ends s σ β γ (clo ends s σ (insert (w i₃) (L i₃))) y₁ h₁ M₁ ∧
        IsExit ends s σ β γ (clo ends s σ (insert (w i₃) (L i₃))) y₂ h₂ M₂ ∧
        IsExit ends s σ β γ (clo ends s σ (insert (w i₃) (L i₃))) y₃ h₃ M₃ ∧
        y₁ M₁ = x₁ m₁ ∧ y₂ M₂ = x₂ m₂ ∧ y₃ M₃ = x₃ m₃ ∧ M₁ + M₂ + M₃ < m₁ + m₂ + m₃ ∧
        y₁ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r₃ ∧
        y₂ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r₃ := by
  set T := stage ends s c e α₀ δ n with hTdef
  set W := insert (w i₃) (L i₃) with hWdef
  have hTL : T ⊆ L m := hL.stage_subset m le_rfl
  have hcl : Closed ends s c (L m) := hL.closed le_rfl
  have hLi : L i₃ ⊆ L m := hL.mono hi₃.le le_rfl
  have hLsucc : L (i₃ + 1) = clo ends s c W := (hL.2 i₃ hi₃).2
  have hWL : ∀ r, layer ends s c W r ⊆ L m := fun r =>
    (layer_subset_clo W r).trans (hLsucc ▸ hL.mono (by omega) le_rfl)
  have hβ : ∀ v ∈ L m, ¬ Misses ends s c v β := hE₁.notMissing_snd hcl ⟨z, hz, hzα⟩
  have hb₃L : x₃ 0 ∈ L m := hE₃.start
  have hγβ : γ ≠ β := fun h => hβ _ hb₃L (h ▸ hγ)
  have hαβ : α ≠ β := fun h => hβ z hz (h ▸ hzα)
  have hβα₀ : β ≠ α₀ := by
    obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
    exact fun h => hβ z₀ (hTL hz₀) (h ▸ hz₀α)
  have hb₃T : x₃ 0 ∉ T := fun h => hb₃i (hL.stage_subset i₃ hi₃.le h)
  have hγα₀ : α₀ ≠ γ := by
    intro h
    obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
    exact hel z₀ (hTL hz₀) _ hb₃L (fun h' => hb₃T (h' ▸ hz₀)) α₀ hz₀α (h ▸ hγ)

  have eqEnd : ∀ {y y' : ℕ → V} {h h' : ℕ → ι} {M M' : ℕ}, IsExit ends s c α β (L m) y h M →
      IsExit ends s c α β (L m) y' h' M' → y 0 = y' 0 → y M = y' M' := fun hE hE' h0 =>
    hE.eq_end_of_eq_start hc hcl ⟨z, hz, hzα⟩ hE' h0

  obtain ⟨hL₁, hst₁⟩ := hL.swap_out' hc hloop hadm.lower hEU hαT hαδ hz hb₃L hzα hγ hα₀α hγα₀
  have hK₁ : KempeClosed ends s c α γ {u | u ∉ L m} := hcl.kempeClosed_compl hz hb₃L hzα hγ
  set c₁ := kempeSwap ends c α γ {u | u ∉ L m} with hc₁def
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hAg₁ : AgreeAt ends s c c₁ (L m) := agreeAt_kempeSwap_of_disjoint hK₁ fun v hv h => h hv
  have hE₁' := hE₁.swap_out hcl hz hzα hb₃L hγ hαβ hγβ
  have hE₂' := hE₂.swap_out hcl hz hzα hb₃L hγ hαβ hγβ
  have hE₃' := hE₃.swap_out hcl hz hzα hb₃L hγ hαβ hγβ
  have hγ₁ : Misses ends s c₁ (x₃ 0) γ := (hAg₁.misses_iff hb₃L γ).mp hγ

  have hK₂ : KempeClosed ends s c₁ γ β (pathSet x₃ m₃) :=
    hE₃'.path.kempeClosed hc₁ hE₃'.one_le (Or.inl hγ₁) hE₃'.last
  set σ := kempeSwap ends c₁ γ β (pathSet x₃ m₃) with hσdef
  have hσ : ProperOn ends s σ := hc₁.kempeSwap hK₂
  have pathL : ∀ v ∈ L m, v ∈ pathSet x₃ m₃ → v = x₃ 0 := by
    intro v hv hvP
    obtain ⟨l, hl, rfl⟩ := mem_pathSet.mp hvP
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rfl
    · exact absurd hv (hE₃.out l hl0 hl)
  have hx0P : x₃ 0 ∈ pathSet x₃ m₃ := mem_pathSet.mpr ⟨0, Nat.zero_le _, rfl⟩
  have hAg₂ : AgreeAt ends s c₁ σ ((L m).erase (x₃ 0)) := by
    intro i hi v hv hI
    obtain ⟨hvx, hvL⟩ := mem_erase.mp hv
    by_cases hcol : c₁ i = γ ∨ c₁ i = β
    · by_cases h1 : (ends i).1 ∈ pathSet x₃ m₃
      · exfalso
        have h2 := (hK₂ i hi hcol).mp h1
        have hvP : v ∈ pathSet x₃ m₃ := by
          rcases hI with h | h
          · exact h ▸ h1
          · exact h ▸ h2
        exact hvx (pathL v hvL hvP)
      · exact (kempeSwap_of_first_notMem h1).symm
    · push Not at hcol
      exact (kempeSwap_eq_of_ne hcol.1 hcol.2).symm
  have hAgIn₂ : AgreeIn ends s c₁ σ (L m) := by
    intro i hi h1 h2
    by_cases hcol : c₁ i = γ ∨ c₁ i = β
    · by_cases hP1 : (ends i).1 ∈ pathSet x₃ m₃
      · exfalso
        have hP2 := (hK₂ i hi hcol).mp hP1
        exact hloop i ((pathL _ h1 hP1).trans (pathL _ h2 hP2).symm)
      · exact (kempeSwap_of_first_notMem hP1).symm
    · push Not at hcol
      exact (kempeSwap_eq_of_ne hcol.1 hcol.2).symm
  have agZ : ∀ Z : Finset V, Z ⊆ L m → x₃ 0 ∉ Z → AgreeAt ends s c σ Z := fun Z hZ hxZ =>
    hAg₁.trans hAg₂ Z hZ (fun v hv => mem_erase.mpr ⟨fun h => hxZ (h ▸ hv), hZ hv⟩)
  have hAgT : AgreeAt ends s c σ T := agZ T hTL hb₃T
  have hstσ : stage ends s σ e α₀ δ n = T := stage_eq_of_agree_adm hc hloop hadm.lower hEU hAgT n le_rfl
  have hadmσ : Adm ends s e σ α₀ (n + 1) := hadm.of_agreeAt' hAgT
  have hclT' : Closed ends s σ T := by rw [← hstσ]; exact stage_closed n

  have hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ), IsExit ends s σ α₀ (δ n) T y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ), IsExit ends s c α₀ (δ n) T y₁ h₁ M₁ ∧
        y₁ 0 = y 0 := by
    by_cases hδ : ∃ v ∈ L m, Misses ends s c v (δ n)
    · obtain ⟨v, hv, hvδ⟩ := hδ
      obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
      exact exitStart_of_earsIn hc hloop hσ (stage_closed n) hclT' ⟨z₀, hz₀, hz₀α⟩ hαδ hAgT
        ((hAg₁.agreeIn.trans hAgIn₂).cols _ _)
        (earsIn_of_closed hTL hcl (hTL hz₀) hv hz₀α hvδ)
    · push Not at hδ
      have hS₁ : SameOn ends s c c₁ α₀ (δ n) :=
        sameOn_kempeSwap _ hα₀α hγα₀ (fun h => hδ z hz (h ▸ hzα))
          (fun h => hδ _ hb₃L (h ▸ hγ))
      have hS₂ : SameOn ends s c₁ σ α₀ (δ n) :=
        sameOn_kempeSwap _ hγα₀ hβα₀.symm (fun h => hδ _ hb₃L (h ▸ hγ)) hβδ.symm
      exact fun y h M hE => ⟨y, h, M, hE.of_sameOn (hS₁.trans hS₂).symm, rfl⟩

  have hLσ : IsLevels ends s σ e α₀ δ n L w i₃ :=
    (hL.trunc hi₃.le).of_agree hc hloop hσ hstσ (agZ _ hLi hb₃i) hαT hαδ hEx
  have hstep : EarStep ends s σ α₀ (δ n) (stage ends s σ e α₀ δ n) (L i₃) (w i₃) := by
    rw [hstσ]
    exact (hL.2 i₃ hi₃).1.of_agree hc hloop hσ (hL.stage_subset i₃ hi₃.le) (stage_closed n)
      hclT' (agZ _ hLi hb₃i) hαT hαδ hEx
  set T' := clo ends s σ W with hT'def
  have hL' : IsLevels ends s σ e α₀ δ n (fun j => if j ≤ i₃ then L j else T') w (i₃ + 1) := by
    refine ⟨by simp only [if_pos (Nat.zero_le _)]; rw [hstσ, hL.1], fun j hj => ?_⟩
    rcases Nat.lt_or_ge j i₃ with hji | hji
    · obtain ⟨hs, he'⟩ := hLσ.2 j hji
      simp only [if_pos hji.le, if_pos (show j + 1 ≤ i₃ by omega)]
      exact ⟨hs, he'⟩
    · obtain rfl : j = i₃ := by omega
      simp only [if_pos le_rfl, if_neg (show ¬ j + 1 ≤ j by omega)]
      exact ⟨hstep, rfl⟩

  have hlay : layer ends s σ W r₃ = layer ends s c W r₃ := by
    rcases Nat.eq_zero_or_pos r₃ with h0 | hr
    · rw [h0]; rfl
    · have hA : AgreeAt ends s c σ (layer ends s c W (r₃ - 1)) :=
        agZ _ (hWL _) (hb₃min _ (by omega))
      exact layer_congr hA r₃ (by omega)
  have hlayT' : layer ends s c W r₃ ⊆ T' := hlay ▸ layer_subset_clo W r₃
  have hb₃T' : x₃ 0 ∈ T' := hlayT' hb₃
  have hb₁T' : x₁ 0 ∈ T' := hlayT' hb₁
  have hb₂T' : x₂ 0 ∈ T' := hlayT' hb₂
  have hβσ : Misses ends s σ (x₃ 0) β := by
    rw [misses_kempeSwap_of_mem_iff hK₂ hx0P, Equiv.swap_apply_right]; exact hγ₁

  have hmissσ : ∀ v ∈ L m, v ≠ x₃ 0 → ∀ d, Misses ends s c v d ↔ Misses ends s σ v d := by
    intro v hv hvx d
    have hA : AgreeAt ends s c σ {v} := agZ {v} (by simpa using hv) (by simpa using hvx.symm)
    exact hA.misses_iff (mem_singleton_self v) d

  have avoid : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α β (L m) y h M →
      IsExit ends s c₁ γ β (L m) y h M → y M ≠ x₃ m₃ → ∀ l ≤ M, y l ∉ pathSet x₃ m₃ := by
    intro y h M hE hE' hne l hl hP
    have h0P := (hE'.path.mem_iff_of_closed hK₂ l hl).mp hP
    exact hne (eqEnd hE hE₃ (pathL _ hE.start h0P))
  have hP₁ : IsChainPath ends s σ γ β x₁ g₁ m₁ := hE₁'.path.kempeSwap_same _
  have hP₂ : IsChainPath ends s σ γ β x₂ g₂ m₂ := hE₂'.path.kempeSwap_same _
  have hP₃ : IsChainPath ends s σ γ β x₃ g₃ m₃ := hE₃'.path.kempeSwap_same _
  have ha₁ : MissAB ends s σ γ β (x₁ m₁) := hE₁'.last.kempeSwap hK₂
  have ha₂ : MissAB ends s σ γ β (x₂ m₂) := hE₂'.last.kempeSwap hK₂
  have ha₃ : MissAB ends s σ γ β (x₃ m₃) := hE₃'.last.kempeSwap hK₂

  have helT' : Elementary ends s σ T' := by
    have := helLev σ hσ hadmσ _ w hL'
    simpa using this
  have hclT'' : Closed ends s σ T' := clo_closed W
  have outT : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α β (L m) y h M →
      y M ∉ L m := fun hE => hE.out _ hE.one_le le_rfl

  have hnone : x₁ m₁ ∉ T' ∧ x₂ m₂ ∉ T' ∧ x₃ m₃ ∉ T' := by
    have key : ∀ a, a ∈ T' → a ≠ x₃ 0 → MissAB ends s σ γ β a →
        x₁ m₁ ∈ T' ∧ x₂ m₂ ∈ T' ∧ x₃ m₃ ∈ T' := by
      intro a ha hax ham
      rcases ham with haγ | haβ
      · have hK : KempeClosed ends s σ γ β {u | u ∈ T'} :=
          hclT''.kempeClosed ha hb₃T' haγ hβσ
        exact ⟨(hP₁.mem_iff_of_closed hK m₁ le_rfl).mpr hb₁T',
          (hP₂.mem_iff_of_closed hK m₂ le_rfl).mpr hb₂T',
          (hP₃.mem_iff_of_closed hK m₃ le_rfl).mpr hb₃T'⟩
      · exact absurd hβσ (helT' a ha _ hb₃T' hax β haβ)
    have hne₃ : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α β (L m) y h M →
        y M ≠ x₃ 0 := fun hE h => outT hE (h ▸ hb₃L)
    have all3 : x₁ m₁ ∈ T' ∧ x₂ m₂ ∈ T' ∧ x₃ m₃ ∈ T' → False := fun ⟨i1, i2, i3⟩ =>
      not_three_missAB helT' i1 i2 i3 h12 h13 h23 ha₁ ha₂ ha₃
    refine ⟨fun h => all3 (key _ h (hne₃ hE₁) ha₁), fun h => all3 (key _ h (hne₃ hE₂) ha₂),
      fun h => all3 (key _ h (hne₃ hE₃) ha₃)⟩

  have second : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α β (L m) y h M →
      IsExit ends s c₁ γ β (L m) y h M → y M ≠ x₃ m₃ → y 0 ∈ T' → y 1 ∈ T' := by
    intro y h M hE hE' hne h0
    by_contra hout
    have hJ := hE.path.joins 1 le_rfl hE.one_le
    simp only [Nat.sub_self] at hJ
    have hb : IsBoundary ends T' (h 1) := hJ.symm.isBoundary h0 hout
    have hcolc : c (h 1) = β := hE.first_colour hcl ⟨z, hz, hzα⟩
    have hcol₁ : c₁ (h 1) = β := by
      rw [← hAg₁ _ (hE.path.mem 1 le_rfl hE.one_le) _ hE.start hJ.symm.incident_left]
      exact hcolc
    have hfirst : (ends (h 1)).1 ∉ pathSet x₃ m₃ := by
      rcases hJ with ⟨e1, _⟩ | ⟨e1, _⟩
      · rw [e1]; exact avoid hE hE' hne 1 hE.one_le
      · rw [e1]; exact avoid hE hE' hne 0 (Nat.zero_le _)
    have hcolσ : σ (h 1) = β := by rw [hσdef, kempeSwap_of_first_notMem hfirst, hcol₁]
    exact hclT'' _ (hE.path.mem 1 le_rfl hE.one_le) hb _ hb₃T' (by rw [hcolσ]; exact hβσ)
  have hy₁1 := second hE₁ hE₁' h13 hb₁T'
  have hy₂1 := second hE₂ hE₂' h23 hb₂T'

  obtain ⟨l₁, hl₁, hl₁T, hlast₁, hF₁⟩ := exists_exit_suffix hP₁ hb₁T' hnone.1 ha₁
  obtain ⟨l₂, hl₂, hl₂T, hlast₂, hF₂⟩ := exists_exit_suffix hP₂ hb₂T' hnone.2.1 ha₂
  obtain ⟨l₃, hl₃, -, -, hF₃⟩ := exists_exit_suffix hP₃ hb₃T' hnone.2.2 ha₃
  have hl₁1 : 1 ≤ l₁ := by
    by_contra h0
    exact hlast₁ 1 (by omega) hE₁.one_le hy₁1
  have hl₂1 : 1 ≤ l₂ := by
    by_contra h0
    exact hlast₂ 1 (by omega) hE₂.one_le hy₂1
  have sw : ∀ {x : ℕ → V} {g : ℕ → ι} {M : ℕ}, IsExit ends s σ γ β T' x g M →
      IsExit ends s σ β γ T' x g M := fun hF =>
    ⟨hF.one_le, hF.path.symm, hF.start, hF.out, hF.last.symm⟩
  have e₁ : x₁ (l₁ + (m₁ - l₁)) = x₁ m₁ := by rw [show l₁ + (m₁ - l₁) = m₁ by omega]
  have e₂ : x₂ (l₂ + (m₂ - l₂)) = x₂ m₂ := by rw [show l₂ + (m₂ - l₂) = m₂ by omega]
  have e₃ : x₃ (l₃ + (m₃ - l₃)) = x₃ m₃ := by rw [show l₃ + (m₃ - l₃) = m₃ by omega]
  have outlay : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α β (L m) y h M →
      ∀ l, 1 ≤ l → l ≤ M → y l ∉ layer ends s c W r₃ := fun hE l h1 h2 hl =>
    hE.out l h1 h2 (hWL r₃ hl)
  refine ⟨σ, hσ, hadmσ, hstσ, hL', hlay, hmissσ, hb₃T', hβσ, hβα₀, _, _, _, _, _, _,
    m₁ - l₁, m₂ - l₂, m₃ - l₃, sw hF₁, sw hF₂, sw hF₃, e₁, e₂, e₃, by omega, ?_, ?_⟩
  · simpa using outlay hE₁ l₁ hl₁1 hl₁.le
  · simpa using outlay hE₂ l₂ hl₂1 hl₂.le
end M_GoldbergSeymour_LevelCaseI

section M_GoldbergSeymour_LevelCaseII
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V}
  {w : ℕ → V} {m : ℕ}
variable [ElemCloHyp ends s k e] [C7Hyp ends s k e]
set_option maxHeartbeats 1600000 in
theorem level_caseII [Fintype ι] (hc : ProperOn ends s c) (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hadm : Adm ends s e c α₀ (n + 1))
    (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hαT : ∃ z ∈ stage ends s c e α₀ δ n, Misses ends s c z α₀) (hαδ : α₀ ≠ δ n)
    (hel : Elementary ends s c (L m))
    {α : Fin k} (hα₀α : α₀ ≠ α) {z : V} (hz : z ∈ L m)
    (hzα : Misses ends s c z α)
    {x₁ x₃ : ℕ → V} {g₁ g₃ : ℕ → ι} {m₁ m₃ : ℕ}
    (hE₁ : IsExit ends s c α (δ n) (L m) x₁ g₁ m₁) (hE₃ : IsExit ends s c α (δ n) (L m) x₃ g₃ m₃)
    (h13 : x₁ m₁ ≠ x₃ m₃) {i₃ r₃ : ℕ} (hi₃ : i₃ < m) (hb₃i : x₃ 0 ∉ L i₃)
    (hb₃ : x₃ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃)
    (hb₃min : ∀ r' < r₃, x₃ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r')
    (hb₁ : x₁ 0 ∈ layer ends s c (insert (w i₃) (L i₃)) r₃)
    (helLev : ∀ σ' : ι → Fin k, ProperOn ends s σ' → Adm ends s e σ' α₀ (n + 1) → ∀ L' w',
      IsLevels ends s σ' e α₀ δ n L' w' (i₃ + 1) → Elementary ends s σ' (L' (i₃ + 1)))
    {γ : Fin k} (hγ : Misses ends s c (x₃ 0) γ)
    (hEx : ∀ (y : ℕ → V) (h : ℕ → ι) (M : ℕ),
      IsExit ends s (kempeSwap ends (kempeSwap ends c α γ {u | u ∉ L m}) γ (δ n)
        (pathSet x₃ m₃)) α₀ (δ n) (stage ends s c e α₀ δ n) y h M →
      ∃ (y₁ : ℕ → V) (h₁ : ℕ → ι) (M₁ : ℕ),
        IsExit ends s c α₀ (δ n) (stage ends s c e α₀ δ n) y₁ h₁ M₁ ∧ y₁ 0 = y 0) :
    ∃ σ : ι → Fin k, ProperOn ends s σ ∧ Adm ends s e σ α₀ (n + 1) ∧
      stage ends s σ e α₀ δ n = stage ends s c e α₀ δ n ∧
      IsLevels ends s σ e α₀ δ n
        (fun j => if j ≤ i₃ then L j else clo ends s σ (insert (w i₃) (L i₃))) w (i₃ + 1) ∧
      layer ends s σ (insert (w i₃) (L i₃)) r₃ = layer ends s c (insert (w i₃) (L i₃)) r₃ ∧
      (∀ v ∈ L m, v ≠ x₃ 0 → ∀ d, Misses ends s c v d ↔ Misses ends s σ v d) ∧
      x₃ 0 ∈ clo ends s σ (insert (w i₃) (L i₃)) ∧ Misses ends s σ (x₃ 0) (δ n) ∧
      ∃ (y₁ y₃ : ℕ → V) (h₁ h₃ : ℕ → ι) (M₁ M₃ : ℕ),
        IsExit ends s σ (δ n) γ (clo ends s σ (insert (w i₃) (L i₃))) y₁ h₁ M₁ ∧
        IsExit ends s σ (δ n) γ (clo ends s σ (insert (w i₃) (L i₃))) y₃ h₃ M₃ ∧
        y₁ M₁ = x₁ m₁ ∧ y₃ M₃ = x₃ m₃ ∧
        y₁ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r₃ ∧
        (y₃ 0 = x₃ 0 ∨ y₃ 0 ∉ layer ends s c (insert (w i₃) (L i₃)) r₃) := by
  set T := stage ends s c e α₀ δ n with hTdef
  set W := insert (w i₃) (L i₃) with hWdef
  have hTL : T ⊆ L m := hL.stage_subset m le_rfl
  have hcl : Closed ends s c (L m) := hL.closed le_rfl
  have hLi : L i₃ ⊆ L m := hL.mono hi₃.le le_rfl
  have hLsucc : L (i₃ + 1) = clo ends s c W := (hL.2 i₃ hi₃).2
  have hWL : ∀ r, layer ends s c W r ⊆ L m := fun r =>
    (layer_subset_clo W r).trans (hLsucc ▸ hL.mono (by omega) le_rfl)
  have hβ : ∀ v ∈ L m, ¬ Misses ends s c v (δ n) := hE₁.notMissing_snd hcl ⟨z, hz, hzα⟩
  have hb₃L : x₃ 0 ∈ L m := hE₃.start
  have hγβ : γ ≠ δ n := fun h => hβ _ hb₃L (h ▸ hγ)
  have hαβ : α ≠ δ n := fun h => hβ z hz (h ▸ hzα)
  have hb₃T : x₃ 0 ∉ T := fun h => hb₃i (hL.stage_subset i₃ hi₃.le h)
  have hγα₀ : α₀ ≠ γ := by
    intro h
    obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
    exact hel z₀ (hTL hz₀) _ hb₃L (fun h' => hb₃T (h' ▸ hz₀)) α₀ hz₀α (h ▸ hγ)

  have eqEnd : ∀ {y y' : ℕ → V} {h h' : ℕ → ι} {M M' : ℕ}, IsExit ends s c α (δ n) (L m) y h M →
      IsExit ends s c α (δ n) (L m) y' h' M' → y 0 = y' 0 → y M = y' M' := fun hE hE' h0 =>
    hE.eq_end_of_eq_start hc hcl ⟨z, hz, hzα⟩ hE' h0

  obtain ⟨hL₁, hst₁⟩ := hL.swap_out' hc hloop hadm.lower hEU hαT hαδ hz hb₃L hzα hγ hα₀α hγα₀
  have hK₁ : KempeClosed ends s c α γ {u | u ∉ L m} := hcl.kempeClosed_compl hz hb₃L hzα hγ
  set c₁ := kempeSwap ends c α γ {u | u ∉ L m} with hc₁def
  have hc₁ : ProperOn ends s c₁ := hc.kempeSwap hK₁
  have hAg₁ : AgreeAt ends s c c₁ (L m) := agreeAt_kempeSwap_of_disjoint hK₁ fun v hv h => h hv
  have hE₁' := hE₁.swap_out hcl hz hzα hb₃L hγ hαβ hγβ
  have hE₃' := hE₃.swap_out hcl hz hzα hb₃L hγ hαβ hγβ
  have hγ₁ : Misses ends s c₁ (x₃ 0) γ := (hAg₁.misses_iff hb₃L γ).mp hγ

  have hK₂ : KempeClosed ends s c₁ γ (δ n) (pathSet x₃ m₃) :=
    hE₃'.path.kempeClosed hc₁ hE₃'.one_le (Or.inl hγ₁) hE₃'.last
  set σ := kempeSwap ends c₁ γ (δ n) (pathSet x₃ m₃) with hσdef
  have hσ : ProperOn ends s σ := hc₁.kempeSwap hK₂
  have pathL : ∀ v ∈ L m, v ∈ pathSet x₃ m₃ → v = x₃ 0 := by
    intro v hv hvP
    obtain ⟨l, hl, rfl⟩ := mem_pathSet.mp hvP
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rfl
    · exact absurd hv (hE₃.out l hl0 hl)
  have hx0P : x₃ 0 ∈ pathSet x₃ m₃ := mem_pathSet.mpr ⟨0, Nat.zero_le _, rfl⟩
  have hAg₂ : AgreeAt ends s c₁ σ ((L m).erase (x₃ 0)) := by
    intro i hi v hv hI
    obtain ⟨hvx, hvL⟩ := mem_erase.mp hv
    by_cases hcol : c₁ i = γ ∨ c₁ i = δ n
    · by_cases h1 : (ends i).1 ∈ pathSet x₃ m₃
      · exfalso
        have h2 := (hK₂ i hi hcol).mp h1
        have hvP : v ∈ pathSet x₃ m₃ := by
          rcases hI with h | h
          · exact h ▸ h1
          · exact h ▸ h2
        exact hvx (pathL v hvL hvP)
      · exact (kempeSwap_of_first_notMem h1).symm
    · push Not at hcol
      exact (kempeSwap_eq_of_ne hcol.1 hcol.2).symm
  have hAgIn₂ : AgreeIn ends s c₁ σ (L m) := by
    intro i hi h1 h2
    by_cases hcol : c₁ i = γ ∨ c₁ i = δ n
    · by_cases hP1 : (ends i).1 ∈ pathSet x₃ m₃
      · exfalso
        have hP2 := (hK₂ i hi hcol).mp hP1
        exact hloop i ((pathL _ h1 hP1).trans (pathL _ h2 hP2).symm)
      · exact (kempeSwap_of_first_notMem hP1).symm
    · push Not at hcol
      exact (kempeSwap_eq_of_ne hcol.1 hcol.2).symm
  have agZ : ∀ Z : Finset V, Z ⊆ L m → x₃ 0 ∉ Z → AgreeAt ends s c σ Z := fun Z hZ hxZ =>
    hAg₁.trans hAg₂ Z hZ (fun v hv => mem_erase.mpr ⟨fun h => hxZ (h ▸ hv), hZ hv⟩)
  have hAgT : AgreeAt ends s c σ T := agZ T hTL hb₃T
  have hstσ : stage ends s σ e α₀ δ n = T := stage_eq_of_agree_adm hc hloop hadm.lower hEU hAgT n le_rfl
  have hadmσ : Adm ends s e σ α₀ (n + 1) := hadm.of_agreeAt' hAgT
  have hclT' : Closed ends s σ T := by rw [← hstσ]; exact stage_closed n

  have hLσ : IsLevels ends s σ e α₀ δ n L w i₃ :=
    (hL.trunc hi₃.le).of_agree hc hloop hσ hstσ (agZ _ hLi hb₃i) hαT hαδ hEx
  have hstep : EarStep ends s σ α₀ (δ n) (stage ends s σ e α₀ δ n) (L i₃) (w i₃) := by
    rw [hstσ]
    exact (hL.2 i₃ hi₃).1.of_agree hc hloop hσ (hL.stage_subset i₃ hi₃.le) (stage_closed n)
      hclT' (agZ _ hLi hb₃i) hαT hαδ hEx
  set T' := clo ends s σ W with hT'def
  have hL' : IsLevels ends s σ e α₀ δ n (fun j => if j ≤ i₃ then L j else T') w (i₃ + 1) := by
    refine ⟨by simp only [if_pos (Nat.zero_le _)]; rw [hstσ, hL.1], fun j hj => ?_⟩
    rcases Nat.lt_or_ge j i₃ with hji | hji
    · obtain ⟨hs, he'⟩ := hLσ.2 j hji
      simp only [if_pos hji.le, if_pos (show j + 1 ≤ i₃ by omega)]
      exact ⟨hs, he'⟩
    · obtain rfl : j = i₃ := by omega
      simp only [if_pos le_rfl, if_neg (show ¬ j + 1 ≤ j by omega)]
      exact ⟨hstep, rfl⟩

  have hlay : layer ends s σ W r₃ = layer ends s c W r₃ := by
    rcases Nat.eq_zero_or_pos r₃ with h0 | hr
    · rw [h0]; rfl
    · have hA : AgreeAt ends s c σ (layer ends s c W (r₃ - 1)) :=
        agZ _ (hWL _) (hb₃min _ (by omega))
      exact layer_congr hA r₃ (by omega)
  have hlayT' : layer ends s c W r₃ ⊆ T' := hlay ▸ layer_subset_clo W r₃
  have hb₃T' : x₃ 0 ∈ T' := hlayT' hb₃
  have hb₁T' : x₁ 0 ∈ T' := hlayT' hb₁
  have hβσ : Misses ends s σ (x₃ 0) (δ n) := by
    rw [misses_kempeSwap_of_mem_iff hK₂ hx0P, Equiv.swap_apply_right]; exact hγ₁

  have hmissσ : ∀ v ∈ L m, v ≠ x₃ 0 → ∀ d, Misses ends s c v d ↔ Misses ends s σ v d := by
    intro v hv hvx d
    have hA : AgreeAt ends s c σ {v} := agZ {v} (by simpa using hv) (by simpa using hvx.symm)
    exact hA.misses_iff (mem_singleton_self v) d

  have avoid : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α (δ n) (L m) y h M →
      IsExit ends s c₁ γ (δ n) (L m) y h M → y M ≠ x₃ m₃ → ∀ l ≤ M, y l ∉ pathSet x₃ m₃ := by
    intro y h M hE hE' hne l hl hP
    have h0P := (hE'.path.mem_iff_of_closed hK₂ l hl).mp hP
    exact hne (eqEnd hE hE₃ (pathL _ hE.start h0P))
  have hP₁ : IsChainPath ends s σ γ (δ n) x₁ g₁ m₁ := hE₁'.path.kempeSwap_same _
  have hP₃ : IsChainPath ends s σ γ (δ n) x₃ g₃ m₃ := hE₃'.path.kempeSwap_same _
  have ha₁ : MissAB ends s σ γ (δ n) (x₁ m₁) := hE₁'.last.kempeSwap hK₂
  have ha₃ : MissAB ends s σ γ (δ n) (x₃ m₃) := hE₃'.last.kempeSwap hK₂
  have helT' : Elementary ends s σ T' := by
    have := helLev σ hσ hadmσ _ w hL'
    simpa using this
  have hclT'' : Closed ends s σ T' := clo_closed W
  have outT : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α (δ n) (L m) y h M →
      y M ∉ L m := fun hE => hE.out _ hE.one_le le_rfl
  have hne₃ : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α (δ n) (L m) y h M →
      y M ≠ x₃ 0 := fun hE h => outT hE (h ▸ hb₃L)
  have hb₃m : MissAB ends s σ γ (δ n) (x₃ 0) := Or.inr hβσ
  have hnone : x₁ m₁ ∉ T' ∧ x₃ m₃ ∉ T' := by
    have key : ∀ a, a ∈ T' → a ≠ x₃ 0 → MissAB ends s σ γ (δ n) a →
        x₁ m₁ ∈ T' ∧ x₃ m₃ ∈ T' := by
      intro a ha hax ham
      rcases ham with haγ | haβ
      · have hK : KempeClosed ends s σ γ (δ n) {u | u ∈ T'} :=
          hclT''.kempeClosed ha hb₃T' haγ hβσ
        exact ⟨(hP₁.mem_iff_of_closed hK m₁ le_rfl).mpr hb₁T',
          (hP₃.mem_iff_of_closed hK m₃ le_rfl).mpr hb₃T'⟩
      · exact absurd hβσ (helT' a ha _ hb₃T' hax (δ n) haβ)
    have all2 : x₁ m₁ ∈ T' ∧ x₃ m₃ ∈ T' → False := fun ⟨i1, i3⟩ =>
      not_three_missAB helT' hb₃T' i1 i3 (hne₃ hE₁).symm (hne₃ hE₃).symm h13 hb₃m ha₁ ha₃
    exact ⟨fun h => all2 (key _ h (hne₃ hE₁) ha₁), fun h => all2 (key _ h (hne₃ hE₃) ha₃)⟩

  have hy₁1 : x₁ 1 ∈ T' := by
    by_contra hout
    have hJ := hE₁.path.joins 1 le_rfl hE₁.one_le
    simp only [Nat.sub_self] at hJ
    have hb : IsBoundary ends T' (g₁ 1) := hJ.symm.isBoundary hb₁T' hout
    have hcolc : c (g₁ 1) = δ n := hE₁.first_colour hcl ⟨z, hz, hzα⟩
    have hcol₁ : c₁ (g₁ 1) = δ n := by
      rw [← hAg₁ _ (hE₁.path.mem 1 le_rfl hE₁.one_le) _ hE₁.start hJ.symm.incident_left]
      exact hcolc
    have hfirst : (ends (g₁ 1)).1 ∉ pathSet x₃ m₃ := by
      rcases hJ with ⟨e1, _⟩ | ⟨e1, _⟩
      · rw [e1]; exact avoid hE₁ hE₁' h13 1 hE₁.one_le
      · rw [e1]; exact avoid hE₁ hE₁' h13 0 (Nat.zero_le _)
    have hcolσ : σ (g₁ 1) = δ n := by rw [hσdef, kempeSwap_of_first_notMem hfirst, hcol₁]
    exact hclT'' _ (hE₁.path.mem 1 le_rfl hE₁.one_le) hb _ hb₃T' (by rw [hcolσ]; exact hβσ)
  obtain ⟨l₁, hl₁, hl₁T, hlast₁, hF₁⟩ := exists_exit_suffix hP₁ hb₁T' hnone.1 ha₁
  obtain ⟨l₃, hl₃, -, -, hF₃⟩ := exists_exit_suffix hP₃ hb₃T' hnone.2 ha₃
  have hl₁1 : 1 ≤ l₁ := by
    by_contra h0
    exact hlast₁ 1 (by omega) hE₁.one_le hy₁1
  have sw : ∀ {x : ℕ → V} {g : ℕ → ι} {M : ℕ}, IsExit ends s σ γ (δ n) T' x g M →
      IsExit ends s σ (δ n) γ T' x g M := fun hF =>
    ⟨hF.one_le, hF.path.symm, hF.start, hF.out, hF.last.symm⟩
  have e₁ : x₁ (l₁ + (m₁ - l₁)) = x₁ m₁ := by rw [show l₁ + (m₁ - l₁) = m₁ by omega]
  have e₃ : x₃ (l₃ + (m₃ - l₃)) = x₃ m₃ := by rw [show l₃ + (m₃ - l₃) = m₃ by omega]
  have outlay : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ}, IsExit ends s c α (δ n) (L m) y h M →
      ∀ l, 1 ≤ l → l ≤ M → y l ∉ layer ends s c W r₃ := fun hE l h1 h2 hl =>
    hE.out l h1 h2 (hWL r₃ hl)
  refine ⟨σ, hσ, hadmσ, hstσ, hL', hlay, hmissσ, hb₃T', hβσ, _, _, _, _, m₁ - l₁, m₃ - l₃,
    sw hF₁, sw hF₃, e₁, e₃, ?_, ?_⟩
  · simpa using outlay hE₁ l₁ hl₁1 hl₁.le
  · rcases Nat.eq_zero_or_pos l₃ with h0 | hpos
    · left; simp [h0]
    · right; simpa using outlay hE₃ l₃ hpos hl₃.le
end M_GoldbergSeymour_LevelCaseII

section M_GoldbergSeymour_LevelOrder
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
  {c : ι → Fin k} {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V}
  {w : ℕ → V} {m : ℕ}
variable [ElemCloHyp ends s k e] [C7Hyp ends s k e]
def LPre (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α₀ : Fin k)
    (δ : ℕ → Fin k) (n : ℕ) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) (v b : V) : Prop :=
  (b ∈ stage ends s c e α₀ δ n → v ∈ stage ends s c e α₀ δ n) ∧
    ∀ t < m, ∀ r, b ∈ layer ends s c (insert (w t) (L t)) r →
      v ∈ layer ends s c (insert (w t) (L t)) r
theorem LPre.refl (v : V) : LPre ends s c e α₀ δ n L w m v v :=
  ⟨id, fun _ _ _ h => h⟩
theorem LPre.trans {u v b : V} (h₁ : LPre ends s c e α₀ δ n L w m u v)
    (h₂ : LPre ends s c e α₀ δ n L w m v b) : LPre ends s c e α₀ δ n L w m u b :=
  ⟨fun h => h₁.1 (h₂.1 h), fun t ht r hb => h₁.2 t ht r (h₂.2 t ht r hb)⟩
theorem IsLevels.layer_subset_succ (hL : IsLevels ends s c e α₀ δ n L w m) {t : ℕ} (ht : t < m)
    (r : ℕ) : layer ends s c (insert (w t) (L t)) r ⊆ L (t + 1) := by
  rw [(hL.2 t ht).2]; exact layer_subset_clo _ r
theorem IsLevels.subset_layer (hL : IsLevels ends s c e α₀ δ n L w m) {i t : ℕ} (hit : i ≤ t)
    (htm : t ≤ m) (r : ℕ) : L i ⊆ layer ends s c (insert (w t) (L t)) r :=
  (hL.mono hit htm).trans ((subset_insert _ _).trans (GoldbergSeymour.subset_layer _ r))
theorem LPre.iff_layer (hL : IsLevels ends s c e α₀ δ n L w m) {i r : ℕ} (hi : i < m) {b : V}
    (hbi : b ∉ L i) (hb : b ∈ layer ends s c (insert (w i) (L i)) r)
    (hbmin : ∀ r' < r, b ∉ layer ends s c (insert (w i) (L i)) r') (v : V) :
    LPre ends s c e α₀ δ n L w m v b ↔ v ∈ layer ends s c (insert (w i) (L i)) r := by
  constructor
  · intro h; exact h.2 i hi r hb
  · intro hv
    refine ⟨fun h => absurd (hL.stage_subset i hi.le h) hbi, fun t ht r' hb' => ?_⟩
    rcases Nat.lt_trichotomy t i with hti | rfl | hti
    · exact absurd ((hL.mono (by omega) hi.le) (hL.layer_subset_succ ht r' hb')) hbi
    · rcases Nat.lt_or_ge r' r with hr | hr
      · exact absurd hb' (hbmin r' hr)
      · exact layer_mono _ hr hv
    · exact hL.subset_layer (by omega) ht.le r' (hL.layer_subset_succ hi r hv)
theorem LPre.iff_stage (hL : IsLevels ends s c e α₀ δ n L w m) {b : V}
    (hb : b ∈ stage ends s c e α₀ δ n) (v : V) :
    LPre ends s c e α₀ δ n L w m v b ↔ v ∈ stage ends s c e α₀ δ n := by
  constructor
  · intro h; exact h.1 hb
  · intro hv
    exact ⟨fun _ => hv, fun t ht r _ =>
      hL.subset_layer (Nat.zero_le t) ht.le r (by rw [hL.1]; exact hv)⟩
theorem LPre.of_pos (hL : IsLevels ends s c e α₀ δ n L w m) {iv rv ib rb : ℕ} (hiv : iv < m)
    (hib : ib < m) {v b : V} (hvr : v ∈ layer ends s c (insert (w iv) (L iv)) rv)
    (hbi : b ∉ L ib) (hbr : b ∈ layer ends s c (insert (w ib) (L ib)) rb)
    (hbmin : ∀ r' < rb, b ∉ layer ends s c (insert (w ib) (L ib)) r')
    (hle : iv < ib ∨ (iv = ib ∧ rv ≤ rb)) : LPre ends s c e α₀ δ n L w m v b := by
  refine (LPre.iff_layer hL hib hbi hbr hbmin v).mpr ?_
  rcases hle with hlt | ⟨rfl, hr⟩
  · exact hL.subset_layer (by omega) hib.le rb (hL.layer_subset_succ hiv rv hvr)
  · exact layer_mono _ hr hvr
theorem LPre.total (hL : IsLevels ends s c e α₀ δ n L w m) {v b : V} (hv : v ∈ L m)
    (hb : b ∈ L m) : LPre ends s c e α₀ δ n L w m v b ∨ LPre ends s c e α₀ δ n L w m b v := by
  have hst : ∀ {u : V} {i : ℕ}, u ∈ stage ends s c e α₀ δ n → i ≤ m → ∀ r,
      u ∈ layer ends s c (insert (w i) (L i)) r := fun hu hi r =>
    hL.subset_layer (Nat.zero_le _) hi r (by rw [hL.1]; exact hu)
  rcases hL.exists_pos hb with hbT | ⟨ib, hib, hbi, rb, hbr, hbmin⟩
  · rcases hL.exists_pos hv with hvT | ⟨iv, hiv, hvi, rv, hvr, hvmin⟩
    · exact Or.inl ((LPre.iff_stage hL hbT v).mpr hvT)
    · exact Or.inr ((LPre.iff_layer hL hiv hvi hvr hvmin b).mpr (hst hbT hiv.le rv))
  · rcases hL.exists_pos hv with hvT | ⟨iv, hiv, hvi, rv, hvr, hvmin⟩
    · exact Or.inl ((LPre.iff_layer hL hib hbi hbr hbmin v).mpr (hst hvT hib.le rb))
    · by_cases hle : iv < ib ∨ (iv = ib ∧ rv ≤ rb)
      · exact Or.inl (LPre.of_pos hL hiv hib hvr hbi hbr hbmin hle)
      · refine Or.inr (LPre.of_pos hL hib hiv hbr hvi hvr hvmin ?_)
        omega
end M_GoldbergSeymour_LevelOrder

section M_GoldbergSeymour_LevelExitUniq
open ShannonColouring Finset Classical
variable {V ι : Type*} [DecidableEq V] [Fintype V] {ends : ι → V × V} {s : Finset ι} {k : ℕ}
structure CE3 (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (X : Finset V) (α β : Fin k)
    (x₁ x₂ x₃ : ℕ → V) (g₁ g₂ g₃ : ℕ → ι) (m₁ m₂ m₃ : ℕ) : Prop where
  e₁ : IsExit ends s c α β X x₁ g₁ m₁
  e₂ : IsExit ends s c α β X x₂ g₂ m₂
  e₃ : IsExit ends s c α β X x₃ g₃ m₃
  d₁₂ : x₁ m₁ ≠ x₂ m₂
  d₁₃ : x₁ m₁ ≠ x₃ m₃
  d₂₃ : x₂ m₂ ≠ x₃ m₃
variable {c : ι → Fin k} {X : Finset V} {α β : Fin k} {x₁ x₂ x₃ : ℕ → V} {g₁ g₂ g₃ : ℕ → ι}
  {m₁ m₂ m₃ : ℕ}
theorem CE3.swap₁₂ (h : CE3 ends s c X α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃) :
    CE3 ends s c X α β x₂ x₁ x₃ g₂ g₁ g₃ m₂ m₁ m₃ :=
  ⟨h.e₂, h.e₁, h.e₃, h.d₁₂.symm, h.d₂₃, h.d₁₃⟩
theorem CE3.swap₁₃ (h : CE3 ends s c X α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃) :
    CE3 ends s c X α β x₃ x₂ x₁ g₃ g₂ g₁ m₃ m₂ m₁ :=
  ⟨h.e₃, h.e₂, h.e₁, h.d₂₃.symm, h.d₁₃.symm, h.d₁₂.symm⟩
theorem CE3.swap₂₃ (h : CE3 ends s c X α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃) :
    CE3 ends s c X α β x₁ x₃ x₂ g₁ g₃ g₂ m₁ m₃ m₂ :=
  ⟨h.e₁, h.e₃, h.e₂, h.d₁₃, h.d₁₂, h.d₂₃.symm⟩
theorem EarStep.ne_alpha {α₀ : Fin k} {T Li : Finset V} {v : V} (hTL : T ⊆ Li)
    (hcl : Closed ends s c T) (hαT : ∃ z ∈ T, Misses ends s c z α₀)
    (h : EarStep ends s c α₀ α₀ T Li v) : False := by
  obtain ⟨x, g, M, hP, h0, hM, hint, l, hlM, -, hxv, hvL⟩ := h
  obtain ⟨z, hz, hzα⟩ := hαT
  rcases Nat.lt_or_ge M 2 with h1 | h2
  · obtain rfl : M = 1 := by omega
    obtain rfl : l = 0 := by omega
    exact hvL (hxv ▸ hTL hM)
  · have hJ := hP.joins 1 le_rfl (by omega)
    simp only [Nat.sub_self] at hJ
    have hb : IsBoundary ends T (g 1) := hJ.symm.isBoundary h0 (hint 1 (by omega) (by omega))
    have hcol : c (g 1) = α₀ := by rcases hP.col 1 le_rfl (by omega) with h' | h' <;> exact h'
    exact hcl _ (hP.mem 1 le_rfl (by omega)) hb z hz (hcol ▸ hzα)
theorem pick_max3 {R : V → V → Prop} {A : Finset V} (hrefl : ∀ v, R v v)
    (htrans : ∀ u v w, R u v → R v w → R u w)
    (htot : ∀ u ∈ A, ∀ v ∈ A, R u v ∨ R v u) {b₁ b₂ b₃ : V} (h₁ : b₁ ∈ A) (h₂ : b₂ ∈ A)
    (h₃ : b₃ ∈ A) :
    (R b₂ b₁ ∧ R b₃ b₁) ∨ (R b₁ b₂ ∧ R b₃ b₂) ∨ (R b₁ b₃ ∧ R b₂ b₃) := by
  rcases htot _ h₁ _ h₂ with a | a <;> rcases htot _ h₁ _ h₃ with b | b <;>
    rcases htot _ h₂ _ h₃ with c | c
  all_goals first
    | exact Or.inl ⟨by assumption, by assumption⟩
    | exact Or.inr (Or.inl ⟨by assumption, by assumption⟩)
    | exact Or.inr (Or.inr ⟨by assumption, by assumption⟩)
    | exact Or.inl ⟨by assumption, htrans _ _ _ (by assumption) (by assumption)⟩
    | exact Or.inr (Or.inl ⟨htrans _ _ _ (by assumption) (by assumption), by assumption⟩)
    | exact Or.inr (Or.inl ⟨by assumption, htrans _ _ _ (by assumption) (by assumption)⟩)
    | exact Or.inr (Or.inr ⟨htrans _ _ _ (by assumption) (by assumption), by assumption⟩)
    | exact Or.inr (Or.inr ⟨by assumption, htrans _ _ _ (by assumption) (by assumption)⟩)
    | exact Or.inl ⟨htrans _ _ _ (by assumption) (by assumption), by assumption⟩
variable {e : ι} {α₀ : Fin k} {δ : ℕ → Fin k} {n : ℕ} {L : ℕ → Finset V} {w : ℕ → V} {m : ℕ}
variable [ElemCloHyp ends s k e] [C7Hyp ends s k e]
theorem LPre.of_not_mem_layer {σ : ι → Fin k} {i₃ r₃ : ℕ}
    (hL' : IsLevels ends s σ e α₀ δ n
      (fun j => if j ≤ i₃ then L j else clo ends s σ (insert (w i₃) (L i₃))) w (i₃ + 1))
    (hstL : stage ends s σ e α₀ δ n ⊆ layer ends s σ (insert (w i₃) (L i₃)) r₃)
    (hmono : ∀ t < i₃, L (t + 1) ⊆ layer ends s σ (insert (w i₃) (L i₃)) r₃)
    {v y : V} (hv : v ∈ layer ends s σ (insert (w i₃) (L i₃)) r₃)
    (hy : y ∉ layer ends s σ (insert (w i₃) (L i₃)) r₃) :
    LPre ends s σ e α₀ δ n (fun j => if j ≤ i₃ then L j else clo ends s σ (insert (w i₃) (L i₃)))
      w (i₃ + 1) v y := by
  refine ⟨fun hyst => absurd (hstL hyst) hy, fun t ht r hyr => ?_⟩
  dsimp only at hyr ⊢
  rw [if_pos (show t ≤ i₃ by omega)] at hyr ⊢
  rcases Nat.lt_or_ge t i₃ with hti | hti
  · exfalso
    have h1 := hL'.layer_subset_succ ht r
    try dsimp only at h1
    rw [if_pos (show t ≤ i₃ by omega), if_pos (show t + 1 ≤ i₃ by omega)] at h1
    exact hy (hmono t hti (h1 hyr))
  · obtain rfl : t = i₃ := by omega
    rcases Nat.lt_or_ge r₃ r with hr | hr
    · exact layer_mono _ hr.le hv
    · exact absurd (layer_mono _ hr hyr) hy
set_option maxHeartbeats 1600000 in
theorem ce_caseI [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hEUn : ExitUniq ends s e k n) {M : ℕ}
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L' w' m',
      m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' → Elementary ends s c' (L' m'))
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ (n + 1))
    (hαT : ∃ z₀ ∈ stage ends s c e α₀ δ n, Misses ends s c z₀ α₀)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hmM : m ≤ M) (hα₀α : α₀ ≠ α) {z : V}
    (hz : z ∈ L m) (hzα : Misses ends s c z α)
    (hCE : CE3 ends s c (L m) α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃) (hβδ : β ≠ δ n)
    (hl₁ : LPre ends s c e α₀ δ n L w m (x₁ 0) (x₃ 0))
    (hl₂ : LPre ends s c e α₀ δ n L w m (x₂ 0) (x₃ 0)) :
    ∃ (σ : ι → Fin k) (L' : ℕ → Finset V) (m' : ℕ) (γ : Fin k) (y₁ y₂ y₃ : ℕ → V)
      (h₁ h₂ h₃ : ℕ → ι) (M₁ M₂ M₃ : ℕ),
      ProperOn ends s σ ∧ Adm ends s e σ α₀ (n + 1) ∧
      (∃ z₀ ∈ stage ends s σ e α₀ δ n, Misses ends s σ z₀ α₀) ∧ m' ≤ m ∧
      IsLevels ends s σ e α₀ δ n L' w m' ∧ α₀ ≠ β ∧ (∃ z' ∈ L' m', Misses ends s σ z' β) ∧
      CE3 ends s σ (L' m') β γ y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ ∧ M₁ + M₂ + M₃ < m₁ + m₂ + m₃ ∧
      (∀ v ∈ L m, v ≠ x₃ 0 → LPre ends s c e α₀ δ n L w m v (x₃ 0) →
        Misses ends s c v (δ n) → v ∈ L' m' ∧ Misses ends s σ v (δ n) ∧
        LPre ends s σ e α₀ δ n L' w m' v (y₁ 0) ∧ LPre ends s σ e α₀ δ n L' w m' v (y₂ 0)) := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hTL : T₀ ⊆ L m := hL.stage_subset m le_rfl
  obtain ⟨z₀, hz₀, hz₀α⟩ := hαT

  have hb₃T : x₃ 0 ∉ T₀ := by
    intro h
    exact level_exits_not_both_in_stage hc hloop hdeg hL hadm.lower hEU hEUn hz hzα hCE.e₁ hCE.e₃
      hCE.d₁₃ ((LPre.iff_stage hL h (x₁ 0)).mp hl₁) h
  obtain hb | ⟨i₃, hi₃, hb₃i, r₃, hb₃, hb₃min⟩ := hL.exists_pos hCE.e₃.start
  · exact absurd hb hb₃T
  have hb₁ := (LPre.iff_layer hL hi₃ hb₃i hb₃ hb₃min (x₁ 0)).mp hl₁
  have hb₂ := (LPre.iff_layer hL hi₃ hb₃i hb₃ hb₃min (x₂ 0)).mp hl₂
  have hαδ : α₀ ≠ δ n := by
    intro h
    have hs := (hL.2 0 (by omega)).1
    rw [← h] at hs
    exact hs.ne_alpha (fun x hx => by rw [hL.1]; exact hx) (stage_closed n) ⟨z₀, hz₀, hz₀α⟩
  have hel := helLev c hc hadm L w m hmM hL
  obtain ⟨γ, hγ⟩ := exists_misses hdeg s c (x₃ 0)
  have helLev' : ∀ σ' : ι → Fin k, ProperOn ends s σ' → Adm ends s e σ' α₀ (n + 1) → ∀ L' w',
      IsLevels ends s σ' e α₀ δ n L' w' (i₃ + 1) → Elementary ends s σ' (L' (i₃ + 1)) :=
    fun σ' h1 h2 L' w' h3 => helLev σ' h1 h2 L' w' (i₃ + 1) (by omega) h3
  obtain ⟨σ, hσ, hadmσ, hstσ, hL', hlay, hmissσ, hb₃T', hβσ, hβα₀, y₁, y₂, y₃, h₁, h₂, h₃,
    M₁, M₂, M₃, hF₁, hF₂, hF₃, e₁, e₂, e₃, hlt, hy₁, hy₂⟩ :=
    level_caseI hc hloop hL hadm hEU ⟨z₀, hz₀, hz₀α⟩ hαδ hel hα₀α hβδ hz hzα hCE.e₁ hCE.e₂
      hCE.e₃ hCE.d₁₂ hCE.d₁₃ hCE.d₂₃ hi₃ hb₃i hb₃ hb₃min hb₁ hb₂ helLev' hγ
  set W := insert (w i₃) (L i₃) with hWdef
  set T' := clo ends s σ W with hT'def
  have hL'm : (if i₃ + 1 ≤ i₃ then L (i₃ + 1) else T') = T' := if_neg (by omega)
  have hlayT' : layer ends s σ W r₃ ⊆ T' := layer_subset_clo W r₃
  have hstL : stage ends s σ e α₀ δ n ⊆ layer ends s σ W r₃ := by
    rw [hstσ, hlay]
    intro x hx
    exact hL.subset_layer (Nat.zero_le _) hi₃.le r₃ (by rw [hL.1]; exact hx)
  have hmono : ∀ t < i₃, L (t + 1) ⊆ layer ends s σ W r₃ := fun t ht => by
    rw [hlay]; exact hL.subset_layer (by omega) hi₃.le r₃
  refine ⟨σ, _, i₃ + 1, γ, y₁, y₂, y₃, h₁, h₂, h₃, M₁, M₂, M₃, hσ, hadmσ,
    ⟨z₀, by rw [hstσ]; exact hz₀, (hmissσ z₀ (hTL hz₀) (fun h => hb₃T (h ▸ hz₀)) α₀).mp hz₀α⟩,
    by omega, hL', hβα₀.symm, ⟨x₃ 0, by rw [hL'm]; exact hb₃T', hβσ⟩, ?_, hlt, ?_⟩
  · refine ⟨by rw [hL'm]; exact hF₁, by rw [hL'm]; exact hF₂, by rw [hL'm]; exact hF₃,
      by rw [e₁, e₂]; exact hCE.d₁₂, by rw [e₁, e₃]; exact hCE.d₁₃,
      by rw [e₂, e₃]; exact hCE.d₂₃⟩
  · intro v hv hvx hlv hvδ
    have hvlay : v ∈ layer ends s c W r₃ := (LPre.iff_layer hL hi₃ hb₃i hb₃ hb₃min v).mp hlv
    have hvlay' : v ∈ layer ends s σ W r₃ := by rw [hlay]; exact hvlay
    refine ⟨by rw [hL'm]; exact hlayT' hvlay', (hmissσ v hv hvx (δ n)).mp hvδ,
      LPre.of_not_mem_layer hL' hstL hmono hvlay' (by rw [hlay]; exact hy₁),
      LPre.of_not_mem_layer hL' hstL hmono hvlay' (by rw [hlay]; exact hy₂)⟩
set_option maxHeartbeats 1600000 in
theorem ce_caseII_core [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hEU : ∀ i < n, ExitUniq ends s e k i) {M : ℕ}
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L' w' m',
      m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' → Elementary ends s c' (L' m'))
    (hNB : NoBad ends s e k n)
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ (n + 1))
    (hαT : ∃ z₀ ∈ stage ends s c e α₀ δ n, Misses ends s c z₀ α₀)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hmM : m ≤ M) (hα₀α : α₀ ≠ α) {z : V}
    (hz : z ∈ L m) (hzα : Misses ends s c z α)
    (hE₁ : IsExit ends s c α (δ n) (L m) x₁ g₁ m₁) (hE₃ : IsExit ends s c α (δ n) (L m) x₃ g₃ m₃)
    (h13 : x₁ m₁ ≠ x₃ m₃) (hl : LPre ends s c e α₀ δ n L w m (x₁ 0) (x₃ 0))
    {γ' : Fin k} (hγ'e : Misses ends s c (ends e).1 γ') (hγ'α₀ : γ' ≠ α₀)
    (hav : ∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
        (kempeSwap ends c α γ' {u | u ∉ L m}) γ' (δ n)).Reachable (x₃ 0) t) :
    ∃ (σ : ι → Fin k) (L' : ℕ → Finset V) (m' : ℕ) (γ : Fin k) (y₁ y₂ y₃ : ℕ → V)
      (h₁ h₂ h₃ : ℕ → ι) (M₁ M₂ M₃ : ℕ),
      ProperOn ends s σ ∧ Adm ends s e σ α₀ (n + 1) ∧
      (∃ z₀ ∈ stage ends s σ e α₀ δ n, Misses ends s σ z₀ α₀) ∧ m' ≤ m ∧
      IsLevels ends s σ e α₀ δ n L' w m' ∧ α₀ ≠ δ n ∧
      (∃ z' ∈ L' m', Misses ends s σ z' (δ n)) ∧
      CE3 ends s σ (L' m') (δ n) γ y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ ∧
      ∃ v ∈ L' m', Misses ends s σ v (δ n) ∧ LPre ends s σ e α₀ δ n L' w m' v (y₁ 0) ∧
        LPre ends s σ e α₀ δ n L' w m' v (y₃ 0) := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hTL : T₀ ⊆ L m := hL.stage_subset m le_rfl
  obtain ⟨z₀, hz₀, hz₀α⟩ := hαT
  have hb₃T : x₃ 0 ∉ T₀ := fun h => hav _ h (SimpleGraph.Reachable.refl _)
  obtain hb | ⟨i₃, hi₃, hb₃i, r₃, hb₃, hb₃min⟩ := hL.exists_pos hE₃.start
  · exact absurd hb hb₃T
  have hb₁ := (LPre.iff_layer hL hi₃ hb₃i hb₃ hb₃min (x₁ 0)).mp hl
  have hαδ : α₀ ≠ δ n := by
    intro h
    have hs := (hL.2 0 (by omega)).1
    rw [← h] at hs
    exact hs.ne_alpha (fun x hx => by rw [hL.1]; exact hx) (stage_closed n) ⟨z₀, hz₀, hz₀α⟩
  have hel := helLev c hc hadm L w m hmM hL
  obtain ⟨γ, hγ⟩ := exists_misses hdeg s c (x₃ 0)
  have helLev' : ∀ σ' : ι → Fin k, ProperOn ends s σ' → Adm ends s e σ' α₀ (n + 1) → ∀ L' w',
      IsLevels ends s σ' e α₀ δ n L' w' (i₃ + 1) → Elementary ends s σ' (L' (i₃ + 1)) :=
    fun σ' h1 h2 L' w' h3 => helLev σ' h1 h2 L' w' (i₃ + 1) (by omega) h3
  have hclL : Closed ends s c (L m) := hL.closed le_rfl
  have hfirst₃ : c (g₃ 1) = δ n := hE₃.first_colour hclL ⟨z, hz, hzα⟩
  have hb₃' : IsBoundary ends (L m) (g₃ 1) := by
    have hJ := hE₃.path.joins 1 le_rfl hE₃.one_le
    simp only [Nat.sub_self] at hJ
    exact hJ.symm.isBoundary hE₃.start (hE₃.out 1 le_rfl hE₃.one_le)
  have hEx := fun (y : ℕ → V) (h : ℕ → ι) (M' : ℕ) hY =>
    C7Hyp.c7 hNB hc hadm.lower ⟨z₀, hz₀, hz₀α⟩
      (fun x hx hm' => hclL _ (hE₃.path.mem 1 le_rfl hE₃.one_le) hb₃' x (hTL hx) (by rw [hfirst₃]; exact hm'))
      hα₀α.symm hTL hel hE₃ hb₃T hγ'e hγ'α₀ hav hγ
      (fun g hg hb h' => hclL g hg hb z hz (h' ▸ hzα))
      (fun g hg hb h' => hclL g hg hb _ hE₃.start (h' ▸ hγ))
      (fun g hg hb h' => hclL g hg hb _ (hTL (endsSet_subset_stage n (by simp [endsSet]))) (h' ▸ hγ'e))
      (y := y) (h := h) (M' := M') hY
  obtain ⟨σ, hσ, hadmσ, hstσ, hL', hlay, hmissσ, hb₃T', hβσ, y₁, y₃, h₁, h₃, M₁, M₃, hF₁, hF₃,
    e₁, e₃, hy₁, hy₃⟩ :=
    level_caseII hc hloop hL hadm hEU ⟨z₀, hz₀, hz₀α⟩ hαδ hel hα₀α hz hzα hE₁ hE₃ h13 hi₃ hb₃i
      hb₃ hb₃min hb₁ helLev' hγ hEx
  set W := insert (w i₃) (L i₃) with hWdef
  set T' := clo ends s σ W with hT'def
  have hL'm : (if i₃ + 1 ≤ i₃ then L (i₃ + 1) else T') = T' := if_neg (by omega)
  have helT' : Elementary ends s σ T' := by
    have := helLev' σ hσ hadmσ _ w hL'
    simpa using this
  have hne13 : y₁ M₁ ≠ y₃ M₃ := by rw [e₁, e₃]; exact h13
  obtain ⟨y₂, h₂, M₂, hF₂, hn21, hn23⟩ :=
    exists_third_exit hσ hloop (clo_closed W) helT' hb₃T' hβσ hF₁ hF₃ hne13
  have hstL : stage ends s σ e α₀ δ n ⊆ layer ends s σ W r₃ := by
    rw [hstσ, hlay]
    intro x hx
    exact hL.subset_layer (Nat.zero_le _) hi₃.le r₃ (by rw [hL.1]; exact hx)
  have hmono : ∀ t < i₃, L (t + 1) ⊆ layer ends s σ W r₃ := fun t ht => by
    rw [hlay]; exact hL.subset_layer (by omega) hi₃.le r₃
  have hb₃lay : x₃ 0 ∈ layer ends s σ W r₃ := by rw [hlay]; exact hb₃
  refine ⟨σ, _, i₃ + 1, γ, y₁, y₂, y₃, h₁, h₂, h₃, M₁, M₂, M₃, hσ, hadmσ,
    ⟨z₀, by rw [hstσ]; exact hz₀, (hmissσ z₀ (hTL hz₀) (fun h => hb₃T (h ▸ hz₀)) α₀).mp hz₀α⟩,
    by omega, hL', hαδ, ⟨x₃ 0, by rw [hL'm]; exact hb₃T', hβσ⟩, ?_,
    x₃ 0, by rw [hL'm]; exact hb₃T', hβσ, ?_, ?_⟩
  · exact ⟨by rw [hL'm]; exact hF₁, by rw [hL'm]; exact hF₂, by rw [hL'm]; exact hF₃,
      hn21.symm, hne13, hn23⟩
  · exact LPre.of_not_mem_layer hL' hstL hmono hb₃lay (by rw [hlay]; exact hy₁)
  · rcases hy₃ with h | h
    · rw [h]; exact LPre.refl _
    · exact LPre.of_not_mem_layer hL' hstL hmono hb₃lay (by rw [hlay]; exact h)
theorem pick_latest_ne {R : V → V → Prop} {A : Finset V} (hrefl : ∀ v, R v v)
    (htrans : ∀ u v w, R u v → R v w → R u w)
    (htot : ∀ u ∈ A, ∀ v ∈ A, R u v ∨ R v u) {b₁ b₂ b₃ : V} (h₁ : b₁ ∈ A) (h₂ : b₂ ∈ A)
    (h₃ : b₃ ∈ A) (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃) {v : V}
    (hQ : (R v b₁ ∧ R v b₂) ∨ (R v b₁ ∧ R v b₃) ∨ (R v b₂ ∧ R v b₃)) :
    (R b₂ b₁ ∧ R b₃ b₁ ∧ b₁ ≠ v ∧ R v b₁) ∨ (R b₁ b₂ ∧ R b₃ b₂ ∧ b₂ ≠ v ∧ R v b₂) ∨
      (R b₁ b₃ ∧ R b₂ b₃ ∧ b₃ ≠ v ∧ R v b₃) := by
  have hv : R v b₁ ∨ R v b₂ ∨ R v b₃ := by
    rcases hQ with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  rcases pick_max3 hrefl htrans htot h₁ h₂ h₃ with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
  · by_cases hb : b₁ = v
    · subst hb
      rcases hQ with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
      · exact Or.inr (Or.inl ⟨h, htrans _ _ _ a2 h, h12.symm, h⟩)
      · exact Or.inr (Or.inr ⟨h, htrans _ _ _ a1 h, h13.symm, h⟩)
      · exact Or.inr (Or.inl ⟨h, htrans _ _ _ a2 h, h12.symm, h⟩)
    · refine Or.inl ⟨a1, a2, hb, ?_⟩
      rcases hv with h | h | h
      · exact h
      · exact htrans _ _ _ h a1
      · exact htrans _ _ _ h a2
  · by_cases hb : b₂ = v
    · subst hb
      rcases hQ with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inl ⟨h, htrans _ _ _ a2 h, h12, h⟩
      · exact Or.inr (Or.inr ⟨htrans _ _ _ a1 h, h, h23.symm, h⟩)
      · exact Or.inr (Or.inr ⟨htrans _ _ _ a1 h, h, h23.symm, h⟩)
    · refine Or.inr (Or.inl ⟨a1, a2, hb, ?_⟩)
      rcases hv with h | h | h
      · exact htrans _ _ _ h a1
      · exact h
      · exact htrans _ _ _ h a2
  · by_cases hb : b₃ = v
    · subst hb
      rcases hQ with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl ⟨htrans _ _ _ a2 h, h, h13, h⟩
      · exact Or.inl ⟨htrans _ _ _ a2 h, h, h13, h⟩
      · exact Or.inr (Or.inl ⟨htrans _ _ _ a1 h, h, h23, h⟩)
    · refine Or.inr (Or.inr ⟨a1, a2, hb, ?_⟩)
      rcases hv with h | h | h
      · exact htrans _ _ _ h a1
      · exact htrans _ _ _ h a2
      · exact h
theorem CE3.starts_ne (hc : ProperOn ends s c) {z : V} (hcl : Closed ends s c X) (hz : z ∈ X) (hzα : Misses ends s c z α)
    (h : CE3 ends s c X α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃) :
    x₁ 0 ≠ x₂ 0 ∧ x₁ 0 ≠ x₃ 0 ∧ x₂ 0 ≠ x₃ 0 :=
  ⟨fun h' => h.d₁₂ (h.e₁.eq_end_of_eq_start hc hcl ⟨z, hz, hzα⟩ h.e₂ h'),
    fun h' => h.d₁₃ (h.e₁.eq_end_of_eq_start hc hcl ⟨z, hz, hzα⟩ h.e₃ h'),
    fun h' => h.d₂₃ (h.e₂.eq_end_of_eq_start hc hcl ⟨z, hz, hzα⟩ h.e₃ h')⟩
def Q0 (ends : ι → V × V) (s : Finset ι) (c : ι → Fin k) (e : ι) (α₀ : Fin k) (δ : ℕ → Fin k)
    (n : ℕ) (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ) (b₁ b₂ b₃ : V) : Prop :=
  ∃ v ∈ L m, Misses ends s c v (δ n) ∧
    ((LPre ends s c e α₀ δ n L w m v b₁ ∧ LPre ends s c e α₀ δ n L w m v b₂) ∨
      (LPre ends s c e α₀ δ n L w m v b₁ ∧ LPre ends s c e α₀ δ n L w m v b₃) ∨
      (LPre ends s c e α₀ δ n L w m v b₂ ∧ LPre ends s c e α₀ δ n L w m v b₃))
theorem noCE_Q0 [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hEUn : ExitUniq ends s e k n) {M : ℕ}
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L' w' m',
      m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' → Elementary ends s c' (L' m')) (N : ℕ) :
    ∀ (c : ι → Fin k), ProperOn ends s c → Adm ends s e c α₀ (n + 1) →
      (∃ z₀ ∈ stage ends s c e α₀ δ n, Misses ends s c z₀ α₀) →
      ∀ (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ), m ≤ M → IsLevels ends s c e α₀ δ n L w m →
      ∀ α β : Fin k, α₀ ≠ α → ∀ z ∈ L m, Misses ends s c z α →
      ∀ (x₁ x₂ x₃ : ℕ → V) (g₁ g₂ g₃ : ℕ → ι) (m₁ m₂ m₃ : ℕ),
        CE3 ends s c (L m) α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃ → m₁ + m₂ + m₃ ≤ N →
        Q0 ends s c e α₀ δ n L w m (x₁ 0) (x₂ 0) (x₃ 0) → False := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro c hc hadm hαT L w m hmM hL α β hα₀α z hz hzα x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃ hCE hN hQ
  obtain ⟨v, hv, hvδ, hQ⟩ := hQ
  have hcl := hL.closed le_rfl
  have hβ := hCE.e₁.notMissing_snd hcl ⟨z, hz, hzα⟩
  have hβδ : β ≠ δ n := fun h => hβ v hv (h ▸ hvδ)
  obtain ⟨n12, n13, n23⟩ := hCE.starts_ne hc hcl hz hzα
  have htot : ∀ u ∈ L m, ∀ u' ∈ L m, LPre ends s c e α₀ δ n L w m u u' ∨
      LPre ends s c e α₀ δ n L w m u' u := fun u hu u' hu' => LPre.total hL hu hu'

  have step : ∀ {y₁ y₂ y₃ : ℕ → V} {h₁ h₂ h₃ : ℕ → ι} {M₁ M₂ M₃ : ℕ},
      CE3 ends s c (L m) α β y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ → M₁ + M₂ + M₃ ≤ N →
      LPre ends s c e α₀ δ n L w m (y₁ 0) (y₃ 0) → LPre ends s c e α₀ δ n L w m (y₂ 0) (y₃ 0) →
      y₃ 0 ≠ v → LPre ends s c e α₀ δ n L w m v (y₃ 0) → False := by
    intro y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ hC hM hl1 hl2 hne hv3
    obtain ⟨σ, L', m', γ, u₁, u₂, u₃, k₁, k₂, k₃, N₁, N₂, N₃, hσ, hadmσ, hαTσ, hm', hL',
      hα₀β, ⟨z', hz', hz'β⟩, hC', hlt, hQt⟩ :=
      ce_caseI hloop hdeg hEU hEUn helLev hc hadm hαT hL hmM hα₀α hz hzα hC hβδ hl1 hl2
    obtain ⟨hvL', hvδ', hp1, hp2⟩ := hQt v hv (Ne.symm hne) hv3 hvδ
    exact IH _ (by omega) σ hσ hadmσ hαTσ L' w m' (hm'.trans hmM) hL' β γ hα₀β z' hz' hz'β
      u₁ u₂ u₃ k₁ k₂ k₃ N₁ N₂ N₃ hC' le_rfl ⟨v, hvL', hvδ', Or.inl ⟨hp1, hp2⟩⟩
  rcases pick_latest_ne (R := LPre ends s c e α₀ δ n L w m) LPre.refl
      (fun _ _ _ h₁ h₂ => h₁.trans h₂) htot hCE.e₁.start hCE.e₂.start hCE.e₃.start n12 n13 n23
      hQ with ⟨a1, a2, hne, hvb⟩ | ⟨a1, a2, hne, hvb⟩ | ⟨a1, a2, hne, hvb⟩
  · exact step hCE.swap₁₃ (by omega) a2 a1 hne hvb
  · exact step hCE.swap₂₃ (by omega) a1 a2 hne hvb
  · exact step hCE (by omega) a1 a2 hne hvb
theorem chain_avoids_stage [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hEU : ∀ i < n, ExitUniq ends s e k i) (hEUn : ExitUniq ends s e k n)
    (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ (n + 1))
    (hL : IsLevels ends s c e α₀ δ n L w m) {z : V} (hz : z ∈ L m) (hzα : Misses ends s c z α)
    {γ' : Fin k} (hγ'e : Misses ends s c (ends e).1 γ')
    {y₁ y₂ : ℕ → V} {h₁ h₂ : ℕ → ι} {M₁ M₂ : ℕ} (hE₁ : IsExit ends s c α (δ n) (L m) y₁ h₁ M₁)
    (hE₂ : IsExit ends s c α (δ n) (L m) y₂ h₂ M₂) (hne : y₁ M₁ ≠ y₂ M₂) :
    (∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
        (kempeSwap ends c α γ' {u | u ∉ L m}) γ' (δ n)).Reachable (y₁ 0) t) ∨
      (∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
        (kempeSwap ends c α γ' {u | u ∉ L m}) γ' (δ n)).Reachable (y₂ 0) t) := by
  set T₀ := stage ends s c e α₀ δ n with hT₀def
  have hTL : T₀ ⊆ L m := hL.stage_subset m le_rfl
  have hcl := hL.closed le_rfl
  have hu : (ends e).1 ∈ T₀ := endsSet_subset_stage n (by simp [endsSet])
  have hβ := hE₁.notMissing_snd hcl ⟨z, hz, hzα⟩
  have hαβ : α ≠ δ n := fun h => hβ z hz (h ▸ hzα)
  have hγβ : γ' ≠ δ n := fun h => hβ _ (hTL hu) (h ▸ hγ'e)
  have hK : KempeClosed ends s c α γ' {u | u ∉ L m} := hcl.kempeClosed_compl hz (hTL hu) hzα hγ'e
  set c' := kempeSwap ends c α γ' {u | u ∉ L m} with hc'def
  have hc' : ProperOn ends s c' := hc.kempeSwap hK
  have hAg : AgreeAt ends s c c' (L m) := agreeAt_kempeSwap_of_disjoint hK fun v hv h => h hv
  have hst : stage ends s c' e α₀ δ n = T₀ :=
    stage_eq_of_agree_adm hc hloop hadm.lower hEU (hAg.mono hTL) n le_rfl
  have hadm' : Adm ends s e c' α₀ (n + 1) := hadm.of_agreeAt' (hAg.mono hTL)
  have hE₁' := hE₁.swap_out hcl hz hzα (hTL hu) hγ'e hαβ hγβ
  have hE₂' := hE₂.swap_out hcl hz hzα (hTL hu) hγ'e hαβ hγβ
  have hγ'c : Misses ends s c' (ends e).1 γ' := (hAg.misses_iff (hTL hu) γ').mp hγ'e
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨t₁, ht₁, hr₁⟩, ⟨t₂, ht₂, hr₂⟩⟩ := hcon
  have mk : ∀ {y : ℕ → V} {h : ℕ → ι} {M : ℕ} {t : V}, IsExit ends s c' γ' (δ n) (L m) y h M →
      t ∈ T₀ → (kempeGraph ends s c' γ' (δ n)).Reachable (y 0) t →
      ∃ (x : ℕ → V) (g : ℕ → ι) (Mx : ℕ),
        IsExit ends s c' γ' (δ n) (stage ends s c' e α₀ δ n) x g Mx ∧ x Mx = y M := by
    intro y h M t hE ht hr
    have hrM := hE.path.reachable M le_rfl
    obtain ⟨x, g, Mx, hF, hxM⟩ := exists_exit_of_reachable (hrM.symm.trans hr) ht
      (fun h' => hE.out M hE.one_le le_rfl (hTL h')) hE.last
    exact ⟨x, g, Mx, by rw [hst]; exact hF, hxM⟩
  obtain ⟨x₁', g₁', M₁', hF₁, e₁⟩ := mk hE₁' ht₁ hr₁
  obtain ⟨x₂', g₂', M₂', hF₂, e₂⟩ := mk hE₂' ht₂ hr₂
  exact hne (e₁.symm.trans ((hEUn c' α₀ δ hc' hadm'.lower γ' (δ n)
    ⟨(ends e).1, by rw [hst]; exact hu, hγ'c⟩ _ _ _ _ _ _ hF₁ hF₂).trans e₂))
theorem noCE [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s) (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hEUn : ExitUniq ends s e k n) {M : ℕ}
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L' w' m',
      m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' → Elementary ends s c' (L' m'))
    (hNB : NoBad ends s e k n) (N : ℕ) :
    ∀ (c : ι → Fin k), ProperOn ends s c → Adm ends s e c α₀ (n + 1) →
      (∃ z₀ ∈ stage ends s c e α₀ δ n, Misses ends s c z₀ α₀) →
      ∀ (L : ℕ → Finset V) (w : ℕ → V) (m : ℕ), m ≤ M → IsLevels ends s c e α₀ δ n L w m →
      ∀ α β : Fin k, α₀ ≠ α → ∀ z ∈ L m, Misses ends s c z α →
      ∀ (x₁ x₂ x₃ : ℕ → V) (g₁ g₂ g₃ : ℕ → ι) (m₁ m₂ m₃ : ℕ),
        CE3 ends s c (L m) α β x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃ → m₁ + m₂ + m₃ ≤ N → False := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro c hc hadm hαT L w m hmM hL α β hα₀α z hz hzα x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃ hCE hN
  have htot : ∀ u ∈ L m, ∀ u' ∈ L m, LPre ends s c e α₀ δ n L w m u u' ∨
      LPre ends s c e α₀ δ n L w m u' u := fun u hu u' hu' => LPre.total hL hu hu'
  by_cases hβδ : β = δ n
  · subst hβδ

    obtain ⟨γ', hγ'e, hγ'ne⟩ := exists_misses_ne hdeg he c (x := (ends e).1) (Or.inl rfl) α₀
    have core : ∀ {y₁ y₂ y₃ : ℕ → V} {h₁ h₂ h₃ : ℕ → ι} {M₁ M₂ M₃ : ℕ},
        CE3 ends s c (L m) α (δ n) y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ →
        LPre ends s c e α₀ δ n L w m (y₁ 0) (y₂ 0) →
        LPre ends s c e α₀ δ n L w m (y₁ 0) (y₃ 0) → False := by
      intro y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ hC hl2 hl3
      have fin : ∀ {u : ℕ → V} {hu : ℕ → ι} {Mu : ℕ},
          IsExit ends s c α (δ n) (L m) u hu Mu → y₁ M₁ ≠ u Mu →
          LPre ends s c e α₀ δ n L w m (y₁ 0) (u 0) →
          (∀ t ∈ stage ends s c e α₀ δ n, ¬ (kempeGraph ends s
            (kempeSwap ends c α γ' {u | u ∉ L m}) γ' (δ n)).Reachable (u 0) t) → False := by
        intro u hu Mu hEu hne hl hav
        obtain ⟨σ, L', m', γ, v₁, v₂, v₃, k₁, k₂, k₃, N₁, N₂, N₃, hσ, hadmσ, hαTσ, hm', hL',
          hαδ, ⟨z', hz', hz'δ⟩, hC', v, hv, hvδ, hp1, hp3⟩ :=
          ce_caseII_core hloop hdeg hEU helLev hNB hc hadm hαT hL hmM hα₀α hz hzα hC.e₁ hEu
            hne hl hγ'e hγ'ne hav
        exact noCE_Q0 hloop hdeg hEU hEUn helLev _ σ hσ hadmσ hαTσ L' w m' (hm'.trans hmM)
          hL' (δ n) γ hαδ z' hz' hz'δ v₁ v₂ v₃ k₁ k₂ k₃ N₁ N₂ N₃ hC' le_rfl
          ⟨v, hv, hvδ, Or.inr (Or.inl ⟨hp1, hp3⟩)⟩
      rcases chain_avoids_stage hloop hEU hEUn hc hadm hL hz hzα hγ'e hC.e₂ hC.e₃ hC.d₂₃ with
        hav | hav
      · exact fin hC.e₂ hC.d₁₂ hl2 hav
      · exact fin hC.e₃ hC.d₁₃ hl3 hav
    rcases pick_max3 (R := fun u u' => LPre ends s c e α₀ δ n L w m u' u)
        (fun _ => LPre.refl _) (fun _ _ _ h₁ h₂ => h₂.trans h₁)
        (fun u hu u' hu' => (htot u hu u' hu').symm) hCE.e₁.start hCE.e₂.start hCE.e₃.start with
      ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact core hCE a1 a2
    · exact core hCE.swap₁₂ a1 a2
    · exact core hCE.swap₁₃ a2 a1
  ·
    have step : ∀ {y₁ y₂ y₃ : ℕ → V} {h₁ h₂ h₃ : ℕ → ι} {M₁ M₂ M₃ : ℕ},
        CE3 ends s c (L m) α β y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ → M₁ + M₂ + M₃ ≤ N →
        LPre ends s c e α₀ δ n L w m (y₁ 0) (y₃ 0) →
        LPre ends s c e α₀ δ n L w m (y₂ 0) (y₃ 0) → False := by
      intro y₁ y₂ y₃ h₁ h₂ h₃ M₁ M₂ M₃ hC hM hl1 hl2
      obtain ⟨σ, L', m', γ, u₁, u₂, u₃, k₁, k₂, k₃, N₁, N₂, N₃, hσ, hadmσ, hαTσ, hm', hL',
        hα₀β, ⟨z', hz', hz'β⟩, hC', hlt, -⟩ :=
        ce_caseI hloop hdeg hEU hEUn helLev hc hadm hαT hL hmM hα₀α hz hzα hC hβδ hl1 hl2
      exact IH _ (by omega) σ hσ hadmσ hαTσ L' w m' (hm'.trans hmM) hL' β γ hα₀β z' hz' hz'β
        u₁ u₂ u₃ k₁ k₂ k₃ N₁ N₂ N₃ hC' le_rfl
    rcases pick_max3 (R := LPre ends s c e α₀ δ n L w m) LPre.refl
        (fun _ _ _ h₁ h₂ => h₁.trans h₂) htot hCE.e₁.start hCE.e₂.start hCE.e₃.start with
      ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact step hCE.swap₁₃ (by omega) a2 a1
    · exact step hCE.swap₂₃ (by omega) a1 a2
    · exact step hCE (by omega) a1 a2
theorem levelExitUniq [Fintype ι] (hloop : ∀ i, (ends i).1 ≠ (ends i).2)
    (hdeg : ∀ v, degree ends v + 1 ≤ k) (he : e ∉ s) (hEU : ∀ i < n, ExitUniq ends s e k i)
    (hEUn : ExitUniq ends s e k n) {M : ℕ}
    (helLev : ∀ c' : ι → Fin k, ProperOn ends s c' → Adm ends s e c' α₀ (n + 1) → ∀ L' w' m',
      m' ≤ M → IsLevels ends s c' e α₀ δ n L' w' m' → Elementary ends s c' (L' m'))
    (hNB : NoBad ends s e k n) (hc : ProperOn ends s c) (hadm : Adm ends s e c α₀ (n + 1))
    (hαT : ∃ z₀ ∈ stage ends s c e α₀ δ n, Misses ends s c z₀ α₀)
    (hL : IsLevels ends s c e α₀ δ n L w m) (hmM : m ≤ M) (hα₀α : α₀ ≠ α) {z : V}
    (hz : z ∈ L m) (hzα : Misses ends s c z α)
    (hE₁ : IsExit ends s c α β (L m) x₁ g₁ m₁) (hE₂ : IsExit ends s c α β (L m) x₂ g₂ m₂) :
    x₁ m₁ = x₂ m₂ := by
  by_contra hne
  obtain ⟨x₃, g₃, m₃, hE₃, h31, h32⟩ := exists_third_exit hc hloop (hL.closed le_rfl)
    (helLev c hc hadm L w m hmM hL) hz hzα hE₁ hE₂ hne
  exact noCE hloop hdeg he hEU hEUn helLev hNB _ c hc hadm hαT L w m hmM hL α β hα₀α z hz hzα
    x₁ x₂ x₃ g₁ g₂ g₃ m₁ m₂ m₃ ⟨hE₁, hE₂, hE₃, hne, h31.symm, h32.symm⟩ le_rfl
end M_GoldbergSeymour_LevelExitUniq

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

lemma isLevels_iff {V ι : Type} [DecidableEq V] [Fintype V] (u w : ι → V) (s : Finset ι) {k : ℕ}
    (e : ι) (c : ι → Fin k) (a : Fin k) (δ : ℕ → Fin k) (n : ℕ) (L : ℕ → Finset V) (f : ℕ → V) (m : ℕ) :
    IsLevels (mkEnds u w) s c e a δ n L f m ↔
      ((L 0 : Set V) = (stage (mkEnds u w) s c e a δ n : Set V) ∧
       ∀ i < m, (∃ p K,
          ((InjOn p (Iic K) ∧ ∀ l < K, ∃ j ∈ s, (u j = p l ∧ w j = p (l + 1) ∨ u j = p (l + 1) ∧ w j = p l) ∧ (c j = a ∨ c j = δ n)) ∧
           p 0 ∈ (stage (mkEnds u w) s c e a δ n : Set V) ∧ p K ∈ (stage (mkEnds u w) s c e a δ n : Set V) ∧
           ∀ l ∈ Ioo 0 K, p l ∉ (stage (mkEnds u w) s c e a δ n : Set V)) ∧
          ∃ l < K, (∀ j ≤ l, p j ∈ (L i : Set V)) ∧ p (l + 1) = f i ∧ f i ∉ (L i : Set V)) ∧
        (L (i + 1) : Set V) = (clo (mkEnds u w) s c (insert (f i) (L i)) : Set V)) := by
  unfold IsLevels EarStep
  simp only [Finset.coe_inj, Finset.mem_coe]
  refine and_congr Iff.rfl (forall_congr' fun i => imp_congr Iff.rfl (and_congr ?_ Iff.rfl))
  constructor
  · rintro ⟨p, g, K, hP, h0, hK, hint, l, hlK, hpl, hpl1, hfn⟩
    exact ⟨p, K, ⟨(cp_iff u w s e c a (δ n) p K).mp ⟨g, hP⟩, h0, hK, fun l' ⟨h1, h2⟩ => hint l' h1 h2⟩, l, hlK, hpl, hpl1, hfn⟩
  · rintro ⟨p, K, ⟨hcp, h0, hK, hint⟩, l, hlK, hpl, hpl1, hfn⟩
    obtain ⟨g, hP⟩ := (cp_iff u w s e c a (δ n) p K).mpr hcp
    exact ⟨p, g, K, hP, h0, hK, fun l' h1 h2 => hint l' ⟨h1, h2⟩, l, hlK, hpl, hpl1, hfn⟩

private theorem sol_main : OMA.R_opg_seymours_r_graph_conjecture_R4_H2_R1_H1_R1.H2 := by
  intro V ι _ _ u w s k e
  dsimp only
  intro hloop hdeg hno he hnb0 hc7 n K a δ hNB helLev c L f m α β z p q r t hc hadm hz hIL hm haα hzL hzα hEp hEq
  have hdeg' := deg_of_lt u w hdeg
  have hno' := noExt_of_not u w s k e he hno
  have h0 : ∀ c' : ι → Fin k, ProperOn (mkEnds u w) s c' →
      Elementary (mkEnds u w) s c' (clo (mkEnds u w) s c' (endsSet (mkEnds u w) e)) := by
    intro c' hc''
    have := hnb0 c' a δ ((proper_iff u w s c').mp hc'') (Or.inl rfl) 0 le_rfl
    rw [← stage_set_eq u w s e c' a δ 0, stage_zero] at this
    exact (elem_iff u w s c' _).mpr this
  letI : ElemCloHyp (mkEnds u w) s k e := ⟨h0⟩
  letI : C7Hyp (mkEnds u w) s k e := ⟨by
    intro n' c' a' δ' U' α' x₃ g₃ m₃ γ' γ y h M' hNB' hc' hadm' hz' hnoδ' hα' hTU' helU' hE₃ hx₃0 hγ'e hγ'a hav hγ hclα hclγ hclγ' hY
    have hT_eq := stage_set_eq u w s e c' a' δ' n'
    have hEp_r := (ex_iff u w s e c' α' (δ' n') U' x₃ m₃).mp ⟨g₃, hE₃⟩
    have hUc : ({v | v ∉ U'} : Set V) = (U' : Set V)ᶜ := by ext v; simp
    have hEy_r := (ex_iff u w s e _ a' (δ' n') (stage (mkEnds u w) s c' e a' δ' n') y M').mp ⟨h, hY⟩
    rw [sw_eq, sw_eq, hUc, pathSet_eq, hT_eq] at hEy_r
    obtain ⟨z', r', hEz', heq0⟩ := hc7 n' c' a' δ' (U' : Set V) α'
      (fun c'' a'' δ'' hc'' hadm'' i hi => by
        have := (noBad_iff u w s e n' h0).mp hNB' c'' a'' δ'' ((proper_iff u w s c'').mpr hc'') ((adm_iff u w s e c'' a'' n').mpr hadm'') i hi
        rw [elem_iff, stage_set_eq u w s e c'' a'' δ'' i] at this; exact this)
      ((proper_iff u w s c').mp hc')
      ((adm_iff u w s e c' a' n').mp hadm')
      (by obtain ⟨z', hz'1, hz'2⟩ := hz'; exact ⟨z', by rw [← hT_eq]; exact Finset.mem_coe.mpr hz'1, hz'2⟩)
      (by intro z' hz'; rw [← hT_eq, Finset.mem_coe] at hz'; exact hnoδ' z' hz')
      hα' (by rw [← hT_eq]; exact Finset.coe_subset.mpr hTU') ((elem_iff u w s c' U').mp helU')
      x₃ m₃ γ' γ hEp_r (by rw [← hT_eq, Finset.mem_coe]; exact hx₃0) hγ'e hγ'a
      (by intro q r hcp hq0 hqr; rw [← hT_eq, Finset.mem_coe] at hqr; apply hav (q r) hqr; rw [reachable_iff u w s e, sw_eq, hUc]; exact ⟨q, r, hcp, hq0, rfl⟩)
      hγ
      (by intro i hi hb; have hb' : IsBoundary (mkEnds u w) U' i := (boundary_iff u w U' i).mpr (by simpa using hb); exact ⟨hclα i hi hb', hclγ i hi hb', hclγ' i hi hb'⟩)
      y M' hEy_r
    rw [← hT_eq] at hEz'
    obtain ⟨g', hE'⟩ := (ex_iff u w s e c' a' (δ' n') (stage (mkEnds u w) s c' e a' δ' n') z' r').mpr hEz'
    exact ⟨z', g', r', hE', heq0⟩⟩
  have hNB' : NoBad (mkEnds u w) s e k n := by
    rw [noBad_iff u w s e n h0]
    intro c' a' δ' hc'' hadm' i hi
    rw [elem_iff, stage_set_eq u w s e c' a' δ' i]
    exact hNB c' a' δ' ((proper_iff u w s c').mp hc'') ((adm_iff u w s e c' a' n).mp hadm') i hi
  have hEU : ∀ i < n, ExitUniq (mkEnds u w) s e k i :=
    fun i hi => exitUniq_of_noBad hloop hdeg' hno' he i (hNB'.mono hi.le)
  have hEUn : ExitUniq (mkEnds u w) s e k n := exitUniq_of_noBad hloop hdeg' hno' he n hNB'
  have helLev' : ∀ c' : ι → Fin k, ProperOn (mkEnds u w) s c' → Adm (mkEnds u w) s e c' a (n + 1) →
      ∀ L' w' m', m' ≤ K → IsLevels (mkEnds u w) s c' e a δ n L' w' m' → Elementary (mkEnds u w) s c' (L' m') := by
    intro c' hc' hadm' L' w' m' hm' hL'
    rw [elem_iff]
    have hIL' := (isLevels_iff u w s e c' a δ n L' w' m').mp hL'
    have hT_eq := stage_set_eq u w s e c' a δ n
    rw [hT_eq] at hIL'
    exact helLev c' (fun i => (L' i : Set V)) w' m' ((proper_iff u w s c').mp hc')
      ((adm_iff u w s e c' a (n + 1)).mp hadm') hm'
      ⟨hIL'.1, fun i hi => ⟨(hIL'.2 i hi).1, by have := (hIL'.2 i hi).2; rw [clo_finset_eq] at this; simpa using this⟩⟩
  let Lf : ℕ → Finset V := fun i => (L i).toFinset
  have hLf : ∀ i, (Lf i : Set V) = L i := fun i => Set.coe_toFinset (L i)
  have hL' : IsLevels (mkEnds u w) s c e a δ n Lf f m := by
    rw [isLevels_iff u w s e]
    have hT_eq := stage_set_eq u w s e c a δ n
    refine ⟨by rw [hLf, hT_eq]; exact hIL.1, fun i hi => ⟨?_, ?_⟩⟩
    · simpa only [hLf, hT_eq] using (hIL.2 i hi).1
    · rw [hLf, clo_finset_eq]; simpa only [Finset.coe_insert, hLf] using (hIL.2 i hi).2
  have hT_eq := stage_set_eq u w s e c a δ n
  have hz' : ∃ v ∈ stage (mkEnds u w) s c e a δ n, Misses (mkEnds u w) s c v a := by
    obtain ⟨v, hv1, hv2⟩ := hz; rw [← hT_eq, Finset.mem_coe] at hv1; exact ⟨v, hv1, hv2⟩
  obtain ⟨gp, hE₁⟩ : ∃ g, IsExit (mkEnds u w) s c α β (Lf m) p g r := by
    rw [ex_iff u w s e, hLf]; exact hEp
  obtain ⟨gq, hE₂⟩ : ∃ g, IsExit (mkEnds u w) s c α β (Lf m) q g t := by
    rw [ex_iff u w s e, hLf]; exact hEq
  exact levelExitUniq hloop hdeg' he hEU hEUn helLev' hNB'
    ((proper_iff u w s c).mpr hc) ((adm_iff u w s e c a (n + 1)).mpr hadm)
    hz' hL' hm haα (Set.mem_toFinset.mpr hzL) hzα hE₁ hE₂

end Bridge
end GSLeaf5

theorem OMA.solution : OMA.R_opg_seymours_r_graph_conjecture_R4_H2_R1_H1_R1.H2 := GSLeaf5.sol_main
