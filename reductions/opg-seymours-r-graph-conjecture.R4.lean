import OMAStatements.S_opg_seymours_r_graph_conjecture
import Mathlib

-- Reduction opg-seymours-r-graph-conjecture.R4 of Seymour's r-graph conjecture
-- Adapted from jtraverso/goldberg-seymour (Apache-2.0, Juan Pablo Traverso Gianini, 2026)
-- Credit: @laurilehtinen

namespace OMA.R_opg_seymours_r_graph_conjecture_R4

open Classical Finset

private lemma card_colour_eq {V ι:Type} [Fintype V] [Fintype ι] (u w : ι → V)
    (hloop : ∀ i, u i ≠ w i) {s : Finset ι} {k : ℕ} {c : ι → Fin k}
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, (u i = x ∨ w i = x) → (u j = x ∨ w j = x) → c i ≠ c j)
    (X : Finset V) (β : Fin k) :
    #(X.filter fun x => ∀ i ∈ s, u i = x ∨ w i = x → c i ≠ β) +
      2 * #(s.filter fun i => (u i ∈ X ∧ w i ∈ X) ∧ c i = β) +
      #(s.filter fun i => (u i ∈ X ↔ w i ∉ X) ∧ c i = β) = #X := by
  let S := s.filter fun i => c i = β
  have h1 : ∀ x : V, #(S.filter fun i => u i = x ∨ w i = x) +
      (if ∀ i ∈ s, u i = x ∨ w i = x → c i ≠ β then 1 else 0) = 1 := by
    intro x
    by_cases hm : ∀ i ∈ s, u i = x ∨ w i = x → c i ≠ β
    · have hempty : S.filter (fun i => u i = x ∨ w i = x) = ∅ := by
        ext i; simp only [S, mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨his, hci⟩, hinc⟩; exact hm i his hinc hci
      rw [hempty, card_empty, zero_add, if_pos hm]
    · have hm' : ∃ i₀ ∈ s, (u i₀ = x ∨ w i₀ = x) ∧ c i₀ = β := by simpa using hm
      obtain ⟨i₀, hi₀s, hi₀x, hi₀c⟩ := hm'
      have hsing : S.filter (fun i => u i = x ∨ w i = x) = {i₀} := by
        ext i; simp only [S, mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨⟨his, hci⟩, hix⟩ => ?_, fun h => by subst h; exact ⟨⟨hi₀s, hi₀c⟩, hi₀x⟩⟩
        by_contra hne
        exact hc i his i₀ hi₀s hne x hix hi₀x (hci.trans hi₀c.symm)
      simp [hsing, hm]
  have h2 : ∀ i : ι, #(X.filter fun x => u i = x ∨ w i = x) =
      2 * (if u i ∈ X ∧ w i ∈ X then 1 else 0) + (if (u i ∈ X ↔ w i ∉ X) then 1 else 0) := by
    intro i
    have hpair : X.filter (fun x => u i = x ∨ w i = x) = X ∩ {u i, w i} := by
      ext x; simp [eq_comm]
    rw [hpair]
    by_cases hu : u i ∈ X <;> by_cases hw : w i ∈ X
    · have : X ∩ {u i, w i} = {u i, w i} :=
        inter_eq_right.mpr (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      rw [this, card_pair (hloop i)]; simp [hu, hw]
    · have : X ∩ {u i, w i} = {u i} := by
        ext x; simp only [mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, h⟩ => h.elim id (fun h' => absurd (h' ▸ hx) hw), fun h => ⟨h ▸ hu, Or.inl h⟩⟩
      rw [this]; simp [hu, hw]
    · have : X ∩ {u i, w i} = {w i} := by
        ext x; simp only [mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, h⟩ => h.elim (fun h' => absurd (h' ▸ hx) hu) id, fun h => ⟨h ▸ hw, Or.inr h⟩⟩
      rw [this]; simp [hu, hw]
    · have : X ∩ {u i, w i} = ∅ := by
        ext x; simp only [mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨hx, rfl | rfl⟩ <;> contradiction
      rw [this]; simp [hu, hw]
  have hswap : ∑ x ∈ X, #(S.filter fun i => u i = x ∨ w i = x) =
      ∑ i ∈ S, #(X.filter fun x => u i = x ∨ w i = x) := by
    simp only [card_filter]; rw [sum_comm]
  have hleft : ∑ x ∈ X, #(S.filter fun i => u i = x ∨ w i = x) +
      #(X.filter fun x => ∀ i ∈ s, u i = x ∨ w i = x → c i ≠ β) = #X := by
    rw [card_filter, ← sum_add_distrib, card_eq_sum_ones]
    exact sum_congr rfl fun x _ => h1 x
  have hright : ∑ i ∈ S, #(X.filter fun x => u i = x ∨ w i = x) =
      2 * #(s.filter fun i => (u i ∈ X ∧ w i ∈ X) ∧ c i = β) +
      #(s.filter fun i => (u i ∈ X ↔ w i ∉ X) ∧ c i = β) := by
    have e1 : (S.filter fun i => u i ∈ X ∧ w i ∈ X) = s.filter fun i => (u i ∈ X ∧ w i ∈ X) ∧ c i = β := by
      ext i; simp only [S, mem_filter]; tauto
    have e2 : (S.filter fun i => u i ∈ X ↔ w i ∉ X) = s.filter fun i => (u i ∈ X ↔ w i ∉ X) ∧ c i = β := by
      ext i; simp only [S, mem_filter]; tauto
    rw [sum_congr rfl (fun i _ => h2 i), sum_add_distrib, ← mul_sum, ← card_filter, ← card_filter, e1, e2]
  omega

private lemma not_elem_sc {V ι:Type} [Fintype V] [Fintype ι] (u w : ι → V)
    (hloop : ∀ i, u i ≠ w i) {k : ℕ}
    (hρ : ∀ U : Finset V, Odd #U → 3 ≤ #U → 2 * #(univ.filter fun i => u i ∈ U ∧ w i ∈ U) ≤ k * (#U - 1))
    {s : Finset ι} {c : ι → Fin k}
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, (u i = x ∨ w i = x) → (u j = x ∨ w j = x) → c i ≠ c j)
    {e : ι} (he : e ∉ s) {X : Finset V} (huX : u e ∈ X) (hwX : w e ∈ X)
    {β₀ : Fin k} (hβ₀ : ∀ i ∈ s, u i = u e ∨ w i = u e → c i ≠ β₀)
    (hel : ∀ x ∈ (X : Set V), ∀ y ∈ (X : Set V), x ≠ y → ∀ a,
      ¬((∀ i ∈ s, u i = x ∨ w i = x → c i ≠ a) ∧ (∀ i ∈ s, u i = y ∨ w i = y → c i ≠ a)))
    (hcl : ∀ i ∈ s, (u i ∈ X ↔ w i ∉ X) → ∀ z ∈ X, ¬(∀ j ∈ s, u j = z ∨ w j = z → c j ≠ c i))
    (hbd : ∀ b : Fin k, #(s.filter fun i => (u i ∈ X ↔ w i ∉ X) ∧ c i = b) ≤ 1) : False := by
  have hM1 : ∀ β, #(X.filter fun x => ∀ i ∈ s, u i = x ∨ w i = x → c i ≠ β) ≤ 1 := by
    intro β; rw [card_le_one]; intro a ha b hb
    rw [mem_filter] at ha hb; by_contra hab; exact hel a ha.1 b hb.1 hab β ⟨ha.2, hb.2⟩
  have hB0 : ∀ β, ∀ x ∈ X, (∀ i ∈ s, u i = x ∨ w i = x → c i ≠ β) →
      #(s.filter fun i => (u i ∈ X ↔ w i ∉ X) ∧ c i = β) = 0 := by
    intro β x hx hm; rw [card_eq_zero, filter_eq_empty_iff]
    rintro i hi ⟨hb, rfl⟩; exact hcl i hi hb x hx hm
  have hodd : Odd #X := by
    have h := card_colour_eq u w hloop hc X β₀
    have h1 : #(X.filter fun x => ∀ i ∈ s, u i = x ∨ w i = x → c i ≠ β₀) = 1 := by
      have := hM1 β₀
      have hpos : 0 < #(X.filter fun x => ∀ i ∈ s, u i = x ∨ w i = x → c i ≠ β₀) :=
        card_pos.mpr ⟨u e, mem_filter.mpr ⟨huX, hβ₀⟩⟩
      omega
    rw [h1, hB0 β₀ (u e) huX hβ₀] at h
    exact ⟨#(s.filter fun i => (u i ∈ X ∧ w i ∈ X) ∧ c i = β₀), by omega⟩
  have hcls : ∀ β : Fin k, 2 * #(s.filter fun i => (u i ∈ X ∧ w i ∈ X) ∧ c i = β) = #X - 1 := by
    intro β; have h := card_colour_eq u w hloop hc X β; have hm := hM1 β; have hb := hbd β
    obtain ⟨m, hm'⟩ := hodd
    by_cases hz : #(X.filter fun x => ∀ i ∈ s, u i = x ∨ w i = x → c i ≠ β) = 0
    · omega
    · obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
      rw [mem_filter] at hx; have := hB0 β x hx.1 hx.2; omega
  have hsum : 2 * #(s.filter fun i => u i ∈ X ∧ w i ∈ X) = k * (#X - 1) := by
    have hsplit : #(s.filter fun i => u i ∈ X ∧ w i ∈ X) =
        ∑ β : Fin k, #((s.filter fun i => u i ∈ X ∧ w i ∈ X).filter fun i => c i = β) :=
      card_eq_sum_card_fiberwise (fun i _ => mem_univ (c i))
    have hfilt : ∀ β : Fin k, ((s.filter fun i => u i ∈ X ∧ w i ∈ X).filter fun i => c i = β) =
        s.filter fun i => (u i ∈ X ∧ w i ∈ X) ∧ c i = β := fun β => by ext i; simp [and_assoc]
    calc 2 * #(s.filter fun i => u i ∈ X ∧ w i ∈ X)
        = ∑ β : Fin k, 2 * #((s.filter fun i => u i ∈ X ∧ w i ∈ X).filter fun i => c i = β) := by
            rw [hsplit, mul_sum]
      _ = ∑ _β : Fin k, (#X - 1) := sum_congr rfl (fun β _ => by rw [hfilt β]; exact hcls β)
      _ = k * (#X - 1) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hsub : insert e (s.filter fun i => u i ∈ X ∧ w i ∈ X) ⊆ univ.filter fun i => u i ∈ X ∧ w i ∈ X := by
    intro i hi; simp only [Finset.mem_insert, mem_filter, mem_univ, true_and] at hi ⊢
    rcases hi with rfl | ⟨_, h⟩
    · exact ⟨huX, hwX⟩
    · exact h
  have henot : e ∉ s.filter fun i => u i ∈ X ∧ w i ∈ X := fun h => he (mem_filter.mp h).1
  have hcard : #(s.filter fun i => u i ∈ X ∧ w i ∈ X) + 1 ≤ #(univ.filter fun i => u i ∈ X ∧ w i ∈ X) := by
    simpa [card_insert_of_notMem henot] using card_le_card hsub
  have h2 : 2 ≤ #X := by
    have : ({u e, w e} : Finset V) ⊆ X := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    simpa [card_pair (hloop e)] using card_le_card this
  have h3 : 3 ≤ #X := by obtain ⟨m, hm⟩ := hodd; omega
  have hle := hρ X hodd h3
  omega

def H1 : Prop :=
  ∀ {V ι:Type} [Fintype V] [Fintype ι] (u w:ι→V) (s:Finset ι) k e,
let I i x:=u i=x∨w i=x
let M t c x a:=∀ i∈t,I i x→c i≠a
let P t c:=∀ i∈t,∀ j∈t,i≠j→∀ x,I i x→I j x→c i≠c j
let clo t c U:={x|∀ W:Set V,U⊆W→(∀ i∈t,(u i∈W↔w i∉W)→∀ z∈W,¬M t c z (c i))→x∈W}
(∀ i,u i≠w i)→(∀ x,#(univ.filter (I · x)) < k)→(¬∃ c:ι→Fin k,P s c∧∀ i∈s,∀ x,I i x→I e x→c i≠c e)→e∉s→
(∀ c:ι→Fin k,P s c→∀ x∈clo s c {u e,w e},∀ y∈clo s c {u e,w e},x≠y→∀ a,¬(M s c x a∧M s c y a))∧
((∀ U:Finset V,Odd #U→3≤#U→2*#(univ.filter fun i=>u i∈U∧w i∈U)≤k*(#U-1))→∀ c:ι→Fin k,P s c→∃ e'∈insert e s,∃ c':ι→Fin k,P ((insert e s).erase e') c'∧7≤(clo ((insert e s).erase e') c' {u e',w e'}).ncard)

def H2 : Prop :=
  ∀ {V ι:Type} [Fintype V] [Fintype ι] (u w:ι→V) (s:Finset ι) k e,
let I i x:=u i=x∨w i=x
let M c x a:=∀ i∈s,I i x→c i≠a
let P c:=∀ i∈s,∀ j∈s,i≠j→∀ x,I i x→I j x→c i≠c j
let E c (X:Set V):=∀ x∈X,∀ y∈X,x≠y→∀ a,¬(M c x a∧M c y a)
let clo c U:={x|∀ W:Set V,U⊆W→(∀ i∈s,(u i∈W↔w i∉W)→∀ z∈W,¬M c z (c i))→x∈W}
(∀ i,u i≠w i)→(∀ x,#(univ.filter (I · x)) < k)→(¬∃ c:ι→Fin k,P c∧∀ i∈s,∀ x,I i x→I e x→c i≠c e)→e∉s→(∀ c:ι→Fin k,P c→E c (clo c {u e,w e}))→∀ c:ι→Fin k,P c→7≤(clo c {u e,w e}).ncard→∃ X:Finset V,u e∈X∧w e∈X∧E c (X:Set V)∧(∀ i∈s,(u i∈X↔w i∉X)→∀ z∈X,¬M c z (c i))∧∀ b:Fin k,#(s.filter fun i=>(u i∈X↔w i∉X)∧c i=b)≤1

theorem main : H1 → H2 → type_of% @OMA.S_opg_seymours_r_graph_conjecture.main := by
  intro h1 h2 V E _ _ _ ends hnd r hreg hcut
  let k : ℕ := r + 1
  let u : E → V := fun e => (Quot.out (ends e)).1
  let w : E → V := fun e => (Quot.out (ends e)).2
  have hmem : ∀ e v, v ∈ ends e ↔ u e = v ∨ w e = v := by
    intro e v
    have hq : s(u e, w e) = ends e := Quot.out_eq (ends e)
    rw [← hq, Sym2.mem_iff, eq_comm (a := v), eq_comm (a := v)]
  have hloop : ∀ e, u e ≠ w e := by
    intro e heq
    have hq : s(u e, w e) = ends e := Quot.out_eq (ends e)
    exact hnd e (by rw [← hq, heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hdeg_eq : ∀ x : V, #(univ.filter fun i : E => u i = x ∨ w i = x) = r := by
    intro x
    have heq : (univ.filter fun i : E => u i = x ∨ w i = x) = univ.filter fun i : E => x ∈ ends i := by
      ext i; simp [hmem]
    rw [heq]; exact hreg x
  have hdeg' : ∀ x : V, #(univ.filter fun i : E => (fun i x => u i = x ∨ w i = x) i x) < k := by
    intro x; change #(univ.filter fun i : E => u i = x ∨ w i = x) < r + 1; rw [hdeg_eq x]; omega
  have hρ : ∀ U : Finset V, Odd #U → 3 ≤ #U →
      2 * #(@Finset.filter E (fun i => u i ∈ U ∧ w i ∈ U) (Classical.decPred _) univ) ≤ k * (#U - 1) := by
    intro U hodd h3
    have h2 : ∀ i : E, #(U.filter fun x => u i = x ∨ w i = x) =
        2 * (if u i ∈ U ∧ w i ∈ U then 1 else 0) + (if (u i ∈ U ↔ w i ∉ U) then 1 else 0) := by
      intro i
      have hpair : U.filter (fun x => u i = x ∨ w i = x) = U ∩ {u i, w i} := by
        ext x; simp [eq_comm]
      rw [hpair]
      by_cases hu : u i ∈ U <;> by_cases hw : w i ∈ U
      · have : U ∩ {u i, w i} = {u i, w i} :=
          inter_eq_right.mpr (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        rw [this, card_pair (hloop i)]; simp [hu, hw]
      · have : U ∩ {u i, w i} = {u i} := by
          ext x; simp only [mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hx, h⟩ => h.elim id (fun h' => absurd (h' ▸ hx) hw), fun h => ⟨h ▸ hu, Or.inl h⟩⟩
        rw [this]; simp [hu, hw]
      · have : U ∩ {u i, w i} = {w i} := by
          ext x; simp only [mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hx, h⟩ => h.elim (fun h' => absurd (h' ▸ hx) hu) id, fun h => ⟨h ▸ hw, Or.inr h⟩⟩
        rw [this]; simp [hu, hw]
      · have : U ∩ {u i, w i} = ∅ := by
          ext x; simp only [mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨hx, rfl | rfl⟩ <;> contradiction
        rw [this]; simp [hu, hw]
    have hsum_v : ∑ x ∈ U, #(univ.filter fun i : E => u i = x ∨ w i = x) = #U * r := by
      rw [sum_congr rfl (fun x _ => hdeg_eq x), sum_const, smul_eq_mul]
    have hswap : ∑ x ∈ U, #(univ.filter fun i : E => u i = x ∨ w i = x) =
        ∑ i ∈ univ, #(U.filter fun x => u i = x ∨ w i = x) := by
      simp only [card_filter]; rw [sum_comm]
    have hsum_e : ∑ i ∈ univ, #(U.filter fun x => u i = x ∨ w i = x) =
        2 * #(univ.filter fun i : E => u i ∈ U ∧ w i ∈ U) +
        #(univ.filter fun i : E => u i ∈ U ↔ w i ∉ U) := by
      rw [sum_congr rfl (fun i _ => h2 i), sum_add_distrib, ← mul_sum, ← card_filter, ← card_filter]
    have hcut_eq : (univ.filter fun i : E => u i ∈ U ↔ w i ∉ U) =
        univ.filter fun i : E => (∃ v : V, v ∈ ends i ∧ v ∈ U) ∧ ∃ v : V, v ∈ ends i ∧ v ∉ U := by
      ext i; simp only [mem_filter, mem_univ, true_and, hmem]
      constructor
      · intro h
        by_cases hu : u i ∈ U
        · exact ⟨⟨u i, Or.inl rfl, hu⟩, ⟨w i, Or.inr rfl, h.mp hu⟩⟩
        · exact ⟨⟨w i, Or.inr rfl, by tauto⟩, ⟨u i, Or.inl rfl, hu⟩⟩
      · rintro ⟨⟨v₁, rfl | rfl, hv₁⟩, ⟨v₂, rfl | rfl, hv₂⟩⟩ <;> tauto
    have hcut' : r ≤ #(univ.filter fun i : E => u i ∈ U ↔ w i ∉ U) := by
      rw [hcut_eq]; exact hcut U hodd
    have hmul : #U * r = r * (#U - 1) + r := by
      have : #U = (#U - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    have hle1 : 2 * #(univ.filter fun i : E => u i ∈ U ∧ w i ∈ U) ≤ r * (#U - 1) := by
      omega
    have hle2 : r * (#U - 1) ≤ (r + 1) * (#U - 1) := Nat.mul_le_mul_right (#U - 1) (Nat.le_succ r)
    have hflt : @Finset.filter E (fun i => u i ∈ U ∧ w i ∈ U) (Classical.decPred _) univ =
        univ.filter fun i : E => u i ∈ U ∧ w i ∈ U := by ext i; simp
    rw [hflt]
    exact hle1.trans hle2
  have hall : ∀ s : Finset E, ∃ c : E → Fin k,
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, (u i = x ∨ w i = x) → (u j = x ∨ w j = x) → c i ≠ c j := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => ⟨0, Nat.succ_pos r⟩, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert e s₀ he ih =>
      obtain ⟨c₀, hc₀⟩ := ih
      by_contra hno
      have hno' : ¬ ∃ c : E → Fin k,
          (∀ i ∈ s₀, ∀ j ∈ s₀, i ≠ j → ∀ x, (u i = x ∨ w i = x) → (u j = x ∨ w j = x) → c i ≠ c j) ∧
          ∀ i ∈ s₀, ∀ x, (u i = x ∨ w i = x) → (u e = x ∨ w e = x) → c i ≠ c e := by
        rintro ⟨c, hc1, hc2⟩
        apply hno; refine ⟨c, fun i hi j hj hij x hix hjx => ?_⟩
        simp only [Finset.mem_insert] at hi hj
        rcases hi with rfl | hi <;> rcases hj with rfl | hj
        · exact absurd rfl hij
        · exact (hc2 j hj x hjx hix).symm
        · exact hc2 i hi x hix hjx
        · exact hc1 i hi j hj hij x hix hjx
      obtain ⟨_, h7ex⟩ := h1 u w s₀ k e hloop (by convert hdeg') hno' he
      obtain ⟨e', he', c', hc', h7⟩ := h7ex (by convert hρ) c₀ hc₀
      let s₁ := (insert e s₀).erase e'
      have he's : e' ∉ s₁ := notMem_erase e' _
      have hno₁ : ¬ ∃ c : E → Fin k,
          (∀ i ∈ s₁, ∀ j ∈ s₁, i ≠ j → ∀ x, (u i = x ∨ w i = x) → (u j = x ∨ w j = x) → c i ≠ c j) ∧
          ∀ i ∈ s₁, ∀ x, (u i = x ∨ w i = x) → (u e' = x ∨ w e' = x) → c i ≠ c e' := by
        rintro ⟨c, hc1, hc2⟩
        apply hno; refine ⟨c, fun i hi j hj hij x hix hjx => ?_⟩
        by_cases hie : i = e'
        · subst hie
          have hj1 : j ∈ s₁ := mem_erase.mpr ⟨hij.symm, hj⟩
          exact (hc2 j hj1 x hjx hix).symm
        · have hi1 : i ∈ s₁ := mem_erase.mpr ⟨hie, hi⟩
          by_cases hje : j = e'
          · subst hje; exact hc2 i hi1 x hix hjx
          · exact hc1 i hi1 j (mem_erase.mpr ⟨hje, hj⟩) hij x hix hjx
      have hNB0 := (h1 u w s₁ k e' hloop (by convert hdeg') hno₁ he's).1
      obtain ⟨X, huX, hwX, hel, hcl, hbd⟩ := h2 u w s₁ k e' hloop (by convert hdeg') hno₁ he's hNB0 c' hc' h7
      have hmiss : ∃ β₀ : Fin k, ∀ i ∈ s₁, u i = u e' ∨ w i = u e' → c' i ≠ β₀ := by
        by_contra hnone; push Not at hnone
        have hinj : Function.Injective (fun a : Fin k => Classical.choose (hnone a)) := by
          intro a b hab
          have ha := (Classical.choose_spec (hnone a)).2.2
          have hb := (Classical.choose_spec (hnone b)).2.2
          dsimp only at hab; rw [hab] at ha; exact ha.symm.trans hb
        have hle : k ≤ #(univ.filter fun i : E => u i = u e' ∨ w i = u e') := by
          have : #(univ.image fun a : Fin k => Classical.choose (hnone a)) ≤
              #(univ.filter fun i : E => u i = u e' ∨ w i = u e') :=
            card_le_card (by
              intro i hi; obtain ⟨a, _, rfl⟩ := mem_image.mp hi
              exact mem_filter.mpr ⟨mem_univ _, (Classical.choose_spec (hnone a)).2.1⟩)
          rwa [Finset.card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at this
        have := hdeg' (u e'); change #(univ.filter fun i : E => u i = u e' ∨ w i = u e') < k at this
        omega
      obtain ⟨β₀, hβ₀⟩ := hmiss
      exact not_elem_sc u w hloop (by convert hρ) hc' he's huX hwX hβ₀ hel hcl hbd
  obtain ⟨c, hc⟩ := hall univ
  refine ⟨c, fun e f hef ⟨v, hve, hvf⟩ => hc e (mem_univ _) f (mem_univ _) hef v ((hmem e v).mp hve) ((hmem f v).mp hvf)⟩

end OMA.R_opg_seymours_r_graph_conjecture_R4
