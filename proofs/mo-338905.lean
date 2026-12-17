import OMAStatements.S_mo_338905
import Mathlib

namespace MO338905

open OMA.S_mo_338905

noncomputable def cycleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

lemma cycleCount_le {n : ℕ} (σ : Equiv.Perm (Fin n)) : cycleCount σ ≤ n := by
  have hle := Nat.card_le_card_of_surjective
    (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) Quotient.mk_surjective
  simpa [cycleCount] using hle

lemma cycleCount_pos {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) : 0 < cycleCount σ := by
  have _ : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
    ⟨Quotient.mk _ ⟨0, hn⟩⟩
  exact Nat.card_pos

lemma isGeodesic_iff_cycleCount {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    IsGeodesic σ ↔ cycleCount σ + cycleCount (σ⁻¹ * finRotate n) = n + 1 := by
  unfold IsGeodesic transpositionLength cycleCount
  have h1 : cycleCount σ ≤ n := cycleCount_le σ
  have h2 : cycleCount (σ⁻¹ * finRotate n) ≤ n := cycleCount_le _
  unfold cycleCount at h1 h2
  omega

lemma finRotate_succ_apply {n : ℕ} (i : Fin (n + 1)) :
    finRotate (n + 1) i = if h : i.val < n then ⟨i.val + 1, Nat.succ_lt_succ h⟩ else 0 := by
  by_cases h : i.val < n
  · rw [dif_pos h]
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (Nat.succ_lt_succ h)]
  · rw [dif_neg h]
    have heq : i = Fin.last n := by
      ext
      simp [Fin.last]
      omega
    rw [heq, finRotate_last]

lemma finRotate_succ_ne_self {n : ℕ} (hn : 0 < n) (x : Fin (n + 1)) :
    finRotate (n + 1) x ≠ x := by
  rw [finRotate_succ_apply]
  by_cases h : x.val < n
  · rw [dif_pos h]
    intro heq
    have hv := congrArg Fin.val heq
    simp at hv
  · rw [dif_neg h]
    intro heq
    have hv := congrArg Fin.val heq
    simp at hv
    omega

private lemma exists_succAbove_eq {n : ℕ} {x y : Fin (n + 1)} (h : y ≠ x) :
    ∃ i : Fin n, x.succAbove i = y :=
  Fin.exists_succAbove_eq h

noncomputable def spliceFun {n : ℕ} (x : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1))) :
    Fin n → Fin n := fun i =>
  if h : σ (x.succAbove i) = x then
    (exists_succAbove_eq (show σ x ≠ x from fun hx =>
      Fin.succAbove_ne x i (σ.injective (h.trans hx.symm)))).choose
  else
    (exists_succAbove_eq h).choose

lemma succAbove_spliceFun {n : ℕ} (x : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    x.succAbove (spliceFun x σ i) =
      if σ (x.succAbove i) = x then σ x else σ (x.succAbove i) := by
  unfold spliceFun
  by_cases h : σ (x.succAbove i) = x
  · rw [dif_pos h, if_pos h]
    exact (exists_succAbove_eq (show σ x ≠ x from fun hx =>
      Fin.succAbove_ne x i (σ.injective (h.trans hx.symm)))).choose_spec
  · rw [dif_neg h, if_neg h]
    exact (exists_succAbove_eq h).choose_spec

private lemma perm_inv_apply {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

private lemma perm_apply_inv {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

lemma spliceFun_comp_inv {n : ℕ} (x : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    spliceFun x σ⁻¹ (spliceFun x σ i) = i := by
  apply Fin.succAbove_right_injective (p := x)
  rw [succAbove_spliceFun, succAbove_spliceFun]
  by_cases h : σ (x.succAbove i) = x
  · rw [if_pos h]
    have h1 : σ⁻¹ (σ x) = x := perm_inv_apply σ x
    rw [if_pos h1]
    calc
      σ⁻¹ x = σ⁻¹ (σ (x.succAbove i)) := by rw [h]
      _ = x.succAbove i := perm_inv_apply σ _
  · rw [if_neg h]
    have h1 : σ⁻¹ (σ (x.succAbove i)) ≠ x := by
      rw [perm_inv_apply]
      exact Fin.succAbove_ne x i
    rw [if_neg h1, perm_inv_apply]

noncomputable def splicePerm {n : ℕ} (x : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin n) where
  toFun := spliceFun x σ
  invFun := spliceFun x σ⁻¹
  left_inv := spliceFun_comp_inv x σ
  right_inv := fun i => by simpa using spliceFun_comp_inv x σ⁻¹ i

lemma succAbove_splicePerm {n : ℕ} (x : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    x.succAbove (splicePerm x σ i) =
      if σ (x.succAbove i) = x then σ x else σ (x.succAbove i) :=
  succAbove_spliceFun x σ i

lemma splicePerm_inv {n : ℕ} (x : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1))) :
    (splicePerm x σ)⁻¹ = splicePerm x σ⁻¹ := by
  ext i
  rfl

lemma sameCycle_iff_exists_nat_pow {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (a b : α) :
    σ.SameCycle a b ↔ ∃ k : ℕ, (σ ^ k) a = b := by
  constructor
  · rintro ⟨m, rfl⟩
    have hord : 0 < orderOf σ := orderOf_pos σ
    refine ⟨(m % (orderOf σ : ℤ)).toNat, ?_⟩
    have hmod_nn : 0 ≤ m % (orderOf σ : ℤ) := Int.emod_nonneg m (by positivity)
    have hpow : σ ^ (m % (orderOf σ : ℤ)) = σ ^ m := by
      have hdiv : (orderOf σ : ℤ) * (m / (orderOf σ : ℤ)) + m % (orderOf σ : ℤ) = m :=
        Int.mul_ediv_add_emod m (orderOf σ : ℤ)
      calc
        σ ^ (m % (orderOf σ : ℤ))
            = σ ^ ((orderOf σ : ℤ) * (m / (orderOf σ : ℤ)) + m % (orderOf σ : ℤ)) := by
              rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
        _ = σ ^ m := by rw [hdiv]
    rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nn, hpow]
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ℤ), by simp⟩

lemma sameCycle_splicePerm_iff {n : ℕ} (x : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1)))
    (i j : Fin n) :
    (splicePerm x σ).SameCycle i j ↔ σ.SameCycle (x.succAbove i) (x.succAbove j) := by
  rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
  constructor
  · rintro ⟨k, rfl⟩
    induction k generalizing i with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      have hstep : ∃ m : ℕ, (σ ^ m) (x.succAbove i) = x.succAbove (splicePerm x σ i) := by
        rw [succAbove_splicePerm]
        by_cases h : σ (x.succAbove i) = x
        · rw [if_pos h]
          exact ⟨2, by simp [pow_succ, h]⟩
        · rw [if_neg h]
          exact ⟨1, by simp⟩
      obtain ⟨m₁, hm₁⟩ := hstep
      obtain ⟨m₂, hm₂⟩ := ih (splicePerm x σ i)
      refine ⟨m₂ + m₁, ?_⟩
      rw [pow_add, Equiv.Perm.mul_apply, hm₁, hm₂, pow_succ, Equiv.Perm.mul_apply]
  · rintro ⟨k, hk⟩
    induction k using Nat.strongRecOn generalizing i with
    | ind k ih =>
      cases k with
      | zero =>
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hk
        exact ⟨0, by simp [Fin.succAbove_right_injective hk]⟩
      | succ k' =>
        rw [pow_succ, Equiv.Perm.mul_apply] at hk
        by_cases h : σ (x.succAbove i) = x
        · rw [h] at hk
          cases k' with
          | zero =>
            simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hk
            exact absurd hk.symm (Fin.succAbove_ne x j)
          | succ k'' =>
            rw [pow_succ, Equiv.Perm.mul_apply] at hk
            have hsp : x.succAbove (splicePerm x σ i) = σ x := by
              rw [succAbove_splicePerm, if_pos h]
            rw [← hsp] at hk
            obtain ⟨m, hm⟩ := ih k'' (by omega) (splicePerm x σ i) hk
            exact ⟨m + 1, by rw [pow_succ, Equiv.Perm.mul_apply, hm]⟩
        · have hsp : x.succAbove (splicePerm x σ i) = σ (x.succAbove i) := by
            rw [succAbove_splicePerm, if_neg h]
          rw [← hsp] at hk
          obtain ⟨m, hm⟩ := ih k' (by omega) (splicePerm x σ i) hk
          exact ⟨m + 1, by rw [pow_succ, Equiv.Perm.mul_apply, hm]⟩

lemma cycleCount_splicePerm_of_fixed {n : ℕ} {x : Fin (n + 1)} {σ : Equiv.Perm (Fin (n + 1))}
    (hx : σ x = x) :
    cycleCount (splicePerm x σ) + 1 = cycleCount σ := by
  classical
  let Q1 := Quotient (Equiv.Perm.SameCycle.setoid (splicePerm x σ))
  let Q2 := Quotient (Equiv.Perm.SameCycle.setoid σ)
  let c0 : Q2 := Quotient.mk _ x
  have hfix_inv : σ⁻¹ x = x := by
    have h := congrArg (fun z => σ⁻¹ z) hx
    rw [perm_inv_apply] at h
    exact h.symm
  have hsame_x : ∀ y : Fin (n + 1), σ.SameCycle x y ↔ y = x := by
    intro y
    constructor
    · rintro ⟨m, rfl⟩
      have hfix : ∀ k : ℤ, (σ ^ k) x = x := fun k => by
        induction k using Int.induction_on with
        | zero => simp
        | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hx, ih]
        | pred k ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, hfix_inv, ih]
      exact hfix m
    · rintro rfl; exact Equiv.Perm.SameCycle.refl σ y
  let f : Option Q1 → Q2
    | none => c0
    | some q => Quotient.liftOn q (fun i => Quotient.mk _ (x.succAbove i)) (fun i j hij => by
        exact Quotient.sound ((sameCycle_splicePerm_iff x σ i j).mp hij))
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some qb =>
          obtain ⟨j, rfl⟩ := Quotient.exists_rep qb
          have hsc : σ.SameCycle x (x.succAbove j) := Quotient.exact hab
          exact absurd ((hsame_x _).mp hsc) (Fin.succAbove_ne x j)
      | some qa =>
        cases b with
        | none =>
          obtain ⟨i, rfl⟩ := Quotient.exists_rep qa
          have hsc : σ.SameCycle x (x.succAbove i) := (Quotient.exact hab).symm
          exact absurd ((hsame_x _).mp hsc) (Fin.succAbove_ne x i)
        | some qb =>
          obtain ⟨i, rfl⟩ := Quotient.exists_rep qa
          obtain ⟨j, rfl⟩ := Quotient.exists_rep qb
          have hsc : σ.SameCycle (x.succAbove i) (x.succAbove j) := Quotient.exact hab
          exact congrArg some (Quotient.sound ((sameCycle_splicePerm_iff x σ i j).mpr hsc))
    · intro q
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q
      by_cases hy : y = x
      · exact ⟨none, by simp [f, c0, hy]⟩
      · obtain ⟨i, hi⟩ := exists_succAbove_eq hy
        exact ⟨some (Quotient.mk _ i), by simp [f, hi]⟩
  have hcard : Nat.card (Option Q1) = Nat.card Q2 :=
    Nat.card_congr (Equiv.ofBijective f hf_bij)
  simpa [cycleCount, Q1, Q2, Nat.card_eq_fintype_card, Fintype.card_option] using hcard

lemma cycleCount_splicePerm_of_not_fixed {n : ℕ} {x : Fin (n + 1)} {σ : Equiv.Perm (Fin (n + 1))}
    (hx : σ x ≠ x) :
    cycleCount (splicePerm x σ) = cycleCount σ := by
  classical
  let Q1 := Quotient (Equiv.Perm.SameCycle.setoid (splicePerm x σ))
  let Q2 := Quotient (Equiv.Perm.SameCycle.setoid σ)
  let f : Q1 → Q2 := Quotient.lift (fun i => Quotient.mk _ (x.succAbove i)) (fun i j hij =>
    Quotient.sound ((sameCycle_splicePerm_iff x σ i j).mp hij))
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨i, rfl⟩ := Quotient.exists_rep a
      obtain ⟨j, rfl⟩ := Quotient.exists_rep b
      have hsc : σ.SameCycle (x.succAbove i) (x.succAbove j) := Quotient.exact hab
      exact Quotient.sound ((sameCycle_splicePerm_iff x σ i j).mpr hsc)
    · intro q
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q
      by_cases hy : y = x
      · obtain ⟨i, hi⟩ := exists_succAbove_eq hx
        refine ⟨Quotient.mk _ i, ?_⟩
        change Quotient.mk _ (x.succAbove i) = Quotient.mk _ y
        rw [hi, hy]
        exact Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)
      · obtain ⟨i, hi⟩ := exists_succAbove_eq hy
        exact ⟨Quotient.mk _ i, by simp [f, hi]⟩
  exact Nat.card_congr (Equiv.ofBijective f hf_bij)

private lemma val_succAbove_of_lt {n : ℕ} (x : Fin (n + 1)) (i : Fin n) (h : i.val < x.val) :
    (x.succAbove i).val = i.val := by
  have hlt : i.castSucc < x := h
  rw [Fin.succAbove_of_castSucc_lt x i hlt]
  rfl

private lemma val_succAbove_of_le {n : ℕ} (x : Fin (n + 1)) (i : Fin n) (h : x.val ≤ i.val) :
    (x.succAbove i).val = i.val + 1 := by
  have hle : x ≤ i.castSucc := h
  rw [Fin.succAbove_of_le_castSucc x i hle]
  rfl

lemma splicePerm_finRotate {n : ℕ} (hn : 0 < n) (x : Fin (n + 1)) :
    splicePerm x (finRotate (n + 1)) = finRotate n := by
  cases n with
  | zero => omega
  | succ m =>
    ext i
    apply congrArg Fin.val
    apply Fin.succAbove_right_injective (p := x)
    rw [succAbove_splicePerm]
    by_cases hix : i.val < x.val
    · have hsucc_i : (x.succAbove i).val = i.val := val_succAbove_of_lt x i hix
      have hilt : (x.succAbove i).val < m + 1 := by omega
      have hrot_i : finRotate (m + 2) (x.succAbove i) = ⟨i.val + 1, by omega⟩ := by
        rw [finRotate_succ_apply, dif_pos hilt]
        ext; simp [hsucc_i]
      by_cases h1 : i.val + 1 = x.val
      · have heq : finRotate (m + 2) (x.succAbove i) = x := by
          ext; simp [hrot_i, h1]
        rw [if_pos heq]
        by_cases hxlt : x.val < m + 1
        · have hilt_m : i.val < m := by omega
          rw [finRotate_succ_apply, dif_pos hxlt, finRotate_succ_apply, dif_pos hilt_m]
          ext
          rw [val_succAbove_of_le x ⟨i.val + 1, Nat.succ_lt_succ hilt_m⟩ (by simp; omega)]
          simp [h1]
        · have hi_not_lt : ¬ i.val < m := by omega
          rw [finRotate_succ_apply, dif_neg hxlt, finRotate_succ_apply, dif_neg hi_not_lt]
          ext
          rw [val_succAbove_of_lt x 0 (by rw [Fin.val_zero]; omega)]
          rfl
      · have hne : finRotate (m + 2) (x.succAbove i) ≠ x := by
          intro heq
          have hv := congrArg Fin.val heq
          simp [hrot_i] at hv
          exact h1 hv
        have hilt_m : i.val < m := by omega
        rw [if_neg hne, hrot_i, finRotate_succ_apply, dif_pos hilt_m]
        ext
        rw [val_succAbove_of_lt x ⟨i.val + 1, Nat.succ_lt_succ hilt_m⟩ (by simp; omega)]
    · have hsucc_i : (x.succAbove i).val = i.val + 1 := val_succAbove_of_le x i (by omega)
      by_cases hilt_m : i.val < m
      · have hlt2 : (x.succAbove i).val < m + 1 := by omega
        have hrot_i : finRotate (m + 2) (x.succAbove i) = ⟨i.val + 2, by omega⟩ := by
          rw [finRotate_succ_apply, dif_pos hlt2]
          ext; simp [hsucc_i]
        have hne : finRotate (m + 2) (x.succAbove i) ≠ x := by
          intro heq
          have hv := congrArg Fin.val heq
          simp [hrot_i] at hv
          omega
        rw [if_neg hne, hrot_i, finRotate_succ_apply, dif_pos hilt_m]
        ext
        rw [val_succAbove_of_le x ⟨i.val + 1, Nat.succ_lt_succ hilt_m⟩ (by simp; omega)]
      · have hnotlt : ¬ (x.succAbove i).val < m + 1 := by omega
        have hrot_i : finRotate (m + 2) (x.succAbove i) = 0 := by
          rw [finRotate_succ_apply, dif_neg hnotlt]
        have hrot_rhs : finRotate (m + 1) i = 0 := by
          rw [finRotate_succ_apply, dif_neg hilt_m]
        rw [hrot_rhs]
        by_cases hx0 : x = 0
        · rw [if_pos (hrot_i.trans hx0.symm), hx0, finRotate_succ_apply,
            dif_pos (show (0 : Fin (m + 2)).val < m + 1 by simp)]
          ext
          rw [val_succAbove_of_le 0 0 (by simp)]
          rfl
        · rw [if_neg (by rw [hrot_i]; exact Ne.symm hx0), hrot_i]
          ext
          have hxv : x.val ≠ 0 := fun hv => hx0 (Fin.ext hv)
          rw [val_succAbove_of_lt x 0 (by rw [Fin.val_zero]; omega)]
          rfl

lemma splicePerm_inv_mul_finRotate {n : ℕ} (hn : 0 < n) (x : Fin (n + 1))
    (σ : Equiv.Perm (Fin (n + 1)))
    (hcase : σ x = x ∨ σ x = finRotate (n + 1) x) :
    (splicePerm x σ)⁻¹ * finRotate n = splicePerm x (σ⁻¹ * finRotate (n + 1)) := by
  ext i
  apply congrArg Fin.val
  apply Fin.succAbove_right_injective (p := x)
  rw [Equiv.Perm.mul_apply, splicePerm_inv, succAbove_splicePerm, succAbove_splicePerm]
  rw [← splicePerm_finRotate hn x, succAbove_splicePerm]
  rcases hcase with hfix | hrot
  · have hfix_inv : σ⁻¹ x = x := by
      have h := congrArg (fun z => σ⁻¹ z) hfix
      rw [perm_inv_apply] at h
      exact h.symm
    by_cases hr : finRotate (n + 1) (x.succAbove i) = x
    · rw [if_pos hr]
      have h1 : (σ⁻¹ * finRotate (n + 1)) (x.succAbove i) = x := by
        rw [Equiv.Perm.mul_apply, hr, hfix_inv]
      rw [if_pos h1]
      have h2 : σ⁻¹ (finRotate (n + 1) x) ≠ x := by
        intro heq
        have h3 := congrArg σ heq
        rw [perm_apply_inv, hfix] at h3
        exact finRotate_succ_ne_self hn x h3
      rw [if_neg h2, Equiv.Perm.mul_apply]
    · rw [if_neg hr]
      have h1 : σ⁻¹ (finRotate (n + 1) (x.succAbove i)) ≠ x := by
        intro heq
        have h3 := congrArg σ heq
        rw [perm_apply_inv, hfix] at h3
        exact hr h3
      rw [if_neg h1, if_neg (show (σ⁻¹ * finRotate (n + 1)) (x.succAbove i) ≠ x from h1),
        Equiv.Perm.mul_apply]
  · have htau_fix : (σ⁻¹ * finRotate (n + 1)) x = x := by
      rw [Equiv.Perm.mul_apply, ← hrot, perm_inv_apply]
    have htau_ne : (σ⁻¹ * finRotate (n + 1)) (x.succAbove i) ≠ x := by
      intro heq
      exact Fin.succAbove_ne x i ((σ⁻¹ * finRotate (n + 1)).injective (heq.trans htau_fix.symm))
    rw [if_neg htau_ne, Equiv.Perm.mul_apply]
    by_cases hr : finRotate (n + 1) (x.succAbove i) = x
    · rw [if_pos hr, ← hrot, perm_inv_apply, if_pos rfl, hr]
    · rw [if_neg hr]
      have hne2 : σ⁻¹ (finRotate (n + 1) (x.succAbove i)) ≠ x := htau_ne
      rw [if_neg hne2]

lemma isGeodesic_iff_splicePerm {n : ℕ} (hn : 0 < n) (x : Fin (n + 1))
    (σ : Equiv.Perm (Fin (n + 1)))
    (hcase : σ x = x ∨ σ x = finRotate (n + 1) x) :
    IsGeodesic σ ↔ IsGeodesic (splicePerm x σ) := by
  rw [isGeodesic_iff_cycleCount (show 0 < n + 1 from Nat.succ_pos n), isGeodesic_iff_cycleCount hn]
  rw [splicePerm_inv_mul_finRotate hn x σ hcase]
  rcases hcase with hfix | hrot
  · have hc1 : cycleCount (splicePerm x σ) + 1 = cycleCount σ :=
      cycleCount_splicePerm_of_fixed hfix
    have htau_ne : (σ⁻¹ * finRotate (n + 1)) x ≠ x := by
      rw [Equiv.Perm.mul_apply]
      intro heq
      have h3 := congrArg σ heq
      rw [perm_apply_inv, hfix] at h3
      exact finRotate_succ_ne_self hn x h3
    have hc2 : cycleCount (splicePerm x (σ⁻¹ * finRotate (n + 1))) =
        cycleCount (σ⁻¹ * finRotate (n + 1)) :=
      cycleCount_splicePerm_of_not_fixed htau_ne
    omega
  · have hne : σ x ≠ x := by rw [hrot]; exact finRotate_succ_ne_self hn x
    have hc1 : cycleCount (splicePerm x σ) = cycleCount σ :=
      cycleCount_splicePerm_of_not_fixed hne
    have htau_fix : (σ⁻¹ * finRotate (n + 1)) x = x := by
      rw [Equiv.Perm.mul_apply, ← hrot, perm_inv_apply]
    have hc2 : cycleCount (splicePerm x (σ⁻¹ * finRotate (n + 1))) + 1 =
        cycleCount (σ⁻¹ * finRotate (n + 1)) :=
      cycleCount_splicePerm_of_fixed htau_fix
    omega

lemma exists_fixed_or_rotate_of_isGeodesic {n : ℕ} (_hn : 0 < n)
    (σ : Equiv.Perm (Fin (n + 1))) (hgeo : IsGeodesic σ) :
    ∃ x : Fin (n + 1), σ x = x ∨ σ x = finRotate (n + 1) x := by
  classical
  have hsum : cycleCount σ + cycleCount (σ⁻¹ * finRotate (n + 1)) = n + 2 :=
    (isGeodesic_iff_cycleCount (show 0 < n + 1 from Nat.succ_pos n) σ).mp hgeo
  have hbound : ∀ τ : Equiv.Perm (Fin (n + 1)),
      (∀ x, τ x ≠ x) → 2 * cycleCount τ ≤ n + 1 := by
    intro τ hnofix
    let Q := Quotient (Equiv.Perm.SameCycle.setoid τ)
    have hcard_ge2 : ∀ q : Q,
        2 ≤ (Finset.univ.filter fun y : Fin (n + 1) => Quotient.mk _ y = q).card := by
      intro q
      obtain ⟨a, rfl⟩ := Quotient.exists_rep q
      have h1 : a ∈ Finset.univ.filter (fun y : Fin (n + 1) =>
          Quotient.mk (Equiv.Perm.SameCycle.setoid τ) y = Quotient.mk _ a) := by simp
      have h2 : τ a ∈ Finset.univ.filter (fun y : Fin (n + 1) =>
          Quotient.mk (Equiv.Perm.SameCycle.setoid τ) y = Quotient.mk _ a) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)
      have hsub : ({a, τ a} : Finset (Fin (n + 1))) ⊆
          Finset.univ.filter (fun y : Fin (n + 1) =>
            Quotient.mk (Equiv.Perm.SameCycle.setoid τ) y = Quotient.mk _ a) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact h1
        · exact h2
      have hpair : ({a, τ a} : Finset (Fin (n + 1))).card = 2 :=
        Finset.card_pair (Ne.symm (hnofix a))
      exact hpair ▸ Finset.card_le_card hsub
    have hpart :
        ∑ q : Q, (Finset.univ.filter fun y : Fin (n + 1) => Quotient.mk _ y = q).card = n + 1 := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (f := fun y : Fin (n + 1) => (Quotient.mk (Equiv.Perm.SameCycle.setoid τ) y : Q))
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simpa using h1.symm
    have hsum_le : ∑ _q : Q, (2 : ℕ) ≤ n + 1 :=
      (Finset.sum_le_sum fun q _ => hcard_ge2 q).trans_eq hpart
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_le
    have hq : Fintype.card Q = cycleCount τ := (Nat.card_eq_fintype_card).symm
    omega
  by_contra hall
  push Not at hall
  have h1 : 2 * cycleCount σ ≤ n + 1 := hbound σ (fun x => (hall x).1)
  have h2 : 2 * cycleCount (σ⁻¹ * finRotate (n + 1)) ≤ n + 1 := by
    refine hbound _ fun x heq => (hall x).2 ?_
    rw [Equiv.Perm.mul_apply] at heq
    have h3 := congrArg σ heq
    rw [perm_apply_inv] at h3
    exact h3.symm
  omega

noncomputable def blockSet {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun y => P.r x y) (Classical.decPred _) Finset.univ

lemma mem_blockSet {n : ℕ} (P : Setoid (Fin n)) (x y : Fin n) :
    y ∈ blockSet P x ↔ P.r x y := by
  simp [blockSet]

lemma self_mem_blockSet {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) :
    x ∈ blockSet P x :=
  (mem_blockSet P x x).mpr (P.iseqv.1 x)

lemma blockSet_nonempty {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) :
    (blockSet P x).Nonempty :=
  ⟨x, self_mem_blockSet P x⟩

lemma blockSet_eq_of_rel {n : ℕ} (P : Setoid (Fin n)) {x y : Fin n} (h : P.r x y) :
    blockSet P x = blockSet P y := by
  ext z
  simp only [mem_blockSet]
  exact ⟨fun hxz => P.iseqv.3 (P.iseqv.2 h) hxz, fun hyz => P.iseqv.3 h hyz⟩

noncomputable def aboveSet {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) : Finset (Fin n) :=
  (blockSet P x).filter (fun y => x < y)

noncomputable def belowSet {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) : Finset (Fin n) :=
  (blockSet P x).filter (fun y => y < x)

lemma mem_aboveSet {n : ℕ} (P : Setoid (Fin n)) (x y : Fin n) :
    y ∈ aboveSet P x ↔ P.r x y ∧ x < y := by
  simp [aboveSet, mem_blockSet]

lemma mem_belowSet {n : ℕ} (P : Setoid (Fin n)) (x y : Fin n) :
    y ∈ belowSet P x ↔ P.r x y ∧ y < x := by
  simp [belowSet, mem_blockSet]

noncomputable def canonNext {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) : Fin n :=
  if h : (aboveSet P x).Nonempty then
    (aboveSet P x).min' h
  else
    (blockSet P x).min' (blockSet_nonempty P x)

noncomputable def canonPrev {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) : Fin n :=
  if h : (belowSet P x).Nonempty then
    (belowSet P x).max' h
  else
    (blockSet P x).max' (blockSet_nonempty P x)

lemma rel_canonNext {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) :
    P.r x (canonNext P x) := by
  unfold canonNext
  by_cases h : (aboveSet P x).Nonempty
  · rw [dif_pos h]
    exact ((mem_aboveSet P x _).mp (Finset.min'_mem _ h)).1
  · rw [dif_neg h]
    exact (mem_blockSet P x _).mp (Finset.min'_mem _ (blockSet_nonempty P x))

lemma rel_canonPrev {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) :
    P.r x (canonPrev P x) := by
  unfold canonPrev
  by_cases h : (belowSet P x).Nonempty
  · rw [dif_pos h]
    exact ((mem_belowSet P x _).mp (Finset.max'_mem _ h)).1
  · rw [dif_neg h]
    exact (mem_blockSet P x _).mp (Finset.max'_mem _ (blockSet_nonempty P x))

lemma canonPrev_canonNext {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) :
    canonPrev P (canonNext P x) = x := by
  have hrel : P.r x (canonNext P x) := rel_canonNext P x
  have hblk : blockSet P (canonNext P x) = blockSet P x := (blockSet_eq_of_rel P hrel).symm
  unfold canonNext at hrel hblk ⊢
  by_cases h : (aboveSet P x).Nonempty
  · rw [dif_pos h] at hrel hblk ⊢
    set y := (aboveSet P x).min' h
    have hy_mem : y ∈ aboveSet P x := Finset.min'_mem _ h
    have hxy : x < y := ((mem_aboveSet P x y).mp hy_mem).2
    have hxb : x ∈ belowSet P y := (mem_belowSet P y x).mpr ⟨P.iseqv.2 hrel, hxy⟩
    have hbne : (belowSet P y).Nonempty := ⟨x, hxb⟩
    unfold canonPrev
    rw [dif_pos hbne]
    apply le_antisymm
    · apply Finset.max'_le
      intro z hz
      have ⟨hyz, hzy⟩ := (mem_belowSet P y z).mp hz
      have hxz : P.r x z := P.iseqv.3 hrel hyz
      by_contra hnot
      push Not at hnot
      have hza : z ∈ aboveSet P x := (mem_aboveSet P x z).mpr ⟨hxz, hnot⟩
      have hle : y ≤ z := Finset.min'_le _ z hza
      exact not_lt_of_ge hle hzy
    · exact Finset.le_max' _ x hxb
  · rw [dif_neg h] at hrel hblk ⊢
    set y := (blockSet P x).min' (blockSet_nonempty P x)
    have hb_empty : ¬ (belowSet P y).Nonempty := by
      rintro ⟨z, hz⟩
      have ⟨hyz, hzy⟩ := (mem_belowSet P y z).mp hz
      have hxz : z ∈ blockSet P x := (mem_blockSet P x z).mpr (P.iseqv.3 hrel hyz)
      have hle : y ≤ z := Finset.min'_le _ z hxz
      exact not_lt_of_ge hle hzy
    unfold canonPrev
    rw [dif_neg hb_empty]
    apply le_antisymm
    · apply Finset.max'_le
      intro z hz
      have hxz : P.r x z := (mem_blockSet P x z).mp (hblk ▸ hz)
      by_contra hnot
      push Not at hnot
      exact h ⟨z, (mem_aboveSet P x z).mpr ⟨hxz, hnot⟩⟩
    · exact Finset.le_max' _ x (hblk ▸ self_mem_blockSet P x)

lemma canonNext_canonPrev {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) :
    canonNext P (canonPrev P x) = x := by
  have hrel : P.r x (canonPrev P x) := rel_canonPrev P x
  have hblk : blockSet P (canonPrev P x) = blockSet P x := (blockSet_eq_of_rel P hrel).symm
  unfold canonPrev at hrel hblk ⊢
  by_cases h : (belowSet P x).Nonempty
  · rw [dif_pos h] at hrel hblk ⊢
    set y := (belowSet P x).max' h
    have hy_mem : y ∈ belowSet P x := Finset.max'_mem _ h
    have hyx : y < x := ((mem_belowSet P x y).mp hy_mem).2
    have hxa : x ∈ aboveSet P y := (mem_aboveSet P y x).mpr ⟨P.iseqv.2 hrel, hyx⟩
    have hane : (aboveSet P y).Nonempty := ⟨x, hxa⟩
    unfold canonNext
    rw [dif_pos hane]
    apply le_antisymm
    · exact Finset.min'_le _ x hxa
    · apply Finset.le_min'
      intro z hz
      have ⟨hyz, hyz_lt⟩ := (mem_aboveSet P y z).mp hz
      have hxz : P.r x z := P.iseqv.3 hrel hyz
      by_contra hnot
      push Not at hnot
      have hzb : z ∈ belowSet P x := (mem_belowSet P x z).mpr ⟨hxz, hnot⟩
      have hle : z ≤ y := Finset.le_max' _ z hzb
      exact not_lt_of_ge hle hyz_lt
  · rw [dif_neg h] at hrel hblk ⊢
    set y := (blockSet P x).max' (blockSet_nonempty P x)
    have ha_empty : ¬ (aboveSet P y).Nonempty := by
      rintro ⟨z, hz⟩
      have ⟨hyz, hyz_lt⟩ := (mem_aboveSet P y z).mp hz
      have hxz : z ∈ blockSet P x := (mem_blockSet P x z).mpr (P.iseqv.3 hrel hyz)
      have hle : z ≤ y := Finset.le_max' _ z hxz
      exact not_lt_of_ge hle hyz_lt
    unfold canonNext
    rw [dif_neg ha_empty]
    apply le_antisymm
    · exact Finset.min'_le _ x (hblk ▸ self_mem_blockSet P x)
    · apply Finset.le_min'
      intro z hz
      have hxz : P.r x z := (mem_blockSet P x z).mp (hblk ▸ hz)
      by_contra hnot
      push Not at hnot
      exact h ⟨z, (mem_belowSet P x z).mpr ⟨hxz, hnot⟩⟩

noncomputable def canonPerm {n : ℕ} (P : Setoid (Fin n)) : Equiv.Perm (Fin n) where
  toFun := canonNext P
  invFun := canonPrev P
  left_inv := canonPrev_canonNext P
  right_inv := canonNext_canonPrev P

lemma sameCycle_canonPerm_iff {n : ℕ} (P : Setoid (Fin n)) (x y : Fin n) :
    (canonPerm P).SameCycle x y ↔ P.r x y := by
  constructor
  · rintro ⟨m, rfl⟩
    induction m using Int.induction_on generalizing x with
    | zero =>
      simp only [zpow_zero, Equiv.Perm.coe_one, id_eq]
      exact P.iseqv.1 x
    | succ k ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply]
      exact P.iseqv.3 (rel_canonNext P x) (ih (canonPerm P x))
    | pred k ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply]
      exact P.iseqv.3 (rel_canonPrev P x) (ih ((canonPerm P)⁻¹ x))
  · intro hxy
    set m := (blockSet P x).min' (blockSet_nonempty P x)
    have hm_mem : m ∈ blockSet P x := Finset.min'_mem _ (blockSet_nonempty P x)
    have hreach : ∀ k : ℕ, ∀ z : Fin n, z.val = k → z ∈ blockSet P x →
        (canonPerm P).SameCycle m z := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro z hzk hz
        by_cases hzm : z = m
        · rw [hzm]
        · have hm_le : m ≤ z := Finset.min'_le _ z hz
          have hm_lt : m < z := lt_of_le_of_ne hm_le (Ne.symm hzm)
          have hmz_rel : P.r z m := P.iseqv.3 (P.iseqv.2 ((mem_blockSet P x z).mp hz))
            ((mem_blockSet P x m).mp hm_mem)
          have hbne : (belowSet P z).Nonempty := ⟨m, (mem_belowSet P z m).mpr ⟨hmz_rel, hm_lt⟩⟩
          set w := canonPrev P z
          have hw_def : w = (belowSet P z).max' hbne := by
            change canonPrev P z = _
            unfold canonPrev
            rw [dif_pos hbne]
          have hw_mem_b : w ∈ belowSet P z := hw_def ▸ Finset.max'_mem _ hbne
          have ⟨hzw, hw_lt⟩ := (mem_belowSet P z w).mp hw_mem_b
          have hw_blk : w ∈ blockSet P x :=
            (mem_blockSet P x w).mpr (P.iseqv.3 ((mem_blockSet P x z).mp hz) hzw)
          have hmw : (canonPerm P).SameCycle m w := ih w.val (by omega) w rfl hw_blk
          have hwz : (canonPerm P).SameCycle w z :=
            ⟨1, by simpa [canonPerm] using canonNext_canonPrev P z⟩
          exact hmw.trans hwz
    have hmx := hreach x.val x rfl (self_mem_blockSet P x)
    have hmy := hreach y.val y rfl ((mem_blockSet P x y).mpr hxy)
    exact hmx.symm.trans hmy

lemma sameCycle_setoid_canonPerm {n : ℕ} (P : Setoid (Fin n)) :
    Equiv.Perm.SameCycle.setoid (canonPerm P) = P := by
  ext x y
  exact sameCycle_canonPerm_iff P x y

lemma canonPerm_eq_self_of_singleton {n : ℕ} (P : Setoid (Fin n)) {x : Fin n}
    (h : ∀ y, P.r x y → y = x) :
    canonPerm P x = x :=
  h _ (rel_canonNext P x)

lemma canonPerm_eq_finRotate_of_rel {n : ℕ} (P : Setoid (Fin (n + 1))) {x : Fin (n + 1)}
    (hrel : P.r x (finRotate (n + 1) x)) :
    canonPerm P x = finRotate (n + 1) x := by
  change canonNext P x = finRotate (n + 1) x
  unfold canonNext
  by_cases hx : x.val < n
  · have hrot : finRotate (n + 1) x = ⟨x.val + 1, Nat.succ_lt_succ hx⟩ := by
      rw [finRotate_succ_apply, dif_pos hx]
    have hlt : x < finRotate (n + 1) x := by
      rw [hrot, Fin.lt_def]
      simp
    have hmem : finRotate (n + 1) x ∈ aboveSet P x := (mem_aboveSet P x _).mpr ⟨hrel, hlt⟩
    have hne : (aboveSet P x).Nonempty := ⟨_, hmem⟩
    rw [dif_pos hne]
    apply le_antisymm
    · exact Finset.min'_le _ _ hmem
    · apply Finset.le_min'
      intro z hz
      have hxz : x < z := ((mem_aboveSet P x z).mp hz).2
      rw [hrot, Fin.le_def]
      exact Nat.succ_le_of_lt hxz
  · have hrot : finRotate (n + 1) x = 0 := by
      rw [finRotate_succ_apply, dif_neg hx]
    have ha_empty : ¬ (aboveSet P x).Nonempty := by
      rintro ⟨z, hz⟩
      have hxz : x < z := ((mem_aboveSet P x z).mp hz).2
      have hzv : z.val < n + 1 := z.isLt
      have hxv : x.val < z.val := hxz
      omega
    rw [dif_neg ha_empty, hrot]
    apply le_antisymm
    · exact Finset.min'_le _ 0 ((mem_blockSet P x 0).mpr (hrot ▸ hrel))
    · exact Fin.zero_le _

lemma splicePerm_canonPerm {n : ℕ} (x : Fin (n + 1)) (P : Setoid (Fin (n + 1))) :
    splicePerm x (canonPerm P) = canonPerm (P.comap x.succAbove) := by
  set P' : Setoid (Fin n) := P.comap x.succAbove
  ext i
  apply congrArg Fin.val
  apply Fin.succAbove_right_injective (p := x)
  rw [succAbove_splicePerm]
  set u := x.succAbove i
  have hux : u ≠ x := Fin.succAbove_ne x i
  change (if canonNext P u = x then canonNext P x else canonNext P u) = x.succAbove (canonNext P' i)
  by_cases hnx : canonNext P u = x
  · rw [if_pos hnx]
    have hrux : P.r u x := hnx ▸ rel_canonNext P u
    have hblk_ux : blockSet P x = blockSet P u := (blockSet_eq_of_rel P hrux).symm
    by_cases hau : (aboveSet P u).Nonempty
    · have hx_min : x = (aboveSet P u).min' hau := by
        rw [← hnx]
        unfold canonNext
        rw [dif_pos hau]
      have hux_lt : u < x := ((mem_aboveSet P u x).mp (hx_min ▸ Finset.min'_mem _ hau)).2
      have hno_between : ∀ z : Fin (n + 1), P.r u z → u < z → x ≤ z := by
        intro z hrz hlt
        rw [hx_min]
        exact Finset.min'_le _ z ((mem_aboveSet P u z).mpr ⟨hrz, hlt⟩)
      by_cases hax : (aboveSet P x).Nonempty
      · have hax_eq : canonNext P x = (aboveSet P x).min' hax := by
          unfold canonNext; rw [dif_pos hax]
        set v := (aboveSet P x).min' hax
        have hv_mem : v ∈ aboveSet P x := Finset.min'_mem _ hax
        have ⟨hrxv, hxv⟩ := (mem_aboveSet P x v).mp hv_mem
        have hvx : v ≠ x := ne_of_gt hxv
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hvx
        have hij : i < j := (Fin.succAbove_lt_succAbove_iff (p := x)).mp (hj.symm ▸ lt_trans hux_lt hxv)
        have hj_mem : j ∈ aboveSet P' i :=
          (mem_aboveSet P' i j).mpr ⟨by change P.r u (x.succAbove j); rw [hj]; exact P.iseqv.3 hrux hrxv, hij⟩
        have hap' : (aboveSet P' i).Nonempty := ⟨j, hj_mem⟩
        have hcp' : canonNext P' i = (aboveSet P' i).min' hap' := by
          unfold canonNext; rw [dif_pos hap']
        rw [hax_eq, hcp']
        apply le_antisymm
        · have hm := Finset.min'_mem _ hap'
          have ⟨hrim, him⟩ := (mem_aboveSet P' i _).mp hm
          have hlt_u : u < x.succAbove ((aboveSet P' i).min' hap') :=
            (Fin.succAbove_lt_succAbove_iff (p := x)).mpr him
          have hge_x : x ≤ x.succAbove ((aboveSet P' i).min' hap') :=
            hno_between _ hrim hlt_u
          have hgt_x : x < x.succAbove ((aboveSet P' i).min' hap') :=
            lt_of_le_of_ne hge_x (Ne.symm (Fin.succAbove_ne x _))
          exact Finset.min'_le _ _
            ((mem_aboveSet P x _).mpr ⟨P.iseqv.3 (P.iseqv.2 hrux) hrim, hgt_x⟩)
        · rw [← hj]
          exact Fin.succAbove_le_succAbove_iff.mpr (Finset.min'_le _ j hj_mem)
      · have hax_eq : canonNext P x = (blockSet P x).min' (blockSet_nonempty P x) := by
          unfold canonNext; rw [dif_neg hax]
        have hap'_empty : ¬ (aboveSet P' i).Nonempty := by
          rintro ⟨k, hk⟩
          have ⟨hrik, hik⟩ := (mem_aboveSet P' i k).mp hk
          have hlt_u : u < x.succAbove k := (Fin.succAbove_lt_succAbove_iff (p := x)).mpr hik
          have hge_x : x ≤ x.succAbove k := hno_between _ hrik hlt_u
          have hgt_x : x < x.succAbove k := lt_of_le_of_ne hge_x (Ne.symm (Fin.succAbove_ne x k))
          exact hax ⟨x.succAbove k, (mem_aboveSet P x _).mpr ⟨P.iseqv.3 (P.iseqv.2 hrux) hrik, hgt_x⟩⟩
        have hcp' : canonNext P' i = (blockSet P' i).min' (blockSet_nonempty P' i) := by
          unfold canonNext; rw [dif_neg hap'_empty]
        rw [hax_eq, hcp']
        set v := (blockSet P x).min' (blockSet_nonempty P x)
        have hv_le_u : v ≤ u := Finset.min'_le _ u ((mem_blockSet P x u).mpr (P.iseqv.2 hrux))
        have hvx : v ≠ x := ne_of_lt (lt_of_le_of_lt hv_le_u hux_lt)
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hvx
        have hj_mem : j ∈ blockSet P' i := by
          have hv_mem := Finset.min'_mem _ (blockSet_nonempty P x)
          exact (mem_blockSet P' i j).mpr (P.iseqv.3 hrux (hj.symm ▸ (mem_blockSet P x v).mp hv_mem))
        apply le_antisymm
        · have hm := Finset.min'_mem _ (blockSet_nonempty P' i)
          exact Finset.min'_le _ _ ((mem_blockSet P x _).mpr
            (P.iseqv.3 (P.iseqv.2 hrux) ((mem_blockSet P' i _).mp hm)))
        · rw [← hj]
          exact Fin.succAbove_le_succAbove_iff.mpr (Finset.min'_le _ j hj_mem)
    · have hx_min : x = (blockSet P u).min' (blockSet_nonempty P u) := by
        rw [← hnx]
        unfold canonNext
        rw [dif_neg hau]
      have hx_le_u : x ≤ u := hx_min ▸ Finset.min'_le _ u (self_mem_blockSet P u)
      have hxu_lt : x < u := lt_of_le_of_ne hx_le_u (Ne.symm hux)
      have hax : (aboveSet P x).Nonempty := ⟨u, (mem_aboveSet P x u).mpr ⟨P.iseqv.2 hrux, hxu_lt⟩⟩
      have hax_eq : canonNext P x = (aboveSet P x).min' hax := by
        unfold canonNext; rw [dif_pos hax]
      have hap'_empty : ¬ (aboveSet P' i).Nonempty := by
        rintro ⟨k, hk⟩
        have ⟨hrik, hik⟩ := (mem_aboveSet P' i k).mp hk
        exact hau ⟨x.succAbove k, (mem_aboveSet P u _).mpr
          ⟨hrik, (Fin.succAbove_lt_succAbove_iff (p := x)).mpr hik⟩⟩
      have hcp' : canonNext P' i = (blockSet P' i).min' (blockSet_nonempty P' i) := by
        unfold canonNext; rw [dif_neg hap'_empty]
      rw [hax_eq, hcp']
      set v := (aboveSet P x).min' hax
      have hv_mem := Finset.min'_mem _ hax
      have ⟨hrxv, hxv⟩ := (mem_aboveSet P x v).mp hv_mem
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (ne_of_gt hxv)
      have hj_mem : j ∈ blockSet P' i :=
        (mem_blockSet P' i j).mpr (P.iseqv.3 hrux (hj.symm ▸ hrxv))
      apply le_antisymm
      · have hm := Finset.min'_mem _ (blockSet_nonempty P' i)
        have hrim : P.r u (x.succAbove ((blockSet P' i).min' (blockSet_nonempty P' i))) :=
          (mem_blockSet P' i _).mp hm
        have hle_m : x ≤ x.succAbove ((blockSet P' i).min' (blockSet_nonempty P' i)) :=
          calc
            x = (blockSet P u).min' (blockSet_nonempty P u) := hx_min
            _ ≤ x.succAbove ((blockSet P' i).min' (blockSet_nonempty P' i)) :=
              Finset.min'_le _ _ ((mem_blockSet P u _).mpr hrim)
        have hlt_m : x < x.succAbove ((blockSet P' i).min' (blockSet_nonempty P' i)) :=
          lt_of_le_of_ne hle_m (Ne.symm (Fin.succAbove_ne x _))
        exact Finset.min'_le _ _ ((mem_aboveSet P x _).mpr ⟨P.iseqv.3 (P.iseqv.2 hrux) hrim, hlt_m⟩)
      · rw [← hj]
        exact Fin.succAbove_le_succAbove_iff.mpr (Finset.min'_le _ j hj_mem)
  · rw [if_neg hnx]
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hnx
    by_cases hau : (aboveSet P u).Nonempty
    · have hcu : canonNext P u = (aboveSet P u).min' hau := by
        unfold canonNext; rw [dif_pos hau]
      have hv_mem := Finset.min'_mem _ hau
      have ⟨hruv, huv⟩ := (mem_aboveSet P u _).mp (hcu ▸ hv_mem)
      have hij : i < j := (Fin.succAbove_lt_succAbove_iff (p := x)).mp (hj.symm ▸ huv)
      have hj_mem : j ∈ aboveSet P' i :=
        (mem_aboveSet P' i j).mpr ⟨by change P.r u (x.succAbove j); rw [hj]; exact hruv, hij⟩
      have hap' : (aboveSet P' i).Nonempty := ⟨j, hj_mem⟩
      have hcp' : canonNext P' i = (aboveSet P' i).min' hap' := by
        unfold canonNext; rw [dif_pos hap']
      rw [hcu, hcp']
      apply le_antisymm
      · have hm := Finset.min'_mem _ hap'
        have ⟨hrim, him⟩ := (mem_aboveSet P' i _).mp hm
        exact Finset.min'_le _ _ ((mem_aboveSet P u _).mpr
          ⟨hrim, (Fin.succAbove_lt_succAbove_iff (p := x)).mpr him⟩)
      · rw [← hcu, ← hj]
        exact Fin.succAbove_le_succAbove_iff.mpr (Finset.min'_le _ j hj_mem)
    · have hcu : canonNext P u = (blockSet P u).min' (blockSet_nonempty P u) := by
        unfold canonNext; rw [dif_neg hau]
      have hap'_empty : ¬ (aboveSet P' i).Nonempty := by
        rintro ⟨k, hk⟩
        have ⟨hrik, hik⟩ := (mem_aboveSet P' i k).mp hk
        exact hau ⟨x.succAbove k, (mem_aboveSet P u _).mpr
          ⟨hrik, (Fin.succAbove_lt_succAbove_iff (p := x)).mpr hik⟩⟩
      have hcp' : canonNext P' i = (blockSet P' i).min' (blockSet_nonempty P' i) := by
        unfold canonNext; rw [dif_neg hap'_empty]
      have hj_mem : j ∈ blockSet P' i :=
        (mem_blockSet P' i j).mpr (by change P.r u (x.succAbove j); rw [hj]; exact rel_canonNext P u)
      rw [hcu, hcp']
      apply le_antisymm
      · have hm := Finset.min'_mem _ (blockSet_nonempty P' i)
        exact Finset.min'_le _ _ ((mem_blockSet P u _).mpr ((mem_blockSet P' i _).mp hm))
      · rw [← hcu, ← hj]
        exact Fin.succAbove_le_succAbove_iff.mpr (Finset.min'_le _ j hj_mem)

lemma perm_eq_of_splicePerm_eq {n : ℕ} {x : Fin (n + 1)}
    {σ τ : Equiv.Perm (Fin (n + 1))}
    (hx : σ x = τ x) (hsp : splicePerm x σ = splicePerm x τ) :
    σ = τ := by
  ext z
  apply congrArg Fin.val
  by_cases hzx : z = x
  · rw [hzx, hx]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hzx
    have h1 := congrArg (fun ρ : Equiv.Perm (Fin n) => x.succAbove (ρ i)) hsp
    simp only [succAbove_splicePerm] at h1
    by_cases hs : σ (x.succAbove i) = x <;> by_cases ht : τ (x.succAbove i) = x
    · rw [hs, ht]
    · rw [if_pos hs, if_neg ht] at h1
      exact absurd (τ.injective (hx.symm.trans h1)) (Ne.symm (Fin.succAbove_ne x i))
    · rw [if_neg hs, if_pos ht] at h1
      exact absurd (σ.injective (h1.trans hx.symm)) (Fin.succAbove_ne x i)
    · rw [if_neg hs, if_neg ht] at h1
      exact h1

lemma isNoncrossing_comap {n : ℕ} {x : Fin (n + 1)} {P : Setoid (Fin (n + 1))}
    (hnc : IsNoncrossing P) :
    IsNoncrossing (P.comap x.succAbove) := by
  intro a b c d hab hbc hcd hac hbd
  exact hnc (x.succAbove a) (x.succAbove b) (x.succAbove c) (x.succAbove d)
    ((Fin.succAbove_lt_succAbove_iff (p := x)).mpr hab)
    ((Fin.succAbove_lt_succAbove_iff (p := x)).mpr hbc)
    ((Fin.succAbove_lt_succAbove_iff (p := x)).mpr hcd)
    hac hbd

lemma isNoncrossing_of_comap_of_singleton_or_adj {n : ℕ} (_hn : 0 < n)
    {x : Fin (n + 1)} {P : Setoid (Fin (n + 1))}
    (hnc' : IsNoncrossing (P.comap x.succAbove))
    (hcase : (∀ y, P.r x y → y = x) ∨ P.r x (finRotate (n + 1) x)) :
    IsNoncrossing P := by
  have hlift : ∀ a b c d : Fin (n + 1), a ≠ x → b ≠ x → c ≠ x → d ≠ x →
      a < b → b < c → c < d → P.r a c → P.r b d → P.r a b := by
    intro a b c d ha hb hc hd hab hbc hcd hac hbd
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hb
    obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hc
    obtain ⟨d', rfl⟩ := Fin.exists_succAbove_eq hd
    exact hnc' a' b' c' d'
      ((Fin.succAbove_lt_succAbove_iff (p := x)).mp hab)
      ((Fin.succAbove_lt_succAbove_iff (p := x)).mp hbc)
      ((Fin.succAbove_lt_succAbove_iff (p := x)).mp hcd)
      hac hbd
  intro a b c d hab hbc hcd hac hbd
  rcases hcase with hsing | hadj
  · apply hlift a b c d
    · intro h; subst h; exact ne_of_lt (lt_trans hab hbc) (hsing c hac).symm
    · intro h; subst h; exact ne_of_lt (lt_trans hbc hcd) (hsing d hbd).symm
    · intro h; subst h; exact ne_of_lt (lt_trans hab hbc) (hsing a (P.iseqv.2 hac))
    · intro h; subst h; exact ne_of_lt (lt_trans hbc hcd) (hsing b (P.iseqv.2 hbd))
    · exact hab
    · exact hbc
    · exact hcd
    · exact hac
    · exact hbd
  · by_cases hx : x.val < n
    · set y : Fin (n + 1) := finRotate (n + 1) x
      have hy_val : y.val = x.val + 1 := by
        have hrot : finRotate (n + 1) x = ⟨x.val + 1, Nat.succ_lt_succ hx⟩ := by
          rw [finRotate_succ_apply, dif_pos hx]
        change (finRotate (n + 1) x).val = x.val + 1
        rw [hrot]
      have hxy : x < y := by rw [Fin.lt_def, hy_val]; omega
      have hgt_imp : ∀ z : Fin (n + 1), x < z → y ≤ z := by
        intro z hxz
        rw [Fin.le_def, hy_val]
        exact Nat.succ_le_of_lt hxz
      by_cases ha : a = x
      · subst ha
        rcases eq_or_lt_of_le (hgt_imp b hab) with rfl | hyb
        · exact hadj
        · have hyb_r := hlift y b c d (ne_of_gt hxy) (ne_of_gt hab)
            (ne_of_gt (lt_trans hab hbc)) (ne_of_gt (lt_trans hab (lt_trans hbc hcd)))
            hyb hbc hcd (P.iseqv.3 (P.iseqv.2 hadj) hac) hbd
          exact P.iseqv.3 hadj hyb_r
      · by_cases hb : b = x
        · subst hb
          rcases eq_or_lt_of_le (hgt_imp c hbc) with rfl | hyc
          · exact P.iseqv.3 hac (P.iseqv.2 hadj)
          · have hay_r := hlift a y c d ha (ne_of_gt hxy)
              (ne_of_gt hbc) (ne_of_gt (lt_trans hbc hcd))
              (lt_trans hab hxy) hyc hcd hac (P.iseqv.3 (P.iseqv.2 hadj) hbd)
            exact P.iseqv.3 hay_r (P.iseqv.2 hadj)
        · by_cases hc : c = x
          · subst hc
            rcases eq_or_lt_of_le (hgt_imp d hcd) with rfl | hyd
            · exact P.iseqv.3 (P.iseqv.3 hac hadj) (P.iseqv.2 hbd)
            · exact hlift a b y d ha hb (ne_of_gt hxy) (ne_of_gt hcd)
                hab (lt_trans hbc hxy) hyd (P.iseqv.3 hac hadj) hbd
          · by_cases hd : d = x
            · subst hd
              exact hlift a b c y ha hb hc (ne_of_gt hxy)
                hab hbc (lt_trans hcd hxy) hac (P.iseqv.3 hbd hadj)
            · exact hlift a b c d ha hb hc hd hab hbc hcd hac hbd
    · have hrot0 : finRotate (n + 1) x = 0 := by
        rw [finRotate_succ_apply, dif_neg hx]
      have hx_last : x = Fin.last n := by
        ext; simp [Fin.last]; omega
      have ha : a ≠ x := by
        intro h; rw [h, hx_last] at hab; exact not_lt_of_ge (Fin.le_last b) hab
      have hb : b ≠ x := by
        intro h; rw [h, hx_last] at hbc; exact not_lt_of_ge (Fin.le_last c) hbc
      have hc : c ≠ x := by
        intro h; rw [h, hx_last] at hcd; exact not_lt_of_ge (Fin.le_last d) hcd
      by_cases hd : d = x
      · rw [hd] at hcd hbd
        rw [hrot0] at hadj
        by_cases ha0 : a = 0
        · rw [ha0]
          exact P.iseqv.3 (P.iseqv.2 hadj) (P.iseqv.2 hbd)
        · have h0a : (0 : Fin (n + 1)) < a := Fin.pos_of_ne_zero ha0
          have h0x : (0 : Fin (n + 1)) ≠ x := ne_of_lt (lt_trans h0a (lt_trans hab (lt_trans hbc hcd)))
          have h0a_r := hlift 0 a b c h0x ha hb hc h0a hab hbc
            (P.iseqv.3 (P.iseqv.2 hadj) (P.iseqv.2 hbd)) hac
          exact P.iseqv.3 (P.iseqv.2 h0a_r) (P.iseqv.3 (P.iseqv.2 hadj) (P.iseqv.2 hbd))
      · exact hlift a b c d ha hb hc hd hab hbc hcd hac hbd

lemma exists_singleton_or_adj_of_isNoncrossing {n : ℕ} (_hn : 0 < n)
    (P : Setoid (Fin (n + 1))) (hnc : IsNoncrossing P) :
    ∃ x : Fin (n + 1), canonPerm P x = x ∨ canonPerm P x = finRotate (n + 1) x := by
  classical
  by_cases hfix : ∃ x : Fin (n + 1), canonPerm P x = x
  · obtain ⟨x, hx⟩ := hfix
    exact ⟨x, Or.inl hx⟩
  · push Not at hfix
    let S : Finset (Fin (n + 1) × Fin (n + 1)) :=
      Finset.univ.filter fun p => p.1 < p.2 ∧ P.r p.1 p.2
    have hS_ne : S.Nonempty := by
      have h0ne : canonPerm P 0 ≠ 0 := hfix 0
      have h0lt : (0 : Fin (n + 1)) < canonPerm P 0 := Fin.pos_of_ne_zero h0ne
      exact ⟨(0, canonPerm P 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0lt, rel_canonNext P 0⟩⟩
    obtain ⟨⟨a, b⟩, hab_mem, hmin⟩ := Finset.exists_min_image S (fun p => p.2.val - p.1.val) hS_ne
    have hab_and : a < b ∧ P.r a b := by simpa [S] using hab_mem
    obtain ⟨hab_lt, hab_rel⟩ := hab_and
    have hdiff1 : b.val - a.val = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ b.val - a.val := by
        have hltv : a.val < b.val := hab_lt
        omega
      let z : Fin (n + 1) := ⟨a.val + 1, by omega⟩
      have haz : a < z := by rw [Fin.lt_def]; simp [z]
      have hzb : z < b := by rw [Fin.lt_def]; simp [z]; omega
      let w : Fin (n + 1) := canonPerm P z
      have hwz : w ≠ z := hfix z
      have hzw_rel : P.r z w := rel_canonNext P z
      have hnot_az : ¬ P.r a z := by
        intro hraz
        have hmem : (a, z) ∈ S := by simp [S, haz, hraz]
        have hle := hmin (a, z) hmem
        simp only [z] at hle
        omega
      have hnot_zb : ¬ P.r z b := by
        intro hrzb
        have hmem : (z, b) ∈ S := by simp [S, hzb, hrzb]
        have hle := hmin (z, b) hmem
        simp only [z] at hle
        omega
      rcases lt_trichotomy w a with hwa | hwa_eq | haw
      · have hrwa : P.r w a := hnc w a z b hwa haz hzb (P.iseqv.2 hzw_rel) hab_rel
        exact hnot_az (P.iseqv.3 (P.iseqv.2 hrwa) (P.iseqv.2 hzw_rel))
      · exact hnot_az (hwa_eq ▸ P.iseqv.2 hzw_rel)
      · rcases lt_trichotomy w b with hwb | hwb_eq | hbw
        · rcases lt_trichotomy w z with hwz_lt | hwz_eq | hzw_lt
          · have hmem : (w, z) ∈ S := by simp [S, hwz_lt, P.iseqv.2 hzw_rel]
            have hle := hmin (w, z) hmem
            have : a.val < w.val := haw
            simp only [z] at hle
            omega
          · exact hwz hwz_eq
          · have hmem : (z, w) ∈ S := by simp [S, hzw_lt, hzw_rel]
            have hle := hmin (z, w) hmem
            have : w.val < b.val := hwb
            simp only [z] at hle
            omega
        · exact hnot_zb (hwb_eq ▸ hzw_rel)
        · exact hnot_az (hnc a z b w haz hzb hbw hab_rel hzw_rel)
    have halt : a.val < n := by omega
    have hrot : finRotate (n + 1) a = b := by
      rw [finRotate_succ_apply, dif_pos halt]
      apply Fin.ext
      change a.val + 1 = b.val
      have : a.val < b.val := hab_lt
      omega
    exact ⟨a, Or.inr (canonPerm_eq_finRotate_of_rel P (hrot ▸ hab_rel))⟩

private lemma sameCycle_of_fixed {n : ℕ} {σ : Equiv.Perm (Fin n)} {x : Fin n}
    (hfix : σ x = x) {y : Fin n} (hxy : σ.SameCycle x y) : y = x := by
  have hfix_inv : σ⁻¹ x = x := by
    have h := congrArg (fun z => σ⁻¹ z) hfix
    have h1 : σ⁻¹ (σ x) = x := σ.symm_apply_apply x
    rw [h1] at h
    exact h.symm
  rcases hxy with ⟨m, rfl⟩
  have hfix_pow : ∀ k : ℤ, (σ ^ k) x = x := fun k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ihk => rw [zpow_add_one, Equiv.Perm.mul_apply, hfix, ihk]
    | pred k ihk => rw [zpow_sub_one, Equiv.Perm.mul_apply, hfix_inv, ihk]
  exact hfix_pow m

lemma isGeodesic_implies_isNoncrossing_and_eq_canonPerm :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), IsGeodesic σ →
      IsNoncrossing (Equiv.Perm.SameCycle.setoid σ) ∧
      σ = canonPerm (Equiv.Perm.SameCycle.setoid σ) := by
  intro n
  induction n with
  | zero =>
    intro σ _
    refine ⟨fun a => Fin.elim0 a, ?_⟩
    exact Subsingleton.elim _ _
  | succ n ih =>
    intro σ hgeo
    by_cases hn : n = 0
    · subst hn
      refine ⟨?_, ?_⟩
      · intro a b c d hab hbc hcd _ _
        omega
      · ext i
        have h1 : (σ i).val < 1 := (σ i).isLt
        have h2 : (canonPerm (Equiv.Perm.SameCycle.setoid σ) i).val < 1 :=
          (canonPerm (Equiv.Perm.SameCycle.setoid σ) i).isLt
        omega
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      obtain ⟨x, hcase⟩ := exists_fixed_or_rotate_of_isGeodesic hn_pos σ hgeo
      have hgeo' : IsGeodesic (splicePerm x σ) :=
        (isGeodesic_iff_splicePerm hn_pos x σ hcase).mp hgeo
      obtain ⟨hnc', hcanon'⟩ := ih (splicePerm x σ) hgeo'
      set P : Setoid (Fin (n + 1)) := Equiv.Perm.SameCycle.setoid σ
      have hcomap : Equiv.Perm.SameCycle.setoid (splicePerm x σ) = P.comap x.succAbove := by
        ext i j
        exact sameCycle_splicePerm_iff x σ i j
      rw [hcomap] at hnc' hcanon'
      have hP_case : (∀ y, P.r x y → y = x) ∨ P.r x (finRotate (n + 1) x) := by
        rcases hcase with hfix | hrot
        · exact Or.inl fun y hxy => sameCycle_of_fixed hfix hxy
        · exact Or.inr ⟨1, by simpa using hrot⟩
      have hnc : IsNoncrossing P :=
        isNoncrossing_of_comap_of_singleton_or_adj hn_pos hnc' hP_case
      have hcx : σ x = canonPerm P x := by
        rcases hcase with hfix | hrot
        · rw [hfix, canonPerm_eq_self_of_singleton P (fun y hxy => sameCycle_of_fixed hfix hxy)]
        · rw [hrot, canonPerm_eq_finRotate_of_rel P ⟨1, by simpa using hrot⟩]
      have hsp_eq : splicePerm x σ = splicePerm x (canonPerm P) := by
        rw [hcanon', splicePerm_canonPerm]
      exact ⟨hnc, perm_eq_of_splicePerm_eq hcx hsp_eq⟩

lemma isGeodesic_canonPerm_of_isNoncrossing :
    ∀ (n : ℕ) (P : Setoid (Fin n)), IsNoncrossing P → IsGeodesic (canonPerm P) := by
  intro n
  induction n with
  | zero =>
    intro P _
    unfold IsGeodesic transpositionLength
    simp
  | succ n ih =>
    intro P hnc
    by_cases hn : n = 0
    · subst hn
      rw [isGeodesic_iff_cycleCount (Nat.succ_pos 0)]
      have h1 : ∀ τ : Equiv.Perm (Fin 1), cycleCount τ = 1 := by
        intro τ
        have hle : cycleCount τ ≤ 1 := cycleCount_le τ
        have hpos : 0 < cycleCount τ := cycleCount_pos (Nat.succ_pos 0) τ
        omega
      rw [h1, h1]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      obtain ⟨x, hcase⟩ := exists_singleton_or_adj_of_isNoncrossing hn_pos P hnc
      rw [isGeodesic_iff_splicePerm hn_pos x (canonPerm P) hcase, splicePerm_canonPerm]
      exact ih (P.comap x.succAbove) (isNoncrossing_comap hnc)

theorem biane_bijection (n : ℕ) :
    ∃ e : {σ : Equiv.Perm (Fin n) // IsGeodesic σ} ≃
      {P : Setoid (Fin n) // IsNoncrossing P},
      ∀ σ, (e σ).1 = Equiv.Perm.SameCycle.setoid σ.1 := by
  refine ⟨{
    toFun := fun σ => ⟨Equiv.Perm.SameCycle.setoid σ.1,
      (isGeodesic_implies_isNoncrossing_and_eq_canonPerm n σ.1 σ.2).1⟩
    invFun := fun P => ⟨canonPerm P.1, isGeodesic_canonPerm_of_isNoncrossing n P.1 P.2⟩
    left_inv := fun σ => by
      ext1
      exact (isGeodesic_implies_isNoncrossing_and_eq_canonPerm n σ.1 σ.2).2.symm
    right_inv := fun P => by
      ext1
      exact sameCycle_setoid_canonPerm P.1
  }, fun _ => rfl⟩

def letterVal {n : ℕ} : Option (Fin n) → ℤ
  | none => -1
  | some i => (i.val : ℤ)

def targetCount (n : ℕ) (m : Fin n → ℕ) : Option (Fin n) → ℕ
  | none => n + 1 - ∑ i : Fin n, m i
  | some i => m i

lemma sum_le_weighted {n : ℕ} (m : Fin n → ℕ) :
    (∑ i : Fin n, m i) ≤ ∑ i : Fin n, (i.val + 1) * m i := by
  apply Finset.sum_le_sum
  intro i _
  exact Nat.le_mul_of_pos_left (m i) (Nat.succ_pos i.val)

lemma sum_targetCount {n : ℕ} {m : Fin n → ℕ}
    (hm : (∑ i : Fin n, (i.val + 1) * m i) = n) :
    (∑ a : Option (Fin n), targetCount n m a) = n + 1 := by
  have hle : (∑ i : Fin n, m i) ≤ n := (sum_le_weighted m).trans_eq hm
  rw [Fintype.sum_option]
  simp only [targetCount]
  omega

lemma sum_targetCount_mul_letterVal {n : ℕ} {m : Fin n → ℕ}
    (hm : (∑ i : Fin n, (i.val + 1) * m i) = n) :
    (∑ a : Option (Fin n), (targetCount n m a : ℤ) * letterVal a) = -1 := by
  have hle : (∑ i : Fin n, m i) ≤ n := (sum_le_weighted m).trans_eq hm
  rw [Fintype.sum_option]
  simp only [targetCount, letterVal]
  have hsub : ((n + 1 - ∑ i : Fin n, m i : ℕ) : ℤ) = (n : ℤ) + 1 - ∑ i : Fin n, (m i : ℤ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  rw [hsub]
  have hwm : (∑ i : Fin n, (m i : ℤ) * ((i.val : ℤ) + 1)) = (n : ℤ) := by
    have h1 : ((∑ i : Fin n, (i.val + 1) * m i : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hm
    rw [← h1, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have hsplit :
      (∑ i : Fin n, (m i : ℤ) * (i.val : ℤ)) + (∑ i : Fin n, (m i : ℤ)) =
        ∑ i : Fin n, (m i : ℤ) * ((i.val : ℤ) + 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

abbrev WordCount (n : ℕ) (m : Fin n → ℕ) : Type :=
  {w : Fin (n + 1) → Option (Fin n) //
    ∀ a : Option (Fin n), (Finset.univ.filter fun k => w k = a).card = targetCount n m a}

def prefixSum {n : ℕ} (w : Fin (n + 1) → Option (Fin n)) (r : ℕ) : ℤ :=
  ∑ k : Fin (n + 1), if k.val < r then letterVal (w k) else 0

lemma prefixSum_zero {n : ℕ} (w : Fin (n + 1) → Option (Fin n)) :
    prefixSum w 0 = 0 := by
  simp [prefixSum]

lemma prefixSum_succ {n : ℕ} (w : Fin (n + 1) → Option (Fin n)) {r : ℕ} (hr : r < n + 1) :
    prefixSum w (r + 1) = prefixSum w r + letterVal (w ⟨r, hr⟩) := by
  unfold prefixSum
  have hsingle : letterVal (w ⟨r, hr⟩) =
      ∑ k : Fin (n + 1), if k = ⟨r, hr⟩ then letterVal (w k) else 0 := by
    simp
  rw [hsingle, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hlt : k.val < r
  · have hlt1 : k.val < r + 1 := by omega
    have hne : k ≠ ⟨r, hr⟩ := by intro h; rw [h] at hlt; simp at hlt
    simp [hlt, hlt1, hne]
  · by_cases heq : k = ⟨r, hr⟩
    · subst heq
      simp
    · have hne : k.val ≠ r := fun hv => heq (Fin.ext hv)
      have hnotlt1 : ¬ k.val < r + 1 := by omega
      simp [hlt, hnotlt1, heq]

lemma prefixSum_full_eq_neg_one {n : ℕ} {m : Fin n → ℕ}
    (hm : (∑ i : Fin n, (i.val + 1) * m i) = n) (w : WordCount n m) :
    prefixSum w.1 (n + 1) = -1 := by
  have hall : prefixSum w.1 (n + 1) = ∑ k : Fin (n + 1), letterVal (w.1 k) := by
    unfold prefixSum
    apply Finset.sum_congr rfl
    intro k _
    simp [k.isLt]
  rw [hall]
  have hfib : (∑ k : Fin (n + 1), letterVal (w.1 k)) =
      ∑ a : Option (Fin n), ∑ k ∈ Finset.univ.filter (fun k => w.1 k = a), letterVal (w.1 k) := by
    rw [Finset.sum_fiberwise_of_maps_to (g := w.1) (fun _ _ => Finset.mem_univ _)]
  rw [hfib]
  have hrew : ∀ a : Option (Fin n),
      (∑ k ∈ Finset.univ.filter (fun k => w.1 k = a), letterVal (w.1 k)) =
        (targetCount n m a : ℤ) * letterVal a := by
    intro a
    calc
      (∑ k ∈ Finset.univ.filter (fun k => w.1 k = a), letterVal (w.1 k))
          = ∑ _k ∈ Finset.univ.filter (fun k => w.1 k = a), letterVal a := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [(Finset.mem_filter.mp hk).2]
      _ = ((Finset.univ.filter fun k => w.1 k = a).card : ℤ) * letterVal a := by
            simp
      _ = (targetCount n m a : ℤ) * letterVal a := by rw [w.2 a]
  simp_rw [hrew]
  exact sum_targetCount_mul_letterVal hm

abbrev LukExt (n : ℕ) (m : Fin n → ℕ) : Type :=
  {w : WordCount n m // ∀ r : ℕ, r ≤ n → 0 ≤ prefixSum w.1 r}

def shiftWord {n : ℕ} (s : Fin (n + 1)) (w : Fin (n + 1) → Option (Fin n)) :
    Fin (n + 1) → Option (Fin n) :=
  fun k => w (s + k)

lemma shiftWord_add {n : ℕ} (s t : Fin (n + 1)) (w : Fin (n + 1) → Option (Fin n)) :
    shiftWord t (shiftWord s w) = shiftWord (s + t) w := by
  ext k
  simp [shiftWord, add_assoc]

lemma shiftWord_zero {n : ℕ} (w : Fin (n + 1) → Option (Fin n)) :
    shiftWord 0 w = w := by
  ext k
  simp [shiftWord]

lemma shiftWord_mem_wordCount {n : ℕ} {m : Fin n → ℕ} (s : Fin (n + 1)) (w : WordCount n m) :
    ∀ a : Option (Fin n), (Finset.univ.filter fun k => shiftWord s w.1 k = a).card =
      targetCount n m a := by
  intro a
  have hbij : (Finset.univ.filter fun k : Fin (n + 1) => shiftWord s w.1 k = a).card =
      (Finset.univ.filter fun k : Fin (n + 1) => w.1 k = a).card := by
    apply Finset.card_bij (fun k _ => s + k)
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
    · intro k₁ _ k₂ _ heq
      exact add_left_cancel heq
    · intro j hj
      refine ⟨j - s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      simpa [shiftWord] using (Finset.mem_filter.mp hj).2
  rw [hbij, w.2 a]

def shiftWC {n : ℕ} {m : Fin n → ℕ} (s : Fin (n + 1)) (w : WordCount n m) : WordCount n m :=
  ⟨shiftWord s w.1, shiftWord_mem_wordCount s w⟩

private lemma prefixSum_shiftWord_no_wrap {n : ℕ} (s : Fin (n + 1))
    (w : Fin (n + 1) → Option (Fin n)) {r : ℕ} (hr : s.val + r ≤ n + 1) :
    prefixSum (shiftWord s w) r = prefixSum w (s.val + r) - prefixSum w s.val := by
  unfold prefixSum
  have hreidx :
      (∑ k : Fin (n + 1), if k.val < r then letterVal (shiftWord s w k) else 0) =
        ∑ j : Fin (n + 1), if s.val ≤ j.val ∧ j.val < s.val + r then letterVal (w j) else 0 := by
    apply Fintype.sum_equiv (Equiv.addLeft s)
    intro k
    change (if k.val < r then letterVal (w (s + k)) else 0) =
      if s.val ≤ (s + k).val ∧ (s + k).val < s.val + r then letterVal (w (s + k)) else 0
    have hiff : k.val < r ↔ s.val ≤ (s + k).val ∧ (s + k).val < s.val + r := by
      have hadd : (s + k).val = (s.val + k.val) % (n + 1) := Fin.val_add s k
      constructor
      · intro hk
        have hlt : s.val + k.val < n + 1 := by omega
        rw [hadd, Nat.mod_eq_of_lt hlt]
        omega
      · rintro ⟨h1, h2⟩
        by_cases hlt : s.val + k.val < n + 1
        · rw [hadd, Nat.mod_eq_of_lt hlt] at h2
          omega
        · have hmod : (s.val + k.val) % (n + 1) = s.val + k.val - (n + 1) := by
            have hklt : k.val < n + 1 := k.isLt
            have hslt : s.val < n + 1 := s.isLt
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hadd, hmod] at h1
          have hklt : k.val < n + 1 := k.isLt
          omega
    simp [hiff]
  rw [hreidx, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h1 : j.val < s.val
  · have h2 : j.val < s.val + r := by omega
    have hnot : ¬ s.val ≤ j.val := by omega
    simp [h1, h2, hnot]
  · by_cases h2 : j.val < s.val + r
    · have hge : s.val ≤ j.val := by omega
      simp [h1, h2, hge]
    · simp [h1, h2]

private lemma prefixSum_shiftWord_wrap {n : ℕ} {m : Fin n → ℕ}
    (hm : (∑ i : Fin n, (i.val + 1) * m i) = n)
    (s : Fin (n + 1)) (w : WordCount n m) {r : ℕ} (hrle : r ≤ n) (hwrap : n + 1 < s.val + r) :
    prefixSum (shiftWord s w.1) r =
      prefixSum w.1 (s.val + r - (n + 1)) - prefixSum w.1 s.val - 1 := by
  have hfull : prefixSum w.1 (n + 1) = -1 := prefixSum_full_eq_neg_one hm w
  have hreidx :
      prefixSum (shiftWord s w.1) r =
        ∑ j : Fin (n + 1),
          if s.val ≤ j.val ∨ j.val < s.val + r - (n + 1) then letterVal (w.1 j) else 0 := by
    unfold prefixSum
    apply Fintype.sum_equiv (Equiv.addLeft s)
    intro k
    change (if k.val < r then letterVal (w.1 (s + k)) else 0) =
      if s.val ≤ (s + k).val ∨ (s + k).val < s.val + r - (n + 1) then
        letterVal (w.1 (s + k))
      else 0
    have hiff : k.val < r ↔ s.val ≤ (s + k).val ∨ (s + k).val < s.val + r - (n + 1) := by
      have hadd : (s + k).val = (s.val + k.val) % (n + 1) := Fin.val_add s k
      have hslt : s.val < n + 1 := s.isLt
      have hklt : k.val < n + 1 := k.isLt
      by_cases hlt : s.val + k.val < n + 1
      · rw [hadd, Nat.mod_eq_of_lt hlt]
        constructor
        · intro _; left; omega
        · intro _; omega
      · have hmod : (s.val + k.val) % (n + 1) = s.val + k.val - (n + 1) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hadd, hmod]
        constructor
        · intro hk; right; omega
        · rintro (h1 | h2) <;> omega
    simp [hiff]
  rw [hreidx]
  have hsum_eq :
      (∑ j : Fin (n + 1),
        if s.val ≤ j.val ∨ j.val < s.val + r - (n + 1) then letterVal (w.1 j) else 0) +
      prefixSum w.1 s.val =
      prefixSum w.1 (s.val + r - (n + 1)) + prefixSum w.1 (n + 1) := by
    unfold prefixSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hjlt : j.val < n + 1 := j.isLt
    have hlt_s : s.val + r - (n + 1) < s.val := by omega
    by_cases h1 : j.val < s.val + r - (n + 1)
    · have h2 : j.val < s.val := by omega
      have hnotge : ¬ s.val ≤ j.val := by omega
      simp [h1, h2, hnotge, hjlt]
    · by_cases h2 : j.val < s.val
      · have hnotge : ¬ s.val ≤ j.val := by omega
        simp [h1, h2, hnotge, hjlt]
      · have hge : s.val ≤ j.val := by omega
        simp [h1, h2, hge, hjlt]
  linarith

lemma shiftWC_isLuk_iff {n : ℕ} {m : Fin n → ℕ}
    (hm : (∑ i : Fin n, (i.val + 1) * m i) = n)
    (w : WordCount n m) (s : Fin (n + 1)) :
    (∀ r : ℕ, r ≤ n → 0 ≤ prefixSum (shiftWord s w.1) r) ↔
      (∀ t : Fin (n + 1), s ≤ t → prefixSum w.1 s.val ≤ prefixSum w.1 t.val) ∧
      (∀ t : Fin (n + 1), t < s → prefixSum w.1 s.val < prefixSum w.1 t.val) := by
  constructor
  · intro h
    constructor
    · intro t hst
      have hle : s.val ≤ t.val := hst
      have hrle : t.val - s.val ≤ n := by have := t.isLt; omega
      have hnw : s.val + (t.val - s.val) ≤ n + 1 := by have := t.isLt; omega
      have h0 := h (t.val - s.val) hrle
      rw [prefixSum_shiftWord_no_wrap s w.1 hnw] at h0
      have heq : s.val + (t.val - s.val) = t.val := by omega
      rw [heq] at h0
      linarith
    · intro t hts
      have hlt : t.val < s.val := hts
      have hrle : n + 1 - s.val + t.val ≤ n := by omega
      by_cases ht0 : t.val = 0
      · have hnw : s.val + (n + 1 - s.val) ≤ n + 1 := by have := s.isLt; omega
        have h0 := h (n + 1 - s.val) (by omega)
        rw [prefixSum_shiftWord_no_wrap s w.1 hnw] at h0
        have heq : s.val + (n + 1 - s.val) = n + 1 := by have := s.isLt; omega
        rw [heq, prefixSum_full_eq_neg_one hm w] at h0
        rw [ht0, prefixSum_zero]
        linarith
      · have hwr2 : n + 1 < s.val + (n + 1 - s.val + t.val) := by have := s.isLt; omega
        have h0 := h (n + 1 - s.val + t.val) hrle
        rw [prefixSum_shiftWord_wrap hm s w hrle hwr2] at h0
        have heq : s.val + (n + 1 - s.val + t.val) - (n + 1) = t.val := by have := s.isLt; omega
        rw [heq] at h0
        linarith
  · rintro ⟨hge, hgt⟩ r hrle
    by_cases hnw : s.val + r ≤ n + 1
    · rw [prefixSum_shiftWord_no_wrap s w.1 hnw]
      by_cases hlt : s.val + r < n + 1
      · let t : Fin (n + 1) := ⟨s.val + r, hlt⟩
        have hst : s ≤ t := by show s.val ≤ s.val + r; omega
        have := hge t hst
        linarith
      · have heq : s.val + r = n + 1 := by omega
        rw [heq, prefixSum_full_eq_neg_one hm w]
        have hspos : 0 < s.val := by omega
        have h0lt : (0 : Fin (n + 1)) < s := hspos
        have h0 := hgt 0 h0lt
        rw [Fin.val_zero, prefixSum_zero] at h0
        linarith
    · push Not at hnw
      rw [prefixSum_shiftWord_wrap hm s w hrle hnw]
      let t : Fin (n + 1) := ⟨s.val + r - (n + 1), by omega⟩
      have hts : t < s := by show s.val + r - (n + 1) < s.val; omega
      have := hgt t hts
      linarith

lemma existsUnique_luk_shift {n : ℕ} {m : Fin n → ℕ}
    (hm : (∑ i : Fin n, (i.val + 1) * m i) = n) (w : WordCount n m) :
    ∃! s : Fin (n + 1), ∀ r : ℕ, r ≤ n → 0 ≤ prefixSum (shiftWord s w.1) r := by
  have huniv_ne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨s₀, _, hs₀_min⟩ := Finset.exists_min_image Finset.univ
    (fun t : Fin (n + 1) => prefixSum w.1 t.val) huniv_ne
  let M : ℤ := prefixSum w.1 s₀.val
  let Smin : Finset (Fin (n + 1)) := Finset.univ.filter fun t => prefixSum w.1 t.val = M
  have hSmin_ne : Smin.Nonempty := ⟨s₀, by simp [Smin, M]⟩
  let s : Fin (n + 1) := Smin.min' hSmin_ne
  have hs_val : prefixSum w.1 s.val = M := by
    have hmem := Finset.min'_mem Smin hSmin_ne
    simpa [Smin] using hmem
  refine ⟨s, ?_, ?_⟩
  · dsimp only
    rw [shiftWC_isLuk_iff hm w s]
    constructor
    · intro t _
      rw [hs_val]
      exact hs₀_min t (Finset.mem_univ t)
    · intro t hts
      rw [hs_val]
      have hle : M ≤ prefixSum w.1 t.val := hs₀_min t (Finset.mem_univ t)
      apply lt_of_le_of_ne hle
      intro heq
      have ht_mem : t ∈ Smin := Finset.mem_filter.mpr ⟨Finset.mem_univ t, heq.symm⟩
      exact not_lt_of_ge (Finset.min'_le Smin t ht_mem) hts
  · intro s' hs'
    rw [shiftWC_isLuk_iff hm w s'] at hs'
    have hs_iff :
        (∀ t : Fin (n + 1), s ≤ t → prefixSum w.1 s.val ≤ prefixSum w.1 t.val) ∧
        (∀ t : Fin (n + 1), t < s → prefixSum w.1 s.val < prefixSum w.1 t.val) := by
      constructor
      · intro t _; rw [hs_val]; exact hs₀_min t (Finset.mem_univ t)
      · intro t hts
        rw [hs_val]
        apply lt_of_le_of_ne (hs₀_min t (Finset.mem_univ t))
        intro heq
        have ht_mem : t ∈ Smin := Finset.mem_filter.mpr ⟨Finset.mem_univ t, heq.symm⟩
        exact not_lt_of_ge (Finset.min'_le Smin t ht_mem) hts
    rcases lt_trichotomy s' s with hlt | heq | hgt
    · have h1 := hs'.1 s (le_of_lt hlt)
      have h2 := hs_iff.2 s' hlt
      linarith
    · exact heq
    · have h1 := hs_iff.1 s' (le_of_lt hgt)
      have h2 := hs'.2 s hgt
      linarith

lemma card_wordCount_eq_mul_card_lukExt {n : ℕ} {m : Fin n → ℕ}
    (hm : (∑ i : Fin n, (i.val + 1) * m i) = n) :
    Fintype.card (WordCount n m) = (n + 1) * Fintype.card (LukExt n m) := by
  let f : Fin (n + 1) × LukExt n m → WordCount n m := fun p => shiftWC (-p.1) p.2.1
  let g : WordCount n m → Fin (n + 1) × LukExt n m := fun w =>
    let s := (existsUnique_luk_shift hm w).choose
    (s, ⟨shiftWC s w, (existsUnique_luk_shift hm w).choose_spec.1⟩)
  have hleft : Function.LeftInverse g f := by
    rintro ⟨s, ⟨u, hu⟩⟩
    dsimp only [f, g]
    have huniq := (existsUnique_luk_shift hm (shiftWC (-s) u)).choose_spec.2
    have hs_eq : (existsUnique_luk_shift hm (shiftWC (-s) u)).choose = s := by
      symm
      apply huniq s
      intro r hr
      have hrew : shiftWord s (shiftWC (-s) u).1 = u.1 := by
        change shiftWord s (shiftWord (-s) u.1) = u.1
        rw [shiftWord_add, neg_add_cancel, shiftWord_zero]
      rw [hrew]
      exact hu r hr
    apply Prod.ext
    · exact hs_eq
    · apply Subtype.ext
      apply Subtype.ext
      change shiftWord (existsUnique_luk_shift hm (shiftWC (-s) u)).choose (shiftWord (-s) u.1) = u.1
      rw [hs_eq, shiftWord_add, neg_add_cancel, shiftWord_zero]
  have hright : Function.RightInverse g f := by
    intro w
    dsimp only [f, g]
    apply Subtype.ext
    change shiftWord (-(existsUnique_luk_shift hm w).choose)
      (shiftWord (existsUnique_luk_shift hm w).choose w.1) = w.1
    rw [shiftWord_add, add_neg_cancel, shiftWord_zero]
  have heq := Fintype.card_congr
    { toFun := f, invFun := g, left_inv := hleft, right_inv := hright }
  simpa [Fintype.card_prod, Fintype.card_fin] using heq.symm

lemma card_wordCount_mul_denom {n : ℕ} {m : Fin n → ℕ}
    (hm : (∑ i : Fin n, (i.val + 1) * m i) = n) :
    Fintype.card (WordCount n m) *
      ((n + 1 - ∑ i : Fin n, m i).factorial * ∏ i : Fin n, (m i).factorial) =
      (n + 1).factorial := by
  classical
  have hsum : Fintype.card (Σ a : Option (Fin n), Fin (targetCount n m a)) =
      Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simpa [Fintype.card_fin] using sum_targetCount hm
  let e0 : (Σ a : Option (Fin n), Fin (targetCount n m a)) ≃ Fin (n + 1) :=
    Fintype.equivOfCardEq hsum
  let w0Fun : Fin (n + 1) → Option (Fin n) := fun k => (e0.symm k).1
  have hw0_mem : ∀ a : Option (Fin n),
      (Finset.univ.filter fun k => w0Fun k = a).card = targetCount n m a := by
    intro a
    have hbij : (Finset.univ.filter fun k : Fin (n + 1) => w0Fun k = a).card =
        (Finset.univ : Finset (Fin (targetCount n m a))).card := by
      apply Finset.card_bij (fun k hk => cast (by
        have h1 : (e0.symm k).1 = a := (Finset.mem_filter.mp hk).2
        rw [h1]) (e0.symm k).2)
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 : (e0.symm k₁).1 = a := (Finset.mem_filter.mp hk₁).2
        have h2 : (e0.symm k₂).1 = a := (Finset.mem_filter.mp hk₂).2
        apply e0.symm.injective
        apply Sigma.ext (h1.trans h2.symm)
        have hheq1 : HEq (e0.symm k₁).2 (cast (by rw [h1]) (e0.symm k₁).2) := (cast_heq _ _).symm
        have hheq2 : HEq (e0.symm k₂).2 (cast (by rw [h2]) (e0.symm k₂).2) := (cast_heq _ _).symm
        exact hheq1.trans (heq ▸ hheq2.symm)
      · intro j _
        refine ⟨e0 ⟨a, j⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [w0Fun]⟩
        · apply eq_of_heq
          have h1 := (cast_heq (by
            have h1 : (e0.symm (e0 ⟨a, j⟩)).1 = a := by simp
            rw [h1]) (e0.symm (e0 ⟨a, j⟩)).2)
          have h2 : e0.symm (e0 ⟨a, j⟩) = ⟨a, j⟩ := e0.symm_apply_apply ⟨a, j⟩
          exact h1.trans (by rw [h2])
    simpa using hbij
  let w0 : WordCount n m := ⟨w0Fun, hw0_mem⟩
  let act : Equiv.Perm (Fin (n + 1)) → WordCount n m := fun σ =>
    ⟨fun k => w0.1 (σ k), fun a => by
      have hbij : (Finset.univ.filter fun k : Fin (n + 1) => w0.1 (σ k) = a).card =
          (Finset.univ.filter fun k : Fin (n + 1) => w0.1 k = a).card := by
        apply Finset.card_bij (fun k _ => σ k)
        · intro k hk; simpa using hk
        · intro k₁ _ k₂ _ heq; exact σ.injective heq
        · intro j hj; exact ⟨σ⁻¹ j, by simpa using hj, by simp⟩
      rw [hbij, w0.2 a]⟩
  have hfib_card : ∀ w : WordCount n m,
      Fintype.card {σ : Equiv.Perm (Fin (n + 1)) // act σ = w} =
        ∏ a : Option (Fin n), (targetCount n m a).factorial := by
    intro w
    let FType := ∀ a : Option (Fin n),
      {k : Fin (n + 1) // w.1 k = a} ≃ {k : Fin (n + 1) // w0.1 k = a}
    let toF : {σ : Equiv.Perm (Fin (n + 1)) // act σ = w} → FType := fun ⟨σ, hσ⟩ a =>
      have hpw : ∀ k, w0.1 (σ k) = w.1 k := fun k => congrFun (congrArg Subtype.val hσ) k
      { toFun := fun ⟨k, hk⟩ => ⟨σ k, (hpw k).trans hk⟩
        invFun := fun ⟨j, hj⟩ => ⟨σ⁻¹ j, by
          have hs : σ (σ⁻¹ j) = j := σ.apply_symm_apply j
          rw [← hpw (σ⁻¹ j), hs]
          exact hj⟩
        left_inv := fun ⟨k, _⟩ => by ext; simp
        right_inv := fun ⟨j, _⟩ => by ext; simp }
    let ofF : FType → {σ : Equiv.Perm (Fin (n + 1)) // act σ = w} := fun φ =>
      ⟨{ toFun := fun k => (φ (w.1 k) ⟨k, rfl⟩).1
         invFun := fun j => ((φ (w0.1 j)).symm ⟨j, rfl⟩).1
         left_inv := fun k => by
           have key : ∀ (b : Option (Fin n)) (hk : w.1 k = b) (y : Fin (n + 1)) (hy : w0.1 y = b),
               φ b ⟨k, hk⟩ = ⟨y, hy⟩ → ((φ (w0.1 y)).symm ⟨y, rfl⟩).1 = k := by
             rintro b hk y rfl h
             rw [← h, Equiv.symm_apply_apply]
           exact key (w.1 k) rfl (φ (w.1 k) ⟨k, rfl⟩).1 (φ (w.1 k) ⟨k, rfl⟩).2 rfl
         right_inv := fun j => by
           have key : ∀ (b : Option (Fin n)) (hj : w0.1 j = b) (x : Fin (n + 1)) (hx : w.1 x = b),
               (φ b).symm ⟨j, hj⟩ = ⟨x, hx⟩ → (φ (w.1 x) ⟨x, rfl⟩).1 = j := by
             rintro b hj x rfl h
             rw [← h, Equiv.apply_symm_apply]
           exact key (w0.1 j) rfl ((φ (w0.1 j)).symm ⟨j, rfl⟩).1 ((φ (w0.1 j)).symm ⟨j, rfl⟩).2 rfl },
       by
         apply Subtype.ext
         funext k
         exact (φ (w.1 k) ⟨k, rfl⟩).2⟩
    have hbij : Fintype.card {σ : Equiv.Perm (Fin (n + 1)) // act σ = w} = Fintype.card FType := by
      apply Fintype.card_congr
      refine ⟨toF, ofF, ?_, ?_⟩
      · rintro ⟨σ, hσ⟩
        apply Subtype.ext
        ext k
        rfl
      · intro φ
        funext a
        ext ⟨k, hk⟩
        subst hk
        rfl
    rw [hbij, Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro a _
    have hc1 : Fintype.card {k : Fin (n + 1) // w.1 k = a} = targetCount n m a := by
      rw [Fintype.card_subtype]
      exact w.2 a
    have hc2 : Fintype.card {k : Fin (n + 1) // w0.1 k = a} = targetCount n m a := by
      rw [Fintype.card_subtype]
      exact w0.2 a
    let ea : {k : Fin (n + 1) // w.1 k = a} ≃ {k : Fin (n + 1) // w0.1 k = a} :=
      Fintype.equivOfCardEq (hc1.trans hc2.symm)
    let ePerm : ({k : Fin (n + 1) // w.1 k = a} ≃ {k : Fin (n + 1) // w0.1 k = a}) ≃
        Equiv.Perm {k : Fin (n + 1) // w.1 k = a} :=
      { toFun := fun g => g.trans ea.symm
        invFun := fun g => g.trans ea
        left_inv := fun g => by ext x; simp
        right_inv := fun g => by ext x; simp }
    rw [Fintype.card_congr ePerm, Fintype.card_perm, hc1]
  have htotal : Fintype.card (Equiv.Perm (Fin (n + 1))) =
      ∑ w : WordCount n m, Fintype.card {σ : Equiv.Perm (Fin (n + 1)) // act σ = w} := by
    rw [← Fintype.card_sigma]
    apply Fintype.card_congr
    refine
      { toFun := fun σ => ⟨act σ, ⟨σ, rfl⟩⟩
        invFun := fun p => p.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl }
  have hprod_eq :
      (∏ a : Option (Fin n), (targetCount n m a).factorial) =
        (n + 1 - ∑ i : Fin n, m i).factorial * ∏ i : Fin n, (m i).factorial := by
    rw [Fintype.prod_option]
    rfl
  rw [Fintype.card_perm, Fintype.card_fin] at htotal
  simp_rw [hfib_card, hprod_eq] at htotal
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at htotal
  exact htotal.symm

abbrev LukCount (n : ℕ) (m : Fin n → ℕ) : Type :=
  {u : Fin n → Option (Fin n) //
    (∀ i : Fin n, (Finset.univ.filter fun k => u k = some i).card = m i) ∧
    (∀ r : ℕ, r ≤ n → 0 ≤ ∑ k : Fin n, if k.val < r then letterVal (u k) else 0)}

lemma card_lukCount_eq_card_lukExt {n : ℕ} {m : Fin n → ℕ}
    (hm : (∑ i : Fin n, (i.val + 1) * m i) = n) :
    Fintype.card (LukCount n m) = Fintype.card (LukExt n m) := by
  have hlast_none : ∀ w : LukExt n m, w.1.1 (Fin.last n) = none := by
    intro w
    have hfull : prefixSum w.1.1 (n + 1) = -1 := prefixSum_full_eq_neg_one hm w.1
    have hstep : prefixSum w.1.1 (n + 1) = prefixSum w.1.1 n + letterVal (w.1.1 (Fin.last n)) :=
      prefixSum_succ w.1.1 (Nat.lt_succ_self n)
    have hnn : 0 ≤ prefixSum w.1.1 n := w.2 n (le_refl n)
    cases hv : w.1.1 (Fin.last n) with
    | none => rfl
    | some i =>
      rw [hv] at hstep
      simp only [letterVal] at hstep
      omega
  have hpref_cast : ∀ (w : Fin (n + 1) → Option (Fin n)) (r : ℕ), r ≤ n →
      prefixSum w r = ∑ k : Fin n, if k.val < r then letterVal (w k.castSucc) else 0 := by
    intro w r hr
    unfold prefixSum
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ n < r := by omega
    simp [Fin.val_last, hlast]
  let toL : LukExt n m → LukCount n m := fun w =>
    ⟨fun k => w.1.1 k.castSucc,
     ⟨fun i => by
        have hbij : (Finset.univ.filter fun k : Fin n => w.1.1 k.castSucc = some i).card =
            (Finset.univ.filter fun k : Fin (n + 1) => w.1.1 k = some i).card := by
          apply Finset.card_bij (fun k _ => k.castSucc)
          · intro k hk; simpa using hk
          · intro k₁ _ k₂ _ heq; exact Fin.castSucc_injective n heq
          · intro j hj
            have hjne : j ≠ Fin.last n := by
              intro h
              rw [h] at hj
              have h1 := (Finset.mem_filter.mp hj).2
              rw [hlast_none w] at h1
              exact absurd h1 (by simp)
            obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hjne
            exact ⟨k, by simpa using hj, rfl⟩
        rw [hbij, w.1.2 (some i)]
        rfl,
      fun r hr => by
        rw [← hpref_cast w.1.1 r hr]
        exact w.2 r hr⟩⟩
  let ofL : LukCount n m → LukExt n m := fun u =>
    let wFun : Fin (n + 1) → Option (Fin n) := Fin.snoc u.1 none
    have hsome : ∀ i : Fin n,
        (Finset.univ.filter fun k : Fin (n + 1) => wFun k = some i).card = m i := by
      intro i
      have hbij : (Finset.univ.filter fun k : Fin n => u.1 k = some i).card =
          (Finset.univ.filter fun k : Fin (n + 1) => wFun k = some i).card := by
        apply Finset.card_bij (fun k _ => k.castSucc)
        · intro k hk; simp [wFun, Fin.snoc_castSucc, (Finset.mem_filter.mp hk).2]
        · intro k₁ _ k₂ _ heq; exact Fin.castSucc_injective n heq
        · intro j hj
          have hjne : j ≠ Fin.last n := by
            intro h
            have h1 := (Finset.mem_filter.mp hj).2
            rw [h] at h1
            simp [wFun] at h1
          obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hjne
          exact ⟨k, by simpa [wFun, Fin.snoc_castSucc] using hj, rfl⟩
      rw [← hbij, u.2.1 i]
    have hnone :
        (Finset.univ.filter fun k : Fin (n + 1) => wFun k = none).card =
          n + 1 - ∑ i : Fin n, m i := by
      have htot :
          ∑ a : Option (Fin n), (Finset.univ.filter fun k : Fin (n + 1) => wFun k = a).card =
            n + 1 := by
        have h1 := Finset.card_eq_sum_card_fiberwise
          (f := wFun) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        simpa using h1.symm
      rw [Fintype.sum_option] at htot
      simp_rw [hsome] at htot
      omega
    ⟨⟨wFun, fun a => by cases a with
      | none => exact hnone
      | some i => exact hsome i⟩,
     fun r hr => by
      rw [hpref_cast wFun r hr]
      simpa [wFun, Fin.snoc_castSucc] using u.2.2 r hr⟩
  apply Fintype.card_congr
  refine ⟨ofL, toL, ?_, ?_⟩
  · intro u
    apply Subtype.ext
    ext k
    simp [toL, ofL, Fin.snoc_castSucc]
  · intro w
    apply Subtype.ext
    apply Subtype.ext
    ext k
    by_cases hk : k = Fin.last n
    · rw [hk]
      simp [toL, ofL, hlast_none w]
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
      simp [toL, ofL, Fin.snoc_castSucc]

theorem card_lukCount {n : ℕ} {m : Fin n → ℕ}
    (hm : (∑ i : Fin n, (i.val + 1) * m i) = n) :
    Fintype.card (LukCount n m) =
      n.factorial / ((n + 1 - ∑ i : Fin n, m i).factorial * ∏ i : Fin n, (m i).factorial) := by
  have h1 := card_wordCount_mul_denom hm
  have h2 := card_wordCount_eq_mul_card_lukExt hm
  have h3 := card_lukCount_eq_card_lukExt hm
  rw [h2, ← h3, Nat.factorial_succ] at h1
  have hmul : Fintype.card (LukCount n m) *
      ((n + 1 - ∑ i : Fin n, m i).factorial * ∏ i : Fin n, (m i).factorial) = n.factorial := by
    have hassoc : (n + 1) * (Fintype.card (LukCount n m) *
        ((n + 1 - ∑ i : Fin n, m i).factorial * ∏ i : Fin n, (m i).factorial)) =
        (n + 1) * n.factorial := by
      simpa [mul_assoc] using h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hassoc
  have hd_pos : 0 < (n + 1 - ∑ i : Fin n, m i).factorial * ∏ i : Fin n, (m i).factorial := by
    apply Nat.mul_pos (Nat.factorial_pos _)
    apply Finset.prod_pos
    intro i _
    exact Nat.factorial_pos _
  exact Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hd_pos) hmul

noncomputable def blockMin {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) : Fin n :=
  (blockSet P x).min' (blockSet_nonempty P x)

lemma blockMin_mem_blockSet {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) :
    blockMin P x ∈ blockSet P x :=
  Finset.min'_mem _ (blockSet_nonempty P x)

lemma rel_blockMin {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) :
    P.r x (blockMin P x) :=
  (mem_blockSet P x _).mp (blockMin_mem_blockSet P x)

lemma blockMin_le {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) :
    blockMin P x ≤ x :=
  Finset.min'_le _ x (self_mem_blockSet P x)

lemma blockMin_le_of_rel {n : ℕ} (P : Setoid (Fin n)) {x y : Fin n} (h : P.r x y) :
    blockMin P x ≤ y :=
  Finset.min'_le _ y ((mem_blockSet P x y).mpr h)

lemma blockMin_eq_of_rel {n : ℕ} (P : Setoid (Fin n)) {x y : Fin n} (h : P.r x y) :
    blockMin P x = blockMin P y := by
  unfold blockMin
  congr 1
  exact blockSet_eq_of_rel P h

lemma rel_iff_blockMin_eq {n : ℕ} (P : Setoid (Fin n)) (x y : Fin n) :
    P.r x y ↔ blockMin P x = blockMin P y := by
  constructor
  · exact blockMin_eq_of_rel P
  · intro heq
    have hx := rel_blockMin P x
    have hy := rel_blockMin P y
    rw [heq] at hx
    exact P.iseqv.3 hx (P.iseqv.2 hy)

lemma blockMin_idem {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) :
    blockMin P (blockMin P x) = blockMin P x :=
  (blockMin_eq_of_rel P (rel_blockMin P x)).symm

lemma blockSet_card_pos {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) :
    0 < (blockSet P x).card :=
  Finset.Nonempty.card_pos (blockSet_nonempty P x)

lemma blockSet_card_le {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) :
    (blockSet P x).card ≤ n := by
  have h := Finset.card_le_univ (blockSet P x)
  simpa using h

noncomputable def ncToWord {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) : Option (Fin n) := by
  classical
  exact if x = blockMin P x then
    some ⟨(blockSet P x).card - 1, by
      have h1 := blockSet_card_pos P x
      have h2 := blockSet_card_le P x
      omega⟩
  else
    none

lemma ncToWord_eq_some_iff {n : ℕ} (P : Setoid (Fin n)) (x i : Fin n) :
    ncToWord P x = some i ↔ x = blockMin P x ∧ (blockSet P x).card = i.val + 1 := by
  unfold ncToWord
  by_cases h : x = blockMin P x
  · rw [if_pos h]
    constructor
    · intro heq
      have hv := congrArg Fin.val (Option.some.inj heq)
      have hpos := blockSet_card_pos P x
      simp only at hv
      exact ⟨h, by omega⟩
    · rintro ⟨_, hcard⟩
      congr 1
      ext
      simp only
      omega
  · rw [if_neg h]
    simp [h]

lemma ncToWord_eq_none_iff {n : ℕ} (P : Setoid (Fin n)) (x : Fin n) :
    ncToWord P x = none ↔ x ≠ blockMin P x := by
  unfold ncToWord
  by_cases h : x = blockMin P x
  · rw [if_pos h]
    exact ⟨fun hc => absurd hc (Option.some_ne_none _), fun hn => absurd h hn⟩
  · rw [if_neg h]
    exact ⟨fun _ => h, fun _ => rfl⟩

lemma blocksOfSize_eq_card_leaders {n : ℕ} (P : Setoid (Fin n)) (i : Fin n) :
    blocksOfSize P (i.val + 1) =
      (Finset.univ.filter fun k : Fin n => ncToWord P k = some i).card := by
  classical
  have hblock_card : ∀ x : Fin n,
      Nat.card {k : Fin n // Quotient.mk P k = Quotient.mk P x} = (blockSet P x).card := by
    intro x
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_blockSet]
    exact ⟨fun h => P.iseqv.2 (Quotient.exact h), fun h => Quotient.sound (P.iseqv.2 h)⟩
  let toB : {k : Fin n // ncToWord P k = some i} →
      {B : Quotient P // Nat.card {k : Fin n // Quotient.mk P k = B} = i.val + 1} :=
    fun ⟨k, hk⟩ =>
      ⟨Quotient.mk P k, by
        rw [hblock_card k]
        exact ((ncToWord_eq_some_iff P k i).mp hk).2⟩
  let ofB : {B : Quotient P // Nat.card {k : Fin n // Quotient.mk P k = B} = i.val + 1} →
      {k : Fin n // ncToWord P k = some i} :=
    fun ⟨B, hB⟩ =>
      let rep : Fin n := Quotient.lift (blockMin P) (fun a b hab => blockMin_eq_of_rel P hab) B
      ⟨rep, by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep B
        have hrep : rep = blockMin P x := rfl
        rw [hrep, ncToWord_eq_some_iff]
        refine ⟨(blockMin_idem P x).symm, ?_⟩
        rw [blockSet_eq_of_rel P (P.iseqv.2 (rel_blockMin P x)), ← hblock_card x]
        exact hB⟩
  have heq : Nat.card {B : Quotient P // Nat.card {k : Fin n // Quotient.mk P k = B} = i.val + 1} =
      Nat.card {k : Fin n // ncToWord P k = some i} := by
    apply Nat.card_congr
    refine ⟨ofB, toB, ?_, ?_⟩
    · rintro ⟨B, hB⟩
      apply Subtype.ext
      obtain ⟨x, rfl⟩ := Quotient.exists_rep B
      exact Quotient.sound (P.iseqv.2 (rel_blockMin P x))
    · rintro ⟨k, hk⟩
      apply Subtype.ext
      exact ((ncToWord_eq_some_iff P k i).mp hk).1.symm
  unfold blocksOfSize
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_subtype]

noncomputable def remCount {n : ℕ} (P : Setoid (Fin n)) (l : Fin n) (r : ℕ) : ℕ :=
  ((blockSet P l).filter fun y => r ≤ y.val).card

lemma prefixSum_ncToWord_nonneg {n : ℕ} (P : Setoid (Fin n)) (r : ℕ) :
    0 ≤ ∑ k : Fin n, if k.val < r then letterVal (ncToWord P k) else 0 := by
  classical
  let g : Fin n → Fin n := blockMin P
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_nonneg
  intro l _
  by_cases hl : l = blockMin P l ∧ l.val < r
  · obtain ⟨hl_min, hl_lt⟩ := hl
    have hfib : Finset.univ.filter (fun k : Fin n => g k = l) = blockSet P l := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_blockSet, g]
      rw [rel_iff_blockMin_eq, ← hl_min]
      exact eq_comm
    rw [hfib]
    have hsplit :
        (∑ k ∈ blockSet P l, if k.val < r then letterVal (ncToWord P k) else 0) =
          letterVal (ncToWord P l) +
          ∑ k ∈ (blockSet P l).erase l, if k.val < r then letterVal (ncToWord P k) else 0 := by
      rw [← Finset.add_sum_erase _ _ (self_mem_blockSet P l), if_pos hl_lt]
    rw [hsplit]
    have hl_val : letterVal (ncToWord P l) = ((blockSet P l).card : ℤ) - 1 := by
      have h1 : ncToWord P l = some ⟨(blockSet P l).card - 1, by
          have := blockSet_card_pos P l; have := blockSet_card_le P l; omega⟩ := by
        rw [ncToWord_eq_some_iff]
        have := blockSet_card_pos P l
        exact ⟨hl_min, by change (blockSet P l).card = (blockSet P l).card - 1 + 1; omega⟩
      rw [h1]
      change (((blockSet P l).card - 1 : ℕ) : ℤ) = ((blockSet P l).card : ℤ) - 1
      have := blockSet_card_pos P l
      omega
    have hrest :
        (∑ k ∈ (blockSet P l).erase l, if k.val < r then letterVal (ncToWord P k) else 0) =
          - (((((blockSet P l).erase l).filter fun k => k.val < r).card : ℕ) : ℤ) := by
      have hterm : ∀ k ∈ (blockSet P l).erase l,
          (if k.val < r then letterVal (ncToWord P k) else 0) =
            if k.val < r then (-1 : ℤ) else 0 := by
        intro k hk
        have hkne : k ≠ l := (Finset.mem_erase.mp hk).1
        have hrel : P.r l k := (mem_blockSet P l k).mp (Finset.mem_erase.mp hk).2
        have hmin_k : blockMin P k = l := (blockMin_eq_of_rel P hrel).symm.trans hl_min.symm
        have hnone : ncToWord P k = none := (ncToWord_eq_none_iff P k).mpr (hmin_k.symm ▸ hkne)
        rw [hnone]
        rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hl_val, hrest]
    have hcard_le : (((blockSet P l).erase l).filter fun k => k.val < r).card ≤
        ((blockSet P l).erase l).card := Finset.card_filter_le _ _
    have herase : ((blockSet P l).erase l).card = (blockSet P l).card - 1 :=
      Finset.card_erase_of_mem (self_mem_blockSet P l)
    have hpos := blockSet_card_pos P l
    omega
  · apply Finset.sum_nonneg
    intro k hk
    have hgk : blockMin P k = l := (Finset.mem_filter.mp hk).2
    have hlk : l ≤ k := hgk ▸ blockMin_le P k
    have hl_min : l = blockMin P l := by
      rw [← hgk, blockMin_idem]
    have hge : r ≤ l.val := by
      by_contra hlt
      exact hl ⟨hl_min, by omega⟩
    have hnot : ¬ k.val < r := by
      have : l.val ≤ k.val := hlk
      omega
    simp [hnot]

def stackStep {n : ℕ} (x : Fin n) (a : Option (Fin n)) (st : List (Fin n × ℕ)) :
    Fin n × List (Fin n × ℕ) :=
  match a with
  | some i =>
    if i.val = 0 then (x, st) else (x, (x, i.val) :: st)
  | none =>
    match st with
    | [] => (x, [])
    | (l, c) :: rest =>
      if c ≤ 1 then (l, rest) else (l, (l, c - 1) :: rest)

def stackBefore {n : ℕ} (u : Fin n → Option (Fin n)) : ℕ → List (Fin n × ℕ)
  | 0 => []
  | r + 1 =>
    if hr : r < n then
      (stackStep ⟨r, hr⟩ (u ⟨r, hr⟩) (stackBefore u r)).2
    else
      stackBefore u r

def leaderOf {n : ℕ} (u : Fin n → Option (Fin n)) (x : Fin n) : Fin n :=
  (stackStep x (u x) (stackBefore u x.val)).1

def stackSum {n : ℕ} (st : List (Fin n × ℕ)) : ℕ :=
  (st.map Prod.snd).sum

def remInStack {n : ℕ} (st : List (Fin n × ℕ)) (l : Fin n) : ℕ :=
  ((st.filter fun p => decide (p.1 = l)).map Prod.snd).sum

private lemma prefSum_succ_fin {n : ℕ} (u : Fin n → Option (Fin n)) {r : ℕ} (hr : r < n) :
    (∑ k : Fin n, if k.val < r + 1 then letterVal (u k) else 0) =
      (∑ k : Fin n, if k.val < r then letterVal (u k) else 0) + letterVal (u ⟨r, hr⟩) := by
  have hsingle : letterVal (u ⟨r, hr⟩) =
      ∑ k : Fin n, if k = ⟨r, hr⟩ then letterVal (u k) else 0 := by simp
  rw [hsingle, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hlt : k.val < r
  · have hlt1 : k.val < r + 1 := by omega
    have hne : k ≠ ⟨r, hr⟩ := by intro h; rw [h] at hlt; simp at hlt
    simp [hlt, hlt1, hne]
  · by_cases heq : k = ⟨r, hr⟩
    · subst heq; simp
    · have hne : k.val ≠ r := fun hv => heq (Fin.ext hv)
      have hnotlt1 : ¬ k.val < r + 1 := by omega
      simp [hlt, hnotlt1, heq]

lemma stackBefore_invariants {n : ℕ} (u : Fin n → Option (Fin n))
    (hpref : ∀ r : ℕ, r ≤ n → 0 ≤ ∑ k : Fin n, if k.val < r then letterVal (u k) else 0) :
    ∀ r : ℕ, r ≤ n →
      (∀ p ∈ stackBefore u r, 0 < p.2) ∧
      ((stackSum (stackBefore u r) : ℤ) =
        ∑ k : Fin n, if k.val < r then letterVal (u k) else 0) ∧
      List.Pairwise (· > ·) ((stackBefore u r).map Prod.fst) ∧
      (∀ p ∈ stackBefore u r, p.1.val < r) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp [stackBefore, stackSum]
  | succ r ih =>
    intro hr
    have hr_lt : r < n := by omega
    obtain ⟨hpos, hsum, hpair, hlt⟩ := ih (by omega)
    have hstep_eq : stackBefore u (r + 1) =
        (stackStep ⟨r, hr_lt⟩ (u ⟨r, hr_lt⟩) (stackBefore u r)).2 := by
      simp [stackBefore, hr_lt]
    rw [hstep_eq]
    cases hu : u ⟨r, hr_lt⟩ with
    | some i =>
      simp only [stackStep]
      by_cases hi0 : i.val = 0
      · rw [if_pos hi0]
        refine ⟨hpos, ?_, hpair, fun p hp => Nat.lt_succ_of_lt (hlt p hp)⟩
        rw [prefSum_succ_fin u hr_lt, hu, hsum]
        simp [letterVal, hi0]
      · rw [if_neg hi0]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact Nat.pos_of_ne_zero hi0
          · exact hpos p hmem
        · rw [prefSum_succ_fin u hr_lt, hu]
          have hlv : letterVal (some i) = (i.val : ℤ) := rfl
          rw [hlv]
          simp only [stackSum, List.map_cons, List.sum_cons]
          rw [Nat.cast_add]
          unfold stackSum at hsum
          linarith
        · simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun l hl => ?_, hpair⟩
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
          exact hlt p hp
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · simp
          · exact Nat.lt_succ_of_lt (hlt p hmem)
    | none =>
      have hnn : 0 ≤ ∑ k : Fin n, if k.val < r + 1 then letterVal (u k) else 0 := hpref (r + 1) hr
      rw [prefSum_succ_fin u hr_lt, hu, ← hsum] at hnn
      simp only [letterVal] at hnn
      have hsum_pos : 0 < stackSum (stackBefore u r) := by omega
      cases hst : stackBefore u r with
      | nil =>
        rw [hst] at hsum_pos
        simp [stackSum] at hsum_pos
      | cons hd tl =>
        rcases hd with ⟨l, c⟩
        rw [hst] at hpos hsum hpair hlt
        have hc_pos : 0 < c := hpos (l, c) List.mem_cons_self
        simp only [stackStep]
        by_cases hc1 : c ≤ 1
        · rw [if_pos hc1]
          have hc_eq : c = 1 := by omega
          refine ⟨fun p hp => hpos p (List.mem_cons_of_mem _ hp), ?_, ?_,
            fun p hp => Nat.lt_succ_of_lt (hlt p (List.mem_cons_of_mem _ hp))⟩
          · rw [prefSum_succ_fin u hr_lt, hu, ← hsum]
            simp only [stackSum, List.map_cons, List.sum_cons, letterVal]
            push_cast
            omega
          · simp only [List.map_cons, List.pairwise_cons] at hpair
            exact hpair.2
        · rw [if_neg hc1]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · omega
            · exact hpos p (List.mem_cons_of_mem _ hmem)
          · rw [prefSum_succ_fin u hr_lt, hu, ← hsum]
            simp only [stackSum, List.map_cons, List.sum_cons, letterVal]
            have hcast : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by omega
            push_cast
            linarith
          · simpa using hpair
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · exact Nat.lt_succ_of_lt (hlt (l, c) List.mem_cons_self)
            · exact Nat.lt_succ_of_lt (hlt p (List.mem_cons_of_mem _ hmem))

lemma stackBefore_empty_of_sum_zero {n : ℕ} (u : Fin n → Option (Fin n))
    (hpref : ∀ r : ℕ, r ≤ n → 0 ≤ ∑ k : Fin n, if k.val < r then letterVal (u k) else 0)
    (hsum0 : (∑ k : Fin n, letterVal (u k)) = 0) :
    stackBefore u n = [] := by
  obtain ⟨hpos, hsum, _, _⟩ := stackBefore_invariants u hpref n (le_refl n)
  have hfull : (∑ k : Fin n, if k.val < n then letterVal (u k) else 0) =
      ∑ k : Fin n, letterVal (u k) := by
    apply Finset.sum_congr rfl
    intro k _
    simp [k.isLt]
  rw [hfull, hsum0] at hsum
  cases hst : stackBefore u n with
  | nil => rfl
  | cons p tl =>
    rw [hst] at hpos hsum
    have hp : 0 < p.2 := hpos p List.mem_cons_self
    simp only [stackSum, List.map_cons, List.sum_cons] at hsum
    omega

lemma leaderOf_le {n : ℕ} (u : Fin n → Option (Fin n))
    (hpref : ∀ r : ℕ, r ≤ n → 0 ≤ ∑ k : Fin n, if k.val < r then letterVal (u k) else 0)
    (x : Fin n) :
    leaderOf u x ≤ x := by
  unfold leaderOf
  cases hu : u x with
  | some i =>
    simp only [stackStep]
    split_ifs <;> exact le_refl x
  | none =>
    obtain ⟨_, _, _, hlt⟩ := stackBefore_invariants u hpref x.val (le_of_lt x.isLt)
    cases hst : stackBefore u x.val with
    | nil => simp [stackStep]
    | cons p tl =>
      rcases p with ⟨l, c⟩
      rw [hst] at hlt
      have hl : l.val < x.val := hlt (l, c) List.mem_cons_self
      simp only [stackStep]
      split_ifs <;> exact le_of_lt hl

lemma leaderOf_lt_of_none {n : ℕ} (u : Fin n → Option (Fin n))
    (hpref : ∀ r : ℕ, r ≤ n → 0 ≤ ∑ k : Fin n, if k.val < r then letterVal (u k) else 0)
    {x : Fin n} (hnone : u x = none) :
    leaderOf u x < x ∧ leaderOf u x ∈ (stackBefore u x.val).map Prod.fst := by
  obtain ⟨_, hsum, _, hlt⟩ := stackBefore_invariants u hpref x.val (le_of_lt x.isLt)
  have hnn := hpref (x.val + 1) x.isLt
  rw [prefSum_succ_fin u x.isLt, show (⟨x.val, x.isLt⟩ : Fin n) = x from Fin.eta x x.isLt,
    hnone, ← hsum] at hnn
  simp only [letterVal] at hnn
  have hsum_pos : 0 < stackSum (stackBefore u x.val) := by omega
  unfold leaderOf
  rw [hnone]
  cases hst : stackBefore u x.val with
  | nil =>
    rw [hst] at hsum_pos
    simp [stackSum] at hsum_pos
  | cons p tl =>
    rcases p with ⟨l, c⟩
    rw [hst] at hlt
    have hl : l.val < x.val := hlt (l, c) List.mem_cons_self
    simp only [stackStep]
    split_ifs <;> exact ⟨hl, List.mem_cons_self⟩

lemma leaderOf_eq_self_of_some {n : ℕ} (u : Fin n → Option (Fin n))
    {x i : Fin n} (hsome : u x = some i) :
    leaderOf u x = x := by
  unfold leaderOf
  rw [hsome]
  simp only [stackStep]
  split_ifs <;> rfl

private lemma mem_stackBefore_prev {n : ℕ} (u : Fin n → Option (Fin n))
    {r : ℕ} (hr : r < n) {l : Fin n} (hlr : l.val < r)
    (hmem : l ∈ (stackBefore u (r + 1)).map Prod.fst) :
    l ∈ (stackBefore u r).map Prod.fst := by
  have hstep_eq : stackBefore u (r + 1) =
      (stackStep ⟨r, hr⟩ (u ⟨r, hr⟩) (stackBefore u r)).2 := by
    simp [stackBefore, hr]
  rw [hstep_eq] at hmem
  cases hu : u ⟨r, hr⟩ with
  | some i =>
    rw [hu] at hmem
    simp only [stackStep] at hmem
    split_ifs at hmem
    · exact hmem
    · rcases List.mem_cons.mp hmem with heq | htail
      · have hv := congrArg Fin.val heq
        simp at hv
        omega
      · exact htail
  | none =>
    rw [hu] at hmem
    cases hst : stackBefore u r with
    | nil =>
      rw [hst] at hmem
      simp [stackStep] at hmem
    | cons p tl =>
      rcases p with ⟨h, c⟩
      rw [hst] at hmem
      simp only [stackStep] at hmem
      split_ifs at hmem
      · exact List.mem_cons_of_mem _ hmem
      · exact hmem

private lemma mem_stackBefore_of_le {n : ℕ} (u : Fin n → Option (Fin n))
    {r₁ r₂ : ℕ} (hr₂ : r₂ ≤ n) (hle : r₁ ≤ r₂) {l : Fin n} (hlr : l.val < r₁)
    (hmem : l ∈ (stackBefore u r₂).map Prod.fst) :
    l ∈ (stackBefore u r₁).map Prod.fst := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simpa using hmem
  | succ d ih =>
    have hr_lt : r₁ + d < n := by change r₁ + (d + 1) ≤ n at hr₂; omega
    have hlr_d : l.val < r₁ + d := by omega
    have hprev := mem_stackBefore_prev u hr_lt hlr_d (by simpa [Nat.add_assoc] using hmem)
    exact ih (by omega) (Nat.le_add_right r₁ d) hprev

private lemma le_leaderOf_of_mem_stackBefore {n : ℕ} (u : Fin n → Option (Fin n))
    (hpref : ∀ r : ℕ, r ≤ n → 0 ≤ ∑ k : Fin n, if k.val < r then letterVal (u k) else 0)
    {y l : Fin n} (hmem : l ∈ (stackBefore u y.val).map Prod.fst) :
    l ≤ leaderOf u y := by
  obtain ⟨_, _, hpair, hlt⟩ := stackBefore_invariants u hpref y.val (le_of_lt y.isLt)
  cases hu : u y with
  | some i =>
    rw [leaderOf_eq_self_of_some u hu]
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
    exact le_of_lt (hlt p hp)
  | none =>
    unfold leaderOf
    rw [hu]
    cases hst : stackBefore u y.val with
    | nil => rw [hst] at hmem; simp at hmem
    | cons p tl =>
      rcases p with ⟨h, c⟩
      rw [hst] at hpair hmem
      simp only [List.map_cons, List.pairwise_cons] at hpair
      simp only [stackStep]
      have hle_h : l ≤ h := by
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact le_refl l
        · exact le_of_lt (hpair.1 l htail)
      split_ifs <;> exact hle_h

def wordToNC {n : ℕ} (u : Fin n → Option (Fin n)) : Setoid (Fin n) :=
  Setoid.ker (leaderOf u)

lemma isNoncrossing_wordToNC {n : ℕ} (u : Fin n → Option (Fin n))
    (hpref : ∀ r : ℕ, r ≤ n → 0 ≤ ∑ k : Fin n, if k.val < r then letterVal (u k) else 0) :
    IsNoncrossing (wordToNC u) := by
  intro a b c d hab hbc hcd hac hbd
  change leaderOf u a = leaderOf u c at hac
  change leaderOf u b = leaderOf u d at hbd
  change leaderOf u a = leaderOf u b
  set l₁ := leaderOf u a
  set l₂ := leaderOf u b
  have hl₁_le_a : l₁ ≤ a := leaderOf_le u hpref a
  have hl₂_le_b : l₂ ≤ b := leaderOf_le u hpref b
  have hl₁_lt_c : l₁ < c := lt_of_le_of_lt hl₁_le_a (lt_trans hab hbc)
  have hl₂_lt_d : l₂ < d := lt_of_le_of_lt hl₂_le_b (lt_trans hbc hcd)
  have hc_none : u c = none := by
    cases huc : u c with
    | none => rfl
    | some i =>
      have := leaderOf_eq_self_of_some u huc
      rw [← hac] at this
      exact absurd this (ne_of_lt hl₁_lt_c)
  have hd_none : u d = none := by
    cases hud : u d with
    | none => rfl
    | some i =>
      have := leaderOf_eq_self_of_some u hud
      rw [← hbd] at this
      exact absurd this (ne_of_lt hl₂_lt_d)
  have hl₁_in_c : l₁ ∈ (stackBefore u c.val).map Prod.fst :=
    hac.symm ▸ (leaderOf_lt_of_none u hpref hc_none).2
  have hl₂_in_d : l₂ ∈ (stackBefore u d.val).map Prod.fst :=
    hbd.symm ▸ (leaderOf_lt_of_none u hpref hd_none).2
  have hl₁_in_b : l₁ ∈ (stackBefore u b.val).map Prod.fst :=
    mem_stackBefore_of_le u (le_of_lt c.isLt) (le_of_lt hbc) (lt_of_le_of_lt hl₁_le_a hab) hl₁_in_c
  have hl₂_in_c : l₂ ∈ (stackBefore u c.val).map Prod.fst :=
    mem_stackBefore_of_le u (le_of_lt d.isLt) (le_of_lt hcd) (lt_of_le_of_lt hl₂_le_b hbc) hl₂_in_d
  have h12 : l₁ ≤ l₂ := le_leaderOf_of_mem_stackBefore u hpref hl₁_in_b
  have h21 : l₂ ≤ l₁ := hac ▸ le_leaderOf_of_mem_stackBefore u hpref hl₂_in_c
  exact le_antisymm h12 h21

private lemma remInStack_eq_zero_of_not_mem {n : ℕ} {st : List (Fin n × ℕ)} {l : Fin n}
    (h : l ∉ st.map Prod.fst) :
    remInStack st l = 0 := by
  induction st with
  | nil => rfl
  | cons p tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    unfold remInStack
    have hne : decide (p.1 = l) = false := decide_eq_false (Ne.symm h.1)
    simp only [List.filter_cons, hne]
    exact ih h.2

private lemma remInStack_cons_eq {n : ℕ} (l : Fin n) (c : ℕ) (tl : List (Fin n × ℕ)) :
    remInStack ((l, c) :: tl) l = c + remInStack tl l := by
  simp [remInStack]

private lemma remInStack_cons_ne {n : ℕ} {h l : Fin n} (hne : h ≠ l) (c : ℕ)
    (tl : List (Fin n × ℕ)) :
    remInStack ((h, c) :: tl) l = remInStack tl l := by
  have hf : decide (h = l) = false := decide_eq_false hne
  simp [remInStack, hf]

private lemma seen_card_succ {n : ℕ} (u : Fin n → Option (Fin n)) (l : Fin n)
    {r : ℕ} (hr : r < n) :
    (Finset.univ.filter fun k : Fin n => k.val < r + 1 ∧ leaderOf u k = l).card =
      (Finset.univ.filter fun k : Fin n => k.val < r ∧ leaderOf u k = l).card +
      if leaderOf u ⟨r, hr⟩ = l then 1 else 0 := by
  have hsplit :
      (Finset.univ.filter fun k : Fin n => k.val < r + 1 ∧ leaderOf u k = l) =
        (Finset.univ.filter fun k : Fin n => k.val < r ∧ leaderOf u k = l) ∪
        (if leaderOf u ⟨r, hr⟩ = l then {⟨r, hr⟩} else ∅) := by
    ext k
    by_cases heq : leaderOf u ⟨r, hr⟩ = l
    · rw [if_pos heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hk1, hlk⟩
        by_cases hk : k.val < r
        · exact Or.inl ⟨hk, hlk⟩
        · exact Or.inr (Fin.ext (show k.val = r by omega))
      · rintro (⟨hk, hlk⟩ | rfl)
        · exact ⟨by omega, hlk⟩
        · exact ⟨Nat.lt_succ_self r, heq⟩
    · rw [if_neg heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.union_empty]
      constructor
      · rintro ⟨hk1, hlk⟩
        have hkne : k.val ≠ r := by
          intro hkr
          have hkeq : k = ⟨r, hr⟩ := Fin.ext hkr
          exact heq (hkeq ▸ hlk)
        exact ⟨by omega, hlk⟩
      · rintro ⟨hk, hlk⟩
        exact ⟨by omega, hlk⟩
  rw [hsplit, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs
    · rw [Finset.disjoint_singleton_right]
      simp
    · exact Finset.disjoint_empty_right _

lemma stack_conservation {n : ℕ} (u : Fin n → Option (Fin n))
    (hpref : ∀ r : ℕ, r ≤ n → 0 ≤ ∑ k : Fin n, if k.val < r then letterVal (u k) else 0)
    (l : Fin n) :
    ∀ r : ℕ, r ≤ n →
      if r ≤ l.val then
        (Finset.univ.filter fun k : Fin n => k.val < r ∧ leaderOf u k = l).card = 0 ∧
        remInStack (stackBefore u r) l = 0
      else
        match u l with
        | none =>
          (Finset.univ.filter fun k : Fin n => k.val < r ∧ leaderOf u k = l).card = 0 ∧
          remInStack (stackBefore u r) l = 0
        | some i =>
          (Finset.univ.filter fun k : Fin n => k.val < r ∧ leaderOf u k = l).card +
            remInStack (stackBefore u r) l = i.val + 1 := by
  intro r
  induction r with
  | zero =>
    intro _
    simp [stackBefore, remInStack]
  | succ r ih =>
    intro hr
    have hr_lt : r < n := by omega
    have hprev := ih (by omega)
    obtain ⟨hpos, _, hpair, hlt⟩ := stackBefore_invariants u hpref r (by omega)
    have hstep_eq : stackBefore u (r + 1) =
        (stackStep ⟨r, hr_lt⟩ (u ⟨r, hr_lt⟩) (stackBefore u r)).2 := by
      simp [stackBefore, hr_lt]
    have hseen := seen_card_succ u l hr_lt
    by_cases hrl : r + 1 ≤ l.val
    · rw [if_pos hrl]
      rw [if_pos (by omega)] at hprev
      have hne_lead : leaderOf u ⟨r, hr_lt⟩ ≠ l := by
        have hle := leaderOf_le u hpref ⟨r, hr_lt⟩
        intro heq
        rw [heq] at hle
        have : l.val ≤ r := hle
        omega
      rw [if_neg hne_lead, add_zero, hprev.1] at hseen
      refine ⟨hseen, ?_⟩
      obtain ⟨_, _, _, hlt1⟩ := stackBefore_invariants u hpref (r + 1) hr
      apply remInStack_eq_zero_of_not_mem
      intro hmem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
      have := hlt1 p hp
      omega
    · rw [if_neg hrl]
      by_cases hreq : r = l.val
      · rw [if_pos (by omega)] at hprev
        have hxeq : (⟨r, hr_lt⟩ : Fin n) = l := Fin.ext hreq
        rw [hxeq] at hseen
        rw [hstep_eq, hxeq]
        cases hul : u l with
        | none =>
          have hlt_lead := (leaderOf_lt_of_none u hpref hul).1
          rw [if_neg (ne_of_lt hlt_lead), add_zero, hprev.1] at hseen
          refine ⟨hseen, ?_⟩
          have hnotmem : l ∉ (stackBefore u r).map Prod.fst := by
            intro hm
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
            have := hlt p hp
            omega
          cases hst : stackBefore u r with
          | nil => simp [stackStep, remInStack]
          | cons p tl =>
            rcases p with ⟨h, c⟩
            rw [hst] at hnotmem
            simp only [List.map_cons, List.mem_cons, not_or] at hnotmem
            simp only [stackStep]
            split_ifs
            · exact remInStack_eq_zero_of_not_mem hnotmem.2
            · rw [remInStack_cons_ne (Ne.symm hnotmem.1), remInStack_eq_zero_of_not_mem hnotmem.2]
        | some i =>
          rw [if_pos (leaderOf_eq_self_of_some u hul), hprev.1] at hseen
          rw [hseen]
          simp only [stackStep]
          by_cases hi0 : i.val = 0
          · rw [if_pos hi0, hprev.2, hi0]
          · rw [if_neg hi0, remInStack_cons_eq, hprev.2]
            omega
      · have hl_lt_r : l.val < r := by omega
        rw [if_neg (by omega)] at hprev
        have hxne : (⟨r, hr_lt⟩ : Fin n) ≠ l := by
          intro h; exact hreq (congrArg Fin.val h)
        cases hux : u ⟨r, hr_lt⟩ with
        | some j =>
          have hlead : leaderOf u ⟨r, hr_lt⟩ = ⟨r, hr_lt⟩ := leaderOf_eq_self_of_some u hux
          rw [hlead, if_neg hxne, add_zero] at hseen
          rw [hseen, hstep_eq, hux]
          simp only [stackStep]
          by_cases hj0 : j.val = 0
          · rw [if_pos hj0]
            exact hprev
          · rw [if_neg hj0]
            have hrem_eq : remInStack ((⟨r, hr_lt⟩, j.val) :: stackBefore u r) l =
                remInStack (stackBefore u r) l := remInStack_cons_ne hxne j.val _
            change match u l with
              | none =>
                (Finset.univ.filter fun k : Fin n => k.val < r ∧ leaderOf u k = l).card = 0 ∧
                  remInStack ((⟨r, hr_lt⟩, j.val) :: stackBefore u r) l = 0
              | some i =>
                (Finset.univ.filter fun k : Fin n => k.val < r ∧ leaderOf u k = l).card +
                  remInStack ((⟨r, hr_lt⟩, j.val) :: stackBefore u r) l = i.val + 1
            rw [hrem_eq]
            exact hprev
        | none =>
          have hlead_info := leaderOf_lt_of_none u hpref hux
          have hst_ne : stackBefore u r ≠ [] := by
            intro hempty
            have hm := hlead_info.2
            simp [hempty] at hm
          cases hst : stackBefore u r with
          | nil => exact absurd hst hst_ne
          | cons p tl =>
            rcases p with ⟨h, c⟩
            rw [hst] at hpos hpair
            have hc_pos : 0 < c := hpos (h, c) List.mem_cons_self
            simp only [List.map_cons, List.pairwise_cons] at hpair
            have hlead_eq : leaderOf u ⟨r, hr_lt⟩ = h := by
              unfold leaderOf
              rw [hux]
              change (stackStep ⟨r, hr_lt⟩ none (stackBefore u r)).1 = h
              rw [hst]
              simp only [stackStep]
              split_ifs <;> rfl
            rw [hlead_eq] at hseen
            rw [hstep_eq, hux, hst]
            simp only [stackStep]
            by_cases hhl : h = l
            · subst hhl
              have hnot_tl : h ∉ tl.map Prod.fst := fun hm => lt_irrefl h (hpair.1 h hm)
              have hrem_tl : remInStack tl h = 0 := remInStack_eq_zero_of_not_mem hnot_tl
              have hrem_before : remInStack ((h, c) :: tl) h = c := by
                rw [remInStack_cons_eq, hrem_tl, add_zero]
              rw [hst, hrem_before] at hprev
              rw [if_pos rfl] at hseen
              cases hul : u h with
              | none =>
                rw [hul] at hprev
                omega
              | some i =>
                rw [hul] at hprev
                rw [hseen]
                by_cases hc1 : c ≤ 1
                · rw [if_pos hc1, hrem_tl]
                  omega
                · rw [if_neg hc1, remInStack_cons_eq, hrem_tl]
                  omega
            · rw [if_neg hhl, add_zero] at hseen
              rw [hseen]
              by_cases hc1 : c ≤ 1
              · rw [if_pos hc1]
                have hrem_eq : remInStack tl l = remInStack ((h, c) :: tl) l :=
                  (remInStack_cons_ne hhl c tl).symm
                change match u l with
                  | none =>
                    (Finset.univ.filter fun k : Fin n => k.val < r ∧ leaderOf u k = l).card = 0 ∧
                      remInStack tl l = 0
                  | some i =>
                    (Finset.univ.filter fun k : Fin n => k.val < r ∧ leaderOf u k = l).card +
                      remInStack tl l = i.val + 1
                rw [hrem_eq, ← hst]
                exact hprev
              · rw [if_neg hc1]
                have hrem_eq : remInStack ((h, c - 1) :: tl) l = remInStack ((h, c) :: tl) l := by
                  rw [remInStack_cons_ne hhl, remInStack_cons_ne hhl]
                change match u l with
                  | none =>
                    (Finset.univ.filter fun k : Fin n => k.val < r ∧ leaderOf u k = l).card = 0 ∧
                      remInStack ((h, c - 1) :: tl) l = 0
                  | some i =>
                    (Finset.univ.filter fun k : Fin n => k.val < r ∧ leaderOf u k = l).card +
                      remInStack ((h, c - 1) :: tl) l = i.val + 1
                rw [hrem_eq, ← hst]
                exact hprev

lemma ncToWord_wordToNC {n : ℕ} (u : Fin n → Option (Fin n))
    (hpref : ∀ r : ℕ, r ≤ n → 0 ≤ ∑ k : Fin n, if k.val < r then letterVal (u k) else 0)
    (hsum0 : (∑ k : Fin n, letterVal (u k)) = 0) :
    ncToWord (wordToNC u) = u := by
  have hempty : stackBefore u n = [] := stackBefore_empty_of_sum_zero u hpref hsum0
  funext l
  have hcons := stack_conservation u hpref l n (le_refl n)
  rw [if_neg (not_le.mpr l.isLt), hempty] at hcons
  have hrem0 : remInStack ([] : List (Fin n × ℕ)) l = 0 := rfl
  rw [hrem0] at hcons
  cases hul : u l with
  | none =>
    rw [ncToWord_eq_none_iff]
    intro hmin
    have hlt := (leaderOf_lt_of_none u hpref hul).1
    have hlead_self : leaderOf u (leaderOf u l) = leaderOf u l := by
      cases h2 : u (leaderOf u l) with
      | some j => exact leaderOf_eq_self_of_some u h2
      | none =>
        exfalso
        have hcons2 := stack_conservation u hpref (leaderOf u l) n (le_refl n)
        rw [if_neg (not_le.mpr (leaderOf u l).isLt), hempty, h2] at hcons2
        have hl_in : l ∈ Finset.univ.filter (fun k : Fin n => k.val < n ∧ leaderOf u k = leaderOf u l) := by
          simp
        have hpos : 0 < (Finset.univ.filter fun k : Fin n => k.val < n ∧ leaderOf u k = leaderOf u l).card :=
          Finset.card_pos.mpr ⟨l, hl_in⟩
        omega
    have hrel : (wordToNC u).r l (leaderOf u l) := hlead_self.symm
    have hle : blockMin (wordToNC u) l ≤ leaderOf u l := blockMin_le_of_rel (wordToNC u) hrel
    rw [← hmin] at hle
    exact not_lt_of_ge hle hlt
  | some i =>
    rw [hul] at hcons
    dsimp only at hcons
    rw [add_zero] at hcons
    rw [ncToWord_eq_some_iff]
    have hlead_l : leaderOf u l = l := leaderOf_eq_self_of_some u hul
    have hblk_eq : blockSet (wordToNC u) l =
        Finset.univ.filter fun k : Fin n => k.val < n ∧ leaderOf u k = l := by
      ext k
      simp only [mem_blockSet, Finset.mem_filter, Finset.mem_univ, true_and, k.isLt]
      change (leaderOf u l = leaderOf u k) ↔ leaderOf u k = l
      rw [hlead_l]
      exact eq_comm
    have hmin_l : l = blockMin (wordToNC u) l := by
      apply le_antisymm
      · apply Finset.le_min'
        intro k hk
        rw [hblk_eq] at hk
        have hlk : leaderOf u k = l := (Finset.mem_filter.mp hk).2.2
        exact hlk ▸ leaderOf_le u hpref k
      · exact blockMin_le (wordToNC u) l
    refine ⟨hmin_l, ?_⟩
    rw [hblk_eq]
    exact hcons

lemma stackBefore_ncToWord_invariants {n : ℕ} (P : Setoid (Fin n)) (hnc : IsNoncrossing P) :
    ∀ r : ℕ, r ≤ n →
      List.Pairwise (· > ·) ((stackBefore (ncToWord P) r).map Prod.fst) ∧
      (∀ l : Fin n, l ∈ (stackBefore (ncToWord P) r).map Prod.fst ↔
        l = blockMin P l ∧ l.val < r ∧ 0 < remCount P l r) ∧
      (∀ p ∈ stackBefore (ncToWord P) r, p.2 = remCount P p.1 r) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp [stackBefore]
  | succ r ih =>
    intro hr
    have hr_lt : r < n := by omega
    obtain ⟨hpair, hmem, hcnt⟩ := ih (by omega)
    let x : Fin n := ⟨r, hr_lt⟩
    have hstep_eq : stackBefore (ncToWord P) (r + 1) =
        (stackStep x (ncToWord P x) (stackBefore (ncToWord P) r)).2 := by
      simp [stackBefore, hr_lt, x]
    have hrem_ne : ∀ l : Fin n, blockMin P l ≠ blockMin P x →
        remCount P l (r + 1) = remCount P l r := by
      intro l hlne
      unfold remCount
      congr 1
      ext y
      simp only [Finset.mem_filter, mem_blockSet]
      constructor
      · rintro ⟨hly, hy⟩; exact ⟨hly, by omega⟩
      · rintro ⟨hly, hy⟩
        refine ⟨hly, ?_⟩
        have hyx : y ≠ x := by
          intro hy_eq
          subst hy_eq
          exact hlne (blockMin_eq_of_rel P hly)
        have : y.val ≠ r := fun hv => hyx (Fin.ext hv)
        omega
    have hrem_dec : ∀ l : Fin n, P.r l x →
        remCount P l (r + 1) = remCount P l r - 1 ∧ 0 < remCount P l r := by
      intro l hrx
      have hx_mem : x ∈ (blockSet P l).filter (fun y => r ≤ y.val) :=
        Finset.mem_filter.mpr ⟨(mem_blockSet P l x).mpr hrx, le_refl r⟩
      have herase : ((blockSet P l).filter fun y => r + 1 ≤ y.val) =
          ((blockSet P l).filter fun y => r ≤ y.val).erase x := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase, mem_blockSet]
        constructor
        · rintro ⟨hly, hy⟩
          refine ⟨fun hyx => by rw [hyx] at hy; simp [x] at hy, hly, by omega⟩
        · rintro ⟨hyx, hly, hy⟩
          have : y.val ≠ r := fun hv => hyx (Fin.ext hv)
          exact ⟨hly, by omega⟩
      unfold remCount
      rw [herase, Finset.card_erase_of_mem hx_mem]
      exact ⟨rfl, Finset.card_pos.mpr ⟨x, hx_mem⟩⟩
    rw [hstep_eq]
    by_cases hxmin : x = blockMin P x
    · have hux : ncToWord P x = some ⟨(blockSet P x).card - 1, by
          have := blockSet_card_pos P x; have := blockSet_card_le P x; omega⟩ := by
        rw [ncToWord_eq_some_iff]
        have := blockSet_card_pos P x
        exact ⟨hxmin, by change (blockSet P x).card = (blockSet P x).card - 1 + 1; omega⟩
      have hrem_x_r : remCount P x r = (blockSet P x).card := by
        unfold remCount
        congr 1
        ext y
        simp only [Finset.mem_filter, mem_blockSet, and_iff_left_iff_imp]
        intro hxy
        have hle : x ≤ y := hxmin.symm ▸ blockMin_le_of_rel P hxy
        exact hle
      have hrem_x_succ : remCount P x (r + 1) = (blockSet P x).card - 1 := by
        rw [(hrem_dec x (P.iseqv.1 x)).1, hrem_x_r]
      rw [hux]
      simp only [stackStep]
      by_cases hsz : (blockSet P x).card - 1 = 0
      · rw [if_pos hsz]
        refine ⟨hpair, ?_, ?_⟩
        · intro l
          rw [hmem l]
          by_cases hlx : l = x
          · rw [hlx]
            have h0 : remCount P x (r + 1) = 0 := by rw [hrem_x_succ, hsz]
            simp [h0, x]
          · have hlv : l.val ≠ r := fun hv => hlx (Fin.ext hv)
            constructor
            · rintro ⟨hlm, hlt, hpos⟩
              have hbm : blockMin P l ≠ blockMin P x := by
                rw [← hlm, ← hxmin]; exact hlx
              rw [hrem_ne l hbm]
              exact ⟨hlm, by omega, hpos⟩
            · rintro ⟨hlm, hlt, hpos⟩
              have hbm : blockMin P l ≠ blockMin P x := by
                rw [← hlm, ← hxmin]; exact hlx
              rw [hrem_ne l hbm] at hpos
              exact ⟨hlm, by omega, hpos⟩
        · intro p hp
          have hpm := (hmem p.1).mp (List.mem_map.mpr ⟨p, hp, rfl⟩)
          have hbm : blockMin P p.1 ≠ blockMin P x := by
            rw [← hpm.1, ← hxmin]
            intro h; rw [h] at hpm; simp [x] at hpm
          rw [hrem_ne p.1 hbm]
          exact hcnt p hp
      · rw [if_neg hsz]
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun l hl => ?_, hpair⟩
          exact ((hmem l).mp hl).2.1
        · intro l
          simp only [List.map_cons, List.mem_cons]
          by_cases hlx : l = x
          · rw [hlx]
            have hpos : 0 < remCount P x (r + 1) := by rw [hrem_x_succ]; omega
            exact ⟨fun _ => ⟨hxmin, by simp [x], hpos⟩, fun _ => Or.inl rfl⟩
          · have hlv : l.val ≠ r := fun hv => hlx (Fin.ext hv)
            simp only [hlx, false_or, hmem l]
            constructor
            · rintro ⟨hlm, hlt, hpos⟩
              have hbm : blockMin P l ≠ blockMin P x := by
                rw [← hlm, ← hxmin]; exact hlx
              rw [hrem_ne l hbm]
              exact ⟨hlm, by omega, hpos⟩
            · rintro ⟨hlm, hlt, hpos⟩
              have hbm : blockMin P l ≠ blockMin P x := by
                rw [← hlm, ← hxmin]; exact hlx
              rw [hrem_ne l hbm] at hpos
              exact ⟨hlm, by omega, hpos⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | htl
          · exact hrem_x_succ.symm
          · have hpm := (hmem p.1).mp (List.mem_map.mpr ⟨p, htl, rfl⟩)
            have hbm : blockMin P p.1 ≠ blockMin P x := by
              rw [← hpm.1, ← hxmin]
              intro h; rw [h] at hpm; simp [x] at hpm
            rw [hrem_ne p.1 hbm]
            exact hcnt p htl
    · have hux : ncToWord P x = none := (ncToWord_eq_none_iff P x).mpr hxmin
      rw [hux]
      set l₀ : Fin n := blockMin P x
      have hl₀_min : l₀ = blockMin P l₀ := (blockMin_idem P x).symm
      have hl₀_lt : l₀ < x := lt_of_le_of_ne (blockMin_le P x) (Ne.symm hxmin)
      have hl₀_rel : P.r l₀ x := P.iseqv.2 (rel_blockMin P x)
      have hl₀_dec := hrem_dec l₀ hl₀_rel
      have hl₀_mem : l₀ ∈ (stackBefore (ncToWord P) r).map Prod.fst :=
        (hmem l₀).mpr ⟨hl₀_min, hl₀_lt, hl₀_dec.2⟩
      cases hst : stackBefore (ncToWord P) r with
      | nil => rw [hst] at hl₀_mem; simp at hl₀_mem
      | cons p tl =>
        rcases p with ⟨h, c⟩
        rw [hst] at hpair hmem hcnt hl₀_mem
        simp only [List.map_cons, List.pairwise_cons] at hpair
        have hh_eq : h = l₀ := by
          have hle : l₀ ≤ h := by
            rcases List.mem_cons.mp hl₀_mem with rfl | htail
            · exact le_refl l₀
            · exact le_of_lt (hpair.1 l₀ htail)
          apply le_antisymm _ hle
          by_contra hnot
          push Not at hnot
          have hh_info := (hmem h).mp List.mem_cons_self
          have ⟨hh_min, hh_lt, hh_pos⟩ := hh_info
          have hh_ne : blockMin P h ≠ blockMin P x := by
            rw [← hh_min]; exact ne_of_gt hnot
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hh_pos
          have ⟨hhy, hry⟩ := Finset.mem_filter.mp hy
          have hrel_hy : P.r h y := (mem_blockSet P h y).mp hhy
          have hxy_le : x ≤ y := hry
          have hxy_ne : x ≠ y := by
            intro heq
            subst heq
            exact hh_ne (blockMin_eq_of_rel P hrel_hy)
          have hxy : x < y := lt_of_le_of_ne hxy_le hxy_ne
          have hcross : P.r l₀ h := hnc l₀ h x y hnot hh_lt hxy hl₀_rel hrel_hy
          exact hh_ne ((blockMin_eq_of_rel P hcross).symm.trans hl₀_min.symm)
        subst hh_eq
        have hc_eq : c = remCount P l₀ r := hcnt (l₀, c) List.mem_cons_self
        have hnot_tl : l₀ ∉ tl.map Prod.fst := fun hm => lt_irrefl l₀ (hpair.1 l₀ hm)
        simp only [stackStep]
        by_cases hc1 : c ≤ 1
        · rw [if_pos hc1]
          refine ⟨hpair.2, ?_, ?_⟩
          · intro l
            by_cases hlh : l = l₀
            · rw [hlh]
              have h0 : remCount P l₀ (r + 1) = 0 := by omega
              simp [hnot_tl, h0]
            · by_cases hlx : l = x
              · rw [hlx]
                have hnotx : x ∉ tl.map Prod.fst := by
                  intro hm
                  have hlt := ((hmem x).mp (List.mem_cons_of_mem _ hm)).2.1
                  simp [x] at hlt
                exact ⟨fun hm => absurd hm hnotx, fun h1 => absurd h1.1 hxmin⟩
              · have hlv : l.val ≠ r := fun hv => hlx (Fin.ext hv)
                have hm_iff : l ∈ tl.map Prod.fst ↔ l ∈ List.map Prod.fst ((l₀, c) :: tl) := by
                  simp [hlh]
                rw [hm_iff, hmem l]
                constructor
                · rintro ⟨hlm, hlt, hpos⟩
                  have hbm : blockMin P l ≠ blockMin P x := by rw [← hlm]; exact hlh
                  rw [hrem_ne l hbm]
                  exact ⟨hlm, by omega, hpos⟩
                · rintro ⟨hlm, hlt, hpos⟩
                  have hbm : blockMin P l ≠ blockMin P x := by rw [← hlm]; exact hlh
                  rw [hrem_ne l hbm] at hpos
                  exact ⟨hlm, by omega, hpos⟩
          · intro q hq
            have hql : q.1 < l₀ := hpair.1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
            have hqm := (hmem q.1).mp (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
            have hbm : blockMin P q.1 ≠ blockMin P x := by
              rw [← hqm.1]; exact ne_of_lt hql
            rw [hrem_ne q.1 hbm]
            exact hcnt q (List.mem_cons_of_mem _ hq)
        · rw [if_neg hc1]
          refine ⟨by simpa using List.pairwise_cons.mpr hpair, ?_, ?_⟩
          · intro l
            simp only [List.map_cons, List.mem_cons]
            by_cases hlh : l = l₀
            · rw [hlh]
              have hpos1 : 0 < remCount P l₀ (r + 1) := by omega
              have hlt1 : l₀.val < r + 1 := Nat.lt_succ_of_lt hl₀_lt
              exact ⟨fun _ => ⟨hl₀_min, hlt1, hpos1⟩, fun _ => Or.inl rfl⟩
            · by_cases hlx : l = x
              · rw [hlx]
                have hnotx : x ∉ tl.map Prod.fst := by
                  intro hm
                  have hlt := ((hmem x).mp (List.mem_cons_of_mem _ hm)).2.1
                  simp [x] at hlt
                exact ⟨fun hm => by rcases hm with h1 | h2; exact absurd h1 hxmin; exact absurd h2 hnotx,
                  fun h1 => absurd h1.1 hxmin⟩
              · have hlv : l.val ≠ r := fun hv => hlx (Fin.ext hv)
                have hm_iff : (l = l₀ ∨ l ∈ tl.map Prod.fst) ↔
                    l ∈ List.map Prod.fst ((l₀, c) :: tl) := by
                  simp
                rw [hm_iff, hmem l]
                constructor
                · rintro ⟨hlm, hlt, hpos⟩
                  have hbm : blockMin P l ≠ blockMin P x := by rw [← hlm]; exact hlh
                  rw [hrem_ne l hbm]
                  exact ⟨hlm, by omega, hpos⟩
                · rintro ⟨hlm, hlt, hpos⟩
                  have hbm : blockMin P l ≠ blockMin P x := by rw [← hlm]; exact hlh
                  rw [hrem_ne l hbm] at hpos
                  exact ⟨hlm, by omega, hpos⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | htl
            · simp only
              omega
            · have hql : q.1 < l₀ := hpair.1 q.1 (List.mem_map.mpr ⟨q, htl, rfl⟩)
              have hqm := (hmem q.1).mp (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, htl, rfl⟩))
              have hbm : blockMin P q.1 ≠ blockMin P x := by
                rw [← hqm.1]; exact ne_of_lt hql
              rw [hrem_ne q.1 hbm]
              exact hcnt q (List.mem_cons_of_mem _ htl)

lemma leaderOf_ncToWord {n : ℕ} (P : Setoid (Fin n)) (hnc : IsNoncrossing P) (x : Fin n) :
    leaderOf (ncToWord P) x = blockMin P x := by
  by_cases hxmin : x = blockMin P x
  · have hux : ncToWord P x = some ⟨(blockSet P x).card - 1, by
        have := blockSet_card_pos P x; have := blockSet_card_le P x; omega⟩ := by
      rw [ncToWord_eq_some_iff]
      have := blockSet_card_pos P x
      exact ⟨hxmin, by change (blockSet P x).card = (blockSet P x).card - 1 + 1; omega⟩
    rw [leaderOf_eq_self_of_some _ hux]
    exact hxmin
  · have hux : ncToWord P x = none := (ncToWord_eq_none_iff P x).mpr hxmin
    obtain ⟨hpair, hmem, _⟩ := stackBefore_ncToWord_invariants P hnc x.val (le_of_lt x.isLt)
    set l₀ := blockMin P x
    have hl₀_min : l₀ = blockMin P l₀ := (blockMin_idem P x).symm
    have hl₀_lt : l₀ < x := lt_of_le_of_ne (blockMin_le P x) (Ne.symm hxmin)
    have hl₀_rel : P.r l₀ x := P.iseqv.2 (rel_blockMin P x)
    have hl₀_pos : 0 < remCount P l₀ x.val :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨(mem_blockSet P l₀ x).mpr hl₀_rel, le_refl _⟩⟩
    have hl₀_mem : l₀ ∈ (stackBefore (ncToWord P) x.val).map Prod.fst :=
      (hmem l₀).mpr ⟨hl₀_min, hl₀_lt, hl₀_pos⟩
    unfold leaderOf
    rw [hux]
    cases hst : stackBefore (ncToWord P) x.val with
    | nil => rw [hst] at hl₀_mem; simp at hl₀_mem
    | cons p tl =>
      rcases p with ⟨h, c⟩
      rw [hst] at hpair hmem hl₀_mem
      simp only [List.map_cons, List.pairwise_cons] at hpair
      have hh_eq : h = l₀ := by
        have hle : l₀ ≤ h := by
          rcases List.mem_cons.mp hl₀_mem with rfl | htail
          · exact le_refl l₀
          · exact le_of_lt (hpair.1 l₀ htail)
        apply le_antisymm _ hle
        by_contra hnot
        push Not at hnot
        have ⟨hh_min, hh_lt, hh_pos⟩ := (hmem h).mp List.mem_cons_self
        have hh_ne : blockMin P h ≠ blockMin P x := by
          rw [← hh_min]; exact ne_of_gt hnot
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hh_pos
        have ⟨hhy, hry⟩ := Finset.mem_filter.mp hy
        have hrel_hy : P.r h y := (mem_blockSet P h y).mp hhy
        have hxy : x < y := lt_of_le_of_ne hry (fun heq => by
          subst heq; exact hh_ne (blockMin_eq_of_rel P hrel_hy))
        have hcross : P.r l₀ h := hnc l₀ h x y hnot hh_lt hxy hl₀_rel hrel_hy
        exact hh_ne ((blockMin_eq_of_rel P hcross).symm.trans hl₀_min.symm)
      subst hh_eq
      simp only [stackStep]
      split_ifs <;> rfl

lemma wordToNC_ncToWord {n : ℕ} (P : Setoid (Fin n)) (hnc : IsNoncrossing P) :
    wordToNC (ncToWord P) = P := by
  ext x y
  change leaderOf (ncToWord P) x = leaderOf (ncToWord P) y ↔ P.r x y
  rw [leaderOf_ncToWord P hnc x, leaderOf_ncToWord P hnc y]
  exact (rel_iff_blockMin_eq P x y).symm

lemma sum_letterVal_eq_zero_of_counts {n : ℕ} {m : Fin n → ℕ}
    (hm : (∑ i : Fin n, (i.val + 1) * m i) = n)
    {u : Fin n → Option (Fin n)}
    (hcnt : ∀ i : Fin n, (Finset.univ.filter fun k => u k = some i).card = m i) :
    (∑ k : Fin n, letterVal (u k)) = 0 := by
  have hfib : (∑ k : Fin n, letterVal (u k)) =
      ∑ a : Option (Fin n), ∑ k ∈ Finset.univ.filter (fun k => u k = a), letterVal (u k) := by
    rw [Finset.sum_fiberwise_of_maps_to (g := u) (fun _ _ => Finset.mem_univ _)]
  rw [hfib, Fintype.sum_option]
  have hnone_cnt : (Finset.univ.filter fun k : Fin n => u k = none).card = n - ∑ i : Fin n, m i := by
    have htot : ∑ a : Option (Fin n), (Finset.univ.filter fun k : Fin n => u k = a).card = n := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (f := u) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simpa using h1.symm
    rw [Fintype.sum_option] at htot
    simp_rw [hcnt] at htot
    omega
  have hnone_sum : (∑ k ∈ Finset.univ.filter (fun k : Fin n => u k = none), letterVal (u k)) =
      - ((n - ∑ i : Fin n, m i : ℕ) : ℤ) := by
    have h1 : ∀ k ∈ Finset.univ.filter (fun k : Fin n => u k = none), letterVal (u k) = -1 := by
      intro k hk; rw [(Finset.mem_filter.mp hk).2]; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hnone_cnt, nsmul_eq_mul]
    ring
  have hsome_sum : ∀ i : Fin n,
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => u k = some i), letterVal (u k)) =
        (m i : ℤ) * (i.val : ℤ) := by
    intro i
    have h1 : ∀ k ∈ Finset.univ.filter (fun k : Fin n => u k = some i),
        letterVal (u k) = (i.val : ℤ) := by
      intro k hk; rw [(Finset.mem_filter.mp hk).2]; rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hcnt i, nsmul_eq_mul]
  rw [hnone_sum]
  simp_rw [hsome_sum]
  have hle : (∑ i : Fin n, m i) ≤ n := (sum_le_weighted m).trans_eq hm
  rw [Nat.cast_sub hle, Nat.cast_sum]
  have hwm : (∑ i : Fin n, (m i : ℤ) * ((i.val : ℤ) + 1)) = (n : ℤ) := by
    have h1 : ((∑ i : Fin n, (i.val + 1) * m i : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hm
    rw [← h1, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  have hsplit : (∑ i : Fin n, (m i : ℤ) * (i.val : ℤ)) + (∑ i : Fin n, (m i : ℤ)) =
      ∑ i : Fin n, (m i : ℤ) * ((i.val : ℤ) + 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

theorem kreweras_count (n : ℕ) (m : Fin n → ℕ)
    (hm : (∑ i : Fin n, (i.val + 1) * m i) = n) :
    Nat.card {P : Setoid (Fin n) //
      IsNoncrossing P ∧ ∀ i : Fin n, blocksOfSize P (i.val + 1) = m i} =
      n.factorial / ((n + 1 - ∑ i : Fin n, m i).factorial * ∏ i : Fin n, (m i).factorial) := by
  let toL : {P : Setoid (Fin n) //
      IsNoncrossing P ∧ ∀ i : Fin n, blocksOfSize P (i.val + 1) = m i} → LukCount n m :=
    fun ⟨P, _, hblk⟩ =>
      ⟨ncToWord P,
       ⟨fun i => by rw [← blocksOfSize_eq_card_leaders P i, hblk i],
        fun r _ => prefixSum_ncToWord_nonneg P r⟩⟩
  let ofL : LukCount n m → {P : Setoid (Fin n) //
      IsNoncrossing P ∧ ∀ i : Fin n, blocksOfSize P (i.val + 1) = m i} :=
    fun ⟨u, hcnt, hpref⟩ =>
      ⟨wordToNC u,
       ⟨isNoncrossing_wordToNC u hpref,
        fun i => by
          rw [blocksOfSize_eq_card_leaders,
            ncToWord_wordToNC u hpref (sum_letterVal_eq_zero_of_counts hm hcnt), hcnt i]⟩⟩
  have heq : Nat.card {P : Setoid (Fin n) //
      IsNoncrossing P ∧ ∀ i : Fin n, blocksOfSize P (i.val + 1) = m i} =
      Nat.card (LukCount n m) := by
    apply Nat.card_congr
    refine ⟨toL, ofL, ?_, ?_⟩
    · rintro ⟨P, hnc, _⟩
      apply Subtype.ext
      exact wordToNC_ncToWord P hnc
    · rintro ⟨u, hcnt, hpref⟩
      apply Subtype.ext
      exact ncToWord_wordToNC u hpref (sum_letterVal_eq_zero_of_counts hm hcnt)
  rw [heq, Nat.card_eq_fintype_card, card_lukCount hm]

end MO338905

theorem OMA.solution : type_of% @OMA.S_mo_338905.main :=
  ⟨MO338905.biane_bijection, MO338905.kreweras_count⟩
