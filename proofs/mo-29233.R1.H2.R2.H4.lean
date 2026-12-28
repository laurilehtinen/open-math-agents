import OMAReductions.R_mo_29233_R1_H2_R2
import Mathlib
open scoped BigOperators Real
open Polynomial Finset Real
namespace MO29233H4
noncomputable def qPoch (s m : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range m, (1 - (Polynomial.X : Polynomial ℤ) ^ (s * (j + 1)))
@[simp] lemma qPoch_zero (s : ℕ) : qPoch s 0 = 1 := by
  simp [qPoch]
lemma qPoch_succ (s m : ℕ) :
    qPoch s (m + 1) = qPoch s m * (1 - Polynomial.X ^ (s * (m + 1))) := by
  simp [qPoch, Finset.prod_range_succ]
lemma qPoch_comp_X_pow (s m : ℕ) :
    (qPoch 1 m).comp (Polynomial.X ^ s) = qPoch s m := by
  simp only [qPoch, Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.one_comp,
    Polynomial.X_pow_comp, one_mul, ← pow_mul]
lemma qPoch_eval_zero (s m : ℕ) (hs : 0 < s) : (qPoch s m).eval 0 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qPoch_succ, Polynomial.eval_mul, ih, one_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (by positivity), sub_zero]
lemma qPoch_ne_zero (s m : ℕ) (hs : 0 < s) : qPoch s m ≠ 0 := by
  intro h
  have := qPoch_eval_zero s m hs
  rw [h, Polynomial.eval_zero] at this
  exact zero_ne_one this
noncomputable def qBinom : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom n (k + 1) + Polynomial.X ^ (n - k) * qBinom n k
@[simp] lemma qBinom_zero_right (n : ℕ) : qBinom n 0 = 1 := by
  cases n <;> simp [qBinom]
@[simp] lemma qBinom_zero_succ (k : ℕ) : qBinom 0 (k + 1) = 0 := by
  simp [qBinom]
lemma qBinom_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → qBinom n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have hlt : n < k := Nat.lt_of_succ_lt_succ h
    simp [qBinom, qBinom_eq_zero_of_lt hlt, qBinom_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]
@[simp] lemma qBinom_self (n : ℕ) : qBinom n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [qBinom, qBinom_eq_zero_of_lt (Nat.lt_succ_self n), ih]
lemma qBinom_coeff_nonneg : ∀ (n k d : ℕ), 0 ≤ (qBinom n k).coeff d
  | _, 0, d => by
    rw [qBinom_zero_right, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | 0, _ + 1, _ => by simp
  | n + 1, k + 1, d => by
    rw [qBinom, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
    have h1 := qBinom_coeff_nonneg n (k + 1) d
    split_ifs with h
    · exact add_nonneg h1 (qBinom_coeff_nonneg n k (d - (n - k)))
    · linarith
lemma qBinom_mul_qPoch : ∀ (n k : ℕ), k ≤ n →
    qBinom n k * qPoch 1 k * qPoch 1 (n - k) = qPoch 1 n
  | n, 0, _ => by simp
  | 0, k + 1, h => absurd h (Nat.not_succ_le_zero k)
  | n + 1, k + 1, h => by
    by_cases hk : k = n
    · subst hk; simp
    · have hle : k + 1 ≤ n := by omega
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub1, qBinom, add_mul, add_mul]
      have hA : qBinom n (k + 1) * qPoch 1 (k + 1) * qPoch 1 (n - k) =
          qPoch 1 n * (1 - Polynomial.X ^ (n - k)) := by
        calc qBinom n (k + 1) * qPoch 1 (k + 1) * qPoch 1 (n - k)
            = (qBinom n (k + 1) * qPoch 1 (k + 1) * qPoch 1 (n - (k + 1))) *
              (1 - Polynomial.X ^ (n - k)) := by
                rw [hsub2, qPoch_succ 1 (n - (k + 1)), one_mul, ← hsub2]; ring
          _ = qPoch 1 n * (1 - Polynomial.X ^ (n - k)) := by
                rw [qBinom_mul_qPoch n (k + 1) hle]
      have hB : Polynomial.X ^ (n - k) * qBinom n k * qPoch 1 (k + 1) * qPoch 1 (n - k) =
          qPoch 1 n * (Polynomial.X ^ (n - k) * (1 - Polynomial.X ^ (k + 1))) := by
        calc Polynomial.X ^ (n - k) * qBinom n k * qPoch 1 (k + 1) * qPoch 1 (n - k)
            = (qBinom n k * qPoch 1 k * qPoch 1 (n - k)) *
              (Polynomial.X ^ (n - k) * (1 - Polynomial.X ^ (k + 1))) := by
                rw [qPoch_succ 1 k]; simp only [one_mul]; ring
          _ = qPoch 1 n * (Polynomial.X ^ (n - k) * (1 - Polynomial.X ^ (k + 1))) := by
                rw [qBinom_mul_qPoch n k (by omega)]
      rw [hA, hB, ← mul_add, qPoch_succ 1 n]
      congr 1
      have : n - k + (k + 1) = n + 1 := by omega
      simp only [one_mul]
      calc (1 - (Polynomial.X : Polynomial ℤ) ^ (n - k)) +
            Polynomial.X ^ (n - k) * (1 - Polynomial.X ^ (k + 1))
          = 1 - Polynomial.X ^ (n - k) * Polynomial.X ^ (k + 1) := by ring
        _ = 1 - Polynomial.X ^ (n + 1) := by rw [← pow_add, this]
lemma qBinom_rec_alt (a b : ℕ) :
    qBinom (a + b + 1) (b + 1) =
      qBinom (a + b) (b + 1) + Polynomial.X ^ a * qBinom (a + b) b := by
  have : a + b - b = a := by omega
  simp [qBinom, this]
lemma qBinom_rec_left (a b : ℕ) :
    qBinom (a + b + 1) (b + 1) =
      qBinom (a + b) b + Polynomial.X ^ (b + 1) * qBinom (a + b) (b + 1) := by
  by_cases ha : a = 0
  · subst ha; simp [qBinom_eq_zero_of_lt (Nat.lt_succ_self b)]
  · have hpos : 0 < a := Nat.pos_of_ne_zero ha
    have heq : qBinom (a + b + 1) (b + 1) * (qPoch 1 (b + 1) * qPoch 1 a) =
        (qBinom (a + b) b + Polynomial.X ^ (b + 1) * qBinom (a + b) (b + 1)) *
        (qPoch 1 (b + 1) * qPoch 1 a) := by
      have hL := qBinom_mul_qPoch (a + b + 1) (b + 1) (by omega)
      rw [show a + b + 1 - (b + 1) = a from by omega] at hL
      have hR1 := qBinom_mul_qPoch (a + b) b (by omega)
      rw [show a + b - b = a from by omega] at hR1
      have hR2 := qBinom_mul_qPoch (a + b) (b + 1) (by omega)
      rw [show a + b - (b + 1) = a - 1 from by omega] at hR2
      calc qBinom (a + b + 1) (b + 1) * (qPoch 1 (b + 1) * qPoch 1 a)
          = qBinom (a + b + 1) (b + 1) * qPoch 1 (b + 1) * qPoch 1 a := by ring
        _ = qPoch 1 (a + b + 1) := hL
        _ = qPoch 1 (a + b) * (1 - Polynomial.X ^ (a + b + 1)) := by
              rw [qPoch_succ 1 (a + b), one_mul]
        _ = qPoch 1 (a + b) * ((1 - Polynomial.X ^ (b + 1)) +
              Polynomial.X ^ (b + 1) * (1 - Polynomial.X ^ a)) := by
              congr 1; rw [show a + b + 1 = (b + 1) + a from by omega, pow_add]; ring
        _ = (qBinom (a + b) b * qPoch 1 b * qPoch 1 a) * (1 - Polynomial.X ^ (b + 1)) +
              (qBinom (a + b) (b + 1) * qPoch 1 (b + 1) * qPoch 1 (a - 1)) *
                (Polynomial.X ^ (b + 1) * (1 - Polynomial.X ^ a)) := by
              rw [hR1, hR2]; ring
        _ = (qBinom (a + b) b + Polynomial.X ^ (b + 1) * qBinom (a + b) (b + 1)) *
              (qPoch 1 (b + 1) * qPoch 1 a) := by
              have hpa : qPoch 1 a = qPoch 1 (a - 1) * (1 - Polynomial.X ^ a) := by
                have := Nat.sub_add_cancel hpos
                conv_lhs => rw [← this, qPoch_succ 1 (a - 1), one_mul, this]
              rw [qPoch_succ 1 b, one_mul, hpa]; ring
    exact mul_right_cancel₀ (mul_ne_zero (qPoch_ne_zero 1 (b + 1) one_pos)
      (qPoch_ne_zero 1 a one_pos)) heq
lemma qBinom_natDegree_le (a b : ℕ) :
    (qBinom (a + b) b).natDegree ≤ a * b := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    induction a with
    | zero => simp
    | succ a iha =>
      rw [show a + 1 + (b + 1) = (a + 1) + b + 1 from by omega, qBinom_rec_alt]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · calc (qBinom (a + 1 + b) (b + 1)).natDegree
            = (qBinom (a + (b + 1)) (b + 1)).natDegree := by
                rw [show a + 1 + b = a + (b + 1) from by omega]
          _ ≤ a * (b + 1) := iha
          _ ≤ (a + 1) * (b + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      · calc (Polynomial.X ^ (a + 1) * qBinom (a + 1 + b) b).natDegree
            ≤ (Polynomial.X ^ (a + 1) : Polynomial ℤ).natDegree +
              (qBinom (a + 1 + b) b).natDegree := Polynomial.natDegree_mul_le
          _ ≤ (a + 1) + (a + 1) * b := by
              rw [Polynomial.natDegree_X_pow]
              exact Nat.add_le_add_left (ih (a + 1)) _
          _ = (a + 1) * (b + 1) := by ring
lemma qBinom_coeff_palindromic : ∀ (a b d : ℕ), d ≤ a * b →
    (qBinom (a + b) b).coeff (a * b - d) = (qBinom (a + b) b).coeff d
  | a, 0, d, hd => by
    have : d = 0 := by omega
    subst this; simp
  | 0, b + 1, d, hd => by
    have : d = 0 := by omega
    subst this; simp
  | a + 1, b + 1, d, hd => by
    have heqL : a + 1 + (b + 1) = (a + 1) + b + 1 := by omega
    have hL : qBinom (a + 1 + (b + 1)) (b + 1) =
        qBinom (a + (b + 1)) (b + 1) +
        Polynomial.X ^ (a + 1) * qBinom ((a + 1) + b) b := by
      rw [heqL, qBinom_rec_alt, show a + 1 + b = a + (b + 1) from by omega]
    have hR : qBinom (a + 1 + (b + 1)) (b + 1) =
        qBinom ((a + 1) + b) b +
        Polynomial.X ^ (b + 1) * qBinom (a + (b + 1)) (b + 1) := by
      rw [heqL, qBinom_rec_left, show a + 1 + b = a + (b + 1) from by omega]
    have hterm1 : (qBinom (a + (b + 1)) (b + 1)).coeff ((a + 1) * (b + 1) - d) =
        (Polynomial.X ^ (b + 1) * qBinom (a + (b + 1)) (b + 1)).coeff d := by
      rw [Polynomial.coeff_X_pow_mul']
      by_cases hdb : b + 1 ≤ d
      · rw [if_pos hdb]
        have hsub : (a + 1) * (b + 1) - d = a * (b + 1) - (d - (b + 1)) := by
          have : (a + 1) * (b + 1) = a * (b + 1) + (b + 1) := by ring
          omega
        by_cases hle : d - (b + 1) ≤ a * (b + 1)
        · rw [hsub, qBinom_coeff_palindromic a (b + 1) (d - (b + 1)) hle]
        · have : a * (b + 1) < d - (b + 1) := by omega
          have : (a + 1) * (b + 1) < d := by
            have : (a + 1) * (b + 1) = a * (b + 1) + (b + 1) := by ring
            omega
          omega
      · rw [if_neg hdb]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine lt_of_le_of_lt (qBinom_natDegree_le a (b + 1)) ?_
        have : (a + 1) * (b + 1) = a * (b + 1) + (b + 1) := by ring
        omega
    have hterm2 : (Polynomial.X ^ (a + 1) * qBinom ((a + 1) + b) b).coeff ((a + 1) * (b + 1) - d) =
        (qBinom ((a + 1) + b) b).coeff d := by
      rw [Polynomial.coeff_X_pow_mul']
      by_cases hda : a + 1 ≤ (a + 1) * (b + 1) - d
      · rw [if_pos hda]
        have hle : d ≤ (a + 1) * b := by
          have : (a + 1) * (b + 1) = (a + 1) * b + (a + 1) := by ring
          omega
        have hsub : (a + 1) * (b + 1) - d - (a + 1) = (a + 1) * b - d := by
          have : (a + 1) * (b + 1) = (a + 1) * b + (a + 1) := by ring
          omega
        rw [hsub, qBinom_coeff_palindromic (a + 1) b d hle]
      · rw [if_neg hda]
        symm
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine lt_of_le_of_lt (qBinom_natDegree_le (a + 1) b) ?_
        have : (a + 1) * (b + 1) = (a + 1) * b + (a + 1) := by ring
        omega
    calc (qBinom (a + 1 + (b + 1)) (b + 1)).coeff ((a + 1) * (b + 1) - d)
        = (qBinom (a + (b + 1)) (b + 1)).coeff ((a + 1) * (b + 1) - d) +
          (Polynomial.X ^ (a + 1) * qBinom ((a + 1) + b) b).coeff ((a + 1) * (b + 1) - d) := by
            rw [hL, Polynomial.coeff_add]
      _ = (Polynomial.X ^ (b + 1) * qBinom (a + (b + 1)) (b + 1)).coeff d +
          (qBinom ((a + 1) + b) b).coeff d := by rw [hterm1, hterm2]
      _ = (qBinom (a + 1 + (b + 1)) (b + 1)).coeff d := by
            rw [hR, Polynomial.coeff_add, add_comm]
termination_by a b _ _ => a + b
def BoxVec (a b d : ℕ) : Type :=
  { m : Fin (a + 1) → ℕ // (∑ j : Fin (a + 1), m j) = b ∧ (∑ j : Fin (a + 1), j.val * m j) = d }
lemma boxVec_finite (a b d : ℕ) : Finite (BoxVec a b d) := by
  let f : BoxVec a b d → (Fin (a + 1) → Fin (b + 1)) := fun m j =>
    ⟨m.1 j, Nat.lt_succ_of_le <| by
      have := Finset.single_le_sum (f := m.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [m.2.1] at this; omega⟩
  refine Finite.of_injective f ?_
  intro x y h
  apply Subtype.ext; ext j
  exact congr_arg Fin.val (congr_fun h j)
noncomputable instance boxVecFintype (a b d : ℕ) : Fintype (BoxVec a b d) :=
  @Fintype.ofFinite _ (boxVec_finite a b d)
lemma qBinom_coeff_eq_card_boxVec : ∀ (a b d : ℕ),
    (qBinom (a + b) b).coeff d = (Fintype.card (BoxVec a b d) : ℤ)
  | 0, b, d => by
    rw [zero_add, qBinom_self, Polynomial.coeff_one]
    haveI : Fintype (BoxVec 0 b d) := boxVecFintype 0 b d
    by_cases hd : d = 0
    · subst hd
      rw [if_pos rfl]
      have hcard : Fintype.card (BoxVec 0 b 0) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨fun _ => b, by simp, by simp⟩, fun y => by
          apply Subtype.ext; funext j; fin_cases j
          have hy := y.2.1; rw [Fin.sum_univ_one] at hy; exact hy⟩
      have hsub := @Fintype.card_congr _ _ _ (boxVecFintype 0 b 0) (Equiv.refl _)
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl]; congr 1
      convert hcard.symm
    · rw [if_neg hd]
      have : IsEmpty (BoxVec 0 b d) := ⟨fun x => hd (by simpa using x.2.2.symm)⟩
      simp [Fintype.card_eq_zero]
  | a + 1, 0, d => by
    rw [add_zero, qBinom_zero_right, Polynomial.coeff_one]
    by_cases hd : d = 0
    · subst hd
      rw [if_pos rfl]
      have hcard : Fintype.card (BoxVec (a + 1) 0 0) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨fun _ => 0, by simp, by simp⟩, fun y => by
          apply Subtype.ext; funext j
          exact Finset.sum_eq_zero_iff.mp y.2.1 j (Finset.mem_univ j)⟩
      exact_mod_cast hcard.symm
    · rw [if_neg hd]
      have : IsEmpty (BoxVec (a + 1) 0 d) := ⟨fun x => hd (by
        have hz : ∀ j : Fin (a + 2), x.1 j = 0 := fun j =>
          Finset.sum_eq_zero_iff.mp x.2.1 j (Finset.mem_univ j)
        simpa [hz] using x.2.2.symm)⟩
      rw [Fintype.card_eq_zero]; rfl
  | a + 1, b + 1, d => by
    rw [show a + 1 + (b + 1) = (a + 1) + b + 1 from by omega, qBinom_rec_alt,
      Polynomial.coeff_add, Polynomial.coeff_X_pow_mul',
      show a + 1 + b = a + (b + 1) from by omega,
      qBinom_coeff_eq_card_boxVec a (b + 1) d]
    let lastIdx : Fin (a + 2) := Fin.last (a + 1)
    let eZero : BoxVec a (b + 1) d ≃ { x : BoxVec (a + 1) (b + 1) d // x.1 lastIdx = 0 } :=
      { toFun := fun y => ⟨⟨Fin.snoc y.1 0, by
            rw [Fin.sum_univ_castSucc]; simp [y.2.1], by
            rw [Fin.sum_univ_castSucc]; simp [y.2.2]⟩, by simp [lastIdx]⟩
        invFun := fun x => ⟨fun j => x.1.1 j.castSucc, by
            have := x.1.2.1; rw [Fin.sum_univ_castSucc] at this
            simpa [lastIdx, x.2] using this, by
            have := x.1.2.2; rw [Fin.sum_univ_castSucc] at this
            simpa [lastIdx, x.2] using this⟩
        left_inv := fun y => by apply Subtype.ext; funext j; simp
        right_inv := fun x => by
          apply Subtype.ext; apply Subtype.ext; funext j
          refine Fin.lastCases ?_ ?_ j
          · simp [lastIdx, x.2]
          · intro i; simp }
    by_cases hda : a + 1 ≤ d
    · rw [if_pos hda, show a + (b + 1) = (a + 1) + b from by omega,
        qBinom_coeff_eq_card_boxVec (a + 1) b (d - (a + 1))]
      let ePos : BoxVec (a + 1) b (d - (a + 1)) ≃
          { x : BoxVec (a + 1) (b + 1) d // x.1 lastIdx ≠ 0 } :=
        { toFun := fun y => ⟨⟨Function.update y.1 lastIdx (y.1 lastIdx + 1), by
              have hs := y.2.1; rw [Fin.sum_univ_castSucc] at hs ⊢
              simp only [lastIdx, Function.update_self]
              have : ∑ i : Fin (a + 1), Function.update y.1 (Fin.last (a + 1))
                    (y.1 (Fin.last (a + 1)) + 1) i.castSucc =
                  ∑ i : Fin (a + 1), y.1 i.castSucc := by
                refine Finset.sum_congr rfl fun i _ => ?_
                exact Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _
              rw [this]; omega, by
              have hs := y.2.2; rw [Fin.sum_univ_castSucc] at hs ⊢
              have : ∑ i : Fin (a + 1), i.castSucc.val *
                    Function.update y.1 (Fin.last (a + 1))
                    (y.1 (Fin.last (a + 1)) + 1) i.castSucc =
                  ∑ i : Fin (a + 1), i.castSucc.val * y.1 i.castSucc := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]
              rw [this]; simp only [lastIdx, Function.update_self, Fin.val_last] at hs ⊢
              rw [Nat.mul_add, mul_one]; omega⟩, by simp [lastIdx]⟩
          invFun := fun x => ⟨Function.update x.1.1 lastIdx (x.1.1 lastIdx - 1), by
              have hs := x.1.2.1; rw [Fin.sum_univ_castSucc] at hs ⊢
              simp only [lastIdx, Function.update_self]
              have : ∑ i : Fin (a + 1), Function.update x.1.1 (Fin.last (a + 1))
                    (x.1.1 (Fin.last (a + 1)) - 1) i.castSucc =
                  ∑ i : Fin (a + 1), x.1.1 i.castSucc := by
                refine Finset.sum_congr rfl fun i _ => ?_
                exact Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _
              rw [this]; have hx := x.2; dsimp [lastIdx] at hx; omega, by
              have hs := x.1.2.2; rw [Fin.sum_univ_castSucc] at hs ⊢
              have : ∑ i : Fin (a + 1), i.castSucc.val *
                    Function.update x.1.1 (Fin.last (a + 1))
                    (x.1.1 (Fin.last (a + 1)) - 1) i.castSucc =
                  ∑ i : Fin (a + 1), i.castSucc.val * x.1.1 i.castSucc := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]
              rw [this]; simp only [lastIdx, Function.update_self, Fin.val_last] at hs ⊢
              have hx := x.2; dsimp [lastIdx] at hx
              have hmul : (a + 1) * x.1.1 (Fin.last (a + 1)) =
                  (a + 1) * (x.1.1 (Fin.last (a + 1)) - 1) + (a + 1) := by
                have := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hx)
                conv_lhs => rw [← this, Nat.mul_add, mul_one]
              omega⟩
          left_inv := fun y => by
            apply Subtype.ext; funext j; by_cases hj : j = lastIdx
            · subst hj; simp
            · simp [hj]
          right_inv := fun x => by
            apply Subtype.ext; apply Subtype.ext; funext j; by_cases hj : j = lastIdx
            · subst hj; simp; have hx := x.2; dsimp [lastIdx] at hx ⊢
              exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hx)
            · simp [hj] }
      have hcard : Fintype.card (BoxVec (a + 1) (b + 1) d) =
          Fintype.card (BoxVec a (b + 1) d) +
          Fintype.card (BoxVec (a + 1) b (d - (a + 1))) := by
        rw [Fintype.card_congr eZero, Fintype.card_congr ePos, ← Fintype.card_sum]
        exact (Fintype.card_congr (Equiv.sumCompl (fun x : BoxVec (a + 1) (b + 1) d =>
          x.1 lastIdx = 0))).symm
      rw [hcard]; push_cast; rfl
    · rw [if_neg hda, add_zero]
      have hcard : Fintype.card (BoxVec (a + 1) (b + 1) d) =
          Fintype.card (BoxVec a (b + 1) d) := by
        rw [Fintype.card_congr eZero]
        refine Fintype.card_congr (Equiv.subtypeUnivEquiv fun x => ?_).symm
        by_contra hne
        have := Finset.single_le_sum (f := fun j : Fin (a + 2) => j.val * x.1 j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ lastIdx)
        rw [x.2.2] at this
        have h1 : 1 ≤ x.1 lastIdx := Nat.one_le_iff_ne_zero.mpr hne
        have : a + 1 ≤ lastIdx.val * x.1 lastIdx := by
          simpa [lastIdx] using Nat.mul_le_mul_left (a + 1) h1
        omega
      rw [hcard]
termination_by a b _ => a + b
private def shiftVec {a : ℕ} (m : Fin (a + 1) → ℕ) (i j : Fin (a + 1)) : Fin (a + 1) → ℕ :=
  Function.update (Function.update m i (m i - 1)) j (m j + 1)
private noncomputable def boxWeight {a : ℕ} (m : Fin (a + 1) → ℕ) : ℝ :=
  ∏ j : Fin (a + 1), ((m j).factorial : ℝ) / ((Nat.choose a j.val : ℝ) ^ (m j))
private lemma boxWeight_pos {a : ℕ} (m : Fin (a + 1) → ℕ) : 0 < boxWeight m := by
  refine Finset.prod_pos fun j _ => ?_
  have hc : 0 < Nat.choose a j.val := Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt)
  positivity
private lemma boxWeight_shift_ratio {a : ℕ} (m : Fin (a + 1) → ℕ)
    (j : Fin (a + 1)) (hj : j.val < a) (hm : 0 < m j) :
    let j' : Fin (a + 1) := ⟨j.val + 1, Nat.succ_lt_succ hj⟩
    (m j : ℝ) * ((a - j.val : ℕ) : ℝ) * boxWeight (shiftVec m j j') =
    ((m j' + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * boxWeight m := by
  intro j'
  have hne : j ≠ j' := fun h => by
    have := congr_arg Fin.val h; dsimp [j'] at this; omega
  have hterm : ∀ k : Fin (a + 1), k ≠ j → k ≠ j' →
      (((shiftVec m j j' k).factorial : ℝ) / ((Nat.choose a k.val : ℝ) ^ (shiftVec m j j' k))) =
      (((m k).factorial : ℝ) / ((Nat.choose a k.val : ℝ) ^ (m k))) := by
    intro k hkj hkj'
    simp [shiftVec, hkj, hkj']
  have hsplit : ∀ f : Fin (a + 1) → ℝ,
      ∏ k : Fin (a + 1), f k =
        f j * (f j' * ∏ k ∈ (Finset.univ.erase j).erase j', f k) := by
    intro f
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j'⟩)]
  dsimp only [boxWeight]
  rw [hsplit, hsplit]
  have hrest : ∏ k ∈ (Finset.univ.erase j).erase j',
        ((shiftVec m j j' k).factorial : ℝ) / ((Nat.choose a k.val : ℝ) ^ (shiftVec m j j' k)) =
      ∏ k ∈ (Finset.univ.erase j).erase j',
        ((m k).factorial : ℝ) / ((Nat.choose a k.val : ℝ) ^ (m k)) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' := Finset.mem_erase.mp hk
    have hk'' := Finset.mem_erase.mp hk'.2
    exact hterm k hk''.1 hk'.1
  rw [hrest]
  have hmj : shiftVec m j j' j = m j - 1 := by simp [shiftVec, hne]
  have hmj' : shiftVec m j j' j' = m j' + 1 := by simp [shiftVec]
  rw [hmj, hmj']
  have hfac1 : (m j : ℝ) * ((m j - 1).factorial : ℝ) = ((m j).factorial : ℝ) := by
    have h1 : m j = (m j - 1) + 1 := by omega
    have h2 : (m j).factorial = m j * (m j - 1).factorial := by
      conv_lhs => rw [h1, Nat.factorial_succ]
      rw [← h1]
    exact_mod_cast h2.symm
  have hfac2 : ((m j' + 1).factorial : ℝ) = ((m j' + 1 : ℕ) : ℝ) * ((m j').factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hch : ((j.val + 1 : ℕ) : ℝ) * (Nat.choose a j'.val : ℝ) =
      ((a - j.val : ℕ) : ℝ) * (Nat.choose a j.val : ℝ) := by
    have := Nat.choose_succ_right_eq a j.val
    dsimp [j']
    exact_mod_cast (by linarith : (j.val + 1) * Nat.choose a (j.val + 1) =
      (a - j.val) * Nat.choose a j.val)
  have hc1 : (Nat.choose a j.val : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt)).ne'
  have hc2 : (Nat.choose a j'.val : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j'.isLt)).ne'
  have hpow1 : (Nat.choose a j.val : ℝ) ^ (m j) =
      (Nat.choose a j.val : ℝ) * (Nat.choose a j.val : ℝ) ^ (m j - 1) := by
    have : m j = (m j - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hpow2 : (Nat.choose a j'.val : ℝ) ^ (m j' + 1) =
      (Nat.choose a j'.val : ℝ) * (Nat.choose a j'.val : ℝ) ^ (m j') := pow_succ' _ _
  rw [hfac2, hpow1, hpow2]
  have hkey : (m j : ℝ) * ((m j - 1).factorial : ℝ) * ((a - j.val : ℕ) : ℝ) *
        (Nat.choose a j.val : ℝ) =
      ((m j).factorial : ℝ) * ((j.val + 1 : ℕ) : ℝ) * (Nat.choose a j'.val : ℝ) := by
    calc (m j : ℝ) * ((m j - 1).factorial : ℝ) * ((a - j.val : ℕ) : ℝ) *
          (Nat.choose a j.val : ℝ)
        = ((m j).factorial : ℝ) * (((a - j.val : ℕ) : ℝ) * (Nat.choose a j.val : ℝ)) := by
            rw [hfac1]; ring
      _ = ((m j).factorial : ℝ) * (((j.val + 1 : ℕ) : ℝ) * (Nat.choose a j'.val : ℝ)) := by
            rw [← hch]
      _ = ((m j).factorial : ℝ) * ((j.val + 1 : ℕ) : ℝ) * (Nat.choose a j'.val : ℝ) := by ring
  set rest := ∏ k ∈ (Finset.univ.erase j).erase j',
      ((m k).factorial : ℝ) / ((Nat.choose a k.val : ℝ) ^ (m k))
  have h1 : (m j : ℝ) * ((a - j.val : ℕ) : ℝ) * ((m j - 1).factorial : ℝ) *
        rest * (Nat.choose a j.val : ℝ) =
      (Nat.choose a j'.val : ℝ) * rest * ((j.val + 1 : ℕ) : ℝ) * ((m j).factorial : ℝ) := by
    linear_combination rest * hkey
  field_simp [hc1, hc2]
  exact h1
private lemma shiftVec_up_mem {a b d : ℕ} (m : BoxVec a b d)
    (j : Fin (a + 1)) (hj : j.val < a) (hm : 0 < m.1 j) :
    let j' : Fin (a + 1) := ⟨j.val + 1, Nat.succ_lt_succ hj⟩
    (∑ k : Fin (a + 1), shiftVec m.1 j j' k) = b ∧
    (∑ k : Fin (a + 1), k.val * shiftVec m.1 j j' k) = d + 1 := by
  intro j'
  have hne : j ≠ j' := fun h => by have := congr_arg Fin.val h; dsimp [j'] at this; omega
  have hsplit : ∀ f : Fin (a + 1) → ℕ,
      ∑ k : Fin (a + 1), f k = f j + (f j' + ∑ k ∈ (Finset.univ.erase j).erase j', f k) := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j'⟩)]
  constructor
  · have := m.2.1; rw [hsplit] at this ⊢
    have hrest : ∑ k ∈ (Finset.univ.erase j).erase j', shiftVec m.1 j j' k =
        ∑ k ∈ (Finset.univ.erase j).erase j', m.1 k :=
      Finset.sum_congr rfl fun k hk => by
        have hk' := Finset.mem_erase.mp hk; have hk'' := Finset.mem_erase.mp hk'.2
        simp [shiftVec, hk'.1, hk''.1]
    rw [hrest]; simp only [shiftVec, Function.update_self, Function.update_of_ne hne]; omega
  · have := m.2.2; rw [hsplit] at this ⊢
    have hrest : ∑ k ∈ (Finset.univ.erase j).erase j', k.val * shiftVec m.1 j j' k =
        ∑ k ∈ (Finset.univ.erase j).erase j', k.val * m.1 k :=
      Finset.sum_congr rfl fun k hk => by
        have hk' := Finset.mem_erase.mp hk; have hk'' := Finset.mem_erase.mp hk'.2
        simp [shiftVec, hk'.1, hk''.1]
    rw [hrest]; simp only [shiftVec, Function.update_self, Function.update_of_ne hne]
    change j.val * (m.1 j - 1) + ((j.val + 1) * (m.1 j' + 1) +
      ∑ k ∈ (Finset.univ.erase j).erase j', k.val * m.1 k) = d + 1
    change j.val * m.1 j + ((j.val + 1) * m.1 j' +
      ∑ k ∈ (Finset.univ.erase j).erase j', k.val * m.1 k) = d at this
    have h1 := Nat.sub_add_cancel hm
    have hm1 : j.val * m.1 j = j.val * (m.1 j - 1) + j.val := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
    have hm2 : (j.val + 1) * (m.1 j' + 1) = (j.val + 1) * m.1 j' + j.val + 1 := by ring
    rw [hm1] at this; rw [hm2]; omega
private lemma shiftVec_down_mem {a b d : ℕ} (m : BoxVec a b (d + 1))
    (j : Fin (a + 1)) (hj : j.val < a)
    (hm : 0 < m.1 ⟨j.val + 1, Nat.succ_lt_succ hj⟩) :
    let j' : Fin (a + 1) := ⟨j.val + 1, Nat.succ_lt_succ hj⟩
    (∑ k : Fin (a + 1), shiftVec m.1 j' j k) = b ∧
    (∑ k : Fin (a + 1), k.val * shiftVec m.1 j' j k) = d := by
  intro j'
  have hne : j' ≠ j := fun h => by have := congr_arg Fin.val h; dsimp [j'] at this; omega
  have hsplit : ∀ f : Fin (a + 1) → ℕ,
      ∑ k : Fin (a + 1), f k = f j' + (f j + ∑ k ∈ (Finset.univ.erase j').erase j, f k) := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j')]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩)]
  constructor
  · have := m.2.1; rw [hsplit] at this ⊢
    have hrest : ∑ k ∈ (Finset.univ.erase j').erase j, shiftVec m.1 j' j k =
        ∑ k ∈ (Finset.univ.erase j').erase j, m.1 k :=
      Finset.sum_congr rfl fun k hk => by
        have hk' := Finset.mem_erase.mp hk; have hk'' := Finset.mem_erase.mp hk'.2
        simp [shiftVec, hk'.1, hk''.1]
    rw [hrest]; simp only [shiftVec, Function.update_self, Function.update_of_ne hne]
    have hm' : 0 < m.1 j' := hm; omega
  · have := m.2.2; rw [hsplit] at this ⊢
    have hrest : ∑ k ∈ (Finset.univ.erase j').erase j, k.val * shiftVec m.1 j' j k =
        ∑ k ∈ (Finset.univ.erase j').erase j, k.val * m.1 k :=
      Finset.sum_congr rfl fun k hk => by
        have hk' := Finset.mem_erase.mp hk; have hk'' := Finset.mem_erase.mp hk'.2
        simp [shiftVec, hk'.1, hk''.1]
    rw [hrest]; simp only [shiftVec, Function.update_self, Function.update_of_ne hne]
    change (j.val + 1) * (m.1 j' - 1) + (j.val * (m.1 j + 1) +
      ∑ k ∈ (Finset.univ.erase j').erase j, k.val * m.1 k) = d
    change (j.val + 1) * m.1 j' + (j.val * m.1 j +
      ∑ k ∈ (Finset.univ.erase j').erase j, k.val * m.1 k) = d + 1 at this
    have h1 := Nat.sub_add_cancel hm
    have hm1 : (j.val + 1) * m.1 j' = (j.val + 1) * (m.1 j' - 1) + (j.val + 1) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
    have hm2 : j.val * (m.1 j + 1) = j.val * m.1 j + j.val := by ring
    rw [hm1] at this; rw [hm2]; omega
private lemma shiftVec_up_down {a : ℕ} (m : Fin (a + 1) → ℕ)
    (j : Fin a) (hm : 0 < m j.castSucc) :
    shiftVec (shiftVec m j.castSucc j.succ) j.succ j.castSucc = m := by
  have hne : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
  funext k
  by_cases h1 : k = j.castSucc
  · subst h1; simp [shiftVec, hne]; exact Nat.sub_add_cancel hm
  · by_cases h2 : k = j.succ
    · subst h2; simp [shiftVec, hne.symm]
    · simp [shiftVec, h1, h2]
private lemma shiftVec_down_up {a : ℕ} (m : Fin (a + 1) → ℕ)
    (j : Fin a) (hm : 0 < m j.succ) :
    shiftVec (shiftVec m j.succ j.castSucc) j.castSucc j.succ = m := by
  have hne : j.succ ≠ j.castSucc := Fin.castSucc_lt_succ.ne'
  funext k
  by_cases h1 : k = j.succ
  · subst h1; simp [shiftVec, hne]; exact Nat.sub_add_cancel hm
  · by_cases h2 : k = j.castSucc
    · subst h2; simp [shiftVec, hne.symm]
    · simp [shiftVec, h1, h2]
private lemma shiftVec_comm_pair {a : ℕ} (m : Fin (a + 1) → ℕ)
    (i j : Fin a) (hne : i ≠ j)
    (hmi : 0 < m i.castSucc) (hmj' : 0 < m j.succ) :
    shiftVec (shiftVec m i.castSucc i.succ) j.succ j.castSucc =
    shiftVec (shiftVec m j.succ j.castSucc) i.castSucc i.succ := by
  have hi'j' : i.succ ≠ j.succ := fun h => hne (Fin.succ_inj.mp h)
  have hij : i.castSucc ≠ j.castSucc := fun h => hne (Fin.castSucc_inj.mp h)
  have hii' : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  have hjj' : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
  funext k
  dsimp only [shiftVec]
  by_cases h1 : k = j.castSucc
  · subst h1
    by_cases h2 : j.castSucc = i.succ
    · simp only [Function.update_self, Function.update_of_ne hjj',
        Function.update_of_ne hii'.symm, h2]
    · simp only [Function.update_self, Function.update_of_ne h2,
        Function.update_of_ne hij.symm]
  · by_cases h2 : k = i.succ
    · subst h2
      simp only [Function.update_self, Function.update_of_ne h1,
        Function.update_of_ne hi'j']
    · by_cases h3 : k = j.succ
      · subst h3
        by_cases h4 : j.succ = i.castSucc
        · rw [h4]
          have h_ic_ne_is : i.castSucc ≠ i.succ := hii'
          have h_ic_ne_jc : i.castSucc ≠ j.castSucc := by rw [← h4]; exact hjj'.symm
          have hL : Function.update (Function.update (Function.update (Function.update m i.castSucc (m i.castSucc - 1)) i.succ (m i.succ + 1)) i.castSucc (Function.update (Function.update m i.castSucc (m i.castSucc - 1)) i.succ (m i.succ + 1) i.castSucc - 1)) j.castSucc (Function.update (Function.update m i.castSucc (m i.castSucc - 1)) i.succ (m i.succ + 1) j.castSucc + 1) i.castSucc = m i.castSucc - 1 - 1 := by
            rw [Function.update_of_ne h_ic_ne_jc, Function.update_self, Function.update_of_ne h_ic_ne_is, Function.update_self]
          have hR : Function.update (Function.update (Function.update (Function.update m i.castSucc (m i.castSucc - 1)) j.castSucc (m j.castSucc + 1)) i.castSucc (Function.update (Function.update m i.castSucc (m i.castSucc - 1)) j.castSucc (m j.castSucc + 1) i.castSucc - 1)) i.succ (Function.update (Function.update m i.castSucc (m i.castSucc - 1)) j.castSucc (m j.castSucc + 1) i.succ + 1) i.castSucc = m i.castSucc - 1 - 1 := by
            rw [Function.update_of_ne h_ic_ne_is, Function.update_self, Function.update_of_ne h_ic_ne_jc, Function.update_self]
          exact hL.trans hR.symm
        · simp only [Function.update_self, Function.update_of_ne h1,
            Function.update_of_ne h2, Function.update_of_ne h4]
      · by_cases h4 : k = i.castSucc
        · subst h4
          have h_ic_ne_js : i.castSucc ≠ j.succ := fun h => h3 h
          simp only [Function.update_of_ne h1, Function.update_of_ne h2,
            Function.update_of_ne h3, Function.update_self]
        · simp only [Function.update_of_ne h1, Function.update_of_ne h2,
            Function.update_of_ne h3, Function.update_of_ne h4]
theorem qBinom_unimodal (a b d : ℕ) (hd : 2 * d < a * b) :
    (qBinom (a + b) b).coeff d ≤ (qBinom (a + b) b).coeff (d + 1) := by
  rw [qBinom_coeff_eq_card_boxVec, qBinom_coeff_eq_card_boxVec]
  norm_cast
  let V (k : ℕ) := BoxVec a b k → ℝ
  let ip (k : ℕ) (u v : V k) : ℝ := ∑ m : BoxVec a b k, boxWeight m.1 * u m * v m
  let X (k : ℕ) : V k →ₗ[ℝ] V (k + 1) :=
    { toFun := fun u m' =>
        ∑ j : Fin a,
          let j0 : Fin (a + 1) := j.castSucc
          let j1 : Fin (a + 1) := j.succ
          if h : 0 < m'.1 j1 then
            ((m'.1 j0 + 1 : ℕ) : ℝ) * ((a - j.val : ℕ) : ℝ) *
              u ⟨shiftVec m'.1 j1 j0, shiftVec_down_mem m' j0 j.isLt h⟩
          else 0
      map_add' := fun u v => by
        funext m'
        change ∑ j : Fin a, (if h : 0 < m'.1 j.succ then
          ((m'.1 j.castSucc + 1 : ℕ) : ℝ) * ((a - j.val : ℕ) : ℝ) *
            (u ⟨shiftVec m'.1 j.succ j.castSucc, shiftVec_down_mem m' j.castSucc j.isLt h⟩ +
             v ⟨shiftVec m'.1 j.succ j.castSucc, shiftVec_down_mem m' j.castSucc j.isLt h⟩) else 0) =
          (∑ j : Fin a, if h : 0 < m'.1 j.succ then
            ((m'.1 j.castSucc + 1 : ℕ) : ℝ) * ((a - j.val : ℕ) : ℝ) *
              u ⟨shiftVec m'.1 j.succ j.castSucc, shiftVec_down_mem m' j.castSucc j.isLt h⟩ else 0) +
          (∑ j : Fin a, if h : 0 < m'.1 j.succ then
            ((m'.1 j.castSucc + 1 : ℕ) : ℝ) * ((a - j.val : ℕ) : ℝ) *
              v ⟨shiftVec m'.1 j.succ j.castSucc, shiftVec_down_mem m' j.castSucc j.isLt h⟩ else 0)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : 0 < m'.1 j.succ <;> simp [h]; ring
      map_smul' := fun c u => by
        funext m'
        change ∑ j : Fin a, (if h : 0 < m'.1 j.succ then
          ((m'.1 j.castSucc + 1 : ℕ) : ℝ) * ((a - j.val : ℕ) : ℝ) *
            (c * u ⟨shiftVec m'.1 j.succ j.castSucc, shiftVec_down_mem m' j.castSucc j.isLt h⟩) else 0) =
          c * ∑ j : Fin a, if h : 0 < m'.1 j.succ then
            ((m'.1 j.castSucc + 1 : ℕ) : ℝ) * ((a - j.val : ℕ) : ℝ) *
              u ⟨shiftVec m'.1 j.succ j.castSucc, shiftVec_down_mem m' j.castSucc j.isLt h⟩ else 0
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : 0 < m'.1 j.succ <;> simp [h]; ring }
  let Y (k : ℕ) : V (k + 1) →ₗ[ℝ] V k :=
    { toFun := fun v m =>
        ∑ j : Fin a,
          let j0 : Fin (a + 1) := j.castSucc
          let j1 : Fin (a + 1) := j.succ
          if h : 0 < m.1 j0 then
            ((m.1 j1 + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) *
              v ⟨shiftVec m.1 j0 j1, shiftVec_up_mem m j0 j.isLt h⟩
          else 0
      map_add' := fun u v => by
        funext m
        change ∑ j : Fin a, (if h : 0 < m.1 j.castSucc then
          ((m.1 j.succ + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) *
            (u ⟨shiftVec m.1 j.castSucc j.succ, shiftVec_up_mem m j.castSucc j.isLt h⟩ +
             v ⟨shiftVec m.1 j.castSucc j.succ, shiftVec_up_mem m j.castSucc j.isLt h⟩) else 0) =
          (∑ j : Fin a, if h : 0 < m.1 j.castSucc then
            ((m.1 j.succ + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) *
              u ⟨shiftVec m.1 j.castSucc j.succ, shiftVec_up_mem m j.castSucc j.isLt h⟩ else 0) +
          (∑ j : Fin a, if h : 0 < m.1 j.castSucc then
            ((m.1 j.succ + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) *
              v ⟨shiftVec m.1 j.castSucc j.succ, shiftVec_up_mem m j.castSucc j.isLt h⟩ else 0)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : 0 < m.1 j.castSucc <;> simp [h]; ring
      map_smul' := fun c u => by
        funext m
        change ∑ j : Fin a, (if h : 0 < m.1 j.castSucc then
          ((m.1 j.succ + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) *
            (c * u ⟨shiftVec m.1 j.castSucc j.succ, shiftVec_up_mem m j.castSucc j.isLt h⟩) else 0) =
          c * ∑ j : Fin a, if h : 0 < m.1 j.castSucc then
            ((m.1 j.succ + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) *
              u ⟨shiftVec m.1 j.castSucc j.succ, shiftVec_up_mem m j.castSucc j.isLt h⟩ else 0
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : 0 < m.1 j.castSucc <;> simp [h]; ring }
  have hadj : ∀ k (u : V k) (v : V (k + 1)), ip (k + 1) (X k u) v = ip k u (Y k v) := by
    intro k u v
    dsimp only [ip, X, Y, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    let j0 : Fin (a + 1) := j.castSucc
    let j1 : Fin (a + 1) := j.succ
    have hne : j0 ≠ j1 := Fin.castSucc_lt_succ.ne
    have hL : ∑ m' : BoxVec a b (k + 1),
          boxWeight m'.1 *
            (if h : 0 < m'.1 j1 then
              ((m'.1 j0 + 1 : ℕ) : ℝ) * ((a - j.val : ℕ) : ℝ) *
                u ⟨shiftVec m'.1 j1 j0, shiftVec_down_mem m' j0 j.isLt h⟩
            else 0) * v m' =
        ∑ m' : { x : BoxVec a b (k + 1) // 0 < x.1 j1 },
          boxWeight m'.1.1 *
            (((m'.1.1 j0 + 1 : ℕ) : ℝ) * ((a - j.val : ℕ) : ℝ) *
              u ⟨shiftVec m'.1.1 j1 j0, shiftVec_down_mem m'.1 j0 j.isLt m'.2⟩) * v m'.1 := by
      have hsub := Finset.sum_subtype_eq_sum_filter
        (s := Finset.univ) (p := fun x : BoxVec a b (k + 1) => 0 < x.1 j1)
        (f := fun m' : BoxVec a b (k + 1) =>
          boxWeight m'.1 *
            (if h : 0 < m'.1 j1 then
              ((m'.1 j0 + 1 : ℕ) : ℝ) * ((a - j.val : ℕ) : ℝ) *
                u ⟨shiftVec m'.1 j1 j0, shiftVec_down_mem m' j0 j.isLt h⟩
            else 0) * v m')
      rw [Finset.sum_filter] at hsub
      trans ∑ m' : BoxVec a b (k + 1),
          (if 0 < m'.1 j1 then
            boxWeight m'.1 *
              (if h : 0 < m'.1 j1 then
                ((m'.1 j0 + 1 : ℕ) : ℝ) * ((a - j.val : ℕ) : ℝ) *
                  u ⟨shiftVec m'.1 j1 j0, shiftVec_down_mem m' j0 j.isLt h⟩
              else 0) * v m'
          else 0)
      · refine Finset.sum_congr rfl fun m' _ => ?_
        by_cases h : 0 < m'.1 j1 <;> simp [h]
      · rw [← hsub]
        refine Finset.sum_congr (by ext x; simp) fun m' _ => by simp [m'.2]
    have hR : ∑ m : BoxVec a b k,
          boxWeight m.1 * u m *
            (if h : 0 < m.1 j0 then
              ((m.1 j1 + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) *
                v ⟨shiftVec m.1 j0 j1, shiftVec_up_mem m j0 j.isLt h⟩
            else 0) =
        ∑ m : { x : BoxVec a b k // 0 < x.1 j0 },
          boxWeight m.1.1 * u m.1 *
            (((m.1.1 j1 + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) *
              v ⟨shiftVec m.1.1 j0 j1, shiftVec_up_mem m.1 j0 j.isLt m.2⟩) := by
      have hsub := Finset.sum_subtype_eq_sum_filter
        (s := Finset.univ) (p := fun x : BoxVec a b k => 0 < x.1 j0)
        (f := fun m : BoxVec a b k =>
          boxWeight m.1 * u m *
            (if h : 0 < m.1 j0 then
              ((m.1 j1 + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) *
                v ⟨shiftVec m.1 j0 j1, shiftVec_up_mem m j0 j.isLt h⟩
            else 0))
      rw [Finset.sum_filter] at hsub
      trans ∑ m : BoxVec a b k,
          (if 0 < m.1 j0 then
            boxWeight m.1 * u m *
              (if h : 0 < m.1 j0 then
                ((m.1 j1 + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) *
                  v ⟨shiftVec m.1 j0 j1, shiftVec_up_mem m j0 j.isLt h⟩
              else 0)
          else 0)
      · refine Finset.sum_congr rfl fun m _ => ?_
        by_cases h : 0 < m.1 j0 <;> simp [h]
      · rw [← hsub]
        refine Finset.sum_congr (by ext x; simp) fun m _ => by simp [m.2]
    rw [hL, hR]
    let e : { x : BoxVec a b (k + 1) // 0 < x.1 j1 } ≃
        { x : BoxVec a b k // 0 < x.1 j0 } :=
      { toFun := fun m' => ⟨⟨shiftVec m'.1.1 j1 j0, shiftVec_down_mem m'.1 j0 j.isLt m'.2⟩, by
          simp [shiftVec]⟩
        invFun := fun m => ⟨⟨shiftVec m.1.1 j0 j1, shiftVec_up_mem m.1 j0 j.isLt m.2⟩, by
          simp [shiftVec]⟩
        left_inv := fun m' => Subtype.ext (Subtype.ext (shiftVec_down_up m'.1.1 j m'.2))
        right_inv := fun m => Subtype.ext (Subtype.ext (shiftVec_up_down m.1.1 j m.2)) }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun m' _ => ?_
    set m : BoxVec a b k := (e m').1
    have hmeq : m.1 = shiftVec m'.1.1 j1 j0 := rfl
    have hpos : 0 < m.1 j0 := (e m').2
    have hup : shiftVec m.1 j0 j1 = m'.1.1 := shiftVec_down_up m'.1.1 j m'.2
    have hm_j0 : m.1 j0 = m'.1.1 j0 + 1 := by simp [hmeq, shiftVec]
    have hm_j1 : m.1 j1 + 1 = m'.1.1 j1 := by simp [hmeq, shiftVec, hne.symm]; omega
    have hw := boxWeight_shift_ratio m.1 j0 j.isLt hpos
    change (m.1 j0 : ℝ) * ((a - j.val : ℕ) : ℝ) * boxWeight (shiftVec m.1 j0 j1) =
      ((m.1 j1 + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) * boxWeight m.1 at hw
    rw [hup, hm_j0] at hw
    have hm'sub : (⟨shiftVec m.1 j0 j1, shiftVec_up_mem m j0 j.isLt hpos⟩ : BoxVec a b (k + 1)) =
        m'.1 := Subtype.ext hup
    change boxWeight m'.1.1 * (((m'.1.1 j0 + 1 : ℕ) : ℝ) * ((a - j.val : ℕ) : ℝ) * u m) * v m'.1 =
      boxWeight m.1 * u m * (((m.1 j1 + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) *
        v ⟨shiftVec m.1 j0 j1, shiftVec_up_mem m j0 j.isLt hpos⟩)
    rw [hm'sub]
    linear_combination u m * v m'.1 * hw
  let XY (k : ℕ) (u : V k) : V k :=
    match k with
    | 0 => 0
    | k' + 1 => X k' (Y k' u)
  let ext (k : ℕ) (u : V k) (f : Fin (a + 1) → ℕ) : ℝ :=
    if h : (∑ j : Fin (a + 1), f j) = b ∧ (∑ j : Fin (a + 1), j.val * f j) = k then u ⟨f, h⟩ else 0
  have hext_X : ∀ k (u : V k) (m' : BoxVec a b (k + 1)),
      X k u m' = ∑ j : Fin a,
        ((m'.1 j.castSucc + 1 : ℕ) : ℝ) * ((a - j.val : ℕ) : ℝ) *
          (if 0 < m'.1 j.succ then ext k u (shiftVec m'.1 j.succ j.castSucc) else 0) := by
    intro k u m'
    dsimp only [X, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : 0 < m'.1 j.succ
    · rw [dif_pos h, if_pos h]
      have hmem := shiftVec_down_mem m' j.castSucc j.isLt h
      rw [show ext k u (shiftVec m'.1 j.succ j.castSucc) =
          u ⟨shiftVec m'.1 j.succ j.castSucc, hmem⟩ from dif_pos hmem]
    · rw [dif_neg h, if_neg h, mul_zero]
  have hext_Y : ∀ k (v : V (k + 1)) (m : BoxVec a b k),
      Y k v m = ∑ i : Fin a,
        ((m.1 i.succ + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) *
          (if 0 < m.1 i.castSucc then ext (k + 1) v (shiftVec m.1 i.castSucc i.succ) else 0) := by
    intro k v m
    dsimp only [Y, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 < m.1 i.castSucc
    · rw [dif_pos h, if_pos h]
      have hmem := shiftVec_up_mem m i.castSucc i.isLt h
      rw [show ext (k + 1) v (shiftVec m.1 i.castSucc i.succ) =
          v ⟨shiftVec m.1 i.castSucc i.succ, hmem⟩ from dif_pos hmem]
    · rw [dif_neg h, if_neg h, mul_zero]
  have hcomm : ∀ k (u : V k) (m : BoxVec a b k),
      Y k (X k u) m - XY k u m = ((a * b : ℝ) - 2 * (k : ℝ)) * u m := by
    intro k u m
    let c (i : Fin a) (f : Fin (a + 1) → ℕ) : ℝ :=
      ((f i.succ + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ)
    let d_coeff (j : Fin a) (f : Fin (a + 1) → ℕ) : ℝ :=
      ((f j.castSucc + 1 : ℕ) : ℝ) * ((a - j.val : ℕ) : ℝ)
    have hYX_eq : Y k (X k u) m =
        ∑ i : Fin a, ∑ j : Fin a,
          c i m.1 * (if 0 < m.1 i.castSucc then
            d_coeff j (shiftVec m.1 i.castSucc i.succ) *
            (if 0 < shiftVec m.1 i.castSucc i.succ j.succ then
              ext k u (shiftVec (shiftVec m.1 i.castSucc i.succ) j.succ j.castSucc)
            else 0)
          else 0) := by
      rw [hext_Y]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 < m.1 i.castSucc
      · have hmem := shiftVec_up_mem m i.castSucc i.isLt hi
        rw [if_pos hi, show ext (k + 1) (X k u) (shiftVec m.1 i.castSucc i.succ) =
          X k u ⟨shiftVec m.1 i.castSucc i.succ, hmem⟩ from dif_pos hmem,
          hext_X k u ⟨shiftVec m.1 i.castSucc i.succ, hmem⟩, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [c, d_coeff]
        by_cases hj : 0 < shiftVec m.1 i.castSucc i.succ j.succ <;> simp [hj, hi]
      · simp [hi]
    have hXY_eq : XY k u m =
        ∑ j : Fin a, ∑ i : Fin a,
          d_coeff j m.1 * (if 0 < m.1 j.succ then
            c i (shiftVec m.1 j.succ j.castSucc) *
            (if 0 < shiftVec m.1 j.succ j.castSucc i.castSucc then
              ext k u (shiftVec (shiftVec m.1 j.succ j.castSucc) i.castSucc i.succ)
            else 0)
          else 0) := by
      cases k with
      | zero =>
        dsimp only [XY]
        symm
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
        by_cases hj : 0 < m.1 j.succ
        · have : j.succ.val * m.1 j.succ = 0 := by
            have := Finset.single_le_sum (f := fun r : Fin (a + 1) => r.val * m.1 r)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j.succ)
            rw [m.2.2] at this; omega
          have : j.succ.val = 0 := (mul_eq_zero.mp this).resolve_right hj.ne'
          exact absurd this (Nat.succ_ne_zero _)
        · simp [hj]
      | succ k' =>
        dsimp only [XY]
        rw [hext_X]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : 0 < m.1 j.succ
        · have hmem := shiftVec_down_mem m j.castSucc j.isLt hj
          rw [if_pos hj, show ext k' (Y k' u) (shiftVec m.1 j.succ j.castSucc) =
            Y k' u ⟨shiftVec m.1 j.succ j.castSucc, hmem⟩ from dif_pos hmem,
            hext_Y k' u ⟨shiftVec m.1 j.succ j.castSucc, hmem⟩, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [c, d_coeff]
          by_cases hi : 0 < shiftVec m.1 j.succ j.castSucc i.castSucc <;> simp [hi, hj]
        · simp [hj]
    rw [hYX_eq, hXY_eq, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i => d_coeff j m.1 * _)]
    rw [← Finset.sum_sub_distrib]
    have hdiag_sum :
        ∑ i : Fin a, (∑ j : Fin a,
          c i m.1 * (if 0 < m.1 i.castSucc then
              d_coeff j (shiftVec m.1 i.castSucc i.succ) *
              (if 0 < shiftVec m.1 i.castSucc i.succ j.succ then
                ext k u (shiftVec (shiftVec m.1 i.castSucc i.succ) j.succ j.castSucc)
              else 0)
            else 0) -
         ∑ j : Fin a,
          d_coeff j m.1 * (if 0 < m.1 j.succ then
              c i (shiftVec m.1 j.succ j.castSucc) *
              (if 0 < shiftVec m.1 j.succ j.castSucc i.castSucc then
                ext k u (shiftVec (shiftVec m.1 j.succ j.castSucc) i.castSucc i.succ)
              else 0)
            else 0)) =
        ∑ i : Fin a, ((i.val + 1 : ℝ) * ((a : ℝ) - (i.val : ℝ)) *
          ((m.1 i.castSucc : ℝ) - (m.1 i.succ : ℝ)) * u m) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
        have hT1 : c i m.1 * (if 0 < m.1 i.castSucc then
              d_coeff i (shiftVec m.1 i.castSucc i.succ) *
              (if 0 < shiftVec m.1 i.castSucc i.succ i.succ then
                ext k u (shiftVec (shiftVec m.1 i.castSucc i.succ) i.succ i.castSucc)
              else 0)
            else 0) =
            ((m.1 i.succ + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) *
            ((m.1 i.castSucc : ℕ) : ℝ) * ((a - i.val : ℕ) : ℝ) * u m := by
          by_cases hi : 0 < m.1 i.castSucc
          · rw [if_pos hi]
            have h0 : shiftVec m.1 i.castSucc i.succ i.castSucc = m.1 i.castSucc - 1 := by
              simp [shiftVec, hne]
            have h1 : shiftVec m.1 i.castSucc i.succ i.succ = m.1 i.succ + 1 := by
              simp [shiftVec]
            dsimp only [c, d_coeff]
            rw [h0, h1, if_pos (Nat.succ_pos _), shiftVec_up_down m.1 i hi,
              show ext k u m.1 = u m from dif_pos m.2,
              show m.1 i.castSucc - 1 + 1 = m.1 i.castSucc by omega]
            ring
          · rw [if_neg hi, show m.1 i.castSucc = 0 by omega]; simp
        have hT2 : d_coeff i m.1 * (if 0 < m.1 i.succ then
              c i (shiftVec m.1 i.succ i.castSucc) *
              (if 0 < shiftVec m.1 i.succ i.castSucc i.castSucc then
                ext k u (shiftVec (shiftVec m.1 i.succ i.castSucc) i.castSucc i.succ)
              else 0)
            else 0) =
            ((m.1 i.castSucc + 1 : ℕ) : ℝ) * ((a - i.val : ℕ) : ℝ) *
            ((m.1 i.succ : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) * u m := by
          by_cases hi : 0 < m.1 i.succ
          · rw [if_pos hi]
            have h0 : shiftVec m.1 i.succ i.castSucc i.succ = m.1 i.succ - 1 := by
              simp [shiftVec, hne.symm]
            have h1 : shiftVec m.1 i.succ i.castSucc i.castSucc = m.1 i.castSucc + 1 := by
              simp [shiftVec]
            dsimp only [c, d_coeff]
            rw [h0, h1, if_pos (Nat.succ_pos _), shiftVec_down_up m.1 i hi,
              show ext k u m.1 = u m from dif_pos m.2,
              show m.1 i.succ - 1 + 1 = m.1 i.succ by omega]
            ring
          · rw [if_neg hi, show m.1 i.succ = 0 by omega]; simp
        rw [hT1, hT2]
        have hsub : ((a - i.val : ℕ) : ℝ) = (a : ℝ) - (i.val : ℝ) :=
          Nat.cast_sub (Nat.le_of_lt i.isLt)
        push_cast [hsub]; ring
      · intro j _ hji
        have hij : i ≠ j := hji.symm
        have hne_s : j.succ ≠ i.succ := fun h => hij (Fin.succ_inj.mp h).symm
        have hne_c : j.castSucc ≠ i.castSucc := fun h => hij (Fin.castSucc_inj.mp h).symm
        have h_c_ne_s : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
        have h_jc_ne_js : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
        have hs1 : shiftVec m.1 i.castSucc i.succ j.succ =
            if j.succ = i.castSucc then m.1 j.succ - 1 else m.1 j.succ := by
          by_cases h : j.succ = i.castSucc
          · rw [if_pos h]; dsimp only [shiftVec]
            rw [Function.update_of_ne hne_s, h, Function.update_self]
          · rw [if_neg h]; dsimp only [shiftVec]
            rw [Function.update_of_ne hne_s, Function.update_of_ne h]
        have hs2 : shiftVec m.1 j.succ j.castSucc i.castSucc =
            if i.castSucc = j.succ then m.1 i.castSucc - 1 else m.1 i.castSucc := by
          by_cases h : i.castSucc = j.succ
          · rw [if_pos h]; dsimp only [shiftVec]
            rw [Function.update_of_ne hne_c.symm, h, Function.update_self]
          · rw [if_neg h]; dsimp only [shiftVec]
            rw [Function.update_of_ne hne_c.symm, Function.update_of_ne h]
        have hc1 : shiftVec m.1 i.castSucc i.succ j.castSucc =
            if j.castSucc = i.succ then m.1 j.castSucc + 1 else m.1 j.castSucc := by
          by_cases h : j.castSucc = i.succ
          · rw [if_pos h]; dsimp only [shiftVec]; rw [h, Function.update_self]
          · rw [if_neg h]; dsimp only [shiftVec]
            rw [Function.update_of_ne h, Function.update_of_ne hne_c]
        have hc2 : shiftVec m.1 j.succ j.castSucc i.succ =
            if i.succ = j.castSucc then m.1 i.succ + 1 else m.1 i.succ := by
          by_cases h : i.succ = j.castSucc
          · rw [if_pos h]; dsimp only [shiftVec]; rw [h, Function.update_self]
          · rw [if_neg h]; dsimp only [shiftVec]
            rw [Function.update_of_ne h, Function.update_of_ne hne_s.symm]
        have hcm_if : ∀ (hi : 0 < m.1 i.castSucc) (hj : 0 < m.1 j.succ),
            shiftVec (shiftVec m.1 i.castSucc i.succ) j.succ j.castSucc =
            shiftVec (shiftVec m.1 j.succ j.castSucc) i.castSucc i.succ := fun hi hj =>
          shiftVec_comm_pair m.1 i j hij hi hj
        dsimp only [c, d_coeff]
        by_cases h1 : i.castSucc = j.succ
        · have h2 : j.castSucc ≠ i.succ := fun h => by
            have e1 := congr_arg Fin.val h1; have e2 := congr_arg Fin.val h
            simp at e1 e2; omega
          rw [hs1, hs2, hc1, hc2, if_pos h1.symm, if_pos h1, if_neg h2, if_neg (Ne.symm h2)]
          by_cases hpos : 2 ≤ m.1 j.succ
          · have hgt0 : 0 < m.1 j.succ := by omega
            have hgtm : 0 < m.1 j.succ - 1 := by omega
            have hgt0' : 0 < m.1 i.castSucc := by rwa [h1]
            have hgtm' : 0 < m.1 i.castSucc - 1 := by rwa [h1]
            rw [if_pos hgt0', if_pos hgtm, if_pos hgt0, if_pos hgtm', hcm_if hgt0' hgt0]
            rw [h1]; ring
          · have hng : ¬ 0 < m.1 j.succ - 1 := by omega
            have hng' : ¬ 0 < m.1 i.castSucc - 1 := by rw [h1]; omega
            rw [if_neg hng, if_neg hng']
            simp only [mul_zero, ite_self, sub_self]
        · by_cases h2 : j.castSucc = i.succ
          · rw [hs1, hs2, hc1, hc2, if_neg (Ne.symm h1), if_neg h1, if_pos h2, if_pos h2.symm]
            by_cases hi : 0 < m.1 i.castSucc
            · by_cases hj : 0 < m.1 j.succ
              · rw [if_pos hi, if_pos hj, if_pos hj, if_pos hi, hcm_if hi hj]
                rw [h2]; ring
              · simp [hi, hj]
            · simp [hi]
          · rw [hs1, hs2, hc1, hc2, if_neg (Ne.symm h1), if_neg h1, if_neg h2, if_neg (Ne.symm h2)]
            by_cases hi : 0 < m.1 i.castSucc
            · by_cases hj : 0 < m.1 j.succ
              · rw [if_pos hi, if_pos hj, if_pos hj, if_pos hi, hcm_if hi hj]; ring
              · simp [hi, hj]
            · simp [hi]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hdiag_sum, ← Finset.sum_mul]
    congr 1
    have htele :
        ∑ i : Fin a, ((i.val + 1 : ℝ) * ((a : ℝ) - (i.val : ℝ)) *
          ((m.1 i.castSucc : ℝ) - (m.1 i.succ : ℝ))) =
        ∑ r : Fin (a + 1), ((a : ℝ) - 2 * (r.val : ℝ)) * (m.1 r : ℝ) := by
      have hsplit : ∑ i : Fin a, ((i.val + 1 : ℝ) * ((a : ℝ) - (i.val : ℝ)) *
            ((m.1 i.castSucc : ℝ) - (m.1 i.succ : ℝ))) =
          (∑ r : Fin (a + 1), (r.val + 1 : ℝ) * ((a : ℝ) - (r.val : ℝ)) * (m.1 r : ℝ)) -
          (∑ r : Fin (a + 1), (r.val : ℝ) * ((a : ℝ) + 1 - (r.val : ℝ)) * (m.1 r : ℝ)) := by
        have h1 : ∑ r : Fin (a + 1), (r.val + 1 : ℝ) * ((a : ℝ) - (r.val : ℝ)) * (m.1 r : ℝ) =
            ∑ i : Fin a, (i.val + 1 : ℝ) * ((a : ℝ) - (i.val : ℝ)) * (m.1 i.castSucc : ℝ) := by
          rw [Fin.sum_univ_castSucc]; simp
        have h2 : ∑ r : Fin (a + 1), (r.val : ℝ) * ((a : ℝ) + 1 - (r.val : ℝ)) * (m.1 r : ℝ) =
            ∑ i : Fin a, (i.val + 1 : ℝ) * ((a : ℝ) - (i.val : ℝ)) * (m.1 i.succ : ℝ) := by
          rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add,
            Fin.val_succ, Nat.cast_add, Nat.cast_one]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsplit, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [htele]
    calc ∑ r : Fin (a + 1), ((a : ℝ) - 2 * (r.val : ℝ)) * (m.1 r : ℝ)
        = (a : ℝ) * (∑ r : Fin (a + 1), (m.1 r : ℝ)) -
          2 * (∑ r : Fin (a + 1), (r.val : ℝ) * (m.1 r : ℝ)) := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      _ = (a * b : ℝ) - 2 * (k : ℝ) := by
            have h1 : (∑ r : Fin (a + 1), (m.1 r : ℝ)) = (b : ℝ) := by exact_mod_cast m.2.1
            have h2 : (∑ r : Fin (a + 1), (r.val : ℝ) * (m.1 r : ℝ)) = (k : ℝ) := by
              exact_mod_cast m.2.2
            rw [h1, h2]
  have hinj : Function.Injective (X d) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hip0 : ip d (Y d (X d u)) u = 0 := by
      have h0 : ip (d + 1) (X d u) (X d u) = 0 := by
        dsimp only [ip]; rw [hu]
        exact Finset.sum_eq_zero fun m _ => by change boxWeight m.1 * 0 * 0 = 0; ring
      rw [hadj d u (X d u)] at h0
      rw [← h0]; dsimp only [ip]
      exact Finset.sum_congr rfl fun m _ => by ring
    have hXY_nonneg : 0 ≤ ip d (XY d u) u := by
      cases d with
      | zero =>
        dsimp only [XY, ip]
        exact (Finset.sum_eq_zero fun m _ => by change boxWeight m.1 * 0 * u m = 0; ring).ge
      | succ d' =>
        dsimp only [XY]
        rw [hadj d' (Y d' u) u]
        exact Finset.sum_nonneg fun m _ => by
          have := boxWeight_pos m.1; nlinarith [mul_self_nonneg (Y d' u m)]
    have hdiff : ip d (Y d (X d u)) u - ip d (XY d u) u =
        ((a * b : ℝ) - 2 * (d : ℝ)) * ip d u u := by
      dsimp only [ip]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hc := hcomm d u m
      linear_combination boxWeight m.1 * u m * hc
    have hcoeff_pos : 0 < (a * b : ℝ) - 2 * (d : ℝ) := by
      have : (2 * d : ℝ) < (a * b : ℝ) := by exact_mod_cast hd
      linarith
    have huu0 : ip d u u = 0 := by
      have hle : ((a * b : ℝ) - 2 * (d : ℝ)) * ip d u u ≤ 0 := by linarith
      have hge : 0 ≤ ip d u u := Finset.sum_nonneg fun m _ => by
        have := boxWeight_pos m.1; nlinarith [mul_self_nonneg (u m)]
      nlinarith
    funext m
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by
      have := boxWeight_pos x.1; nlinarith [mul_self_nonneg (u x)])).mp huu0 m (Finset.mem_univ m)
    have hw := boxWeight_pos m.1
    change boxWeight m.1 * u m * u m = 0 at hterm_zero
    have hsq : u m * u m = 0 := (mul_eq_zero.mp (by rwa [mul_assoc] at hterm_zero)).resolve_left hw.ne'
    exact mul_self_eq_zero.mp hsq
  have hrank := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [V, Module.finrank_fintype_fun_eq_card] using hrank
noncomputable def qFC (j : ℕ) : Polynomial ℤ :=
  ((Polynomial.X - 1) * qBinom (3 * j + 1) j) /ₘ (Polynomial.X ^ (3 * j + 1) - 1)
private lemma aeval_cyclotomic_eq_zero_int {d : ℕ} (hd : 0 < d) :
    Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / d)) (Polynomial.cyclotomic d ℤ) = 0 := by
  have hprim := Complex.isPrimitiveRoot_exp d hd.ne'
  have hroot := hprim.isRoot_cyclotomic hd
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  simpa [Polynomial.map_cyclotomic] using hroot
private lemma aeval_cyclotomic_eq_zero_rat {d : ℕ} (hd : 0 < d) :
    Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / d)) (Polynomial.cyclotomic d ℚ) = 0 := by
  have hprim := Complex.isPrimitiveRoot_exp d hd.ne'
  have hroot := hprim.isRoot_cyclotomic hd
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  simpa [Polynomial.map_cyclotomic] using hroot
private lemma cyclotomic_dvd_qBinom_coprime {m k d : ℕ} (hm : 0 < m) (hkm : k ≤ m)
    (hd : d ∣ m) (hdk : ¬ d ∣ k) :
    Polynomial.cyclotomic d ℤ ∣ qBinom m k := by
  have hprod := qBinom_mul_qPoch m k hkm
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have hirr : Irreducible (Polynomial.cyclotomic d ℤ) :=
    Polynomial.cyclotomic.irreducible hd_pos
  have hdvd_Xpow : ∀ r, 0 < r → (Polynomial.cyclotomic d ℤ ∣ (Polynomial.X ^ r - 1 : Polynomial ℤ) ↔ d ∣ r) := by
    intro r _
    constructor
    · intro h
      by_contra hnd
      have hprim := Complex.isPrimitiveRoot_exp d hd_pos.ne'
      have heval : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / d))
          (Polynomial.X ^ r - 1 : Polynomial ℤ) = 0 := by
        rcases h with ⟨q, hq⟩
        rw [hq, map_mul, aeval_cyclotomic_eq_zero_int hd_pos, zero_mul]
      simp only [map_sub, map_pow, map_one, Polynomial.aeval_X, sub_eq_zero] at heval
      exact hnd (hprim.dvd_of_pow_eq_one r heval)
    · intro h
      exact (Polynomial.cyclotomic.dvd_X_pow_sub_one d ℤ).trans (by
        rcases h with ⟨t, rfl⟩
        simpa [pow_mul] using sub_dvd_pow_sub_pow (Polynomial.X ^ d : Polynomial ℤ) 1 t)
  have hsqfree : ∀ r, 0 < r → ¬ (Polynomial.cyclotomic d ℤ) ^ 2 ∣ (Polynomial.X ^ r - 1 : Polynomial ℤ) := by
    intro r hr h
    have hq := map_dvd (Polynomial.mapRingHom (Int.castRingHom ℚ)) h
    have hq' : (Polynomial.cyclotomic d ℚ) ^ 2 ∣ (Polynomial.X ^ r - 1 : Polynomial ℚ) := by
      simpa [Polynomial.map_cyclotomic] using hq
    have hderiv : Polynomial.cyclotomic d ℚ ∣
        Polynomial.derivative (Polynomial.X ^ r - 1 : Polynomial ℚ) := by
      rcases hq' with ⟨p, hp⟩
      have hd1 := congr_arg Polynomial.derivative hp
      rw [Polynomial.derivative_mul, sq, Polynomial.derivative_mul] at hd1
      refine ⟨Polynomial.derivative (Polynomial.cyclotomic d ℚ) * p +
        Polynomial.derivative (Polynomial.cyclotomic d ℚ) * p +
        Polynomial.cyclotomic d ℚ * Polynomial.derivative p, ?_⟩
      rw [hd1]; ring
    rw [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
      Polynomial.derivative_X_pow] at hderiv
    have hev : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / d))
        ((r : ℚ) • Polynomial.X ^ (r - 1) : Polynomial ℚ) = 0 := by
      rcases hderiv with ⟨p, hp⟩
      rw [show Polynomial.C (r : ℚ) * Polynomial.X ^ (r - 1) = (r : ℚ) • Polynomial.X ^ (r - 1)
        by simp [Polynomial.smul_eq_C_mul]] at hp
      rw [hp, map_mul, aeval_cyclotomic_eq_zero_rat hd_pos, zero_mul]
    rw [map_smul, map_pow, Polynomial.aeval_X, Algebra.smul_def, mul_eq_zero] at hev
    rcases hev with h1 | h2
    · have h1' : (algebraMap ℚ ℂ) (r : ℚ) = 0 := h1
      have h1'' : (r : ℂ) = 0 := by simpa using h1'
      exact hr.ne' (Nat.cast_eq_zero.mp h1'')
    · by_cases h1r : r - 1 = 0
      · simp [h1r] at h2
      · exact (Complex.exp_ne_zero _) (pow_eq_zero_iff h1r |>.mp h2)
  have hexact : ∀ n, ∃ q, qPoch 1 n = (Polynomial.cyclotomic d ℤ) ^ (n / d) * q ∧
      ¬ Polynomial.cyclotomic d ℤ ∣ q := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, by simp, ?_⟩
      intro h
      exact hirr.not_isUnit (isUnit_of_dvd_one h)
    | succ n ih =>
      rcases ih with ⟨q, hq, hnq⟩
      rw [qPoch_succ, hq]
      by_cases hdn : d ∣ n + 1
      · have hdiv : (n + 1) / d = n / d + 1 := by
          rcases hdn with ⟨t, ht⟩
          have htpos : 0 < t := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at ht)
          have htm : 1 ≤ t := htpos
          have hn : n = d * (t - 1) + (d - 1) := by
            have hmul := Nat.mul_sub_left_distrib d t 1
            rw [mul_one] at hmul
            have hdle : d ≤ d * t := Nat.le_mul_of_pos_right d htpos
            omega
          rw [ht, Nat.mul_div_cancel_left _ hd_pos, hn,
            Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega : d - 1 < d), add_zero]
          omega
        rcases (hdvd_Xpow (n + 1) (Nat.succ_pos n)).mpr hdn with ⟨r, hr⟩
        refine ⟨q * (-r), ?_, ?_⟩
        · rw [hdiv, pow_succ]
          have : (1 - Polynomial.X ^ (1 * (n + 1)) : Polynomial ℤ) = -(Polynomial.X ^ (n + 1) - 1) := by
            simp only [one_mul]; ring
          rw [this, hr]; ring
        · intro hdvd
          have hprime := (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
          rcases hprime.dvd_or_dvd hdvd with h1 | h2
          · exact hnq h1
          · have h2' : Polynomial.cyclotomic d ℤ ∣ r := by
              have := dvd_neg.mp h2; simpa using this
            exact hsqfree (n + 1) (Nat.succ_pos n) (by
              rw [hr, sq]; exact mul_dvd_mul_left _ h2')
      · have hdiv : (n + 1) / d = n / d := by
          have hmod : (n + 1) % d ≠ 0 := by
            intro hm0; exact hdn (Nat.dvd_of_mod_eq_zero hm0)
          have h1 := Nat.div_add_mod (n + 1) d
          have h2 := Nat.div_add_mod n d
          have h3 := Nat.mod_lt n hd_pos
          have h4 := Nat.mod_lt (n + 1) hd_pos
          have h5 : (n + 1) / d * d = n / d * d := by
            have hmod_le : n % d + 1 < d := by
              by_contra hge
              push Not at hge
              have : n % d + 1 = d := by omega
              have : (n + 1) % d = 0 := by
                have hd_gt1 : 1 < d := by
                  by_contra h1; push Not at h1
                  have hd1 : d = 1 := by omega
                  subst hd1; exact hmod (Nat.mod_one _)
                rw [Nat.add_mod, Nat.mod_eq_of_lt hd_gt1, this, Nat.mod_self]
              exact hmod this
            have hstep : (n + 1) / d = n / d := by
              have hdiv_add : n + 1 = d * (n / d) + (n % d + 1) := by omega
              rw [hdiv_add, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hmod_le, add_zero]
            rw [hstep]
          exact Nat.eq_of_mul_eq_mul_right hd_pos h5
        refine ⟨q * (1 - Polynomial.X ^ (n + 1)), ?_, ?_⟩
        · rw [hdiv]; simp only [one_mul]; ring
        · intro hdvd
          have hprime := (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
          rcases hprime.dvd_or_dvd hdvd with h1 | h2
          · exact hnq h1
          · have h2' : Polynomial.cyclotomic d ℤ ∣ Polynomial.X ^ (n + 1) - 1 := by
              simpa [neg_sub] using dvd_neg.mpr h2
            exact hdn ((hdvd_Xpow (n + 1) (Nat.succ_pos n)).mp h2')
  rcases hexact m with ⟨qm, hqm, _⟩
  rcases hexact k with ⟨qk, hqk, hnqk⟩
  rcases hexact (m - k) with ⟨qmk, hqmk, hnqmk⟩
  have hdiv_sum : k / d + (m - k) / d + 1 = m / d := by
    rcases hd with ⟨t, ht⟩
    have hk_mod : 0 < k % d := Nat.pos_of_ne_zero (fun h => hdk (Nat.dvd_of_mod_eq_zero h))
    have hk_lt : k % d < d := Nat.mod_lt k hd_pos
    have h1 := Nat.div_add_mod k d
    have hkt : k / d < t := by
      have : d * (k / d) < d * t := by rw [← ht]; omega
      exact lt_of_mul_lt_mul_left this (Nat.zero_le d)
    have h2 : m - k = d * (t - k / d - 1) + (d - k % d) := by
      have hmul : d * (t - k / d - 1) = d * t - d * (k / d) - d := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_one]
      have hlt1 : d ≤ d * t - d * (k / d) := by
        have := Nat.mul_le_mul_left d (show k / d + 1 ≤ t by omega)
        rw [Nat.mul_add, mul_one] at this; omega
      omega
    have h3 : (m - k) / d = t - k / d - 1 := by
      rw [h2, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega : d - k % d < d), add_zero]
    rw [h3, ht, Nat.mul_div_cancel_left _ hd_pos]
    omega
  rw [hqm, hqk, hqmk, ← hdiv_sum] at hprod
  have hcne : (Polynomial.cyclotomic d ℤ) ^ (k / d + (m - k) / d) ≠ 0 :=
    pow_ne_zero _ (Polynomial.cyclotomic_ne_zero d ℤ)
  have hcancel : qBinom m k * (qk * qmk) = Polynomial.cyclotomic d ℤ * qm := by
    apply mul_left_cancel₀ hcne
    calc (Polynomial.cyclotomic d ℤ) ^ (k / d + (m - k) / d) * (qBinom m k * (qk * qmk))
        = qBinom m k * ((Polynomial.cyclotomic d ℤ) ^ (k / d) * qk) *
          ((Polynomial.cyclotomic d ℤ) ^ ((m - k) / d) * qmk) := by rw [pow_add]; ring
      _ = (Polynomial.cyclotomic d ℤ) ^ (k / d + (m - k) / d + 1) * qm := hprod
      _ = (Polynomial.cyclotomic d ℤ) ^ (k / d + (m - k) / d) *
          (Polynomial.cyclotomic d ℤ * qm) := by rw [pow_succ]; ring
  have hdvd_lhs : Polynomial.cyclotomic d ℤ ∣ qBinom m k * (qk * qmk) := ⟨qm, hcancel⟩
  have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  rcases hprime.dvd_or_dvd hdvd_lhs with h1 | h2
  · exact h1
  · rcases hprime.dvd_or_dvd h2 with h2a | h2b
    · exact absurd h2a hnqk
    · exact absurd h2b hnqmk
lemma qFC_mul_eq (j : ℕ) :
    (1 - Polynomial.X ^ (3 * j + 1)) * qFC j = (1 - Polynomial.X) * qBinom (3 * j + 1) j := by
  set m := 3 * j + 1
  have hm : 0 < m := Nat.succ_pos _
  have hdvd : (1 - Polynomial.X ^ m : Polynomial ℤ) ∣
      (1 - Polynomial.X) * qBinom m j := by
    have hfact : Polynomial.X ^ m - 1 =
        (Polynomial.X - 1) * ∏ d ∈ m.divisors.erase 1, Polynomial.cyclotomic d ℤ := by
      rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm ℤ]
      rw [← Finset.mul_prod_erase _ _ (Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩)]
      simp [Polynomial.cyclotomic_one]
    have hfact' : (1 - Polynomial.X ^ m : Polynomial ℤ) =
        (1 - Polynomial.X) * ∏ d ∈ m.divisors.erase 1, Polynomial.cyclotomic d ℤ := by
      calc (1 - Polynomial.X ^ m : Polynomial ℤ)
          = -(Polynomial.X ^ m - 1) := by ring
        _ = -((Polynomial.X - 1) * ∏ d ∈ m.divisors.erase 1, Polynomial.cyclotomic d ℤ) := by
              rw [hfact]
        _ = (1 - Polynomial.X) * ∏ d ∈ m.divisors.erase 1, Polynomial.cyclotomic d ℤ := by ring
    rw [hfact']
    refine mul_dvd_mul_left (1 - Polynomial.X) ?_
    have hndvd_cyc : ∀ d₁ d₂ : ℕ, 0 < d₁ → 0 < d₂ → d₁ ≠ d₂ →
        ¬ Polynomial.cyclotomic d₁ ℤ ∣ Polynomial.cyclotomic d₂ ℤ := by
      intro d₁ d₂ hd₁ hd₂ hne hdvd12
      have hprim1 := Complex.isPrimitiveRoot_exp d₁ hd₁.ne'
      have hprim2 := Complex.isPrimitiveRoot_exp d₂ hd₂.ne'
      have hirr1 := Polynomial.cyclotomic.irreducible hd₁
      have hirr2 := Polynomial.cyclotomic.irreducible hd₂
      rcases hdvd12 with ⟨q, hq⟩
      have hu : IsUnit q := (hirr2.isUnit_or_isUnit hq).resolve_left hirr1.not_isUnit
      have h21 : Polynomial.cyclotomic d₂ ℤ ∣ Polynomial.cyclotomic d₁ ℤ := by
        rcases hu with ⟨u, rfl⟩
        exact ⟨(u⁻¹ : (Polynomial ℤ)ˣ), by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩
      have hpow1 : (Complex.exp (2 * Real.pi * Complex.I / d₁)) ^ d₂ = 1 := by
        have h0 : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / d₁))
            (Polynomial.cyclotomic d₂ ℤ) = 0 := by
          rw [hq, map_mul, aeval_cyclotomic_eq_zero_int hd₁, zero_mul]
        rcases Polynomial.cyclotomic.dvd_X_pow_sub_one d₂ ℤ with ⟨r, hr⟩
        have : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / d₁))
            (Polynomial.X ^ d₂ - 1 : Polynomial ℤ) = 0 := by rw [hr, map_mul, h0, zero_mul]
        simpa [sub_eq_zero] using this
      have hpow2 : (Complex.exp (2 * Real.pi * Complex.I / d₂)) ^ d₁ = 1 := by
        rcases h21 with ⟨q', hq'⟩
        have h0 : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / d₂))
            (Polynomial.cyclotomic d₁ ℤ) = 0 := by
          rw [hq', map_mul, aeval_cyclotomic_eq_zero_int hd₂, zero_mul]
        rcases Polynomial.cyclotomic.dvd_X_pow_sub_one d₁ ℤ with ⟨r, hr⟩
        have : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / d₂))
            (Polynomial.X ^ d₁ - 1 : Polynomial ℤ) = 0 := by rw [hr, map_mul, h0, zero_mul]
        simpa [sub_eq_zero] using this
      exact hne (Nat.dvd_antisymm (hprim1.dvd_of_pow_eq_one d₂ hpow1)
        (hprim2.dvd_of_pow_eq_one d₁ hpow2))
    have hprod_dvd : ∀ (s : Finset ℕ), (∀ d ∈ s, d ∈ m.divisors.erase 1) →
        ∏ d ∈ s, Polynomial.cyclotomic d ℤ ∣ qBinom m j := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert e s he ih =>
        intro hmem
        rcases ih (fun d hd => hmem d (Finset.mem_insert_of_mem hd)) with ⟨q, hq⟩
        have hem := Finset.mem_erase.mp (hmem e (Finset.mem_insert_self e s))
        have hed : e ∣ m := (Nat.mem_divisors.mp hem.2).1
        have he_gt1 : 1 < e := lt_of_le_of_ne (Nat.pos_of_dvd_of_pos hed hm) (Ne.symm hem.1)
        have hnd : ¬ e ∣ j := fun h => by
          have : e ∣ 1 := by
            have := Nat.dvd_sub hed (dvd_mul_of_dvd_right h 3)
            simpa [m] using this
          exact not_lt_of_ge (Nat.le_of_dvd one_pos this) he_gt1
        have he_dvd : Polynomial.cyclotomic e ℤ ∣ qBinom m j :=
          cyclotomic_dvd_qBinom_coprime hm (by omega) hed hnd
        rw [hq] at he_dvd
        have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (Polynomial.cyclotomic.irreducible (by omega : 0 < e))
        have he_q : Polynomial.cyclotomic e ℤ ∣ q := by
          rcases hprime.dvd_or_dvd he_dvd with hprod_e | hqe
          · exfalso
            rcases hprime.dvd_finset_prod_iff (fun d => Polynomial.cyclotomic d ℤ) |>.mp hprod_e
              with ⟨d, hds, hdiv⟩
            have hdm := Finset.mem_erase.mp (hmem d (Finset.mem_insert_of_mem hds))
            exact hndvd_cyc e d (by omega) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdm.2).1 hm)
              (fun h => he (h ▸ hds)) hdiv
          · exact hqe
        rcases he_q with ⟨q', hq'⟩
        rw [Finset.prod_insert he]
        exact ⟨q', by rw [hq, hq']; ring⟩
    exact hprod_dvd _ (fun _ h => h)
  rcases hdvd with ⟨q, hq⟩
  have hmon : (Polynomial.X ^ m - 1 : Polynomial ℤ).Monic :=
    Polynomial.monic_X_pow_sub_C 1 hm.ne'
  have hq' : (Polynomial.X - 1) * qBinom m j = (Polynomial.X ^ m - 1) * q := by
    calc (Polynomial.X - 1) * qBinom m j = -((1 - Polynomial.X) * qBinom m j) := by ring
      _ = -((1 - Polynomial.X ^ m) * q) := by rw [hq]
      _ = (Polynomial.X ^ m - 1) * q := by ring
  have hfc : qFC j = q := by
    dsimp only [qFC]
    rw [hq', Polynomial.mul_divByMonic_cancel_left q hmon]
  rw [hfc, hq]
lemma qFC_eq_of_mul (j : ℕ) (p : Polynomial ℤ)
    (hp : (1 - Polynomial.X ^ (3 * j + 1)) * p = (1 - Polynomial.X) * qBinom (3 * j + 1) j) :
    p = qFC j := by
  have hne : (1 - Polynomial.X ^ (3 * j + 1) : Polynomial ℤ) ≠ 0 := by
    intro h
    have := congr_arg (fun r : Polynomial ℤ => r.eval 0) h
    simp [zero_pow (Nat.succ_ne_zero _)] at this
  exact mul_left_cancel₀ hne (hp.trans (qFC_mul_eq j).symm)
lemma qFC_natDegree_le (j : ℕ) : (qFC j).natDegree ≤ 2 * j * j - 2 * j := by
  by_contra hlt
  push Not at hlt
  set d := (qFC j).natDegree with hd_def
  have hne : (qFC j).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
    intro hz; have : d = 0 := by rw [hd_def, hz, Polynomial.natDegree_zero]
    omega)
  have hlhs : ((1 - Polynomial.X ^ (3 * j + 1)) * qFC j).coeff (d + (3 * j + 1)) =
      -(qFC j).coeff d := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
    have hgt : (qFC j).coeff (d + (3 * j + 1)) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hgt]
  have hdeg_qb : (qBinom (3 * j + 1) j).natDegree ≤ j * (2 * j + 1) := by
    have := qBinom_natDegree_le (2 * j + 1) j
    rw [show 2 * j + 1 + j = 3 * j + 1 from by omega, mul_comm (2 * j + 1) j] at this
    exact this
  have hrhs : ((1 - Polynomial.X) * qBinom (3 * j + 1) j).coeff (d + (3 * j + 1)) = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have h1 : ((1 - Polynomial.X) * qBinom (3 * j + 1) j).natDegree ≤ 1 + j * (2 * j + 1) :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add (by
        refine (Polynomial.natDegree_sub_le _ _).trans ?_; simp) hdeg_qb)
    by_cases hj : j = 0
    · subst hj; simp at h1 hlt ⊢; omega
    · have h2 : 2 * j ≤ 2 * j * j := Nat.mul_le_mul_right j (by omega : 2 ≤ 2 * j)
      have h3 : j * (2 * j + 1) = 2 * j * j + j := by ring
      omega
  rw [qFC_mul_eq j] at hlhs
  rw [hlhs] at hrhs
  exact hne (neg_eq_zero.mp hrhs)
lemma qFC_coeff_palindromic (j k : ℕ) (hk : k ≤ 2 * j * j - 2 * j) :
    (qFC j).coeff (2 * j * j - 2 * j - k) = (qFC j).coeff k := by
  by_cases hj : j = 0
  · subst hj
    have hk0 : k = 0 := by omega
    subst hk0; simp
  · set D := 2 * j * j - 2 * j
    set M := 3 * j + 1
    have hdeg_fc : (qFC j).natDegree ≤ D := qFC_natDegree_le j
    have hDM : D + M = j * (2 * j + 1) + 1 := by
      have h1 : 2 * j ≤ 2 * j * j := Nat.mul_le_mul_right j (by omega : 2 ≤ 2 * j)
      have h2 : j * (2 * j + 1) = 2 * j * j + j := by ring
      omega
    have hrec : ∀ t, (qFC j).coeff t - (if M ≤ t then (qFC j).coeff (t - M) else 0) =
        (qBinom (3 * j + 1) j).coeff t - (if 1 ≤ t then (qBinom (3 * j + 1) j).coeff (t - 1) else 0) := by
      intro t
      have := congr_arg (fun p : Polynomial ℤ => p.coeff t) (qFC_mul_eq j)
      simp only [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul'] at this
      have hx : (Polynomial.X * qBinom (3 * j + 1) j).coeff t =
          if 1 ≤ t then (qBinom (3 * j + 1) j).coeff (t - 1) else 0 := by
        rw [← pow_one (Polynomial.X : Polynomial ℤ), Polynomial.coeff_X_pow_mul']
      rwa [hx] at this
    have hqb_pal : ∀ u, u ≤ j * (2 * j + 1) →
        (qBinom (3 * j + 1) j).coeff (j * (2 * j + 1) - u) = (qBinom (3 * j + 1) j).coeff u := by
      intro u hu
      have := qBinom_coeff_palindromic (2 * j + 1) j u (by rwa [mul_comm])
      rw [show 2 * j + 1 + j = 3 * j + 1 from by omega, mul_comm (2 * j + 1) j] at this
      exact this
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hL := hrec k
      have hR := hrec (D + M - k)
      have hRHS_eq :
          (qBinom (3 * j + 1) j).coeff (D + M - k) -
            (if 1 ≤ D + M - k then (qBinom (3 * j + 1) j).coeff (D + M - k - 1) else 0) =
          -((qBinom (3 * j + 1) j).coeff k -
            (if 1 ≤ k then (qBinom (3 * j + 1) j).coeff (k - 1) else 0)) := by
        rw [if_pos (by omega : 1 ≤ D + M - k),
          show D + M - k - 1 = j * (2 * j + 1) - k by omega,
          hqb_pal k (by omega)]
        by_cases hk1 : 1 ≤ k
        · rw [if_pos hk1, show D + M - k = j * (2 * j + 1) - (k - 1) by omega,
            hqb_pal (k - 1) (by omega)]; ring
        · rw [if_neg hk1]
          have hk0 : k = 0 := by omega
          subst hk0
          have hdeg_qb : (qBinom (3 * j + 1) j).natDegree ≤ j * (2 * j + 1) := by
            have := qBinom_natDegree_le (2 * j + 1) j
            rw [show 2 * j + 1 + j = 3 * j + 1 from by omega, mul_comm (2 * j + 1) j] at this
            exact this
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (qBinom (3 * j + 1) j).natDegree < D + M - 0)]
          ring
      rw [if_pos (by omega : M ≤ D + M - k), show D + M - k - M = D - k by omega,
        hRHS_eq, ← hL] at hR
      by_cases hkM : M ≤ k
      · rw [if_pos hkM] at hR
        have hih := ih (k - M) (by omega) (by omega)
        have hidx : D - (k - M) = D + M - k := by omega
        rw [hidx] at hih
        linarith
      · rw [if_neg hkM] at hR
        have hzeroR : (qFC j).coeff (D + M - k) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hzeroR] at hR; linarith
theorem qFC_coeff_nonneg (j k : ℕ) : 0 ≤ (qFC j).coeff k := by
  by_cases hj : j = 0
  · subst hj
    have h0 : qFC 0 = 1 := by
      symm; apply qFC_eq_of_mul 0 1; simp
    rw [h0, Polynomial.coeff_one]; split_ifs <;> norm_num
  · set D := 2 * j * j - 2 * j
    set M := 3 * j + 1
    by_cases hkD : k ≤ D
    · suffices hhalf : ∀ t, 2 * t ≤ D → 0 ≤ (qFC j).coeff t by
        by_cases ht : 2 * k ≤ D
        · exact hhalf k ht
        · rw [← qFC_coeff_palindromic j k hkD]
          exact hhalf (D - k) (by omega)
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        have hrec := congr_arg (fun p : Polynomial ℤ => p.coeff t) (qFC_mul_eq j)
        simp only [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul'] at hrec
        have hx : (Polynomial.X * qBinom (3 * j + 1) j).coeff t =
            if 1 ≤ t then (qBinom (3 * j + 1) j).coeff (t - 1) else 0 := by
          rw [← pow_one (Polynomial.X : Polynomial ℤ), Polynomial.coeff_X_pow_mul']
        rw [hx] at hrec
        have hdiff : 0 ≤ (qBinom (3 * j + 1) j).coeff t -
            (if 1 ≤ t then (qBinom (3 * j + 1) j).coeff (t - 1) else 0) := by
          by_cases ht1 : 1 ≤ t
          · rw [if_pos ht1, sub_nonneg]
            have h1 : 2 * j ≤ 2 * j * j := Nat.mul_le_mul_right j (by omega : 2 ≤ 2 * j)
            have huni := qBinom_unimodal (2 * j + 1) j (t - 1) (by
              have : 2 * t ≤ 2 * j * j - 2 * j := ht
              have : (2 * j + 1) * j = 2 * j * j + j := by ring
              omega)
            rw [show 2 * j + 1 + j = 3 * j + 1 from by omega,
              show t - 1 + 1 = t from by omega] at huni
            exact huni
          · rw [if_neg ht1, sub_zero]
            exact qBinom_coeff_nonneg (3 * j + 1) j t
        by_cases htM : M ≤ t
        · rw [if_pos htM] at hrec
          have := ih (t - M) (by omega) (by omega)
          linarith
        · rw [if_neg htM] at hrec; linarith
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (qFC_natDegree_le j) (by omega))]
section

lemma qPoch3_mul_qPoch1_eq (a b : ℕ) (h : a ≤ b) :
    qPoch 3 b * qPoch 1 a =
    qPoch 3 a * qPoch 1 b * ∏ k ∈ Finset.Icc (a + 1) b, (1 + (Polynomial.X : Polynomial ℤ) ^ k + Polynomial.X ^ (2 * k)) := by
  induction h with
  | refl => simp
  | @step m h ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ h), qPoch_succ, qPoch_succ, one_mul]
    have h3 : (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * (m + 1))) =
        (1 - Polynomial.X ^ (m + 1)) * (1 + Polynomial.X ^ (m + 1) + Polynomial.X ^ (2 * (m + 1))) := by
      rw [show 3 * (m + 1) = (m + 1) * 3 by ring, show 2 * (m + 1) = (m + 1) * 2 by ring,
        pow_mul, pow_mul]; ring
    rw [h3]
    calc (qPoch 3 m * ((1 - Polynomial.X ^ (m + 1)) * (1 + Polynomial.X ^ (m + 1) + Polynomial.X ^ (2 * (m + 1))))) * qPoch 1 a
        = (qPoch 3 m * qPoch 1 a) * ((1 - Polynomial.X ^ (m + 1)) * (1 + Polynomial.X ^ (m + 1) + Polynomial.X ^ (2 * (m + 1)))) := by ring
      _ = _ := by rw [ih]; ring
lemma qPoch1_mul_qPoch3_div_eq (a b : ℕ) (h : b ≤ a) :
    qPoch 1 a * qPoch 3 (b / 3) =
    qPoch 3 (a / 3) * qPoch 1 b *
      ∏ k ∈ (Finset.Icc (b + 1) a).filter (fun k => ¬ 3 ∣ k), (1 - (Polynomial.X : Polynomial ℤ) ^ k) := by
  induction h with
  | refl => simp [mul_comm]
  | @step m h ih =>
    rw [qPoch_succ, one_mul]
    have hsplit : (Finset.Icc (b + 1) (m + 1)).filter (fun k => ¬ 3 ∣ k) =
        if ¬ 3 ∣ (m + 1) then insert (m + 1) ((Finset.Icc (b + 1) m).filter (fun k => ¬ 3 ∣ k))
        else (Finset.Icc (b + 1) m).filter (fun k => ¬ 3 ∣ k) := by
      ext k; by_cases h3 : 3 ∣ (m + 1)
      · rw [if_neg (not_not.mpr h3)]
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hk1, hk2⟩, hnd⟩
          refine ⟨⟨hk1, ?_⟩, hnd⟩
          rcases eq_or_lt_of_le hk2 with rfl | hlt
          · exact absurd h3 hnd
          · omega
        · rintro ⟨⟨hk1, hk2⟩, hnd⟩; exact ⟨⟨hk1, by omega⟩, hnd⟩
      · rw [if_pos h3]
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hk1, hk2⟩, hnd⟩
          rcases eq_or_lt_of_le hk2 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨hk1, by omega⟩, hnd⟩
        · rintro (rfl | ⟨⟨hk1, hk2⟩, hnd⟩)
          · exact ⟨⟨Nat.succ_le_succ h, le_rfl⟩, h3⟩
          · exact ⟨⟨hk1, by omega⟩, hnd⟩
    rw [hsplit]
    by_cases h3 : 3 ∣ (m + 1)
    · rw [if_neg (by simp [h3])]
      have hdiv1 : (m + 1) / 3 = m / 3 + 1 := by omega
      rw [hdiv1, qPoch_succ, show 3 * (m / 3 + 1) = m + 1 by omega]
      calc qPoch 1 m * (1 - Polynomial.X ^ (m + 1)) * qPoch 3 (b / 3)
          = (qPoch 1 m * qPoch 3 (b / 3)) * (1 - Polynomial.X ^ (m + 1)) := by ring
        _ = _ := by rw [ih]; ring
    · rw [if_pos h3, Finset.prod_insert (by simp)]
      have hdiv : (m + 1) / 3 = m / 3 := by omega
      rw [hdiv]
      calc qPoch 1 m * (1 - Polynomial.X ^ (m + 1)) * qPoch 3 (b / 3)
          = (qPoch 1 m * qPoch 3 (b / 3)) * (1 - Polynomial.X ^ (m + 1)) := by ring
        _ = _ := by rw [ih]; ring
noncomputable def qCyc (j : ℕ) : Polynomial ℤ :=
  (∑ i ∈ Finset.range (j + 1), (Polynomial.X : Polynomial ℤ) ^ (3 * i)) -
  (∑ i ∈ Finset.range j, Polynomial.X ^ (3 * i + 1)) +
  (∑ i ∈ Finset.range j, Polynomial.X ^ (3 * j + 3 + 3 * i)) -
  (∑ i ∈ Finset.range j, Polynomial.X ^ (3 * j + 2 + 3 * i))
lemma geom3_mul (m : ℕ) :
    (1 - (Polynomial.X : Polynomial ℤ) ^ 3) * (∑ i ∈ Finset.range m, Polynomial.X ^ (3 * i)) =
    1 - Polynomial.X ^ (3 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, show 3 * (m + 1) = 3 * m + 3 by ring, pow_add]; ring
lemma qCyc_mul (j : ℕ) :
    (1 + (Polynomial.X : Polynomial ℤ) + Polynomial.X ^ 2) * qCyc j =
    1 + Polynomial.X ^ (3 * j + 1) + Polynomial.X ^ (6 * j + 2) := by
  have hne : (1 - (Polynomial.X : Polynomial ℤ)) ≠ 0 := by
    intro h; have := congr_arg (fun p => p.coeff 0) h; simp at this
  apply mul_left_cancel₀ hne
  have h13 : (1 - (Polynomial.X : Polynomial ℤ)) * (1 + Polynomial.X + Polynomial.X ^ 2) = 1 - Polynomial.X ^ 3 := by ring
  rw [← mul_assoc, h13, qCyc]
  have hf : ∀ a m, (1 - (Polynomial.X : Polynomial ℤ) ^ 3) *
      (∑ i ∈ Finset.range m, Polynomial.X ^ (a + 3 * i)) =
      Polynomial.X ^ a * (1 - Polynomial.X ^ (3 * m)) := fun a m => by
    rw [show (∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ (a + 3 * i)) =
      Polynomial.X ^ a * ∑ i ∈ Finset.range m, Polynomial.X ^ (3 * i) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [pow_add],
      mul_left_comm, geom3_mul]
  rw [mul_sub, mul_add, mul_sub, geom3_mul (j + 1)]
  have h1 := hf 1 j
  have h2 := hf (3 * j + 3) j
  have h3 := hf (3 * j + 2) j
  rw [show (∑ i ∈ Finset.range j, (Polynomial.X : Polynomial ℤ) ^ (3 * i + 1)) =
    ∑ i ∈ Finset.range j, Polynomial.X ^ (1 + 3 * i) from Finset.sum_congr rfl fun i _ => by congr 1; omega,
    h1, h2, h3, pow_one, mul_sub, mul_sub, mul_sub, mul_one, mul_one, mul_one,
    show 3 * (j + 1) = 3 * j + 3 by ring,
    show (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (3 * j) = Polynomial.X ^ (3 * j + 1) by rw [pow_succ'],
    show (Polynomial.X : Polynomial ℤ) ^ (3 * j + 3) * Polynomial.X ^ (3 * j) = Polynomial.X ^ (6 * j + 3) by
      rw [← pow_add]; congr 1; ring,
    show (Polynomial.X : Polynomial ℤ) ^ (3 * j + 2) * Polynomial.X ^ (3 * j) = Polynomial.X ^ (6 * j + 2) by
      rw [← pow_add]; congr 1; ring]
  simp only [show 6 * j + 3 = (3 * j) + (3 * j) + 3 by ring,
    show 6 * j + 2 = (3 * j) + (3 * j) + 2 by ring,
    show 3 * j + 3 = (3 * j) + 3 by ring, pow_add]
  ring
noncomputable def polyD_P (n j : ℕ) : Polynomial ℤ :=
  if 3 * j + 1 < n then
    if 6 * j + 2 ≤ n then
      Polynomial.X ^ (3 * j * j + 3 * j) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ k + Polynomial.X ^ (2 * k))) *
        (qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) *
        (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k)))
    else
      let K := (n - 1) / 3
      Polynomial.X ^ (3 * j * j + 3 * j) *
        (qBinom (K + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3) *
        (∏ k ∈ Finset.Icc (K + j + 2) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) *
        (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 - Polynomial.X ^ k))
  else 0
noncomputable def polyE_P (n j : ℕ) : Polynomial ℤ :=
  if 3 * j + 1 < n then
    if 6 * j + 2 ≤ n then
      Polynomial.X ^ (3 * j * j + 3 * j) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ k + Polynomial.X ^ (2 * k))) *
        (qFC j).comp (Polynomial.X ^ 3) * qCyc j *
        (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k)))
    else
      let K := (n - 1) / 3
      Polynomial.X ^ (3 * j * j + 3 * j) *
        (qBinom (K + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3) * (1 - Polynomial.X) *
        (∏ k ∈ Finset.Icc (K + j + 2) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) *
        (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬ 3 ∣ k), (1 - Polynomial.X ^ k))
  else if n = 3 * j + 1 then
    Polynomial.X ^ (3 * j * j + 3 * j) *
      ∏ k ∈ (Finset.Icc 1 (3 * j)).filter (fun k => ¬ 3 ∣ k), (1 - Polynomial.X ^ k)
  else 0
noncomputable def polyF_P (n j : ℕ) : Polynomial ℤ :=
  if 3 * j + 1 < n then
    Polynomial.X ^ (3 * j) * polyE_P n j
  else if n = 3 * j + 1 ∧ 2 ≤ 3 * j * j then
    Polynomial.X ^ (3 * j * j - 2) *
      ∏ k ∈ (Finset.Icc 1 (3 * j)).filter (fun k => ¬ 3 ∣ k), (1 - Polynomial.X ^ k)
  else 0
lemma polyD_P_zero (n : ℕ) (hn : 2 ≤ n) :
    polyD_P n 0 = ∏ k ∈ Finset.Icc 2 (n - 1), (1 + (Polynomial.X : Polynomial ℤ) ^ k + Polynomial.X ^ (2 * k)) := by
  rw [polyD_P, if_pos (by omega), if_pos (by omega)]
  simp [Finset.Icc_eq_empty (by omega : ¬ n ≤ n - 1)]
noncomputable def tildeD (n j : ℕ) (r : ℝ) : ℝ :=
  if 3 * j + 1 < n then
    if 6 * j + 2 ≤ n then
      r ^ (3 * j * j + 3 * j) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
        ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r *
        (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)))
    else
      let K := (n - 1) / 3
      r ^ (3 * j * j + 3 * j) *
        ((qBinom (K + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r *
        (∏ k ∈ Finset.Icc (K + j + 2) (n - j - 1), (1 + r ^ (3 * k))) *
        (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k))
  else 0
noncomputable def tildeE (n j : ℕ) (r : ℝ) : ℝ :=
  if 3 * j + 1 < n then
    if 6 * j + 2 ≤ n then
      r ^ (3 * j * j + 3 * j) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
        ((qFC j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r *
        (∑ k ∈ Finset.range (6 * j + 1), r ^ k) *
        (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)))
    else
      let K := (n - 1) / 3
      r ^ (3 * j * j + 3 * j) *
        ((qBinom (K + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r * (1 + r) *
        (∏ k ∈ Finset.Icc (K + j + 2) (n - j - 1), (1 + r ^ (3 * k))) *
        (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k))
  else if n = 3 * j + 1 then
    r ^ (3 * j * j + 3 * j) *
      ∏ k ∈ (Finset.Icc 1 (3 * j)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k)
  else 0
noncomputable def tildeF (n j : ℕ) (r : ℝ) : ℝ :=
  if 3 * j + 1 < n then r ^ (3 * j) * tildeE n j r
  else if n = 3 * j + 1 ∧ 2 ≤ 3 * j * j then
    r ^ (3 * j * j - 2) *
      ∏ k ∈ (Finset.Icc 1 (3 * j)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k)
  else 0
lemma norm_eval_nonneg_le (p : Polynomial ℤ) (hp : ∀ k, 0 ≤ p.coeff k) (r : ℝ) (hr : 0 ≤ r) (θ : ℝ) :
    ‖p.eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
    p.eval₂ (Int.castRingHom ℝ) r := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz : ‖z‖ = r := by
    simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]
  rw [Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum]
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [eq_intCast, norm_mul, Complex.norm_intCast, norm_pow, hz]
  have hck : (0 : ℝ) ≤ (p.coeff k : ℝ) := by exact_mod_cast hp k
  rw [abs_of_nonneg hck]
lemma norm_qCyc_eval_le (j : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (θ : ℝ) :
    ‖(qCyc j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
    ∑ k ∈ Finset.range (6 * j + 1), r ^ k := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz : ‖z‖ = r := by simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr0]
  have hsum_norm : ∀ s : Finset ℕ, ‖∑ k ∈ s, z ^ k‖ ≤ ∑ k ∈ s, r ^ k := fun s =>
    le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => by rw [norm_pow, hz])
  have hrew : (qCyc j).eval₂ (Int.castRingHom ℂ) z =
      (∑ i ∈ Finset.range (j + 1), z ^ (3 * i)) -
      (∑ i ∈ Finset.range j, z ^ (3 * i + 1)) +
      (∑ i ∈ Finset.range j, z ^ (3 * j + 3 + 3 * i)) -
      (∑ i ∈ Finset.range j, z ^ (3 * j + 2 + 3 * i)) := by
    simp [qCyc, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_finset_sum, Polynomial.eval₂_X_pow]
  rw [hrew]
  set s1 := (Finset.range (j + 1)).image (fun i => 3 * i)
  set s2 := (Finset.range j).image (fun i => 3 * i + 1)
  set s3 := (Finset.range j).image (fun i => 3 * j + 3 + 3 * i)
  set s4 := (Finset.range j).image (fun i => 3 * j + 2 + 3 * i)
  have htri : ‖(∑ i ∈ Finset.range (j + 1), z ^ (3 * i)) -
      (∑ i ∈ Finset.range j, z ^ (3 * i + 1)) +
      (∑ i ∈ Finset.range j, z ^ (3 * j + 3 + 3 * i)) -
      (∑ i ∈ Finset.range j, z ^ (3 * j + 2 + 3 * i))‖ ≤
      (∑ k ∈ s1, r ^ k) + (∑ k ∈ s2, r ^ k) + (∑ k ∈ s3, r ^ k) + (∑ k ∈ s4, r ^ k) := by
    have hb1 : ‖∑ i ∈ Finset.range (j + 1), z ^ (3 * i)‖ ≤ ∑ k ∈ s1, r ^ k := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]; exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => by rw [norm_pow, hz])
    have hb2 : ‖∑ i ∈ Finset.range j, z ^ (3 * i + 1)‖ ≤ ∑ k ∈ s2, r ^ k := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]; exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => by rw [norm_pow, hz])
    have hb3 : ‖∑ i ∈ Finset.range j, z ^ (3 * j + 3 + 3 * i)‖ ≤ ∑ k ∈ s3, r ^ k := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]; exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => by rw [norm_pow, hz])
    have hb4 : ‖∑ i ∈ Finset.range j, z ^ (3 * j + 2 + 3 * i)‖ ≤ ∑ k ∈ s4, r ^ k := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]; exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => by rw [norm_pow, hz])
    calc _ ≤ ‖(∑ i ∈ Finset.range (j + 1), z ^ (3 * i)) -
              (∑ i ∈ Finset.range j, z ^ (3 * i + 1)) +
              (∑ i ∈ Finset.range j, z ^ (3 * j + 3 + 3 * i))‖ +
            ‖∑ i ∈ Finset.range j, z ^ (3 * j + 2 + 3 * i)‖ := norm_sub_le _ _
      _ ≤ (‖(∑ i ∈ Finset.range (j + 1), z ^ (3 * i)) -
              (∑ i ∈ Finset.range j, z ^ (3 * i + 1))‖ +
            ‖∑ i ∈ Finset.range j, z ^ (3 * j + 3 + 3 * i)‖) +
            ‖∑ i ∈ Finset.range j, z ^ (3 * j + 2 + 3 * i)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ((‖∑ i ∈ Finset.range (j + 1), z ^ (3 * i)‖ +
            ‖∑ i ∈ Finset.range j, z ^ (3 * i + 1)‖) +
            ‖∑ i ∈ Finset.range j, z ^ (3 * j + 3 + 3 * i)‖) +
            ‖∑ i ∈ Finset.range j, z ^ (3 * j + 2 + 3 * i)‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith
  refine le_trans htri ?_
  have hd12 : Disjoint s1 s2 := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp [s1, s2] at h1 h2; rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; omega
  have hd123 : Disjoint (s1 ∪ s2) s3 := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp [s1, s2, s3] at h1 h2; rcases h2 with ⟨_, _, rfl⟩; rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
  have hd1234 : Disjoint (s1 ∪ s2 ∪ s3) s4 := Finset.disjoint_left.mpr fun x h1 h2 => by
    simp [s1, s2, s3, s4] at h1 h2; rcases h2 with ⟨_, _, rfl⟩; rcases h1 with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> omega
  rw [← Finset.sum_union hd12, ← Finset.sum_union hd123, ← Finset.sum_union hd1234]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => pow_nonneg hr0 k)
  intro x hx
  simp only [s1, s2, s3, s4, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx ⊢
  rcases hx with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ <;> omega
private lemma norm_one_sub_pow_le (r : ℝ) (hr : 0 ≤ r) (θ : ℝ) (k : ℕ) :
    ‖1 - ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k‖ ≤ 1 + r ^ k := by
  have hz : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]
  exact le_trans (norm_sub_le _ _) (by simp [norm_pow, abs_of_nonneg hr])
private lemma eval₂_prod_int (f : ℤ →+* ℂ) (z : ℂ) (s : Finset ℕ) (g : ℕ → Polynomial ℤ) :
    (∏ k ∈ s, g k).eval₂ f z = ∏ k ∈ s, (g k).eval₂ f z :=
  map_prod (Polynomial.eval₂RingHom f z) g s
private lemma poly_comp_X3_coeff_nn (p : Polynomial ℤ) (hp : ∀ k, 0 ≤ p.coeff k) (t : ℕ) :
    0 ≤ (p.comp ((Polynomial.X : Polynomial ℤ) ^ 3)).coeff t := by
  rw [Polynomial.comp_eq_aeval, p.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.algebraMap_eq,
    ← pow_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hp i; exact le_rfl]
lemma norm_polyD_P_le_tildeD_prod (n j : ℕ) (r : ℝ) (hr : 0 ≤ r) (θ : ℝ) (hj : 6 * j + 2 ≤ n) :
    ‖(polyD_P n j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
    tildeD n j r * ∏ m ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
      (‖1 + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m +
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz : ‖z‖ = r := by simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]
  have hpos_d : ∀ m : ℕ, 0 < 1 + r ^ m + r ^ (2 * m) := fun m => by positivity
  rw [polyD_P, tildeD, if_pos (by omega), if_pos hj, if_pos (by omega), if_pos hj]
  have hLHS : ‖(Polynomial.X ^ (3 * j * j + 3 * j) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ k + Polynomial.X ^ (2 * k))) *
      (qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k)))).eval₂ (Int.castRingHom ℂ) z‖ =
      r ^ (3 * j * j + 3 * j) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖1 + z ^ k + z ^ (2 * k)‖) *
      ‖((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℂ) z‖ *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖1 - z ^ (3 * k)‖) := by
    simp [Polynomial.eval₂_mul, eval₂_prod_int, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_one, Polynomial.eval₂_X_pow, norm_mul, norm_prod, norm_pow, hz]
  rw [hLHS]
  have hqB_nn : ∀ k, 0 ≤ ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)).coeff k :=
    poly_comp_X3_coeff_nn _ (qBinom_coeff_nonneg _ _)
  have hqB_le := norm_eval_nonneg_le _ hqB_nn r hr θ
  have hprod_le : ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖1 - z ^ (3 * k)‖ ≤
      ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)) :=
    Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => norm_one_sub_pow_le r hr θ (3 * k))
  have hfac_eq : (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (‖1 + z ^ k + z ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k)))) =
      ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖1 + z ^ k + z ^ (2 * k)‖ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => mul_div_cancel₀ _ (hpos_d k).ne'
  have hRHS : r ^ (3 * j * j + 3 * j) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (‖1 + z ^ k + z ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k)))) =
      r ^ (3 * j * j + 3 * j) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖1 + z ^ k + z ^ (2 * k)‖) *
      ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) := by
    calc _ = r ^ (3 * j * j + 3 * j) *
            ((∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
             (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (‖1 + z ^ k + z ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k))))) *
            ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r *
            (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) := by ring
      _ = _ := by rw [hfac_eq]
  rw [hRHS]
  have h1 : 0 ≤ r ^ (3 * j * j + 3 * j) * ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖1 + z ^ k + z ^ (2 * k)‖ :=
    mul_nonneg (pow_nonneg hr _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have h2 : 0 ≤ ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r :=
    le_trans (norm_nonneg _) hqB_le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hqB_le h1) hprod_le
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (mul_nonneg h1 h2)
lemma norm_polyE_P_le_tildeE_prod (n j : ℕ) (r : ℝ) (hr : 0 ≤ r) (θ : ℝ) (hj : 6 * j + 2 ≤ n) :
    ‖(polyE_P n j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
    tildeE n j r * ∏ m ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
      (‖1 + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m +
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz : ‖z‖ = r := by simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]
  have hpos_d : ∀ m : ℕ, 0 < 1 + r ^ m + r ^ (2 * m) := fun m => by positivity
  rw [polyE_P, tildeE, if_pos (by omega), if_pos hj, if_pos (by omega), if_pos hj]
  have hLHS : ‖(Polynomial.X ^ (3 * j * j + 3 * j) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ k + Polynomial.X ^ (2 * k))) *
      (qFC j).comp (Polynomial.X ^ 3) * qCyc j *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k)))).eval₂ (Int.castRingHom ℂ) z‖ =
      r ^ (3 * j * j + 3 * j) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖1 + z ^ k + z ^ (2 * k)‖) *
      ‖((qFC j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℂ) z‖ *
      ‖(qCyc j).eval₂ (Int.castRingHom ℂ) z‖ *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖1 - z ^ (3 * k)‖) := by
    simp [Polynomial.eval₂_mul, eval₂_prod_int, Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_one, Polynomial.eval₂_X_pow, norm_mul, norm_prod, norm_pow, hz]
  rw [hLHS]
  have hqF_nn : ∀ k, 0 ≤ ((qFC j).comp (Polynomial.X ^ 3)).coeff k :=
    poly_comp_X3_coeff_nn _ (qFC_coeff_nonneg j)
  have hqF_le := norm_eval_nonneg_le _ hqF_nn r hr θ
  have hqC_le := norm_qCyc_eval_le j r hr θ
  have hprod_le : ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), ‖1 - z ^ (3 * k)‖ ≤
      ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k)) :=
    Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => norm_one_sub_pow_le r hr θ (3 * k))
  have hfac_eq : (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (‖1 + z ^ k + z ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k)))) =
      ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖1 + z ^ k + z ^ (2 * k)‖ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => mul_div_cancel₀ _ (hpos_d k).ne'
  have hRHS : r ^ (3 * j * j + 3 * j) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
      ((qFC j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r *
      (∑ k ∈ Finset.range (6 * j + 1), r ^ k) *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (‖1 + z ^ k + z ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k)))) =
      r ^ (3 * j * j + 3 * j) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖1 + z ^ k + z ^ (2 * k)‖) *
      ((qFC j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r *
      (∑ k ∈ Finset.range (6 * j + 1), r ^ k) *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) := by
    calc _ = r ^ (3 * j * j + 3 * j) *
            ((∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + r ^ k + r ^ (2 * k))) *
             (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (‖1 + z ^ k + z ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k))))) *
            ((qFC j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r *
            (∑ k ∈ Finset.range (6 * j + 1), r ^ k) *
            (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) := by ring
      _ = _ := by rw [hfac_eq]
  rw [hRHS]
  have h1 : 0 ≤ r ^ (3 * j * j + 3 * j) * ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ‖1 + z ^ k + z ^ (2 * k)‖ :=
    mul_nonneg (pow_nonneg hr _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have h2 : 0 ≤ ((qFC j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r := le_trans (norm_nonneg _) hqF_le
  have h3 : 0 ≤ ∑ k ∈ Finset.range (6 * j + 1), r ^ k := Finset.sum_nonneg fun _ _ => pow_nonneg hr _
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hqF_le h1) hqC_le (norm_nonneg _) (mul_nonneg h1 h2))
    hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (mul_nonneg (mul_nonneg h1 h2) h3)
lemma norm_polyF_P_le_tildeF_prod (n j : ℕ) (r : ℝ) (hr : 0 ≤ r) (θ : ℝ) (hj : 6 * j + 2 ≤ n) :
    ‖(polyF_P n j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
    tildeF n j r * ∏ m ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
      (‖1 + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m +
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) := by
  have hz : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]
  rw [polyF_P, tildeF, if_pos (by omega), if_pos (by omega), Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
    norm_mul, norm_pow, hz, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_polyE_P_le_tildeE_prod n j r hr θ hj) (pow_nonneg hr _)
end

section

lemma rpow_cosh_ratio_le {r a b : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    r ^ ((b - a) / 2) * (1 + r ^ a) ≤ 1 + r ^ b := by
  have h1 : r ^ ((b - a) / 2) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by linarith)
  have h2 : r ^ ((b + a) / 2) ≤ 1 := Real.rpow_le_one hr0.le hr1 (by linarith)
  have hm1 : r ^ ((b - a) / 2) * r ^ a = r ^ ((b + a) / 2) := by
    rw [← Real.rpow_add hr0]; congr 1; ring
  have hm2 : r ^ ((b - a) / 2) * r ^ ((b + a) / 2) = r ^ b := by
    rw [← Real.rpow_add hr0]; congr 1; ring
  rw [mul_add, mul_one, hm1]
  nlinarith
lemma rpow_sinh_ratio_le_nat {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    r ^ (((b : ℝ) - (a : ℝ)) / 2) * (1 - r ^ a) / (1 - r ^ b) ≤ (a : ℝ) / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast lt_of_lt_of_le ha hab
  have hden_pos : 0 < 1 - r ^ b := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))
  rw [div_le_div_iff₀ hden_pos hb_pos]
  set t : ℝ := -Real.log r / 2
  have ht_pos : 0 < t := by
    dsimp only [t]; have := Real.log_neg hr0 hr1; linarith
  have hr_eq : ∀ x : ℝ, r ^ x = Real.exp (-2 * x * t) := fun x => by
    rw [Real.rpow_def_of_pos hr0]; congr 1; dsimp only [t]; ring
  have hrew : ∀ k : ℕ, 1 - r ^ k = 2 * Real.exp (-(k : ℝ) * t) * Real.sinh ((k : ℝ) * t) := fun k => by
    rw [← Real.rpow_natCast, hr_eq, Real.sinh_eq]
    have e1 : Real.exp (-(k : ℝ) * t) * Real.exp ((k : ℝ) * t) = 1 := by rw [← Real.exp_add]; simp
    have e2 : Real.exp (-(k : ℝ) * t) * Real.exp (-((k : ℝ) * t)) = Real.exp (-2 * (k : ℝ) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : 2 * Real.exp (-(k : ℝ) * t) * ((Real.exp ((k : ℝ) * t) - Real.exp (-((k : ℝ) * t))) / 2) =
        Real.exp (-(k : ℝ) * t) * Real.exp ((k : ℝ) * t) -
        Real.exp (-(k : ℝ) * t) * Real.exp (-((k : ℝ) * t)) := by ring
    rw [e3, e1, e2]
  rw [hr_eq, hrew a, hrew b]
  have hLHS : Real.exp (-2 * (((b : ℝ) - (a : ℝ)) / 2) * t) *
      (2 * Real.exp (-(a : ℝ) * t) * Real.sinh ((a : ℝ) * t)) * (b : ℝ) =
      2 * Real.exp (-(b : ℝ) * t) * ((b : ℝ) * Real.sinh ((a : ℝ) * t)) := by
    have he : Real.exp (-2 * (((b : ℝ) - (a : ℝ)) / 2) * t) * Real.exp (-(a : ℝ) * t) =
        Real.exp (-(b : ℝ) * t) := by rw [← Real.exp_add]; congr 1; ring
    calc _ = 2 * (Real.exp (-2 * (((b : ℝ) - (a : ℝ)) / 2) * t) * Real.exp (-(a : ℝ) * t)) *
              ((b : ℝ) * Real.sinh ((a : ℝ) * t)) := by ring
      _ = _ := by rw [he]
  rw [hLHS]
  suffices h : (b : ℝ) * Real.sinh ((a : ℝ) * t) ≤ (a : ℝ) * Real.sinh ((b : ℝ) * t) by
    calc _ ≤ 2 * Real.exp (-(b : ℝ) * t) * ((a : ℝ) * Real.sinh ((b : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hxc : ∀ u : ℝ, 0 ≤ u → Real.sinh u ≤ u * Real.cosh u := fun u hu => by
    have h0 : (0 : ℝ) * Real.cosh 0 - Real.sinh 0 = 0 := by simp
    suffices hs : 0 ≤ u * Real.cosh u - Real.sinh u by linarith
    rw [← h0]
    exact monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun v _ => (((hasDerivAt_id v).mul (Real.hasDerivAt_cosh v)).sub
        (Real.hasDerivAt_sinh v)).differentiableAt.differentiableWithinAt)
      (fun v hv => by
        have hv0 : 0 ≤ v := le_of_lt (by simpa using hv)
        rw [(((hasDerivAt_id v).mul (Real.hasDerivAt_cosh v)).sub (Real.hasDerivAt_sinh v)).deriv]
        change 0 ≤ 1 * Real.cosh v + v * Real.sinh v - Real.cosh v
        rw [show 1 * Real.cosh v + v * Real.sinh v - Real.cosh v = v * Real.sinh v by ring]
        exact mul_nonneg hv0 (Real.sinh_nonneg_iff.mpr hv0))
      (by simp : (0 : ℝ) ∈ Set.Ici 0) hu hu
  have hmono : MonotoneOn (fun s => Real.sinh s / s) (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun u hu => (Real.continuous_sinh.continuousAt.div continuousAt_id (ne_of_gt hu)).continuousWithinAt)
      (fun u hu => by
        have hpos : 0 < u := by simpa [interior_Ioi] using hu
        exact ((Real.hasDerivAt_sinh u).div (hasDerivAt_id u) (ne_of_gt hpos)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hpos : 0 < u := by simpa [interior_Ioi] using hu
        have hd : HasDerivAt (fun s => Real.sinh s / s) ((Real.cosh u * u - Real.sinh u * 1) / u ^ 2) u :=
          (Real.hasDerivAt_sinh u).div (hasDerivAt_id u) (ne_of_gt hpos)
        rw [hd.deriv]
        exact div_nonneg (by linarith [hxc u hpos.le]) (sq_nonneg u))
  have ha_pos : (0 : ℝ) < (a : ℝ) * t := mul_pos (by exact_mod_cast ha) ht_pos
  have hab' : (a : ℝ) * t ≤ (b : ℝ) * t := mul_le_mul_of_nonneg_right (by exact_mod_cast hab) ht_pos.le
  have hm := hmono ha_pos (lt_of_lt_of_le ha_pos hab') hab'
  rw [div_le_div_iff₀ ha_pos (lt_of_lt_of_le ha_pos hab')] at hm
  nlinarith
lemma one_sub_pow_div_antitone {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (1 - r ^ b) / (b : ℝ) ≤ (1 - r ^ a) / (a : ℝ) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast lt_of_lt_of_le ha hab
  rw [div_le_div_iff₀ hb' ha']
  have hgeom : ∀ m : ℕ, 1 - r ^ m = (1 - r) * ∑ i ∈ Finset.range m, r ^ i := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]; ring
  rw [hgeom a, hgeom b]
  suffices h : (a : ℝ) * ∑ i ∈ Finset.range b, r ^ i ≤ (b : ℝ) * ∑ i ∈ Finset.range a, r ^ i by
    calc _ = (1 - r) * ((a : ℝ) * ∑ i ∈ Finset.range b, r ^ i) := by ring
      _ ≤ (1 - r) * ((b : ℝ) * ∑ i ∈ Finset.range a, r ^ i) := mul_le_mul_of_nonneg_left h (by linarith)
      _ = _ := by ring
  rw [← Finset.sum_range_add_sum_Ico _ hab, mul_add]
  have hlo : (∑ i ∈ Finset.Ico a b, r ^ i) ≤ ((b - a : ℕ) : ℝ) * r ^ a := by
    calc _ ≤ ∑ _i ∈ Finset.Ico a b, r ^ a := Finset.sum_le_sum fun i hi =>
            pow_le_pow_of_le_one hr0.le hr1.le (Finset.mem_Ico.mp hi).1
      _ = ((b - a : ℕ) : ℝ) * r ^ a := by simp
  have hhi : (a : ℝ) * r ^ a ≤ ∑ i ∈ Finset.range a, r ^ i := by
    calc (a : ℝ) * r ^ a = ∑ _i ∈ Finset.range a, r ^ a := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => pow_le_pow_of_le_one hr0.le hr1.le (Finset.mem_range.mp hi).le
  rw [Nat.cast_sub hab] at hlo
  have hlo' : (a : ℝ) * ∑ i ∈ Finset.Ico a b, r ^ i ≤ (a : ℝ) * (((b : ℝ) - (a : ℝ)) * r ^ a) :=
    mul_le_mul_of_nonneg_left hlo ha'.le
  have hba_nn : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (by exact_mod_cast hab)
  have hhi' : ((b : ℝ) - (a : ℝ)) * ((a : ℝ) * r ^ a) ≤ ((b : ℝ) - (a : ℝ)) * ∑ i ∈ Finset.range a, r ^ i :=
    mul_le_mul_of_nonneg_left hhi hba_nn
  linarith
lemma rpow_sinh_quad_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {a b c d : ℕ}
    (hb : 0 < b) (hbd : b ≤ d) (hdc : d ≤ c) (hca : c ≤ a) (hsum : a + b ≤ c + d) :
    r ^ (((c : ℝ) + (d : ℝ) - (a : ℝ) - (b : ℝ)) / 2) * (1 - r ^ a) * (1 - r ^ b) /
      ((1 - r ^ c) * (1 - r ^ d)) ≤ (b : ℝ) / ((c : ℝ) + (d : ℝ) - (a : ℝ)) := by
  set e : ℕ := c + d - a
  have he_ge_b : b ≤ e := by omega
  have he_le_d : e ≤ d := by omega
  have he_cast : (e : ℝ) = (c : ℝ) + (d : ℝ) - (a : ℝ) := by
    rw [Nat.cast_sub (by omega : a ≤ c + d), Nat.cast_add]
  have h1 := rpow_sinh_ratio_le_nat hr0 hr1 hb he_ge_b
  have h2 : (1 - r ^ a) * (1 - r ^ e) ≤ (1 - r ^ c) * (1 - r ^ d) := by
    have hsum' : a + e = c + d := by omega
    have hsub1 : (1 - r ^ c) * (1 - r ^ d) - (1 - r ^ a) * (1 - r ^ e) =
        r ^ a + r ^ e - r ^ c - r ^ d := by
      have : r ^ c * r ^ d = r ^ a * r ^ e := by rw [← pow_add, ← pow_add, show c + d = a + e by omega]
      linarith [show (1 - r ^ c) * (1 - r ^ d) = 1 - r ^ c - r ^ d + r ^ c * r ^ d by ring,
        show (1 - r ^ a) * (1 - r ^ e) = 1 - r ^ a - r ^ e + r ^ a * r ^ e by ring]
    rw [← sub_nonneg, hsub1]
    have hfac : r ^ a + r ^ e - r ^ c - r ^ d =
        r ^ e * (1 - r ^ (d - e)) * (1 - r ^ (c - e)) := by
      have h1' : e + (d - e) = d := by omega
      have h2' : e + (c - e) = c := by omega
      have h3' : e + (d - e) + (c - e) = a := by omega
      calc r ^ a + r ^ e - r ^ c - r ^ d
          = r ^ e - r ^ e * r ^ (d - e) - r ^ e * r ^ (c - e) + (r ^ e * r ^ (d - e)) * r ^ (c - e) := by
            rw [← pow_add, h1', ← pow_add, h2', ← pow_add, ← h1', h3']; ring
        _ = r ^ e * (1 - r ^ (d - e)) * (1 - r ^ (c - e)) := by ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg (pow_nonneg hr0.le _) (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)))
      (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))
  have h1e_pos : 0 < 1 - r ^ e := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))
  have h1a_nn : 0 ≤ 1 - r ^ a := sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)
  have hcd_pos : 0 < (1 - r ^ c) * (1 - r ^ d) :=
    mul_pos (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega)))
      (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega)))
  rw [show ((c : ℝ) + (d : ℝ) - (a : ℝ) - (b : ℝ)) / 2 = ((e : ℝ) - (b : ℝ)) / 2 by linarith,
    show (c : ℝ) + (d : ℝ) - (a : ℝ) = (e : ℝ) by linarith]
  calc r ^ (((e : ℝ) - (b : ℝ)) / 2) * (1 - r ^ a) * (1 - r ^ b) / ((1 - r ^ c) * (1 - r ^ d))
      = (r ^ (((e : ℝ) - (b : ℝ)) / 2) * (1 - r ^ b) / (1 - r ^ e)) *
        ((1 - r ^ a) * (1 - r ^ e) / ((1 - r ^ c) * (1 - r ^ d))) := by
        field_simp [h1e_pos.ne', hcd_pos.ne']
    _ ≤ ((b : ℝ) / (e : ℝ)) * 1 := mul_le_mul h1 ((div_le_one hcd_pos).mpr h2)
        (div_nonneg (mul_nonneg h1a_nn h1e_pos.le) hcd_pos.le) (by positivity)
    _ = (b : ℝ) / (e : ℝ) := mul_one _
lemma qPoch_evalR (s m : ℕ) (r : ℝ) :
    (qPoch s m).eval₂ (Int.castRingHom ℝ) r = ∏ i ∈ Finset.Icc 1 m, (1 - r ^ (s * i)) := by
  induction m with
  | zero => simp [qPoch]
  | succ m ih =>
    rw [qPoch_succ, Polynomial.eval₂_mul, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
    simp [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X_pow]
lemma qPoch_evalR_pos (s m : ℕ) (hs : 0 < s) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < (qPoch s m).eval₂ (Int.castRingHom ℝ) r := by
  rw [qPoch_evalR]
  exact Finset.prod_pos fun i hi =>
    sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (Nat.mul_ne_zero (by omega) (by have := (Finset.mem_Icc.mp hi).1; omega)))
lemma qBinom_comp_X3_evalR (a b : ℕ) (hba : b ≤ a) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ((qBinom a b).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r =
    (∏ i ∈ Finset.Icc (a - b + 1) a, (1 - r ^ (3 * i))) /
    (∏ i ∈ Finset.Icc 1 b, (1 - r ^ (3 * i))) := by
  have h := congr_arg (Polynomial.eval₂ (Int.castRingHom ℝ) r)
    (congr_arg (fun p => p.comp ((Polynomial.X : Polynomial ℤ) ^ 3)) (qBinom_mul_qPoch a b hba))
  simp only [Polynomial.mul_comp, qPoch_comp_X_pow, Polynomial.eval₂_mul] at h
  have hsplit : (qPoch 3 a).eval₂ (Int.castRingHom ℝ) r =
      (qPoch 3 (a - b)).eval₂ (Int.castRingHom ℝ) r * ∏ i ∈ Finset.Icc (a - b + 1) a, (1 - r ^ (3 * i)) := by
    rw [qPoch_evalR, qPoch_evalR, ← Finset.prod_union (Finset.disjoint_left.mpr fun x h1 h2 => by
      simp at h1 h2; omega)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [hsplit] at h
  have hne1 := (qPoch_evalR_pos 3 (a - b) (by norm_num) hr0 hr1).ne'
  have hne2 := (qPoch_evalR_pos 3 b (by norm_num) hr0 hr1).ne'
  rw [qPoch_evalR] at h hne2
  rw [eq_div_iff hne2]
  exact mul_left_cancel₀ hne1 (by linear_combination h)
lemma qFC_comp_X3_evalR (j : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ((qFC j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r =
    ((1 - r ^ 3) / (1 - r ^ (9 * j + 3))) *
    ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r := by
  have h := congr_arg (Polynomial.eval₂ (Int.castRingHom ℝ) r)
    (congr_arg (fun p => p.comp ((Polynomial.X : Polynomial ℤ) ^ 3)) (qFC_mul_eq j))
  simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp,
    Polynomial.X_pow_comp, ← pow_mul, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
    Polynomial.eval₂_one, Polynomial.eval₂_X_pow] at h
  rw [show 3 * (3 * j + 1) = 9 * j + 3 by ring] at h
  have hne : 1 - r ^ (9 * j + 3) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))).ne'
  rw [div_mul_eq_mul_div, eq_div_iff hne]
  linear_combination h
lemma geom_sum_evalR (m : ℕ) {r : ℝ} (hr1 : r ≠ 1) :
    ∑ k ∈ Finset.range m, r ^ k = (1 - r ^ m) / (1 - r) := by
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.symm
  rw [eq_div_iff hne]
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
lemma tildeD_evalR_pos (n j : ℕ) (h1 : 3 * j + 1 < n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < tildeD n j r := by
  rw [tildeD, if_pos h1]
  split_ifs with h2
  · rw [qBinom_comp_X3_evalR (3 * j + 1) j (by omega) hr0 hr1]
    refine mul_pos (mul_pos (mul_pos (pow_pos hr0 _) (Finset.prod_pos fun _ _ => by positivity))
      (div_pos (Finset.prod_pos fun i hi => sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by have := (Finset.mem_Icc.mp hi).1; omega)))
        (Finset.prod_pos fun i hi => sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by have := (Finset.mem_Icc.mp hi).1; omega)))))
      (Finset.prod_pos fun _ _ => by positivity)
  · dsimp only
    rw [qBinom_comp_X3_evalR ((n - 1) / 3 + j + 1) (2 * j + 1) (by omega) hr0 hr1]
    refine mul_pos (mul_pos (mul_pos (pow_pos hr0 _)
      (div_pos (Finset.prod_pos fun i hi => sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by have := (Finset.mem_Icc.mp hi).1; omega)))
        (Finset.prod_pos fun i hi => sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by have := (Finset.mem_Icc.mp hi).1; omega)))))
      (Finset.prod_pos fun _ _ => by positivity))
      (Finset.prod_pos fun _ _ => by positivity)
lemma tildeE_evalR_pos (n j : ℕ) (h1 : 3 * j + 1 < n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < tildeE n j r := by
  rw [tildeE, if_pos h1]
  split_ifs with h2
  · rw [qFC_comp_X3_evalR j hr0 hr1, qBinom_comp_X3_evalR (3 * j + 1) j (by omega) hr0 hr1,
      geom_sum_evalR (6 * j + 1) hr1.ne]
    refine mul_pos (mul_pos (mul_pos (mul_pos (pow_pos hr0 _) (Finset.prod_pos fun _ _ => by positivity))
      (mul_pos (div_pos (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by norm_num)))
        (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))))
        (div_pos (Finset.prod_pos fun i hi => sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by have := (Finset.mem_Icc.mp hi).1; omega)))
          (Finset.prod_pos fun i hi => sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by have := (Finset.mem_Icc.mp hi).1; omega))))))
      (div_pos (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))) (sub_pos.mpr hr1)))
      (Finset.prod_pos fun _ _ => by positivity)
  · dsimp only
    rw [qBinom_comp_X3_evalR ((n - 1) / 3 + j + 1) (2 * j + 1) (by omega) hr0 hr1]
    refine mul_pos (mul_pos (mul_pos (mul_pos (pow_pos hr0 _)
      (div_pos (Finset.prod_pos fun i hi => sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by have := (Finset.mem_Icc.mp hi).1; omega)))
        (Finset.prod_pos fun i hi => sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by have := (Finset.mem_Icc.mp hi).1; omega)))))
      (by positivity)) (Finset.prod_pos fun _ _ => by positivity))
      (Finset.prod_pos fun _ _ => by positivity)
private lemma qPochR_pos (s m : ℕ) (hs : 0 < s) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < ∏ i ∈ Finset.Icc 1 m, (1 - r ^ (s * i)) := by
  rw [← qPoch_evalR]; exact qPoch_evalR_pos s m hs hr0 hr1
private lemma qPochR_Icc_eq (s a b : ℕ) (h : a ≤ b) (r : ℝ) :
    ∏ i ∈ Finset.Icc 1 b, (1 - r ^ (s * i)) =
    (∏ i ∈ Finset.Icc 1 a, (1 - r ^ (s * i))) * ∏ i ∈ Finset.Icc (a + 1) b, (1 - r ^ (s * i)) := by
  rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x h1 h2 => by simp at h1 h2; omega)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
private lemma qPochR_plus_eq (s m : ℕ) (h : 1 ≤ m) (r : ℝ) :
    ∏ i ∈ Finset.Icc 1 m, (1 + r ^ (s * i)) =
    (∏ i ∈ Finset.Icc 1 (m - 1), (1 + r ^ (s * i))) * (1 + r ^ (s * m)) := by
  have := Finset.prod_Icc_succ_top (f := fun i => 1 + r ^ (s * i)) (by omega : 1 ≤ m - 1 + 1)
  simpa [show m - 1 + 1 = m by omega] using this
private lemma qPoch3_div_qPoch1_R (a b : ℕ) (h : a ≤ b) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∏ k ∈ Finset.Icc (a + 1) b, (1 + r ^ k + r ^ (2 * k)) =
    ((∏ i ∈ Finset.Icc 1 b, (1 - r ^ (3 * i))) * (∏ i ∈ Finset.Icc 1 a, (1 - r ^ i))) /
    ((∏ i ∈ Finset.Icc 1 a, (1 - r ^ (3 * i))) * (∏ i ∈ Finset.Icc 1 b, (1 - r ^ i))) := by
  have h0 := congr_arg (Polynomial.eval₂ (Int.castRingHom ℝ) r) (qPoch3_mul_qPoch1_eq a b h)
  simp only [Polynomial.eval₂_mul, qPoch_evalR, Nat.one_mul] at h0
  have hp : (∏ k ∈ Finset.Icc (a + 1) b, (1 + (Polynomial.X : Polynomial ℤ) ^ k + Polynomial.X ^ (2 * k))).eval₂
      (Int.castRingHom ℝ) r = ∏ k ∈ Finset.Icc (a + 1) b, (1 + r ^ k + r ^ (2 * k)) := by
    have hm : ∀ (s : Finset ℕ) (g : ℕ → Polynomial ℤ),
        (∏ k ∈ s, g k).eval₂ (Int.castRingHom ℝ) r = ∏ k ∈ s, (g k).eval₂ (Int.castRingHom ℝ) r :=
      fun s g => map_prod (Polynomial.eval₂RingHom (Int.castRingHom ℝ) r) g s
    rw [hm]
    simp [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X_pow]
  rw [hp] at h0
  have hne : (∏ i ∈ Finset.Icc 1 a, (1 - r ^ (3 * i))) * (∏ i ∈ Finset.Icc 1 b, (1 - r ^ i)) ≠ 0 :=
    mul_ne_zero (qPochR_pos 3 a (by norm_num) hr0 hr1).ne'
      (by simpa [Nat.one_mul] using (qPochR_pos 1 b one_pos hr0 hr1).ne')
  rw [eq_div_iff hne]; linarith
private lemma qPoch1_div_qPoch3_R (a b : ℕ) (h : b ≤ a) {r : ℝ} (hr0 : 0 < r) (_hr1 : r < 1) :
    ∏ k ∈ (Finset.Icc (b + 1) a).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k) =
    ((∏ i ∈ Finset.Icc 1 a, (1 + r ^ i)) * (∏ i ∈ Finset.Icc 1 (b / 3), (1 + r ^ (3 * i)))) /
    ((∏ i ∈ Finset.Icc 1 (a / 3), (1 + r ^ (3 * i))) * (∏ i ∈ Finset.Icc 1 b, (1 + r ^ i))) := by
  have hne : (∏ i ∈ Finset.Icc 1 (a / 3), (1 + r ^ (3 * i))) * (∏ i ∈ Finset.Icc 1 b, (1 + r ^ i)) ≠ 0 :=
    mul_ne_zero (Finset.prod_pos fun _ _ => by positivity).ne' (Finset.prod_pos fun _ _ => by positivity).ne'
  rw [eq_div_iff hne]
  have h0 := congr_arg (Polynomial.eval₂ (Int.castRingHom ℝ) (-r)) (qPoch1_mul_qPoch3_div_eq a b h)
  have hev : ∀ s m, (qPoch s m).eval₂ (Int.castRingHom ℝ) (-r) =
      ∏ i ∈ Finset.Icc 1 m, (1 - (-r) ^ (s * i)) := fun s m => qPoch_evalR s m (-r)
  clear h0 hev hne
  induction h with
  | refl => simp [mul_comm]
  | @step m hm ih =>
    have hsplit : (Finset.Icc (b + 1) (m + 1)).filter (fun k => ¬ 3 ∣ k) =
        if ¬ 3 ∣ (m + 1) then insert (m + 1) ((Finset.Icc (b + 1) m).filter (fun k => ¬ 3 ∣ k))
        else (Finset.Icc (b + 1) m).filter (fun k => ¬ 3 ∣ k) := by
      ext k; by_cases h3 : 3 ∣ (m + 1)
      · rw [if_neg (not_not.mpr h3)]; simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨⟨a1, a2⟩, nd⟩ => ⟨⟨a1, by rcases eq_or_lt_of_le a2 with rfl | hlt; exact absurd h3 nd; omega⟩, nd⟩,
          fun ⟨⟨a1, a2⟩, nd⟩ => ⟨⟨a1, by omega⟩, nd⟩⟩
      · rw [if_pos h3]; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨⟨a1, a2⟩, nd⟩ => by rcases eq_or_lt_of_le a2 with rfl | hlt; exact Or.inl rfl; exact Or.inr ⟨⟨a1, by omega⟩, nd⟩,
          fun hh => by rcases hh with rfl | ⟨⟨a1, a2⟩, nd⟩; exact ⟨⟨Nat.succ_le_succ hm, le_rfl⟩, h3⟩; exact ⟨⟨a1, by omega⟩, nd⟩⟩
    rw [hsplit]
    by_cases h3 : 3 ∣ (m + 1)
    · rw [if_neg (not_not.mpr h3), show (m + 1) / 3 = m / 3 + 1 by omega,
        Finset.prod_Icc_succ_top (by omega : 1 ≤ m / 3 + 1),
        Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1),
        show 3 * (m / 3 + 1) = m + 1 by omega]
      linear_combination ih * (1 + r ^ (m + 1))
    · rw [if_pos h3, Finset.prod_insert (by simp), show (m + 1) / 3 = m / 3 by omega,
        Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
      linear_combination ih * (1 + r ^ (m + 1))
private lemma tildeD1_closed (n j : ℕ) (h1 : 3 * j + 1 < n) (h2 : 6 * j + 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    tildeD n j r =
      r ^ (3 * j * j + 3 * j) *
      ((∏ i ∈ Finset.Icc 1 (n - 3 * j - 1), (1 - r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (3 * j + 1), (1 - r ^ i))) /
      ((∏ i ∈ Finset.Icc 1 (n - 3 * j - 1), (1 - r ^ i)) *
       (∏ i ∈ Finset.Icc 1 (2 * j + 1), (1 - r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 j, (1 - r ^ (3 * i)))) *
      (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) := by
  rw [tildeD, if_pos h1, if_pos h2]
  have hq3 := qPoch3_div_qPoch1_R (3 * j + 1) (n - 3 * j - 1) (by omega) hr0 hr1
  rw [show 3 * j + 1 + 1 = 3 * j + 2 by omega] at hq3
  have hqB := qBinom_comp_X3_evalR (3 * j + 1) j (by omega) hr0 hr1
  have hsplit := qPochR_Icc_eq 3 (2 * j + 1) (3 * j + 1) (by omega) r
  rw [show 3 * j + 1 - j + 1 = 2 * j + 2 by omega] at hqB
  rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega] at hsplit
  rw [hq3, hqB]
  have hne1 := (qPochR_pos 3 (3 * j + 1) (by norm_num) hr0 hr1).ne'
  have hne2 : (∏ i ∈ Finset.Icc 1 (n - 3 * j - 1), (1 - r ^ i)) ≠ 0 := by
    simpa [Nat.one_mul] using (qPochR_pos 1 (n - 3 * j - 1) one_pos hr0 hr1).ne'
  have hne3 := (qPochR_pos 3 (2 * j + 1) (by norm_num) hr0 hr1).ne'
  have hne4 := (qPochR_pos 3 j (by norm_num) hr0 hr1).ne'
  have hqB_eq : (∏ i ∈ Finset.Icc (2 * j + 2) (3 * j + 1), (1 - r ^ (3 * i))) /
      (∏ i ∈ Finset.Icc 1 j, (1 - r ^ (3 * i))) =
      (∏ i ∈ Finset.Icc 1 (3 * j + 1), (1 - r ^ (3 * i))) /
      ((∏ i ∈ Finset.Icc 1 (2 * j + 1), (1 - r ^ (3 * i))) * ∏ i ∈ Finset.Icc 1 j, (1 - r ^ (3 * i))) := by
    rw [hsplit]; field_simp [hne3, hne4]
  rw [hqB_eq]
  field_simp [hne1, hne2, hne3, hne4]
private lemma prod_Icc_split {M : Type*} [CommMonoid M] (f : ℕ → M) {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) :
    ∏ k ∈ Finset.Icc a c, f k = (∏ k ∈ Finset.Icc a b, f k) * ∏ k ∈ Finset.Icc (b + 1) c, f k := by
  rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x h1 h2 => by simp at h1 h2; omega)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
private lemma tildeD2_closed (n j : ℕ) (h1 : 3 * j + 1 < n) (h2 : ¬ 6 * j + 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    tildeD n j r =
      r ^ (3 * j * j + 3 * j) *
      ((∏ i ∈ Finset.Icc 1 (n - j - 1), (1 + r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 ((n - 1) / 3 - j), (1 + r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 ((n - 1) / 3 + j + 1), (1 - r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (3 * j + 1), (1 + r ^ i))) /
      ((∏ i ∈ Finset.Icc 1 ((n - 1) / 3 + j + 1), (1 + r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 ((n - 1) / 3 - j), (1 - r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (2 * j + 1), (1 - r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 j, (1 + r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (n - 3 * j - 1), (1 + r ^ i))) := by
  set K := (n - 1) / 3
  rw [tildeD, if_pos h1, if_neg h2]; dsimp only
  have hqB := qBinom_comp_X3_evalR (K + j + 1) (2 * j + 1) (by omega) hr0 hr1
  have hqB_sp := qPochR_Icc_eq 3 (K - j) (K + j + 1) (by omega) r
  rw [show K + j + 1 - (2 * j + 1) = K - j by omega] at hqB
  have hP3_sp : ∏ i ∈ Finset.Icc 1 (n - j - 1), (1 + r ^ (3 * i)) =
      (∏ i ∈ Finset.Icc 1 (K + j + 1), (1 + r ^ (3 * i))) *
      ∏ i ∈ Finset.Icc (K + j + 2) (n - j - 1), (1 + r ^ (3 * i)) := by
    have := prod_Icc_split (fun i => 1 + r ^ (3 * i)) (a := 1) (b := K + j + 1) (c := n - j - 1) (by omega) (by omega)
    simpa [show K + j + 1 + 1 = K + j + 2 by omega] using this
  have hq1 := qPoch1_div_qPoch3_R (3 * j + 1) (n - 3 * j - 1) (by omega) hr0 hr1
  rw [show n - 3 * j - 1 + 1 = n - 3 * j by omega,
    show (3 * j + 1) / 3 = j by omega, show (n - 3 * j - 1) / 3 = K - j by omega] at hq1
  rw [hqB, hq1]
  have hp_pos : ∀ s m, (∏ i ∈ Finset.Icc 1 m, (1 + r ^ (s * i))) ≠ 0 :=
    fun s m => (Finset.prod_pos fun _ _ => by positivity).ne'
  have hq_pos : ∀ s m, 0 < s → (∏ i ∈ Finset.Icc 1 m, (1 - r ^ (s * i))) ≠ 0 :=
    fun s m hs => (qPochR_pos s m hs hr0 hr1).ne'
  field_simp [hq_pos 3 (K - j) (by norm_num), hq_pos 3 (2 * j + 1) (by norm_num),
    hp_pos 3 (K + j + 1), hp_pos 3 j, hp_pos 1 (n - 3 * j - 1)]
  rw [hqB_sp, hP3_sp]; ring
private lemma tildeE1_eq_mul_tildeD1 (n j : ℕ) (h1 : 3 * j + 1 < n) (h2 : 6 * j + 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    tildeE n j r = tildeD n j r * ((1 - r ^ 3) / (1 - r ^ (9 * j + 3))) * ((1 - r ^ (6 * j + 1)) / (1 - r)) := by
  rw [tildeE, tildeD, if_pos h1, if_pos h2, if_pos h1, if_pos h2,
    qFC_comp_X3_evalR j hr0 hr1, geom_sum_evalR (6 * j + 1) hr1.ne]
  ring
private lemma tildeE2_closed (n j : ℕ) (h1 : 3 * j + 1 < n) (h2 : ¬ 6 * j + 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (_hr1 : r < 1) :
    tildeE n j r = tildeD n j r * ((1 + r) / (1 + r ^ (3 * j + 1))) := by
  rw [tildeE, tildeD, if_pos h1, if_neg h2, if_pos h1, if_neg h2]; dsimp only
  have hsplit : (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬ 3 ∣ k) =
      insert (3 * j + 1) ((Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬ 3 ∣ k)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    have hnd : ¬ 3 ∣ (3 * j + 1) := by omega
    exact ⟨fun ⟨⟨a1, a2⟩, nd⟩ => by rcases eq_or_lt_of_le a2 with rfl | hlt; exact Or.inl rfl; exact Or.inr ⟨⟨a1, by omega⟩, nd⟩,
      fun hh => by rcases hh with rfl | ⟨⟨a1, a2⟩, nd⟩; exact ⟨⟨by omega, le_rfl⟩, hnd⟩; exact ⟨⟨a1, by omega⟩, nd⟩⟩
  rw [hsplit, Finset.prod_insert (by simp)]
  have hne : (1 + r ^ (3 * j + 1) : ℝ) ≠ 0 := by positivity
  field_simp [hne]
private lemma ratio1_tailD_le (j : ℕ) (hj : 1 ≤ j) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    r ^ (3 * j + 3 / 2 : ℝ) * ((1 - r ^ (3 * j - 1)) * (1 - r ^ (3 * j + 1))) /
      ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3))) ≤
    ((3 * j - 1 : ℝ) * (3 * j + 1)) / (18 * j * (2 * j + 1)) := by
  have s1 := rpow_sinh_ratio_le_nat hr0 hr1 (a := 3 * j - 1) (b := 6 * j) (by omega) (by omega)
  have s2 := rpow_sinh_ratio_le_nat hr0 hr1 (a := 3 * j + 1) (b := 6 * j + 3) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ 3 * j)] at s1
  push_cast at s1 s2
  have hexp : r ^ (3 * j + 3 / 2 : ℝ) =
      r ^ (((6 * j : ℝ) - (3 * j - 1 : ℝ)) / 2) * r ^ (((6 * j + 3 : ℝ) - (3 * j + 1 : ℝ)) / 2) := by
    rw [← Real.rpow_add hr0]; congr 1; ring
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hmul := mul_le_mul s1 s2
    (div_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)))
      (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)))
    (div_nonneg (by linarith) (by linarith))
  have h1 : (6 * j : ℝ) ≠ 0 := by linarith
  have h2 : (6 * j + 3 : ℝ) ≠ 0 := by linarith
  have h3 : (18 * j * (2 * j + 1) : ℝ) ≠ 0 := by positivity
  calc r ^ (3 * j + 3 / 2 : ℝ) * ((1 - r ^ (3 * j - 1)) * (1 - r ^ (3 * j + 1))) /
        ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))
      = (r ^ (((6 * j : ℝ) - (3 * j - 1 : ℝ)) / 2) * (1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) *
        (r ^ (((6 * j + 3 : ℝ) - (3 * j + 1 : ℝ)) / 2) * (1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3))) := by
        rw [div_mul_div_comm, hexp]; ring
    _ ≤ ((3 * j - 1 : ℝ) / (6 * j)) * ((3 * j + 1 : ℝ) / (6 * j + 3)) := hmul
    _ = ((3 * j - 1 : ℝ) * (3 * j + 1)) / (18 * j * (2 * j + 1)) := by
        field_simp [h1, h2, h3]; ring
private lemma tildeD_step1_le (n j : ℕ) (hj : 1 ≤ j) (h2 : 6 * j + 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    tildeD n j r ≤ tildeD n (j - 1) r *
      (r ^ (6 * j) * ((1 - r ^ (3 * j - 1)) * (1 - r ^ (3 * j + 1)) /
        ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3))))) := by
  have h1j : 3 * j + 1 < n := by omega
  have h1p : 3 * (j - 1) + 1 < n := by omega
  have h2p : 6 * (j - 1) + 2 ≤ n := by omega
  have hpos_p := tildeD_evalR_pos n (j - 1) h1p hr0 hr1
  have hp1 := qPochR_Icc_eq 3 (n - 3 * j - 1) (n - 3 * (j - 1) - 1) (by omega) r
  have hp2 := qPochR_Icc_eq 1 (3 * (j - 1) + 1) (3 * j + 1) (by omega) r
  have hp3 := qPochR_Icc_eq 1 (n - 3 * j - 1) (n - 3 * (j - 1) - 1) (by omega) r
  have hp4 := qPochR_Icc_eq 3 (2 * (j - 1) + 1) (2 * j + 1) (by omega) r
  have hp5 := qPochR_Icc_eq 3 (j - 1) j (by omega) r
  simp only [Nat.one_mul] at hp2 hp3
  have hexp : r ^ (3 * j * j + 3 * j) = r ^ (6 * j) * r ^ (3 * (j - 1) * (j - 1) + 3 * (j - 1)) := by
    rw [← pow_add]; congr 1; zify [hj]; ring
  have h3a : Finset.Icc (n - 3 * j - 1 + 1) (n - 3 * (j - 1) - 1) = {n - 3 * j, n - 3 * j + 1, n - 3 * j + 2} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have h3b : Finset.Icc (3 * (j - 1) + 1 + 1) (3 * j + 1) = {3 * j - 1, 3 * j, 3 * j + 1} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have h3c : Finset.Icc (2 * (j - 1) + 1 + 1) (2 * j + 1) = {2 * j, 2 * j + 1} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have h3d : Finset.Icc (j - 1 + 1) j = {j} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
  have h3_shift : (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) * (1 + r ^ (3 * (n - j))) =
      (1 + r ^ (3 * (n - 3 * j))) * (1 + r ^ (3 * (n - 3 * j + 1))) * (1 + r ^ (3 * (n - 3 * j + 2))) *
      ∏ k ∈ Finset.Icc (n - 3 * (j - 1)) (n - (j - 1) - 1), (1 + r ^ (3 * k)) := by
    have hL : (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) * (1 + r ^ (3 * (n - j))) =
        ∏ k ∈ Finset.Icc (n - 3 * j) (n - j), (1 + r ^ (3 * k)) := by
      have h := Finset.prod_Icc_succ_top (f := fun k => 1 + r ^ (3 * k)) (by omega : n - 3 * j ≤ n - j - 1 + 1)
      simpa [show n - j - 1 + 1 = n - j by omega] using h.symm
    rw [hL, show n - (j - 1) - 1 = n - j by omega]
    have hsp : Finset.Icc (n - 3 * j) (n - j) =
        {n - 3 * j, n - 3 * j + 1, n - 3 * j + 2} ∪ Finset.Icc (n - 3 * (j - 1)) (n - j) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hsp, Finset.prod_union (Finset.disjoint_left.mpr fun x h1 h2 => by simp at h1 h2; omega)]
    repeat rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    rw [Finset.prod_singleton]; ring
  rw [h3a] at hp1 hp3; rw [h3b] at hp2; rw [h3c] at hp4; rw [h3d] at hp5
  repeat rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)] at hp1 hp3 hp2
  rw [Finset.prod_singleton] at hp1 hp3 hp2
  rw [Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton] at hp4
  rw [Finset.prod_singleton] at hp5
  have hcyc : ∀ k : ℕ, (1 - r ^ (3 * k)) = (1 - r ^ k) * (1 + r ^ k + r ^ (2 * k)) := fun k => by
    rw [show 3 * k = k * 3 by ring, show 2 * k = k * 2 by ring, pow_mul, pow_mul]; ring
  have hne : ∀ s m, 0 < s → (∏ i ∈ Finset.Icc 1 m, (1 - r ^ (s * i))) ≠ 0 :=
    fun s m hs => (qPochR_pos s m hs hr0 hr1).ne'
  have hsne : ∀ k, 0 < k → 1 - r ^ k ≠ 0 := fun k hk => (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))).ne'
  have hfac_eq : tildeD n j r = tildeD n (j - 1) r *
      (((1 + r ^ (3 * (n - 3 * j))) * (1 + r ^ (3 * (n - 3 * j + 1))) * (1 + r ^ (3 * (n - 3 * j + 2)))) /
       ((1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
        (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
        (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2))) *
        (1 + r ^ (3 * (n - j))))) *
      (r ^ (6 * j) * ((1 - r ^ (3 * j - 1)) * (1 - r ^ (3 * j + 1)) /
        ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3))))) := by
    rw [tildeD1_closed n j h1j h2 hr0 hr1, tildeD1_closed n (j - 1) h1p h2p hr0 hr1,
      hexp, hp1, hp2, hp3, hp4, hp5,
      hcyc (n - 3 * j), hcyc (n - 3 * j + 1), hcyc (n - 3 * j + 2),
      show 3 * (2 * j) = 6 * j by ring, show 3 * (2 * j + 1) = 6 * j + 3 by ring]
    have hdiv_shift : (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 + r ^ (3 * k))) =
        (1 + r ^ (3 * (n - 3 * j))) * (1 + r ^ (3 * (n - 3 * j + 1))) * (1 + r ^ (3 * (n - 3 * j + 2))) *
        (∏ k ∈ Finset.Icc (n - 3 * (j - 1)) (n - (j - 1) - 1), (1 + r ^ (3 * k))) / (1 + r ^ (3 * (n - j))) := by
      rw [eq_div_iff (by positivity)]; exact h3_shift
    rw [hdiv_shift]
    field_simp [hne 1 (n - 3 * j - 1) one_pos, hne 3 (2 * (j - 1) + 1) (by norm_num),
      hne 3 (j - 1) (by norm_num),
      hsne (n - 3 * j) (by omega), hsne (n - 3 * j + 1) (by omega), hsne (n - 3 * j + 2) (by omega),
      hsne (3 * j) (by omega), hsne (6 * j) (by omega), hsne (6 * j + 3) (by omega),
      (by positivity : 1 + r ^ (3 * (n - j)) ≠ 0),
      (by positivity : 1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j)) ≠ 0),
      (by positivity : 1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1)) ≠ 0),
      (by positivity : 1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2)) ≠ 0)]
  have hhead :
      ((1 + r ^ (3 * (n - 3 * j))) * (1 + r ^ (3 * (n - 3 * j + 1))) * (1 + r ^ (3 * (n - 3 * j + 2)))) /
      ((1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
       (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
       (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2))) *
       (1 + r ^ (3 * (n - j)))) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hc : ∀ k, 1 + r ^ (3 * k) ≤ 1 + r ^ k + r ^ (2 * k) := fun k => by
      have : r ^ (3 * k) ≤ r ^ k := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
      linarith [pow_nonneg hr0.le (2 * k)]
    calc _ ≤ (1 + r ^ (n - 3 * j) + r ^ (2 * (n - 3 * j))) *
              (1 + r ^ (n - 3 * j + 1) + r ^ (2 * (n - 3 * j + 1))) *
              (1 + r ^ (n - 3 * j + 2) + r ^ (2 * (n - 3 * j + 2))) * 1 := by
          rw [mul_one]
          exact mul_le_mul (mul_le_mul (hc _) (hc _) (by positivity) (by positivity)) (hc _)
            (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hr0.le (3 * (n - j))]) (by positivity)
  rw [hfac_eq]
  have ht_nn : 0 ≤ r ^ (6 * j) * ((1 - r ^ (3 * j - 1)) * (1 - r ^ (3 * j + 1)) /
      ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) :=
    mul_nonneg (pow_nonneg hr0.le _) (div_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))
      (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)))
      (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))
        (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))))
  calc tildeD n (j - 1) r * _ * _ ≤ tildeD n (j - 1) r * 1 * _ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhead hpos_p.le) ht_nn
    _ = _ := by ring
theorem tildeD_ratio1 (n j : ℕ) (hj : 1 ≤ j) (h2 : 6 * j + 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    tildeD n j r / tildeD n (j - 1) r ≤
    ((3 * j - 1 : ℝ) * (3 * j + 1)) / (18 * j * (2 * j + 1)) := by
  have hpos_p := tildeD_evalR_pos n (j - 1) (by omega) hr0 hr1
  rw [div_le_iff₀ hpos_p]
  have hD := tildeD_step1_le n j hj h2 hr0 hr1
  have htail := ratio1_tailD_le j hj hr0 hr1
  have hrpow : r ^ (6 * j) ≤ r ^ (3 * j + 3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast]
    have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)
  have hpos_t : 0 ≤ (1 - r ^ (3 * j - 1)) * (1 - r ^ (3 * j + 1)) /
      ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3))) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))
      (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)))
      (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))
        (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)))
  have hfac : r ^ (6 * j) * ((1 - r ^ (3 * j - 1)) * (1 - r ^ (3 * j + 1)) /
        ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) ≤
      ((3 * j - 1 : ℝ) * (3 * j + 1)) / (18 * j * (2 * j + 1)) := by
    calc _ ≤ r ^ (3 * j + 3 / 2 : ℝ) * ((1 - r ^ (3 * j - 1)) * (1 - r ^ (3 * j + 1)) /
              ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) := mul_le_mul_of_nonneg_right hrpow hpos_t
      _ = r ^ (3 * j + 3 / 2 : ℝ) * ((1 - r ^ (3 * j - 1)) * (1 - r ^ (3 * j + 1))) /
            ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3))) := by ring
      _ ≤ _ := htail
  calc tildeD n j r ≤ tildeD n (j - 1) r * _ := hD
    _ = _ * tildeD n (j - 1) r := mul_comm _ _
    _ ≤ _ * tildeD n (j - 1) r := mul_le_mul_of_nonneg_right hfac hpos_p.le
theorem tildeE_ratio1 (n j : ℕ) (hj : 1 ≤ j) (h2 : 6 * j + 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    tildeE n j r / tildeE n (j - 1) r ≤
    (if j = 1 then r ^ (-3 : ℝ) else 1) *
      (((3 * j - 1 : ℝ) * (3 * j - 2) * (6 * j + 1)) / (18 * j * (2 * j + 1) * (6 * j - 5))) := by
  have h1j : 3 * j + 1 < n := by omega
  have h1p : 3 * (j - 1) + 1 < n := by omega
  have h2p : 6 * (j - 1) + 2 ≤ n := by omega
  have hpos_p := tildeE_evalR_pos n (j - 1) h1p hr0 hr1
  have hDpos_p := tildeD_evalR_pos n (j - 1) h1p hr0 hr1
  rw [div_le_iff₀ hpos_p, tildeE1_eq_mul_tildeD1 n j h1j h2 hr0 hr1,
    tildeE1_eq_mul_tildeD1 n (j - 1) h1p h2p hr0 hr1]
  have h9 : 9 * (j - 1) + 3 = 9 * j - 6 := by omega
  have h6 : 6 * (j - 1) + 1 = 6 * j - 5 := by omega
  rw [h9, h6]
  have hhead_pos : 0 < 1 - r ^ 3 := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by norm_num))
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h9a_pos : 0 < 1 - r ^ (9 * j - 6) := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))
  have h9b_pos : 0 < 1 - r ^ (9 * j + 3) := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))
  have h6a_pos : 0 < 1 - r ^ (6 * j - 5) := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))
  have h6b_pos : 0 < 1 - r ^ (6 * j + 1) := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))
  have hD_step := tildeD_step1_le n j hj h2 hr0 hr1
  have h1 := mul_le_mul_of_nonneg_right hD_step
    (mul_nonneg (div_nonneg hhead_pos.le h9b_pos.le) (div_nonneg h6b_pos.le h1r_pos.le))
  rw [mul_comm _ (tildeD n (j - 1) r * ((1 - r ^ 3) / (1 - r ^ (9 * j - 6))) * ((1 - r ^ (6 * j - 5)) / (1 - r)))]
  rw [mul_assoc (tildeD n j r)]
  refine le_trans h1 ?_
  have hEfac : tildeD n (j - 1) r * (r ^ (6 * j) * ((1 - r ^ (3 * j - 1)) * (1 - r ^ (3 * j + 1)) /
        ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3))))) *
        ((1 - r ^ 3) / (1 - r ^ (9 * j + 3)) * ((1 - r ^ (6 * j + 1)) / (1 - r))) =
      tildeD n (j - 1) r * ((1 - r ^ 3) / (1 - r ^ (9 * j - 6))) * ((1 - r ^ (6 * j - 5)) / (1 - r)) *
        (r ^ (6 * j) * ((1 - r ^ (3 * j - 1)) * (1 - r ^ (3 * j + 1)) /
          ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) *
          ((1 - r ^ (9 * j - 6)) / (1 - r ^ (9 * j + 3))) *
          ((1 - r ^ (6 * j + 1)) / (1 - r ^ (6 * j - 5)))) := by
    field_simp [h9a_pos.ne', h9b_pos.ne', h6a_pos.ne', h1r_pos.ne']
  rw [hEfac]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg hDpos_p.le (div_nonneg hhead_pos.le h9a_pos.le))
    (div_nonneg h6a_pos.le h1r_pos.le))
  have s1 := rpow_sinh_ratio_le_nat hr0 hr1 (a := 3 * j - 1) (b := 6 * j) (by omega) (by omega)
  have s2 := rpow_sinh_ratio_le_nat hr0 hr1 (a := 3 * j + 1) (b := 6 * j + 3) (by omega) (by omega)
  have s3 := rpow_sinh_ratio_le_nat hr0 hr1 (a := 9 * j - 6) (b := 9 * j + 3) (by omega) (by omega)
  have s4 := one_sub_pow_div_antitone hr0 hr1 (a := 6 * j - 5) (b := 6 * j + 1) (by omega) (by omega)
  have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have s4' : (1 - r ^ (6 * j + 1)) / (1 - r ^ (6 * j - 5)) ≤ (6 * j + 1 : ℝ) / (6 * j - 5 : ℝ) := by
    rw [div_le_div_iff₀ h6a_pos (by linarith)]
    rw [Nat.cast_sub (by omega : 5 ≤ 6 * j)] at s4
    push_cast at s4
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at s4
    linarith
  have hexp_le : r ^ (6 * j) ≤ (if j = 1 then r ^ (-3 : ℝ) else 1) *
      r ^ (((6 * j : ℝ) - (3 * j - 1 : ℝ)) / 2) *
      r ^ (((6 * j + 3 : ℝ) - (3 * j + 1 : ℝ)) / 2) *
      r ^ (((9 * j + 3 : ℝ) - (9 * j - 6 : ℝ)) / 2) := by
    rw [← Real.rpow_natCast]
    by_cases hj1 : j = 1
    · subst hj1; rw [if_pos rfl, ← Real.rpow_add hr0, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by norm_num)
    · rw [if_neg hj1, one_mul, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
      have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)
  have hsnn : ∀ k : ℕ, 0 ≤ 1 - r ^ k := fun k => sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)
  have hprod_nn : 0 ≤ ((1 - r ^ (3 * j - 1)) * (1 - r ^ (3 * j + 1)) /
      ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) *
      ((1 - r ^ (9 * j - 6)) / (1 - r ^ (9 * j + 3))) *
      ((1 - r ^ (6 * j + 1)) / (1 - r ^ (6 * j - 5))) :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (hsnn _) (hsnn _)) (mul_nonneg (hsnn _) (hsnn _)))
      (div_nonneg (hsnn _) (hsnn _))) (div_nonneg (hsnn _) (hsnn _))
  calc r ^ (6 * j) * ((1 - r ^ (3 * j - 1)) * (1 - r ^ (3 * j + 1)) /
          ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) *
        ((1 - r ^ (9 * j - 6)) / (1 - r ^ (9 * j + 3))) *
        ((1 - r ^ (6 * j + 1)) / (1 - r ^ (6 * j - 5)))
      = r ^ (6 * j) * (((1 - r ^ (3 * j - 1)) * (1 - r ^ (3 * j + 1)) /
          ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) *
          ((1 - r ^ (9 * j - 6)) / (1 - r ^ (9 * j + 3))) *
          ((1 - r ^ (6 * j + 1)) / (1 - r ^ (6 * j - 5)))) := by ring
    _ ≤ ((if j = 1 then r ^ (-3 : ℝ) else 1) *
          r ^ (((6 * j : ℝ) - (3 * j - 1 : ℝ)) / 2) *
          r ^ (((6 * j + 3 : ℝ) - (3 * j + 1 : ℝ)) / 2) *
          r ^ (((9 * j + 3 : ℝ) - (9 * j - 6 : ℝ)) / 2)) *
        (((1 - r ^ (3 * j - 1)) * (1 - r ^ (3 * j + 1)) /
          ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) *
          ((1 - r ^ (9 * j - 6)) / (1 - r ^ (9 * j + 3))) *
          ((1 - r ^ (6 * j + 1)) / (1 - r ^ (6 * j - 5)))) := mul_le_mul_of_nonneg_right hexp_le hprod_nn
    _ = (if j = 1 then r ^ (-3 : ℝ) else 1) *
          ((r ^ (((6 * j : ℝ) - (3 * j - 1 : ℝ)) / 2) * (1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) *
           (r ^ (((6 * j + 3 : ℝ) - (3 * j + 1 : ℝ)) / 2) * (1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3))) *
           (r ^ (((9 * j + 3 : ℝ) - (9 * j - 6 : ℝ)) / 2) * (1 - r ^ (9 * j - 6)) / (1 - r ^ (9 * j + 3))) *
           ((1 - r ^ (6 * j + 1)) / (1 - r ^ (6 * j - 5)))) := by
        have hd6 : (1 - r ^ (6 * j) : ℝ) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))).ne'
        have hd63 : (1 - r ^ (6 * j + 3) : ℝ) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))).ne'
        field_simp [hd6, hd63, h9b_pos.ne', h6a_pos.ne']
    _ ≤ (if j = 1 then r ^ (-3 : ℝ) else 1) *
          (((3 * j - 1 : ℝ) / (6 * j)) * ((3 * j + 1 : ℝ) / (6 * j + 3)) *
           ((9 * j - 6 : ℝ) / (9 * j + 3)) * ((6 * j + 1 : ℝ) / (6 * j - 5))) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 3 * j)] at s1
        rw [Nat.cast_sub (by omega : 6 ≤ 9 * j)] at s3
        push_cast at s1 s2 s3
        have hp1 : 0 ≤ if j = 1 then r ^ (-3 : ℝ) else 1 := by split_ifs <;> positivity
        have t1 : (r ^ (((6 * j : ℝ) - (3 * j - 1 : ℝ)) / 2) * (1 - r ^ (3 * j - 1)) / (1 - r ^ (6 * j))) ≤
            (3 * j - 1 : ℝ) / (6 * j) := s1
        have t2 : (r ^ (((6 * j + 3 : ℝ) - (3 * j + 1 : ℝ)) / 2) * (1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3))) ≤
            (3 * j + 1 : ℝ) / (6 * j + 3) := s2
        have t3 : (r ^ (((9 * j + 3 : ℝ) - (9 * j - 6 : ℝ)) / 2) * (1 - r ^ (9 * j - 6)) / (1 - r ^ (9 * j + 3))) ≤
            (9 * j - 6 : ℝ) / (9 * j + 3) := s3
        have hn1 : 0 ≤ r ^ (((6 * j + 3 : ℝ) - (3 * j + 1 : ℝ)) / 2) * (1 - r ^ (3 * j + 1)) / (1 - r ^ (6 * j + 3)) :=
          div_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (hsnn _)) (hsnn _)
        have hn2 : 0 ≤ r ^ (((9 * j + 3 : ℝ) - (9 * j - 6 : ℝ)) / 2) * (1 - r ^ (9 * j - 6)) / (1 - r ^ (9 * j + 3)) :=
          div_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) (hsnn _)) (hsnn _)
        have hn3 : 0 ≤ (1 - r ^ (6 * j + 1)) / (1 - r ^ (6 * j - 5)) := div_nonneg (hsnn _) (hsnn _)
        have m1 := mul_le_mul t1 t2 hn1 (div_nonneg (by linarith) (by linarith))
        have m2 := mul_le_mul m1 t3 hn2 (mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith)))
        have m3 := mul_le_mul m2 s4' hn3 (mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith))
          (div_nonneg (by linarith) (by linarith))) (div_nonneg (by linarith) (by linarith)))
        exact mul_le_mul_of_nonneg_left m3 hp1
    _ = (if j = 1 then r ^ (-3 : ℝ) else 1) *
          (((3 * j - 1 : ℝ) * (3 * j - 2) * (6 * j + 1)) / (18 * j * (2 * j + 1) * (6 * j - 5))) := by
        have hd1 : (6 * j : ℝ) ≠ 0 := by linarith
        have hd2 : (6 * j + 3 : ℝ) ≠ 0 := by linarith
        have hd3 : (9 * j + 3 : ℝ) ≠ 0 := by linarith
        have hd4 : (6 * j - 5 : ℝ) ≠ 0 := by linarith
        have hd5 : (18 * j * (2 * j + 1) * (6 * j - 5) : ℝ) ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)) hd4
        field_simp [hd1, hd2, hd3, hd4, hd5]; ring
private lemma ratio_swap_ge_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    1 ≤ ((1 - r ^ b) / (1 + r ^ b)) * ((1 + r ^ a) / (1 - r ^ a)) := by
  have hb : r ^ b ≤ r ^ a := pow_le_pow_of_le_one hr0.le hr1.le hab
  have hda : 0 < 1 - r ^ a := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))
  rw [div_mul_div_comm, one_le_div (by positivity)]
  nlinarith [pow_nonneg hr0.le a, pow_nonneg hr0.le b]
private lemma plus_over_minus_ge_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {a : ℕ} (ha : 0 < a) :
    1 ≤ (1 + r ^ a) / (1 - r ^ a) := by
  have hda : 0 < 1 - r ^ a := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))
  rw [one_le_div hda]; linarith [pow_nonneg hr0.le a]
private lemma tildeD2_aux_fac_ge_one (n j : ℕ) (h1 : 3 * j + 1 < n) (h2 : 6 * j + 2 ≤ n)
    (hj_max : n < 6 * (j + 1) + 2) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let K := (n - 1) / 3
    1 ≤ (∏ k ∈ Finset.Icc (K + j + 2) (n - 3 * j - 1), ((1 - r ^ (3 * k)) / (1 + r ^ (3 * k)))) *
        (∏ u ∈ Finset.Icc (j + 1) (K - j), ((1 - r ^ (3 * u)) / (1 + r ^ (3 * u)))) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ((1 + r ^ k) / (1 - r ^ k))) := by
  dsimp only; set K := (n - 1) / 3
  let fm : ℕ → ℝ := fun k => (1 - r ^ k) / (1 + r ^ k)
  let fp : ℕ → ℝ := fun k => (1 + r ^ k) / (1 - r ^ k)
  have hinv : ∀ k, 0 < k → fm k * fp k = 1 := fun k hk => by
    dsimp only [fm, fp]
    have hd : 1 - r ^ k ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))).ne'
    have hp : 1 + r ^ k ≠ 0 := by positivity
    field_simp [hd, hp]
  have hswap : ∀ a b, 0 < a → a ≤ b → 1 ≤ fm (3 * b) * fp a := fun a b ha hab =>
    ratio_swap_ge_one hr0 hr1 ha (by omega)
  have hpp : ∀ a, 0 < a → 1 ≤ fp a := fun a ha => plus_over_minus_ge_one hr0 hr1 ha
  change 1 ≤ (∏ k ∈ Finset.Icc (K + j + 2) (n - 3 * j - 1), fm (3 * k)) *
             (∏ u ∈ Finset.Icc (j + 1) (K - j), fm (3 * u)) *
             (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), fp k)
  rcases (by omega : n = 6 * j + 2 ∨ n = 6 * j + 3 ∨ n = 6 * j + 4 ∨ n = 6 * j + 5 ∨ n = 6 * j + 6 ∨ n = 6 * j + 7)
    with hn0 | hn1 | hn2 | hn3 | hn4 | hn5
  · have hK : K = 2 * j := by omega
    rw [show Finset.Icc (K + j + 2) (n - 3 * j - 1) = ∅ by ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega,
      show Finset.Icc (j + 1) (K - j) = ∅ by ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega,
      show Finset.Icc (3 * j + 2) (n - 3 * j - 1) = ∅ by ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega]
    simp
  · have hK : K = 2 * j := by omega
    rw [show Finset.Icc (K + j + 2) (n - 3 * j - 1) = {3 * j + 2} by ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega,
      show Finset.Icc (j + 1) (K - j) = ∅ by ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega,
      show Finset.Icc (3 * j + 2) (n - 3 * j - 1) = {3 * j + 2} by ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega]
    simp only [Finset.prod_singleton, Finset.prod_empty, mul_one]
    exact hswap (3 * j + 2) (3 * j + 2) (by omega) le_rfl
  · have hK : K = 2 * j + 1 := by omega
    rw [show Finset.Icc (K + j + 2) (n - 3 * j - 1) = {3 * j + 3} by ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega,
      show Finset.Icc (j + 1) (K - j) = {j + 1} by ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; rw [hK]; omega,
      show Finset.Icc (3 * j + 2) (n - 3 * j - 1) = {3 * j + 2, 3 * j + 3} by ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega]
    simp only [Finset.prod_singleton]
    rw [Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton]
    have hc : fm (3 * (j + 1)) * fp (3 * j + 3) = 1 := by
      rw [show 3 * (j + 1) = 3 * j + 3 by ring]; exact hinv (3 * j + 3) (by omega)
    calc (1 : ℝ) ≤ fm (3 * (3 * j + 3)) * fp (3 * j + 2) := hswap (3 * j + 2) (3 * j + 3) (by omega) (by omega)
      _ = (fm (3 * (3 * j + 3)) * fp (3 * j + 2)) * (fm (3 * (j + 1)) * fp (3 * j + 3)) := by rw [hc, mul_one]
      _ = _ := by ring
  · have hK : K = 2 * j + 1 := by omega
    rw [show Finset.Icc (K + j + 2) (n - 3 * j - 1) = {3 * j + 3, 3 * j + 4} by ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega,
      show Finset.Icc (j + 1) (K - j) = {j + 1} by ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; rw [hK]; omega,
      show Finset.Icc (3 * j + 2) (n - 3 * j - 1) = {3 * j + 2, 3 * j + 3, 3 * j + 4} by ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega]
    simp only [Finset.prod_singleton]
    repeat rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    simp only [Finset.prod_singleton]
    have hc : fm (3 * (j + 1)) * fp (3 * j + 3) = 1 := by
      rw [show 3 * (j + 1) = 3 * j + 3 by ring]; exact hinv (3 * j + 3) (by omega)
    have h12 := mul_le_mul (hswap (3 * j + 2) (3 * j + 3) (by omega) (by omega))
      (hswap (3 * j + 4) (3 * j + 4) (by omega) le_rfl) (by norm_num) (by linarith [hswap (3 * j + 2) (3 * j + 3) (by omega) (by omega)])
    calc (1 : ℝ) ≤ (fm (3 * (3 * j + 3)) * fp (3 * j + 2)) * (fm (3 * (3 * j + 4)) * fp (3 * j + 4)) := by linarith
      _ = (fm (3 * (3 * j + 3)) * fp (3 * j + 2)) * (fm (3 * (3 * j + 4)) * fp (3 * j + 4)) *
          (fm (3 * (j + 1)) * fp (3 * j + 3)) := by rw [hc, mul_one]
      _ = _ := by ring
  · have hK : K = 2 * j + 1 := by omega
    rw [show Finset.Icc (K + j + 2) (n - 3 * j - 1) = {3 * j + 3, 3 * j + 4, 3 * j + 5} by ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega,
      show Finset.Icc (j + 1) (K - j) = {j + 1} by ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega,
      show Finset.Icc (3 * j + 2) (n - 3 * j - 1) = {3 * j + 2, 3 * j + 3, 3 * j + 4, 3 * j + 5} by ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega]
    simp only [Finset.prod_singleton]
    repeat rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    simp only [Finset.prod_singleton]
    have hc : fm (3 * (j + 1)) * fp (3 * j + 3) = 1 := by
      rw [show 3 * (j + 1) = 3 * j + 3 by ring]; exact hinv (3 * j + 3) (by omega)
    have ha1 := hswap (3 * j + 2) (3 * j + 3) (by omega) (by omega)
    have ha2 := hswap (3 * j + 4) (3 * j + 4) (by omega) le_rfl
    have ha3 := hswap (3 * j + 5) (3 * j + 5) (by omega) le_rfl
    have ha12 : 1 ≤ (fm (3 * (3 * j + 3)) * fp (3 * j + 2)) * (fm (3 * (3 * j + 4)) * fp (3 * j + 4)) := by nlinarith
    calc (1 : ℝ) ≤ (fm (3 * (3 * j + 3)) * fp (3 * j + 2)) * (fm (3 * (3 * j + 4)) * fp (3 * j + 4)) *
          (fm (3 * (3 * j + 5)) * fp (3 * j + 5)) := by nlinarith
      _ = (fm (3 * (3 * j + 3)) * fp (3 * j + 2)) * (fm (3 * (3 * j + 4)) * fp (3 * j + 4)) *
          (fm (3 * (3 * j + 5)) * fp (3 * j + 5)) * (fm (3 * (j + 1)) * fp (3 * j + 3)) := by rw [hc, mul_one]
      _ = _ := by ring
  · have hK : K = 2 * j + 2 := by omega
    rw [show Finset.Icc (K + j + 2) (n - 3 * j - 1) = {3 * j + 4, 3 * j + 5, 3 * j + 6} by ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega,
      show Finset.Icc (j + 1) (K - j) = {j + 1, j + 2} by ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega,
      show Finset.Icc (3 * j + 2) (n - 3 * j - 1) = {3 * j + 2, 3 * j + 3, 3 * j + 4, 3 * j + 5, 3 * j + 6} by ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega]
    repeat rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    simp only [Finset.prod_singleton]
    have hc1 : fm (3 * (j + 1)) * fp (3 * j + 3) = 1 := by
      rw [show 3 * (j + 1) = 3 * j + 3 by ring]; exact hinv (3 * j + 3) (by omega)
    have hc2 : fm (3 * (j + 2)) * fp (3 * j + 6) = 1 := by
      rw [show 3 * (j + 2) = 3 * j + 6 by ring]; exact hinv (3 * j + 6) (by omega)
    have ha1 := hswap (3 * j + 2) (3 * j + 6) (by omega) (by omega)
    have ha2 := hswap (3 * j + 4) (3 * j + 4) (by omega) le_rfl
    have ha3 := hswap (3 * j + 5) (3 * j + 5) (by omega) le_rfl
    have ha12 : 1 ≤ (fm (3 * (3 * j + 6)) * fp (3 * j + 2)) * (fm (3 * (3 * j + 4)) * fp (3 * j + 4)) := by nlinarith
    calc (1 : ℝ) ≤ (fm (3 * (3 * j + 6)) * fp (3 * j + 2)) * (fm (3 * (3 * j + 4)) * fp (3 * j + 4)) *
          (fm (3 * (3 * j + 5)) * fp (3 * j + 5)) := by nlinarith
      _ = (fm (3 * (3 * j + 6)) * fp (3 * j + 2)) * (fm (3 * (3 * j + 4)) * fp (3 * j + 4)) *
          (fm (3 * (3 * j + 5)) * fp (3 * j + 5)) * (fm (3 * (j + 1)) * fp (3 * j + 3)) *
          (fm (3 * (j + 2)) * fp (3 * j + 6)) := by rw [hc1, hc2, mul_one, mul_one]
      _ = _ := by ring
private lemma tildeD2_aux_le_D1 (n j : ℕ) (h1 : 3 * j + 1 < n) (h2 : 6 * j + 2 ≤ n)
    (hj_max : n < 6 * (j + 1) + 2) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let K := (n - 1) / 3
    r ^ (3 * j * j + 3 * j) *
      ((∏ i ∈ Finset.Icc 1 (n - j - 1), (1 + r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (K - j), (1 + r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (K + j + 1), (1 - r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (3 * j + 1), (1 + r ^ i))) /
      ((∏ i ∈ Finset.Icc 1 (K + j + 1), (1 + r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (K - j), (1 - r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (2 * j + 1), (1 - r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 j, (1 + r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (n - 3 * j - 1), (1 + r ^ i))) ≤ tildeD n j r := by
  dsimp only; set K := (n - 1) / 3
  have hKj_le : K + j + 1 ≤ n - 3 * j - 1 := by omega
  have hK1_le : n - 3 * j - 1 ≤ n - j - 1 := by omega
  have h3j_le : 3 * j + 1 ≤ n - 3 * j - 1 := by omega
  have hj_le : j ≤ K - j := by omega
  have hm_pos : ∀ s m, 0 < s → 0 < ∏ i ∈ Finset.Icc 1 m, (1 - r ^ (s * i)) :=
    fun s m hs => qPochR_pos s m hs hr0 hr1
  have hp_pos : ∀ s m, 0 < ∏ i ∈ Finset.Icc 1 m, (1 + r ^ (s * i)) :=
    fun s m => Finset.prod_pos fun _ _ => by positivity
  have hD2_eq :
      r ^ (3 * j * j + 3 * j) *
        ((∏ i ∈ Finset.Icc 1 (n - j - 1), (1 + r ^ (3 * i))) *
         (∏ i ∈ Finset.Icc 1 (K - j), (1 + r ^ (3 * i))) *
         (∏ i ∈ Finset.Icc 1 (K + j + 1), (1 - r ^ (3 * i))) *
         (∏ i ∈ Finset.Icc 1 (3 * j + 1), (1 + r ^ i))) /
        ((∏ i ∈ Finset.Icc 1 (K + j + 1), (1 + r ^ (3 * i))) *
         (∏ i ∈ Finset.Icc 1 (K - j), (1 - r ^ (3 * i))) *
         (∏ i ∈ Finset.Icc 1 (2 * j + 1), (1 - r ^ (3 * i))) *
         (∏ i ∈ Finset.Icc 1 j, (1 + r ^ (3 * i))) *
         (∏ i ∈ Finset.Icc 1 (n - 3 * j - 1), (1 + r ^ i))) *
      ((∏ k ∈ Finset.Icc (K + j + 2) (n - 3 * j - 1), ((1 - r ^ (3 * k)) / (1 + r ^ (3 * k)))) *
       (∏ u ∈ Finset.Icc (j + 1) (K - j), ((1 - r ^ (3 * u)) / (1 + r ^ (3 * u)))) *
       (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), ((1 + r ^ k) / (1 - r ^ k)))) =
      tildeD n j r := by
    rw [tildeD1_closed n j h1 h2 hr0 hr1]
    simp only [Finset.prod_div_distrib]
    have s1 := prod_Icc_split (fun i => 1 + r ^ (3 * i)) (a := 1) (b := K + j + 1) (c := n - 3 * j - 1) (by omega) hKj_le
    have s2 := prod_Icc_split (fun i => 1 + r ^ (3 * i)) (a := 1) (b := n - 3 * j - 1) (c := n - j - 1) (by omega) hK1_le
    have s3 := prod_Icc_split (fun i => 1 - r ^ (3 * i)) (a := 1) (b := K + j + 1) (c := n - 3 * j - 1) (by omega) hKj_le
    have s4 := prod_Icc_split (fun i => 1 + r ^ (3 * i)) (a := 1) (b := j) (c := K - j) (by omega) hj_le
    have s5 := prod_Icc_split (fun i => 1 - r ^ (3 * i)) (a := 1) (b := j) (c := K - j) (by omega) hj_le
    have s6 := prod_Icc_split (fun i => 1 + r ^ i) (a := 1) (b := 3 * j + 1) (c := n - 3 * j - 1) (by omega) h3j_le
    have s7 := prod_Icc_split (fun i => 1 - r ^ i) (a := 1) (b := 3 * j + 1) (c := n - 3 * j - 1) (by omega) h3j_le
    rw [show K + j + 1 + 1 = K + j + 2 by omega] at s1 s3
    rw [show n - 3 * j - 1 + 1 = n - 3 * j by omega] at s2
    rw [show 3 * j + 1 + 1 = 3 * j + 2 by omega] at s6 s7
    rw [s2, s1, s3, s4, s5, s6, s7]
    have hne_p : ∀ a b s, (∏ i ∈ Finset.Icc a b, (1 + r ^ (s * i))) ≠ 0 :=
      fun a b s => (Finset.prod_pos fun _ _ => by positivity).ne'
    have hne_m : ∀ a b s, 0 < a → 0 < s → (∏ i ∈ Finset.Icc a b, (1 - r ^ (s * i))) ≠ 0 :=
      fun a b s ha hs => (Finset.prod_pos fun i hi =>
        sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (Nat.mul_ne_zero (by omega) (by have := (Finset.mem_Icc.mp hi).1; omega)))).ne'
    field_simp [hne_p 1 (K + j + 1) 3, hne_p (K + j + 2) (n - 3 * j - 1) 3,
      hne_p 1 j 3, hne_p (j + 1) (K - j) 3,
      by simpa [Nat.one_mul] using hne_p 1 (3 * j + 1) 1,
      by simpa [Nat.one_mul] using hne_p (3 * j + 2) (n - 3 * j - 1) 1,
      by simpa [Nat.one_mul] using hne_m 1 (3 * j + 1) 1 one_pos one_pos,
      by simpa [Nat.one_mul] using hne_m (3 * j + 2) (n - 3 * j - 1) 1 (by omega) one_pos,
      hne_m 1 (K - j) 3 one_pos (by norm_num), hne_m 1 j 3 one_pos (by norm_num),
      hne_m 1 (2 * j + 1) 3 one_pos (by norm_num)]
    rw [mul_right_comm, mul_div_cancel_right₀ _ (hne_m (j + 1) (K - j) 3 (by omega) (by norm_num))]
  have hfac_ge_one := tildeD2_aux_fac_ge_one n j h1 h2 hj_max hr0 hr1
  have hD2_nn : 0 ≤ r ^ (3 * j * j + 3 * j) *
      ((∏ i ∈ Finset.Icc 1 (n - j - 1), (1 + r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (K - j), (1 + r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (K + j + 1), (1 - r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (3 * j + 1), (1 + r ^ i))) /
      ((∏ i ∈ Finset.Icc 1 (K + j + 1), (1 + r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (K - j), (1 - r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (2 * j + 1), (1 - r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 j, (1 + r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (n - 3 * j - 1), (1 + r ^ i))) :=
    div_nonneg (mul_nonneg (pow_nonneg hr0.le _) (mul_nonneg (mul_nonneg (mul_nonneg (hp_pos 3 _).le (hp_pos 3 _).le)
      (hm_pos 3 _ (by norm_num)).le) (by simpa [Nat.one_mul] using (hp_pos 1 _).le)))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hp_pos 3 _).le (hm_pos 3 _ (by norm_num)).le)
        (hm_pos 3 _ (by norm_num)).le) (hp_pos 3 _).le) (by simpa [Nat.one_mul] using (hp_pos 1 _).le))
  rw [← hD2_eq]
  simpa [mul_one] using mul_le_mul_of_nonneg_left hfac_ge_one hD2_nn
private lemma one_add_rpow_eq_cosh {r : ℝ} (hr0 : 0 < r) (u : ℝ) :
    1 + r ^ u = 2 * r ^ (u / 2) * Real.cosh (u * (-Real.log r / 2)) := by
  have hr : ∀ x : ℝ, r ^ x = Real.exp (x * Real.log r) := fun x => by
    rw [Real.rpow_def_of_pos hr0, mul_comm]
  rw [Real.cosh_eq, hr u, hr (u / 2)]
  have e1 : Real.exp (u / 2 * Real.log r) * Real.exp (u * (-Real.log r / 2)) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero; ring
  have e2 : Real.exp (u / 2 * Real.log r) * Real.exp (-(u * (-Real.log r / 2))) = Real.exp (u * Real.log r) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith [show 2 * Real.exp (u / 2 * Real.log r) *
      ((Real.exp (u * (-Real.log r / 2)) + Real.exp (-(u * (-Real.log r / 2)))) / 2) =
      Real.exp (u / 2 * Real.log r) * Real.exp (u * (-Real.log r / 2)) +
      Real.exp (u / 2 * Real.log r) * Real.exp (-(u * (-Real.log r / 2))) by ring]
private lemma cosh_mul_cosh_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.cosh x * Real.cosh y ≤ Real.cosh (x + y) := by
  rw [Real.cosh_add]
  linarith [mul_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.sinh_nonneg_iff.mpr hy)]
private lemma d2_f1_cosh_le (n j : ℕ) (hj : 1 ≤ j) (h1 : 3 * j + 1 < n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let K := (n - 1) / 3
    r ^ (3 * (K : ℝ) + 3 / 2) *
      ((1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1)) *
        (1 + r ^ (n - 3 * j)) * (1 + r ^ (n - 3 * j + 1)) * (1 + r ^ (n - 3 * j + 2))) /
      ((1 + r ^ (3 * (K + j + 1))) * (1 + r ^ (3 * (K - j + 1))) * (1 + r ^ (3 * (n - j)))) ≤ 4 := by
  dsimp only; set K := (n - 1) / 3; set t : ℝ := -Real.log r / 2
  have ht : 0 < t := by dsimp only [t]; linarith [Real.log_neg hr0 hr1]
  have hcw : ∀ m : ℕ, 1 + r ^ m = 2 * r ^ ((m : ℝ) / 2) * Real.cosh ((m : ℝ) * t) := fun m => by
    rw [← Real.rpow_natCast, one_add_rpow_eq_cosh hr0]
  rw [div_le_iff₀ (by positivity)]
  rw [hcw (3 * j - 1), hcw (3 * j + 1), hcw (n - 3 * j), hcw (n - 3 * j + 1), hcw (n - 3 * j + 2),
    hcw (3 * (K + j + 1)), hcw (3 * (K - j + 1)), hcw (3 * (n - j))]
  have hpow_eq : r ^ (3 * (K : ℝ) + 3 / 2) *
      (r ^ (((3 * j - 1 : ℕ) : ℝ) / 2) * r ^ (((3 * j + 1 : ℕ) : ℝ) / 2) *
       r ^ (((n - 3 * j : ℕ) : ℝ) / 2) * r ^ (((n - 3 * j + 1 : ℕ) : ℝ) / 2) *
       r ^ (((n - 3 * j + 2 : ℕ) : ℝ) / 2)) =
      r ^ (((3 * (K + j + 1) : ℕ) : ℝ) / 2) * r ^ (((3 * (K - j + 1) : ℕ) : ℝ) / 2) *
      r ^ (((3 * (n - j) : ℕ) : ℝ) / 2) := by
    simp only [← Real.rpow_add hr0]
    congr 1
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ 3 * j), Nat.cast_sub (by omega : 3 * j ≤ n),
      Nat.cast_sub (by omega : j ≤ K), Nat.cast_sub (by omega : j ≤ n)]
    push_cast; ring
  have hcosh_le :
      Real.cosh (((3 * j - 1 : ℕ) : ℝ) * t) * Real.cosh (((3 * j + 1 : ℕ) : ℝ) * t) *
      Real.cosh (((n - 3 * j : ℕ) : ℝ) * t) * Real.cosh (((n - 3 * j + 1 : ℕ) : ℝ) * t) *
      Real.cosh (((n - 3 * j + 2 : ℕ) : ℝ) * t) ≤
      Real.cosh (((3 * (K + j + 1) : ℕ) : ℝ) * t) * Real.cosh (((3 * (K - j + 1) : ℕ) : ℝ) * t) *
      Real.cosh (((3 * (n - j) : ℕ) : ℝ) * t) := by
    have p1 : Real.cosh (((3 * j - 1 : ℕ) : ℝ) * t) * Real.cosh (((n - 3 * j + 2 : ℕ) : ℝ) * t) ≤
        Real.cosh (((3 * (K + j + 1) : ℕ) : ℝ) * t) := by
      refine le_trans (cosh_mul_cosh_le (by positivity) (by positivity)) ?_
      rw [← add_mul, Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by
        have hnat : (3 * j - 1) + (n - 3 * j + 2) ≤ 3 * (K + j + 1) := by omega
        exact_mod_cast hnat) ht.le
    have p2 : Real.cosh (((3 * j + 1 : ℕ) : ℝ) * t) * Real.cosh (((n - 3 * j + 1 : ℕ) : ℝ) * t) ≤
        Real.cosh (((3 * (n - j) : ℕ) : ℝ) * t) := by
      refine le_trans (cosh_mul_cosh_le (by positivity) (by positivity)) ?_
      rw [← add_mul, Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by
        have hnat : (3 * j + 1) + (n - 3 * j + 1) ≤ 3 * (n - j) := by omega
        exact_mod_cast hnat) ht.le
    have p3 : Real.cosh (((n - 3 * j : ℕ) : ℝ) * t) ≤ Real.cosh (((3 * (K - j + 1) : ℕ) : ℝ) * t) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by
        have hnat : n - 3 * j ≤ 3 * (K - j + 1) := by omega
        exact_mod_cast hnat) ht.le
    have h12 := mul_le_mul p1 p2 (by positivity) (by positivity)
    have h123 := mul_le_mul h12 p3 (by positivity) (by positivity)
    linarith [show Real.cosh (((3 * j - 1 : ℕ) : ℝ) * t) * Real.cosh (((3 * j + 1 : ℕ) : ℝ) * t) *
        Real.cosh (((n - 3 * j : ℕ) : ℝ) * t) * Real.cosh (((n - 3 * j + 1 : ℕ) : ℝ) * t) *
        Real.cosh (((n - 3 * j + 2 : ℕ) : ℝ) * t) =
        (Real.cosh (((3 * j - 1 : ℕ) : ℝ) * t) * Real.cosh (((n - 3 * j + 2 : ℕ) : ℝ) * t)) *
        (Real.cosh (((3 * j + 1 : ℕ) : ℝ) * t) * Real.cosh (((n - 3 * j + 1 : ℕ) : ℝ) * t)) *
        Real.cosh (((n - 3 * j : ℕ) : ℝ) * t) by ring,
      show Real.cosh (((3 * (K + j + 1) : ℕ) : ℝ) * t) * Real.cosh (((3 * (K - j + 1) : ℕ) : ℝ) * t) *
        Real.cosh (((3 * (n - j) : ℕ) : ℝ) * t) =
        Real.cosh (((3 * (K + j + 1) : ℕ) : ℝ) * t) * Real.cosh (((3 * (n - j) : ℕ) : ℝ) * t) *
        Real.cosh (((3 * (K - j + 1) : ℕ) : ℝ) * t) by ring]
  have hLHS : r ^ (3 * (K : ℝ) + 3 / 2) *
      ((2 * r ^ (((3 * j - 1 : ℕ) : ℝ) / 2) * Real.cosh (((3 * j - 1 : ℕ) : ℝ) * t)) *
       (2 * r ^ (((3 * j + 1 : ℕ) : ℝ) / 2) * Real.cosh (((3 * j + 1 : ℕ) : ℝ) * t)) *
       (2 * r ^ (((n - 3 * j : ℕ) : ℝ) / 2) * Real.cosh (((n - 3 * j : ℕ) : ℝ) * t)) *
       (2 * r ^ (((n - 3 * j + 1 : ℕ) : ℝ) / 2) * Real.cosh (((n - 3 * j + 1 : ℕ) : ℝ) * t)) *
       (2 * r ^ (((n - 3 * j + 2 : ℕ) : ℝ) / 2) * Real.cosh (((n - 3 * j + 2 : ℕ) : ℝ) * t))) =
      32 * (r ^ (((3 * (K + j + 1) : ℕ) : ℝ) / 2) * r ^ (((3 * (K - j + 1) : ℕ) : ℝ) / 2) *
        r ^ (((3 * (n - j) : ℕ) : ℝ) / 2)) *
      (Real.cosh (((3 * j - 1 : ℕ) : ℝ) * t) * Real.cosh (((3 * j + 1 : ℕ) : ℝ) * t) *
       Real.cosh (((n - 3 * j : ℕ) : ℝ) * t) * Real.cosh (((n - 3 * j + 1 : ℕ) : ℝ) * t) *
       Real.cosh (((n - 3 * j + 2 : ℕ) : ℝ) * t)) := by
    rw [← hpow_eq]; ring
  rw [hLHS]
  calc _ ≤ 32 * (r ^ (((3 * (K + j + 1) : ℕ) : ℝ) / 2) * r ^ (((3 * (K - j + 1) : ℕ) : ℝ) / 2) *
              r ^ (((3 * (n - j) : ℕ) : ℝ) / 2)) *
            (Real.cosh (((3 * (K + j + 1) : ℕ) : ℝ) * t) * Real.cosh (((3 * (K - j + 1) : ℕ) : ℝ) * t) *
             Real.cosh (((3 * (n - j) : ℕ) : ℝ) * t)) :=
        mul_le_mul_of_nonneg_left hcosh_le (by positivity)
    _ = _ := by ring
private lemma d2_step_eq (n j : ℕ) (hj_pos : 1 ≤ j) (h1 : 3 * j + 1 < n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let K := (n - 1) / 3
    let D2 : ℕ → ℝ := fun t =>
      r ^ (3 * t * t + 3 * t) *
        ((∏ i ∈ Finset.Icc 1 (n - t - 1), (1 + r ^ (3 * i))) *
         (∏ i ∈ Finset.Icc 1 (K - t), (1 + r ^ (3 * i))) *
         (∏ i ∈ Finset.Icc 1 (K + t + 1), (1 - r ^ (3 * i))) *
         (∏ i ∈ Finset.Icc 1 (3 * t + 1), (1 + r ^ i))) /
        ((∏ i ∈ Finset.Icc 1 (K + t + 1), (1 + r ^ (3 * i))) *
         (∏ i ∈ Finset.Icc 1 (K - t), (1 - r ^ (3 * i))) *
         (∏ i ∈ Finset.Icc 1 (2 * t + 1), (1 - r ^ (3 * i))) *
         (∏ i ∈ Finset.Icc 1 t, (1 + r ^ (3 * i))) *
         (∏ i ∈ Finset.Icc 1 (n - 3 * t - 1), (1 + r ^ i)))
    D2 j = D2 (j - 1) *
      (((1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1)) *
        (1 + r ^ (n - 3 * j)) * (1 + r ^ (n - 3 * j + 1)) * (1 + r ^ (n - 3 * j + 2))) /
       ((1 + r ^ (3 * (K + j + 1))) * (1 + r ^ (3 * (K - j + 1))) * (1 + r ^ (3 * (n - j))))) *
      (r ^ (6 * j) * ((1 - r ^ (3 * (K + j + 1))) * (1 - r ^ (3 * (K - j + 1))) /
        ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3))))) := by
  dsimp only; set K := (n - 1) / 3
  have hp_n := qPochR_plus_eq 3 (n - j) (by omega) r
  have hp_Km := qPochR_plus_eq 3 (K - j + 1) (by omega) r
  have hm_Kp := qPochR_Icc_eq 3 (K + j) (K + j + 1) (by omega) r
  have hp_Kp := qPochR_plus_eq 3 (K + j + 1) (by omega) r
  have hm_Km := qPochR_Icc_eq 3 (K - j) (K - j + 1) (by omega) r
  have hm_2j := qPochR_Icc_eq 3 (2 * j - 1) (2 * j + 1) (by omega) r
  have hp_j := qPochR_plus_eq 3 j (by omega) r
  have hp_3j' := prod_Icc_split (fun i => 1 + r ^ i) (a := 1) (b := 3 * j - 2) (c := 3 * j + 1) (by omega) (by omega)
  have hp_n3' := prod_Icc_split (fun i => 1 + r ^ i) (a := 1) (b := n - 3 * j - 1) (c := n - 3 * j + 2) (by omega) (by omega)
  have h3a : Finset.Icc (3 * j - 2 + 1) (3 * j + 1) = {3 * j - 1, 3 * j, 3 * j + 1} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have h3b : Finset.Icc (2 * j - 1 + 1) (2 * j + 1) = {2 * j, 2 * j + 1} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have h3c : Finset.Icc (n - 3 * j - 1 + 1) (n - 3 * j + 2) = {n - 3 * j, n - 3 * j + 1, n - 3 * j + 2} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have h3d : Finset.Icc (K + j + 1) (K + j + 1) = {K + j + 1} := by ext x; simp
  have h3e : Finset.Icc (K - j + 1) (K - j + 1) = {K - j + 1} := by ext x; simp
  rw [h3a] at hp_3j'; rw [h3b] at hm_2j; rw [h3c] at hp_n3'; rw [h3d] at hm_Kp; rw [h3e] at hm_Km
  repeat rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)] at hp_3j' hp_n3'
  rw [Finset.prod_singleton] at hp_3j' hp_n3'
  rw [Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton] at hm_2j
  rw [Finset.prod_singleton] at hm_Kp hm_Km
  have hexp : r ^ (3 * j * j + 3 * j) = r ^ (6 * j) * r ^ (3 * (j - 1) * (j - 1) + 3 * (j - 1)) := by
    rw [← pow_add]; congr 1; zify [hj_pos]; ring
  rw [show n - (j - 1) - 1 = n - j by omega, show K - (j - 1) = K - j + 1 by omega,
    show K + (j - 1) + 1 = K + j by omega, show 3 * (j - 1) + 1 = 3 * j - 2 by omega,
    show 2 * (j - 1) + 1 = 2 * j - 1 by omega, show n - 3 * (j - 1) - 1 = n - 3 * j + 2 by omega,
    hexp, hp_n, hp_Km, hm_Kp, hp_3j', hp_Kp, hm_Km, hm_2j, hp_j, hp_n3',
    Nat.add_sub_cancel, Nat.add_sub_cancel,
    show 3 * (2 * j) = 6 * j by ring, show 3 * (2 * j + 1) = 6 * j + 3 by ring]
  have hp_pos : ∀ s m, (∏ i ∈ Finset.Icc 1 m, (1 + r ^ (s * i))) ≠ 0 :=
    fun s m => (Finset.prod_pos fun _ _ => by positivity).ne'
  have hq_pos : ∀ s m, 0 < s → (∏ i ∈ Finset.Icc 1 m, (1 - r ^ (s * i))) ≠ 0 :=
    fun s m hs => (qPochR_pos s m hs hr0 hr1).ne'
  have hsne : ∀ k, 0 < k → 1 - r ^ k ≠ 0 := fun k hk => (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))).ne'
  field_simp [hp_pos 3 (K + j), hp_pos 3 (j - 1),
    by simpa [Nat.one_mul] using hp_pos 1 (n - 3 * j - 1),
    hq_pos 3 (K - j) (by norm_num), hq_pos 3 (2 * j - 1) (by norm_num),
    hsne (6 * j) (by omega), hsne (6 * j + 3) (by omega), hsne (3 * (K - j + 1)) (by omega),
    (by positivity : 1 + r ^ (3 * (K + j + 1)) ≠ 0),
    (by positivity : 1 + r ^ (3 * (K - j + 1)) ≠ 0),
    (by positivity : 1 + r ^ (3 * (n - j)) ≠ 0),
    (by positivity : 1 + r ^ (3 * j) ≠ 0),
    (by positivity : 1 + r ^ (n - 3 * j) ≠ 0),
    (by positivity : 1 + r ^ (n - 3 * j + 1) ≠ 0),
    (by positivity : 1 + r ^ (n - 3 * j + 2) ≠ 0)]
theorem tildeD_ratio2 (n j : ℕ) (hn : 8 ≤ n) (hprev : ¬ 6 * (j - 1) + 2 ≤ n) (h1 : 3 * j + 1 < n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    tildeD n j r / tildeD n (j - 1) r ≤
    4 * ((((n - 1) / 3 : ℕ) : ℝ) - (j : ℝ) + 1) / (3 * (j : ℝ) - (((n - 1) / 3 : ℕ) : ℝ) - 1) := by
  set K := (n - 1) / 3
  have hj_pos : 1 ≤ j := by omega
  have hK_lt : K + 1 < 3 * j := by omega
  have hsum : 3 * (K + j + 1) + 3 * (K - j + 1) ≤ (6 * j + 3) + 6 * j := by omega
  have h1p : 3 * (j - 1) + 1 < n := by omega
  have h2j : ¬ 6 * j + 2 ≤ n := by omega
  have hpos_p := tildeD_evalR_pos n (j - 1) h1p hr0 hr1
  have hstep := d2_step_eq n j hj_pos h1 hr0 hr1
  dsimp only at hstep
  rw [div_le_iff₀ hpos_p, tildeD2_closed n j h1 h2j hr0 hr1, tildeD2_closed n (j - 1) h1p hprev hr0 hr1]
  rw [show (n - 1) / 3 = K from rfl] at *
  rw [hstep]
  rw [show ∀ a b c : ℝ, a * b * c = (b * c) * a by intros; ring]
  refine mul_le_mul_of_nonneg_right ?_ ?_
  · have hf1 := d2_f1_cosh_le n j hj_pos h1 hr0 hr1
    dsimp only at hf1
    have hq := rpow_sinh_quad_le hr0 hr1 (a := 3 * (K + j + 1)) (b := 3 * (K - j + 1))
      (c := 6 * j + 3) (d := 6 * j) (by omega) (by omega) (by omega) (by omega) hsum
    have hexp_eq : r ^ (6 * j) = r ^ (3 * (K : ℝ) + 3 / 2) *
        r ^ ((((6 * j + 3 : ℕ) : ℝ) + ((6 * j : ℕ) : ℝ) - ((3 * (K + j + 1) : ℕ) : ℝ) -
          ((3 * (K - j + 1) : ℕ) : ℝ)) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr0]; congr 1
      push_cast; rw [Nat.cast_sub (by omega : j ≤ K)]; ring
    have hq' : r ^ ((((6 * j + 3 : ℕ) : ℝ) + ((6 * j : ℕ) : ℝ) - ((3 * (K + j + 1) : ℕ) : ℝ) -
          ((3 * (K - j + 1) : ℕ) : ℝ)) / 2) * (1 - r ^ (3 * (K + j + 1))) * (1 - r ^ (3 * (K - j + 1))) /
        ((1 - r ^ (6 * j + 3)) * (1 - r ^ (6 * j))) ≤
        ((K : ℝ) - j + 1) / (3 * j - K - 1) := by
      refine le_trans hq ?_
      have hK_r : (K : ℝ) + 1 < 3 * j := by exact_mod_cast hK_lt
      have hnum_nn : 0 ≤ (K : ℝ) - j + 1 := by
        have : (j : ℝ) ≤ K + 1 := by exact_mod_cast (by omega : j ≤ K + 1)
        linarith
      have hden_eq : (((6 * j + 3 : ℕ) : ℝ) + ((6 * j : ℕ) : ℝ) - ((3 * (K + j + 1) : ℕ) : ℝ)) =
          3 * (3 * (j : ℝ) - K) := by push_cast; ring
      have hnum_eq : ((3 * (K - j + 1) : ℕ) : ℝ) = 3 * ((K : ℝ) - j + 1) := by
        push_cast; rw [Nat.cast_sub (by omega : j ≤ K)]
      rw [hden_eq, hnum_eq,
        show 3 * ((K : ℝ) - j + 1) / (3 * (3 * (j : ℝ) - K)) = ((K : ℝ) - j + 1) / (3 * (j : ℝ) - K) by
          field_simp [(by linarith : (3 * (j : ℝ) - K) ≠ 0)]]
      exact div_le_div_of_nonneg_left hnum_nn (by linarith) (by linarith)
    have hq_nn : 0 ≤ r ^ ((((6 * j + 3 : ℕ) : ℝ) + ((6 * j : ℕ) : ℝ) - ((3 * (K + j + 1) : ℕ) : ℝ) -
          ((3 * (K - j + 1) : ℕ) : ℝ)) / 2) * (1 - r ^ (3 * (K + j + 1))) * (1 - r ^ (3 * (K - j + 1))) /
        ((1 - r ^ (6 * j + 3)) * (1 - r ^ (6 * j))) :=
      div_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
        (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))) (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)))
        (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)) (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)))
    calc _ = (r ^ (3 * (K : ℝ) + 3 / 2) *
              ((1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1)) *
                (1 + r ^ (n - 3 * j)) * (1 + r ^ (n - 3 * j + 1)) * (1 + r ^ (n - 3 * j + 2))) /
              ((1 + r ^ (3 * (K + j + 1))) * (1 + r ^ (3 * (K - j + 1))) * (1 + r ^ (3 * (n - j))))) *
            (r ^ ((((6 * j + 3 : ℕ) : ℝ) + ((6 * j : ℕ) : ℝ) - ((3 * (K + j + 1) : ℕ) : ℝ) -
                ((3 * (K - j + 1) : ℕ) : ℝ)) / 2) * (1 - r ^ (3 * (K + j + 1))) * (1 - r ^ (3 * (K - j + 1))) /
              ((1 - r ^ (6 * j + 3)) * (1 - r ^ (6 * j)))) := by
          rw [hexp_eq]; ring
      _ ≤ 4 * (((K : ℝ) - j + 1) / (3 * j - K - 1)) := mul_le_mul hf1 hq' hq_nn (by norm_num)
      _ = 4 * ((K : ℝ) - j + 1) / (3 * j - K - 1) := by ring
  · exact div_nonneg (mul_nonneg (pow_nonneg hr0.le _)
      (mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
        (Finset.prod_nonneg fun _ _ => by positivity))
        (qPochR_pos 3 _ (by norm_num) hr0 hr1).le)
        (Finset.prod_nonneg fun _ _ => by positivity)))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
        (qPochR_pos 3 _ (by norm_num) hr0 hr1).le)
        (qPochR_pos 3 _ (by norm_num) hr0 hr1).le)
        (Finset.prod_nonneg fun _ _ => by positivity))
        (Finset.prod_nonneg fun _ _ => by positivity))
theorem tildeD_cross_le (n j : ℕ) (hn : 8 ≤ n) (hprev : 6 * (j - 1) + 2 ≤ n) (h2j : ¬ 6 * j + 2 ≤ n)
    (h1 : 3 * j + 1 < n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    tildeD n j r ≤ 64 * tildeD n (j - 1) r := by
  set K := (n - 1) / 3
  have hj_pos : 1 ≤ j := by omega
  have h1p : 3 * (j - 1) + 1 < n := by omega
  have hle_aux := tildeD2_aux_le_D1 n (j - 1) h1p hprev (by omega) hr0 hr1
  have hstep := d2_step_eq n j hj_pos h1 hr0 hr1
  dsimp only at hstep
  rw [tildeD2_closed n j h1 h2j hr0 hr1]
  rw [show (n - 1) / 3 = K from rfl] at *
  rw [hstep]
  have hf1 : ((1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1)) *
        (1 + r ^ (n - 3 * j)) * (1 + r ^ (n - 3 * j + 1)) * (1 + r ^ (n - 3 * j + 2))) /
      ((1 + r ^ (3 * (K + j + 1))) * (1 + r ^ (3 * (K - j + 1))) * (1 + r ^ (3 * (n - j)))) ≤ 32 := by
    rw [div_le_iff₀ (by positivity)]
    have hb : ∀ m : ℕ, 1 + r ^ m ≤ 2 := fun m => by linarith [pow_le_one₀ hr0.le hr1.le (n := m)]
    have hnum : (1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1)) *
        (1 + r ^ (n - 3 * j)) * (1 + r ^ (n - 3 * j + 1)) * (1 + r ^ (n - 3 * j + 2)) ≤ 32 := by
      have m1 := mul_le_mul (hb (3 * j - 1)) (hb (3 * j + 1)) (by positivity) (by norm_num)
      have m2 := mul_le_mul m1 (hb (n - 3 * j)) (by positivity) (by norm_num)
      have m3 := mul_le_mul m2 (hb (n - 3 * j + 1)) (by positivity) (by norm_num)
      have m4 := mul_le_mul m3 (hb (n - 3 * j + 2)) (by positivity) (by norm_num)
      linarith
    have hden : 1 ≤ (1 + r ^ (3 * (K + j + 1))) * (1 + r ^ (3 * (K - j + 1))) * (1 + r ^ (3 * (n - j))) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by linarith [pow_nonneg hr0.le (3 * (K + j + 1))])
        (by linarith [pow_nonneg hr0.le (3 * (K - j + 1))]))
        (by linarith [pow_nonneg hr0.le (3 * (n - j))])
    linarith
  have hf2 : r ^ (6 * j) * ((1 - r ^ (3 * (K + j + 1))) * (1 - r ^ (3 * (K - j + 1))) /
      ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3)))) ≤ 2 := by
    set a := 3 * (K + j + 1); set b := 3 * (K - j + 1); set c := 6 * j + 3; set d := 6 * j
    set e := c + d - a
    have he_pos : 0 < e := by omega
    have hsum : a + e = c + d := by omega
    have h2 : (1 - r ^ a) * (1 - r ^ e) ≤ (1 - r ^ c) * (1 - r ^ d) := by
      have hsub1 : (1 - r ^ c) * (1 - r ^ d) - (1 - r ^ a) * (1 - r ^ e) =
          r ^ a + r ^ e - r ^ c - r ^ d := by
        have : r ^ c * r ^ d = r ^ a * r ^ e := by rw [← pow_add, ← pow_add, hsum.symm]
        linarith [show (1 - r ^ c) * (1 - r ^ d) = 1 - r ^ c - r ^ d + r ^ c * r ^ d by ring,
          show (1 - r ^ a) * (1 - r ^ e) = 1 - r ^ a - r ^ e + r ^ a * r ^ e by ring]
      rw [← sub_nonneg, hsub1]
      have h1' : e + (d - e) = d := by omega
      have h2' : e + (c - e) = c := by omega
      have h3' : e + (d - e) + (c - e) = a := by omega
      have hfac : r ^ a + r ^ e - r ^ c - r ^ d = r ^ e * (1 - r ^ (d - e)) * (1 - r ^ (c - e)) := by
        calc r ^ a + r ^ e - r ^ c - r ^ d
            = r ^ e - r ^ e * r ^ (d - e) - r ^ e * r ^ (c - e) + (r ^ e * r ^ (d - e)) * r ^ (c - e) := by
              rw [← pow_add, h1', ← pow_add, h2', ← pow_add, ← h1', h3']; ring
          _ = r ^ e * (1 - r ^ (d - e)) * (1 - r ^ (c - e)) := by ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg (pow_nonneg hr0.le _) (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)))
        (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))
    have hbe : (1 - r ^ b) / (1 - r ^ e) ≤ 2 := by
      rw [div_le_iff₀ (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega)))]
      by_cases h : b ≤ e
      · have : 1 - r ^ b ≤ 1 - r ^ e := by linarith [pow_le_pow_of_le_one hr0.le hr1.le h]
        linarith [sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le (n := e))]
      · have hrat := one_sub_pow_div_antitone hr0 hr1 he_pos (by omega : e ≤ b)
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < b) (by positivity : (0 : ℝ) < e)] at hrat
        have h2e : (b : ℝ) ≤ 2 * (e : ℝ) := by exact_mod_cast (by omega : b ≤ 2 * e)
        have h1e_nn : 0 ≤ 1 - r ^ e := sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)
        nlinarith [show (0 : ℝ) < e by positivity]
    have hcd_pos : 0 < (1 - r ^ c) * (1 - r ^ d) :=
      mul_pos (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega)))
        (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega)))
    have h1e_pos : 0 < 1 - r ^ e := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))
    have hprod_le : (1 - r ^ a) * (1 - r ^ b) / ((1 - r ^ d) * (1 - r ^ c)) ≤ 2 := by
      rw [show (1 - r ^ a) * (1 - r ^ b) / ((1 - r ^ d) * (1 - r ^ c)) =
        ((1 - r ^ a) * (1 - r ^ e) / ((1 - r ^ c) * (1 - r ^ d))) * ((1 - r ^ b) / (1 - r ^ e)) by
        field_simp [h1e_pos.ne', hcd_pos.ne']]
      calc _ ≤ 1 * 2 := mul_le_mul ((div_le_one hcd_pos).mpr h2) hbe
              (div_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)) h1e_pos.le) (by norm_num)
        _ = 2 := by norm_num
    calc r ^ (6 * j) * ((1 - r ^ a) * (1 - r ^ b) / ((1 - r ^ d) * (1 - r ^ c)))
        ≤ 1 * 2 := mul_le_mul (pow_le_one₀ hr0.le hr1.le) hprod_le
            (div_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))
              (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)))
              (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))
                (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)))) (by norm_num)
      _ = 2 := by norm_num
  have hfac_le :
      (((1 + r ^ (3 * j - 1)) * (1 + r ^ (3 * j + 1)) *
          (1 + r ^ (n - 3 * j)) * (1 + r ^ (n - 3 * j + 1)) * (1 + r ^ (n - 3 * j + 2))) /
        ((1 + r ^ (3 * (K + j + 1))) * (1 + r ^ (3 * (K - j + 1))) * (1 + r ^ (3 * (n - j))))) *
      (r ^ (6 * j) * ((1 - r ^ (3 * (K + j + 1))) * (1 - r ^ (3 * (K - j + 1))) /
        ((1 - r ^ (6 * j)) * (1 - r ^ (6 * j + 3))))) ≤ 64 := by
    have := mul_le_mul hf1 hf2 (mul_nonneg (pow_nonneg hr0.le _)
      (div_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))
        (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)))
        (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))
          (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))))) (by norm_num)
    linarith
  have haux_nn : 0 ≤ r ^ (3 * (j - 1) * (j - 1) + 3 * (j - 1)) *
      ((∏ i ∈ Finset.Icc 1 (n - (j - 1) - 1), (1 + r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (K - (j - 1)), (1 + r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (K + (j - 1) + 1), (1 - r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (3 * (j - 1) + 1), (1 + r ^ i))) /
      ((∏ i ∈ Finset.Icc 1 (K + (j - 1) + 1), (1 + r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (K - (j - 1)), (1 - r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (2 * (j - 1) + 1), (1 - r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (j - 1), (1 + r ^ (3 * i))) *
       (∏ i ∈ Finset.Icc 1 (n - 3 * (j - 1) - 1), (1 + r ^ i))) :=
    div_nonneg (mul_nonneg (pow_nonneg hr0.le _)
      (mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
        (Finset.prod_nonneg fun _ _ => by positivity))
        (qPochR_pos 3 _ (by norm_num) hr0 hr1).le)
        (Finset.prod_nonneg fun _ _ => by positivity)))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
        (qPochR_pos 3 _ (by norm_num) hr0 hr1).le)
        (qPochR_pos 3 _ (by norm_num) hr0 hr1).le)
        (Finset.prod_nonneg fun _ _ => by positivity))
        (Finset.prod_nonneg fun _ _ => by positivity))
  rw [mul_assoc, mul_comm]
  exact mul_le_mul hfac_le hle_aux haux_nn (by norm_num)
lemma tildeE2_le_two_tildeD2 (n j : ℕ) (h1 : 3 * j + 1 < n) (h2 : ¬ 6 * j + 2 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    tildeE n j r ≤ 2 * tildeD n j r := by
  rw [tildeE2_closed n j h1 h2 hr0 hr1]
  have hD := tildeD_evalR_pos n j h1 hr0 hr1
  have hfac : (1 + r) / (1 + r ^ (3 * j + 1)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [pow_nonneg hr0.le (3 * j + 1)]
  calc tildeD n j r * ((1 + r) / (1 + r ^ (3 * j + 1))) ≤ tildeD n j r * 2 :=
        mul_le_mul_of_nonneg_left hfac hD.le
    _ = 2 * tildeD n j r := by ring
lemma tildeD1_le_two_tildeE1 (n j : ℕ) (hj : 1 ≤ j) (h2 : 6 * j + 2 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    tildeD n j r ≤ 2 * tildeE n j r := by
  have h1 : 3 * j + 1 < n := by omega
  rw [tildeE1_eq_mul_tildeD1 n j h1 h2 hr0 hr1]
  have hD := tildeD_evalR_pos n j h1 hr0 hr1
  have hcyc : (1 - r ^ 3) / (1 - r) = 1 + r + r ^ 2 := by
    rw [div_eq_iff (sub_ne_zero.mpr hr1.ne')]; ring
  have hrat := one_sub_pow_div_antitone hr0 hr1 (a := 6 * j + 1) (b := 9 * j + 3) (by omega) (by omega)
  have h6_pos : (0 : ℝ) < 6 * j + 1 := by positivity
  have h9_pos : (0 : ℝ) < 9 * j + 3 := by positivity
  have h19 : 0 < 1 - r ^ (9 * j + 3) := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))
  have hfrac : (1 : ℝ) / 2 ≤ (1 - r ^ (6 * j + 1)) / (1 - r ^ (9 * j + 3)) := by
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have h1 : (6 * j + 1 : ℝ) / (9 * j + 3) ≤ (1 - r ^ (6 * j + 1)) / (1 - r ^ (9 * j + 3)) := by
      rw [div_le_div_iff₀ h9_pos h19]
      rw [div_le_div_iff₀ (by push_cast; linarith) (by push_cast; linarith)] at hrat
      push_cast at hrat; linarith
    have h2 : (1 : ℝ) / 2 ≤ (6 * j + 1 : ℝ) / (9 * j + 3) := by
      rw [div_le_div_iff₀ (by norm_num) h9_pos]; linarith
    linarith
  have hprod_ge : (1 : ℝ) / 2 ≤ ((1 - r ^ 3) / (1 - r ^ (9 * j + 3))) * ((1 - r ^ (6 * j + 1)) / (1 - r)) := by
    rw [show ((1 - r ^ 3) / (1 - r ^ (9 * j + 3))) * ((1 - r ^ (6 * j + 1)) / (1 - r)) =
      ((1 - r ^ 3) / (1 - r)) * ((1 - r ^ (6 * j + 1)) / (1 - r ^ (9 * j + 3))) by ring, hcyc]
    have : 1 ≤ 1 + r + r ^ 2 := by nlinarith [hr0]
    nlinarith
  nlinarith
private lemma edge_filter_split (K : ℕ) (hK : 2 ≤ K) (r : ℝ) :
    ∏ k ∈ (Finset.Icc 1 (3 * K)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k) =
    (1 + r) * (1 + r ^ 2) * (1 + r ^ (3 * K - 2)) * (1 + r ^ (3 * K - 1)) *
    ∏ k ∈ (Finset.Icc (3 * K + 1 - 3 * (K - 1)) (3 * (K - 1))).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k) := by
  have hlo : 3 * K + 1 - 3 * (K - 1) = 4 := by omega
  have hhi : 3 * (K - 1) = 3 * K - 3 := by omega
  rw [hlo, hhi]
  have hset : (Finset.Icc 1 (3 * K)).filter (fun k => ¬ 3 ∣ k) =
      {1, 2, 3 * K - 2, 3 * K - 1} ∪ (Finset.Icc 4 (3 * K - 3)).filter (fun k => ¬ 3 ∣ k) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hset, Finset.prod_union (Finset.disjoint_left.mpr fun k h1 h2 => by simp at h1 h2; omega)]
  rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
    Finset.prod_insert (by simp; omega), Finset.prod_singleton, pow_one]
  ring
lemma tildeE_edge_last (K : ℕ) (hK : 2 ≤ K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    tildeE (3 * K + 1) K r ≤ 8 * tildeE (3 * K + 1) (K - 1) r := by
  set n := 3 * K + 1
  have h1p : 3 * (K - 1) + 1 < n := by omega
  have h2p : ¬ 6 * (K - 1) + 2 ≤ n := by omega
  have hKeq : (n - 1) / 3 = K := by omega
  rw [tildeE, if_neg (by omega : ¬ 3 * K + 1 < n), if_pos rfl,
    tildeE, if_pos h1p, if_neg h2p]
  dsimp only
  rw [hKeq, show K + (K - 1) + 1 = 2 * K by omega, show 2 * (K - 1) + 1 = 2 * K - 1 by omega,
    show K + (K - 1) + 2 = 2 * K + 1 by omega, show n - (K - 1) - 1 = 2 * K + 1 by omega,
    show Finset.Icc (2 * K + 1) (2 * K + 1) = {2 * K + 1} by ext x; simp, Finset.prod_singleton,
    edge_filter_split K hK r]
  have hqB : 1 ≤ ((qBinom (2 * K) (2 * K - 1)).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r := by
    rw [qBinom_comp_X3_evalR (2 * K) (2 * K - 1) (by omega) hr0 hr1]
    rw [show 2 * K - (2 * K - 1) + 1 = 2 by omega]
    have hs := qPochR_Icc_eq 3 (2 * K - 1) (2 * K) (by omega) r
    have hs1 := qPochR_Icc_eq 3 1 (2 * K) (by omega) r
    rw [show 2 * K - 1 + 1 = 2 * K by omega, show Finset.Icc (2 * K) (2 * K) = {2 * K} by ext x; simp,
      Finset.prod_singleton] at hs
    rw [show Finset.Icc 1 1 = {1} by ext x; simp, Finset.prod_singleton, mul_one] at hs1
    rw [le_div_iff₀ (qPochR_pos 3 (2 * K - 1) (by norm_num) hr0 hr1), one_mul]
    have hnum : (∏ i ∈ Finset.Icc 1 (2 * K), (1 - r ^ (3 * i))) =
        (1 - r ^ 3) * ∏ i ∈ Finset.Icc 2 (2 * K), (1 - r ^ (3 * i)) := hs1
    have hpos3 : 0 < 1 - r ^ 3 := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by norm_num))
    have hle : 1 - r ^ 3 ≤ 1 - r ^ (3 * (2 * K)) := by
      have : r ^ (3 * (2 * K)) ≤ r ^ 3 := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
      linarith
    have hprod_nn : 0 ≤ ∏ i ∈ Finset.Icc 1 (2 * K - 1), (1 - r ^ (3 * i)) :=
      (qPochR_pos 3 (2 * K - 1) (by norm_num) hr0 hr1).le
    have := mul_le_mul_of_nonneg_right hle hprod_nn
    have heq : (1 - r ^ 3) * ∏ i ∈ Finset.Icc 2 (2 * K), (1 - r ^ (3 * i)) =
        (∏ i ∈ Finset.Icc 1 (2 * K - 1), (1 - r ^ (3 * i))) * (1 - r ^ (3 * (2 * K))) := by
      rw [← hnum, hs]
    nlinarith
  have hr_le : r ^ (3 * K * K + 3 * K) ≤ r ^ (3 * (K - 1) * (K - 1) + 3 * (K - 1)) :=
    pow_le_pow_of_le_one hr0.le hr1.le (by zify [show 1 ≤ K by omega]; nlinarith)
  have h8 : (1 + r ^ 2) * (1 + r ^ (3 * K - 2)) * (1 + r ^ (3 * K - 1)) ≤ 8 := by
    have a1 : 1 + r ^ 2 ≤ 2 := by linarith [pow_le_one₀ hr0.le hr1.le (n := 2)]
    have a2 : 1 + r ^ (3 * K - 2) ≤ 2 := by linarith [pow_le_one₀ hr0.le hr1.le (n := 3 * K - 2)]
    have a3 : 1 + r ^ (3 * K - 1) ≤ 2 := by linarith [pow_le_one₀ hr0.le hr1.le (n := 3 * K - 1)]
    calc _ ≤ 2 * 2 * 2 := mul_le_mul (mul_le_mul a1 a2 (by positivity) (by norm_num)) a3 (by positivity) (by norm_num)
      _ = 8 := by norm_num
  have hP_pos : 0 ≤ (1 + r) * ∏ k ∈ (Finset.Icc (3 * K + 1 - 3 * (K - 1)) (3 * (K - 1))).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  have hB1 : 1 ≤ 1 + r ^ (3 * (2 * K + 1)) := by linarith [pow_nonneg hr0.le (3 * (2 * K + 1))]
  calc r ^ (3 * K * K + 3 * K) *
        ((1 + r) * (1 + r ^ 2) * (1 + r ^ (3 * K - 2)) * (1 + r ^ (3 * K - 1)) *
          ∏ k ∈ (Finset.Icc (3 * K + 1 - 3 * (K - 1)) (3 * (K - 1))).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k))
      = r ^ (3 * K * K + 3 * K) * ((1 + r ^ 2) * (1 + r ^ (3 * K - 2)) * (1 + r ^ (3 * K - 1))) *
        ((1 + r) * ∏ k ∈ (Finset.Icc (3 * K + 1 - 3 * (K - 1)) (3 * (K - 1))).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k)) := by ring
    _ ≤ r ^ (3 * (K - 1) * (K - 1) + 3 * (K - 1)) * 8 *
        ((1 + r) * ∏ k ∈ (Finset.Icc (3 * K + 1 - 3 * (K - 1)) (3 * (K - 1))).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hr_le h8 (by positivity) (pow_nonneg hr0.le _)) hP_pos
    _ = 8 * (r ^ (3 * (K - 1) * (K - 1) + 3 * (K - 1)) * 1 * (1 + r) * 1 *
        ∏ k ∈ (Finset.Icc (3 * K + 1 - 3 * (K - 1)) (3 * (K - 1))).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k)) := by ring
    _ ≤ 8 * (r ^ (3 * (K - 1) * (K - 1) + 3 * (K - 1)) *
        ((qBinom (2 * K) (2 * K - 1)).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r * (1 + r) *
        (1 + r ^ (3 * (2 * K + 1))) *
        ∏ k ∈ (Finset.Icc (3 * K + 1 - 3 * (K - 1)) (3 * (K - 1))).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have h1' : r ^ (3 * (K - 1) * (K - 1) + 3 * (K - 1)) * 1 * (1 + r) * 1 ≤
            r ^ (3 * (K - 1) * (K - 1) + 3 * (K - 1)) *
            ((qBinom (2 * K) (2 * K - 1)).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r * (1 + r) *
            (1 + r ^ (3 * (2 * K + 1))) := by
          have ha := mul_le_mul_of_nonneg_left hqB (pow_nonneg hr0.le (3 * (K - 1) * (K - 1) + 3 * (K - 1)))
          have hb := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 1 + r)
          exact mul_le_mul hb hB1 (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_right h1' (Finset.prod_nonneg fun _ _ => by positivity)
lemma tildeF_edge_last (K : ℕ) (hK : 2 ≤ K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    tildeF (3 * K + 1) K r ≤ 8 * tildeE (3 * K + 1) (K - 1) r := by
  have h1' : 2 ≤ 3 * K * K := by nlinarith
  rw [tildeF, if_neg (by omega : ¬ 3 * K + 1 < 3 * K + 1), if_pos ⟨rfl, h1'⟩]
  have he := tildeE_edge_last K hK hr0 hr1
  rw [tildeE, if_neg (by omega : ¬ 3 * K + 1 < 3 * K + 1), if_pos rfl] at he
  have hF_le : r ^ (3 * K * K - 2) * ∏ k ∈ (Finset.Icc 1 (3 * K)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k) ≤
      8 * tildeE (3 * K + 1) (K - 1) r := by
    set n := 3 * K + 1
    have h1p : 3 * (K - 1) + 1 < n := by omega
    have h2p : ¬ 6 * (K - 1) + 2 ≤ n := by omega
    have hKeq : (n - 1) / 3 = K := by omega
    rw [tildeE, if_pos h1p, if_neg h2p] at he ⊢; dsimp only at he ⊢
    rw [hKeq, show K + (K - 1) + 1 = 2 * K by omega, show 2 * (K - 1) + 1 = 2 * K - 1 by omega,
      show K + (K - 1) + 2 = 2 * K + 1 by omega, show n - (K - 1) - 1 = 2 * K + 1 by omega,
      show Finset.Icc (2 * K + 1) (2 * K + 1) = {2 * K + 1} by ext x; simp, Finset.prod_singleton,
      edge_filter_split K hK r]
    have hr_le : r ^ (3 * K * K - 2) ≤ r ^ (3 * (K - 1) * (K - 1) + 3 * (K - 1)) := by
      refine pow_le_pow_of_le_one hr0.le hr1.le ?_
      have hge : 3 * (K - 1) * (K - 1) + 3 * (K - 1) + 2 ≤ 3 * K * K := by
        zify [show 1 ≤ K by omega]; nlinarith
      omega
    have hqB : 1 ≤ ((qBinom (2 * K) (2 * K - 1)).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r := by
      rw [qBinom_comp_X3_evalR (2 * K) (2 * K - 1) (by omega) hr0 hr1]
      rw [show 2 * K - (2 * K - 1) + 1 = 2 by omega]
      have hs := qPochR_Icc_eq 3 (2 * K - 1) (2 * K) (by omega) r
      have hs1 := qPochR_Icc_eq 3 1 (2 * K) (by omega) r
      rw [show 2 * K - 1 + 1 = 2 * K by omega, show Finset.Icc (2 * K) (2 * K) = {2 * K} by ext x; simp,
        Finset.prod_singleton] at hs
      rw [show Finset.Icc 1 1 = {1} by ext x; simp, Finset.prod_singleton, mul_one] at hs1
      rw [le_div_iff₀ (qPochR_pos 3 (2 * K - 1) (by norm_num) hr0 hr1), one_mul]
      have hle : 1 - r ^ 3 ≤ 1 - r ^ (3 * (2 * K)) := by
        linarith [pow_le_pow_of_le_one hr0.le hr1.le (by omega : 3 ≤ 3 * (2 * K))]
      have hpos := mul_le_mul_of_nonneg_right hle (qPochR_pos 3 (2 * K - 1) (by norm_num) hr0 hr1).le
      have hnum : (∏ i ∈ Finset.Icc 1 (2 * K), (1 - r ^ (3 * i))) =
          (1 - r ^ 3) * ∏ i ∈ Finset.Icc 2 (2 * K), (1 - r ^ (3 * i)) := hs1
      have heq : (1 - r ^ 3) * ∏ i ∈ Finset.Icc 2 (2 * K), (1 - r ^ (3 * i)) =
          (∏ i ∈ Finset.Icc 1 (2 * K - 1), (1 - r ^ (3 * i))) * (1 - r ^ (3 * (2 * K))) := by
        rw [← hnum, hs]
      have hpos3 : 0 < 1 - r ^ 3 := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by norm_num))
      refine le_of_mul_le_mul_left ?_ hpos3
      calc (1 - r ^ 3) * ∏ i ∈ Finset.Icc 1 (2 * K - 1), (1 - r ^ (3 * i))
          = (∏ i ∈ Finset.Icc 1 (2 * K - 1), (1 - r ^ (3 * i))) * (1 - r ^ 3) := by ring
        _ ≤ (∏ i ∈ Finset.Icc 1 (2 * K - 1), (1 - r ^ (3 * i))) * (1 - r ^ (3 * (2 * K))) := by
            exact mul_le_mul_of_nonneg_left hle (qPochR_pos 3 (2 * K - 1) (by norm_num) hr0 hr1).le
        _ = (1 - r ^ 3) * ∏ i ∈ Finset.Icc 2 (2 * K), (1 - r ^ (3 * i)) := heq.symm
    have h8 : (1 + r ^ 2) * (1 + r ^ (3 * K - 2)) * (1 + r ^ (3 * K - 1)) ≤ 8 := by
      have a1 : 1 + r ^ 2 ≤ 2 := by linarith [pow_le_one₀ hr0.le hr1.le (n := 2)]
      have a2 : 1 + r ^ (3 * K - 2) ≤ 2 := by linarith [pow_le_one₀ hr0.le hr1.le (n := 3 * K - 2)]
      have a3 : 1 + r ^ (3 * K - 1) ≤ 2 := by linarith [pow_le_one₀ hr0.le hr1.le (n := 3 * K - 1)]
      calc (1 + r ^ 2) * (1 + r ^ (3 * K - 2)) * (1 + r ^ (3 * K - 1))
          ≤ 2 * 2 * 2 := mul_le_mul (mul_le_mul a1 a2 (by positivity) (by norm_num)) a3 (by positivity) (by norm_num)
        _ = 8 := by norm_num
    have hB1 : 1 ≤ 1 + r ^ (3 * (2 * K + 1)) := by linarith [pow_nonneg hr0.le (3 * (2 * K + 1))]
    have hP_pos : 0 ≤ (1 + r) * ∏ k ∈ (Finset.Icc (3 * K + 1 - 3 * (K - 1)) (3 * (K - 1))).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k) :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
    calc r ^ (3 * K * K - 2) *
          ((1 + r) * (1 + r ^ 2) * (1 + r ^ (3 * K - 2)) * (1 + r ^ (3 * K - 1)) *
            ∏ k ∈ (Finset.Icc (3 * K + 1 - 3 * (K - 1)) (3 * (K - 1))).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k))
        = r ^ (3 * K * K - 2) * ((1 + r ^ 2) * (1 + r ^ (3 * K - 2)) * (1 + r ^ (3 * K - 1))) *
          ((1 + r) * ∏ k ∈ (Finset.Icc (3 * K + 1 - 3 * (K - 1)) (3 * (K - 1))).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k)) := by ring
      _ ≤ r ^ (3 * (K - 1) * (K - 1) + 3 * (K - 1)) * 8 *
          ((1 + r) * ∏ k ∈ (Finset.Icc (3 * K + 1 - 3 * (K - 1)) (3 * (K - 1))).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hr_le h8 (by positivity) (pow_nonneg hr0.le _)) hP_pos
      _ = 8 * (r ^ (3 * (K - 1) * (K - 1) + 3 * (K - 1)) * 1 * (1 + r) * 1 *
          ∏ k ∈ (Finset.Icc (3 * K + 1 - 3 * (K - 1)) (3 * (K - 1))).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k)) := by ring
      _ ≤ 8 * (r ^ (3 * (K - 1) * (K - 1) + 3 * (K - 1)) *
          ((qBinom (2 * K) (2 * K - 1)).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r * (1 + r) *
          (1 + r ^ (3 * (2 * K + 1))) *
          ∏ k ∈ (Finset.Icc (3 * K + 1 - 3 * (K - 1)) (3 * (K - 1))).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have h1' : r ^ (3 * (K - 1) * (K - 1) + 3 * (K - 1)) * 1 * (1 + r) * 1 ≤
              r ^ (3 * (K - 1) * (K - 1) + 3 * (K - 1)) *
              ((qBinom (2 * K) (2 * K - 1)).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℝ) r * (1 + r) *
              (1 + r ^ (3 * (2 * K + 1))) := by
            have ha := mul_le_mul_of_nonneg_left hqB (pow_nonneg hr0.le (3 * (K - 1) * (K - 1) + 3 * (K - 1)))
            have hb := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 1 + r)
            exact mul_le_mul hb hB1 (by norm_num) (by positivity)
          exact mul_le_mul_of_nonneg_right h1' (Finset.prod_nonneg fun _ _ => by positivity)
  exact hF_le
end

section

def powSum (m n : ℕ) (r : ℝ) : ℝ := ∑ k ∈ Icc 1 n, (k : ℝ) ^ m * r ^ k
lemma powSum_zero_n (m : ℕ) (r : ℝ) : powSum m 0 r = 0 := by simp [powSum]
lemma powSum_succ_n (m n : ℕ) (r : ℝ) :
    powSum m (n + 1) r = powSum m n r + ((n + 1 : ℕ) : ℝ) ^ m * r ^ (n + 1) := by
  simp only [powSum]; exact Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) _
lemma powSum_nonneg (m n : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ powSum m n r :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hr _)
lemma powSum_pos (m n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) : 0 < powSum m n r :=
  sum_pos (fun _ hk => mul_pos (pow_pos (by exact_mod_cast (mem_Icc.mp hk).1) _) (pow_pos hr _))
    ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩
lemma powSum_zero_eq (n : ℕ) (r : ℝ) : (1 - r) * powSum 0 n r = r - r ^ (n + 1) := by
  induction n with
  | zero => simp [powSum]
  | succ n ih => rw [powSum_succ_n, mul_add, ih]; push_cast; simp only [pow_add, pow_one]; ring
lemma powSum_one_eq (n : ℕ) (r : ℝ) :
    (1 - r) ^ 2 * powSum 1 n r = r - ((n : ℝ) + 1) * r ^ (n + 1) + (n : ℝ) * r ^ (n + 2) := by
  induction n with
  | zero => simp [powSum]
  | succ n ih => rw [powSum_succ_n, mul_add, ih]; push_cast; simp only [pow_add, pow_one]; ring
lemma powSum_two_eq (n : ℕ) (r : ℝ) :
    (1 - r) ^ 3 * powSum 2 n r =
      r + r ^ 2 - ((n : ℝ) + 1) ^ 2 * r ^ (n + 1) +
      (2 * (n : ℝ) ^ 2 + 2 * n - 1) * r ^ (n + 2) - (n : ℝ) ^ 2 * r ^ (n + 3) := by
  induction n with
  | zero => simp [powSum]
  | succ n ih => rw [powSum_succ_n, mul_add, ih]; push_cast; simp only [pow_add, pow_one]; ring
lemma powSum_three_eq (n : ℕ) (r : ℝ) :
    (1 - r) ^ 4 * powSum 3 n r =
      r + 4 * r ^ 2 + r ^ 3 - ((n : ℝ) + 1) ^ 3 * r ^ (n + 1) +
      (3 * (n : ℝ) ^ 3 + 6 * n ^ 2 - 4) * r ^ (n + 2) -
      (3 * (n : ℝ) ^ 3 + 3 * n ^ 2 - 3 * n + 1) * r ^ (n + 3) + (n : ℝ) ^ 3 * r ^ (n + 4) := by
  induction n with
  | zero => simp [powSum]; ring
  | succ n ih => rw [powSum_succ_n, mul_add, ih]; push_cast; simp only [pow_add, pow_one]; ring
lemma powSum_four_eq (n : ℕ) (r : ℝ) :
    (1 - r) ^ 5 * powSum 4 n r =
      r + 11 * r ^ 2 + 11 * r ^ 3 + r ^ 4 +
      (-(n : ℝ) ^ 4 - 4 * n ^ 3 - 6 * n ^ 2 - 4 * n - 1) * r ^ (n + 1) +
      (4 * (n : ℝ) ^ 4 + 12 * n ^ 3 + 6 * n ^ 2 - 12 * n - 11) * r ^ (n + 2) +
      (-6 * (n : ℝ) ^ 4 - 12 * n ^ 3 + 6 * n ^ 2 + 12 * n - 11) * r ^ (n + 3) +
      (4 * (n : ℝ) ^ 4 + 4 * n ^ 3 - 6 * n ^ 2 + 4 * n - 1) * r ^ (n + 4) -
      (n : ℝ) ^ 4 * r ^ (n + 5) := by
  induction n with
  | zero => simp [powSum]; ring
  | succ n ih => rw [powSum_succ_n, mul_add, ih]; push_cast; simp only [pow_add, pow_one]; ring
lemma powSum_five_eq (n : ℕ) (r : ℝ) :
    (1 - r) ^ 6 * powSum 5 n r =
      r + 26 * r ^ 2 + 66 * r ^ 3 + 26 * r ^ 4 + r ^ 5 +
      (-(n : ℝ) ^ 5 - 5 * n ^ 4 - 10 * n ^ 3 - 10 * n ^ 2 - 5 * n - 1) * r ^ (n + 1) +
      (5 * (n : ℝ) ^ 5 + 20 * n ^ 4 + 20 * n ^ 3 - 20 * n ^ 2 - 50 * n - 26) * r ^ (n + 2) +
      (-10 * (n : ℝ) ^ 5 - 30 * n ^ 4 + 60 * n ^ 2 - 66) * r ^ (n + 3) +
      (10 * (n : ℝ) ^ 5 + 20 * n ^ 4 - 20 * n ^ 3 - 20 * n ^ 2 + 50 * n - 26) * r ^ (n + 4) +
      (-5 * (n : ℝ) ^ 5 - 5 * n ^ 4 + 10 * n ^ 3 - 10 * n ^ 2 + 5 * n - 1) * r ^ (n + 5) +
      (n : ℝ) ^ 5 * r ^ (n + 6) := by
  induction n with
  | zero => simp [powSum]; ring
  | succ n ih => rw [powSum_succ_n, mul_add, ih]; push_cast; simp only [pow_add, pow_one]; ring
lemma powSum_six_eq (n : ℕ) (r : ℝ) :
    (1 - r) ^ 7 * powSum 6 n r =
      r + 57 * r ^ 2 + 302 * r ^ 3 + 302 * r ^ 4 + 57 * r ^ 5 + r ^ 6 +
      (-(n : ℝ) ^ 6 - 6 * n ^ 5 - 15 * n ^ 4 - 20 * n ^ 3 - 15 * n ^ 2 - 6 * n - 1) * r ^ (n + 1) +
      (6 * (n : ℝ) ^ 6 + 30 * n ^ 5 + 45 * n ^ 4 - 20 * n ^ 3 - 135 * n ^ 2 - 150 * n - 57) * r ^ (n + 2) +
      (-15 * (n : ℝ) ^ 6 - 60 * n ^ 5 - 30 * n ^ 4 + 160 * n ^ 3 + 150 * n ^ 2 - 240 * n - 302) * r ^ (n + 3) +
      (20 * (n : ℝ) ^ 6 + 60 * n ^ 5 - 30 * n ^ 4 - 160 * n ^ 3 + 150 * n ^ 2 + 240 * n - 302) * r ^ (n + 4) +
      (-15 * (n : ℝ) ^ 6 - 30 * n ^ 5 + 45 * n ^ 4 + 20 * n ^ 3 - 135 * n ^ 2 + 150 * n - 57) * r ^ (n + 5) +
      (6 * (n : ℝ) ^ 6 + 6 * n ^ 5 - 15 * n ^ 4 + 20 * n ^ 3 - 15 * n ^ 2 + 6 * n - 1) * r ^ (n + 6) -
      (n : ℝ) ^ 6 * r ^ (n + 7) := by
  induction n with
  | zero => simp [powSum]; ring
  | succ n ih => rw [powSum_succ_n, mul_add, ih]; push_cast; simp only [pow_add, pow_one]; ring
lemma powSum_seven_eq (n : ℕ) (r : ℝ) :
    (1 - r) ^ 8 * powSum 7 n r =
      r + 120 * r ^ 2 + 1191 * r ^ 3 + 2416 * r ^ 4 + 1191 * r ^ 5 + 120 * r ^ 6 + r ^ 7 +
      (-(n : ℝ) ^ 7 - 7 * n ^ 6 - 21 * n ^ 5 - 35 * n ^ 4 - 35 * n ^ 3 - 21 * n ^ 2 - 7 * n - 1) * r ^ (n + 1) +
      (7 * (n : ℝ) ^ 7 + 42 * n ^ 6 + 84 * n ^ 5 - 280 * n ^ 3 - 504 * n ^ 2 - 392 * n - 120) * r ^ (n + 2) +
      (-21 * (n : ℝ) ^ 7 - 105 * n ^ 6 - 105 * n ^ 5 + 315 * n ^ 4 + 665 * n ^ 3 - 315 * n ^ 2 - 1715 * n - 1191) * r ^ (n + 3) +
      (35 * (n : ℝ) ^ 7 + 140 * n ^ 6 - 560 * n ^ 4 + 1680 * n ^ 2 - 2416) * r ^ (n + 4) +
      (-35 * (n : ℝ) ^ 7 - 105 * n ^ 6 + 105 * n ^ 5 + 315 * n ^ 4 - 665 * n ^ 3 - 315 * n ^ 2 + 1715 * n - 1191) * r ^ (n + 5) +
      (21 * (n : ℝ) ^ 7 + 42 * n ^ 6 - 84 * n ^ 5 + 280 * n ^ 3 - 504 * n ^ 2 + 392 * n - 120) * r ^ (n + 6) +
      (-7 * (n : ℝ) ^ 7 - 7 * n ^ 6 + 21 * n ^ 5 - 35 * n ^ 4 + 35 * n ^ 3 - 21 * n ^ 2 + 7 * n - 1) * r ^ (n + 7) +
      (n : ℝ) ^ 7 * r ^ (n + 8) := by
  induction n with
  | zero => simp [powSum]; ring
  | succ n ih => rw [powSum_succ_n, mul_add, ih]; push_cast; simp only [pow_add, pow_one]; ring
private lemma sum_range_eq_powSum (m N : ℕ) (r : ℝ) :
    ∑ k ∈ range (N + 1), (k : ℝ) ^ m * r ^ k = (if m = 0 then 1 else 0) + powSum m N r := by
  have hsp : range (N + 1) = insert 0 (Icc 1 N) := by ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hsp, sum_insert (by simp), pow_zero, mul_one]
  cases m <;> simp [powSum]
private lemma sum_range_succ_powSum (m n : ℕ) (r : ℝ) :
    r * ∑ k ∈ range n, ((k : ℝ) + 1) ^ m * r ^ k = powSum m n r := by
  rw [mul_sum, powSum]
  refine sum_bij (fun k _ => k + 1) (fun _ h => by simp only [mem_range, mem_Icc] at h ⊢; omega)
    (fun _ _ _ _ h => by omega) (fun b hb => ⟨b - 1, by simp only [mem_range, mem_Icc] at hb ⊢; omega, by simp only [mem_Icc] at hb; omega⟩)
    (fun k _ => by push_cast; rw [pow_succ]; ring)
lemma powSum_at_one (n : ℕ) :
    powSum 0 n 1 = n ∧
    6 * powSum 2 n 1 = n * (n + 1) * (2 * n + 1) ∧
    4 * powSum 3 n 1 = n ^ 2 * (n + 1) ^ 2 ∧
    30 * powSum 4 n 1 = n * (n + 1) * (2 * n + 1) * (3 * n ^ 2 + 3 * n - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> induction n with
    | zero => simp [powSum]
    | succ n ih => rw [powSum_succ_n]; push_cast; simp only [one_pow, mul_one]; linarith
lemma le_R2_000 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (powSum 0 n r) ^ 3 ≤ 3 * r ^ 2 * powSum 2 n r := by
  let S := Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n
  let cnt : ℕ → ℕ := fun k => (S.filter fun t => t.1 + t.2.1 + t.2.2 = k).card
  let c : ℕ → ℝ := fun k => (if 3 ≤ k ∧ k ≤ n + 2 then 3 * ((k : ℝ) - 2) ^ 2 else 0) - cnt k
  have hX03 : (powSum 0 n r) ^ 3 = ∑ k ∈ Icc 3 (3 * n), (cnt k : ℝ) * r ^ k := by
    have hpow : (powSum 0 n r) ^ 3 = ∑ t ∈ S, r ^ (t.1 + t.2.1 + t.2.2) := by
      simp only [powSum, pow_zero, one_mul, S, sum_product]
      rw [show (∑ k ∈ Icc 1 n, r ^ k) ^ 3 = (∑ i ∈ Icc 1 n, r ^ i) * (∑ j ∈ Icc 1 n, r ^ j) * (∑ l ∈ Icc 1 n, r ^ l) by ring]
      simp_rw [sum_mul, mul_sum, ← pow_add]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        rw [sum_mul]; exact sum_congr rfl fun l _ => by rw [← pow_add]; congr 1; omega
    rw [hpow, ← sum_fiberwise_of_maps_to (t := Icc 3 (3 * n)) (g := fun t => t.1 + t.2.1 + t.2.2)
      (fun _ ht => by simp only [S, mem_product, mem_Icc] at ht ⊢; omega)]
    exact sum_congr rfl fun k _ => by
      rw [sum_congr rfl fun _ ht => by rw [(mem_filter.mp ht).2], sum_const, nsmul_eq_mul]
  have hsub : Icc 3 (n + 2) ⊆ Icc 3 (3 * n) := fun _ hk => by simp only [mem_Icc] at hk ⊢; omega
  have hX2 : 3 * r ^ 2 * powSum 2 n r = ∑ k ∈ Icc 3 (3 * n),
      (if 3 ≤ k ∧ k ≤ n + 2 then 3 * ((k : ℝ) - 2) ^ 2 else 0) * r ^ k := by
    rw [powSum, mul_sum, ← sum_subset hsub (fun _ _ hnk => by rw [if_neg (fun h => hnk (mem_Icc.mpr h)), zero_mul])]
    refine sum_bij (fun j _ => j + 2) (fun _ h => by simp only [mem_Icc] at h ⊢; omega) (fun _ _ _ _ h => by omega)
      (fun b hb => ⟨b - 2, by simp only [mem_Icc] at hb ⊢; omega, by simp only [mem_Icc] at hb; omega⟩)
      (fun j hj => by rw [if_pos (by simp only [mem_Icc] at hj; omega)]; push_cast; rw [pow_add]; ring)
  have hdiff : 3 * r ^ 2 * powSum 2 n r - (powSum 0 n r) ^ 3 = ∑ k ∈ Icc 3 (3 * n), c k * r ^ k := by
    rw [hX2, hX03, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by dsimp only [c]; ring
  have htri : ∀ m : ℕ, ((Icc 1 m ×ˢ Icc 1 m).filter fun p => p.1 + p.2 ≤ m + 1).card = m * (m + 1) / 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hu : (Icc 1 (m + 1) ×ˢ Icc 1 (m + 1)).filter (fun p => p.1 + p.2 ≤ m + 2) =
          (Icc 1 m ×ˢ Icc 1 m).filter (fun p => p.1 + p.2 ≤ m + 1) ∪ (Icc 1 (m + 1)).image (fun i => (i, m + 2 - i)) := by
        ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_Icc, mem_union, mem_image]
        constructor
        · intro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hs⟩
          exact if h : a + b ≤ m + 1 then Or.inl ⟨⟨⟨ha1, by omega⟩, ⟨hb1, by omega⟩⟩, h⟩
          else Or.inr ⟨a, ⟨ha1, ha2⟩, by ext <;> omega⟩
        · rintro (⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, h⟩ | ⟨i, ⟨hi1, hi2⟩, he⟩)
          · exact ⟨⟨⟨ha1, by omega⟩, ⟨hb1, by omega⟩⟩, by omega⟩
          · cases he; exact ⟨⟨⟨hi1, hi2⟩, ⟨by omega, by omega⟩⟩, by omega⟩
      rw [hu, card_union_of_disjoint (disjoint_left.mpr fun _ h1 h2 => by
          simp only [mem_filter, mem_image, mem_Icc] at h1 h2; rcases h2 with ⟨_, ⟨_, _⟩, rfl⟩; omega),
        ih, card_image_of_injOn (fun _ _ _ _ h => congr_arg Prod.fst h), Nat.card_Icc]
      have e1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
      have e2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
      have e3 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      omega
  have hclo : ∀ k ∈ Icc 3 (n + 2), 0 ≤ c k := fun k hk => by
    have ⟨hk1, hk2⟩ := mem_Icc.mp hk
    dsimp only [c]; rw [if_pos ⟨hk1, hk2⟩]
    have hle1 : cnt k ≤ ((Icc 1 (k - 2) ×ˢ Icc 1 (k - 2)).filter fun p => p.1 + p.2 ≤ k - 1).card :=
      card_le_card_of_injOn (fun t => (t.1, t.2.1))
        (fun t ht => by
          rcases mem_filter.mp ht with ⟨htp, hts⟩
          rcases mem_product.mp htp with ⟨ht1, ht23⟩
          rcases mem_product.mp ht23 with ⟨ht2, ht3⟩
          rcases mem_Icc.mp ht1 with ⟨ha1, ha2⟩
          rcases mem_Icc.mp ht2 with ⟨hb1, hb2⟩
          rcases mem_Icc.mp ht3 with ⟨hc1, hc2⟩
          dsimp only at hts ⊢
          exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha1, by omega⟩, mem_Icc.mpr ⟨hb1, by omega⟩⟩, by omega⟩)
        (fun a ha b hb h => by
          dsimp only at h
          have ha' : a.1 + a.2.1 + a.2.2 = k := (mem_filter.mp ha).2
          have hb' : b.1 + b.2.1 + b.2.2 = k := (mem_filter.mp hb).2
          have h1 : a.1 = b.1 := (Prod.mk.inj h).1; have h2 : a.2.1 = b.2.1 := (Prod.mk.inj h).2
          exact Prod.ext h1 (Prod.ext h2 (by omega)))
    have heq := htri (k - 2); rw [show k - 2 + 1 = k - 1 by omega] at heq
    have h2 : 2 * cnt k ≤ (k - 1) * (k - 2) := by
      have hm := Nat.mul_div_le ((k - 2) * (k - 1)) 2
      have hcomm : (k - 2) * (k - 1) = (k - 1) * (k - 2) := Nat.mul_comm _ _
      omega
    have h3 : (2 : ℝ) * cnt k ≤ ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)] at h3
    simp only [Nat.cast_one, Nat.cast_ofNat] at h3
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith [show 0 ≤ 6 * ((k : ℝ) - 2) ^ 2 - ((k : ℝ) - 1) * ((k : ℝ) - 2) by nlinarith]
  have hchi : ∀ k ∈ Icc (n + 3) (3 * n), c k ≤ 0 := fun k hk => by
    dsimp only [c]; rw [if_neg (by have := (mem_Icc.mp hk).1; omega)]; linarith [Nat.cast_nonneg (α := ℝ) (cnt k)]
  have hsum_c : 0 ≤ ∑ k ∈ Icc 3 (3 * n), c k := by
    have hA : ∑ k ∈ Icc 3 (3 * n), (if 3 ≤ k ∧ k ≤ n + 2 then 3 * ((k : ℝ) - 2) ^ 2 else 0) = 3 * powSum 2 n 1 := by
      rw [← sum_subset hsub (fun _ _ hnk => if_neg (fun h => hnk (mem_Icc.mpr h))), powSum, mul_sum]
      refine sum_bij (fun j _ => j - 2) (fun _ h => by simp only [mem_Icc] at h ⊢; omega)
        (fun _ ha _ hb h => by simp only [mem_Icc] at ha hb; omega)
        (fun b hb => ⟨b + 2, by simp only [mem_Icc] at hb ⊢; omega, by omega⟩)
        (fun j hj => by rw [if_pos (mem_Icc.mp hj), Nat.cast_sub (by have := (mem_Icc.mp hj).1; omega)]; simp)
    have hB : ∑ k ∈ Icc 3 (3 * n), (cnt k : ℝ) = (n : ℝ) ^ 3 := by
      have hf := card_eq_sum_card_fiberwise (s := S) (t := Icc 3 (3 * n)) (f := fun t => t.1 + t.2.1 + t.2.2)
        (fun t ht => by
          rcases mem_product.mp ht with ⟨ht1, ht23⟩
          rcases mem_product.mp ht23 with ⟨ht2, ht3⟩
          rcases mem_Icc.mp ht1 with ⟨ha1, ha2⟩
          rcases mem_Icc.mp ht2 with ⟨hb1, hb2⟩
          rcases mem_Icc.mp ht3 with ⟨hc1, hc2⟩
          dsimp only
          exact mem_Icc.mpr ⟨by omega, by omega⟩)
      have ht : S.card = n ^ 3 := by simp [S, pow_succ]; ring
      rw [← Nat.cast_sum, ← hf, ht]; push_cast; rfl
    simp only [c, sum_sub_distrib]; rw [hA, hB]
    have ⟨_, hf2, _, _⟩ := powSum_at_one n; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2eq : 6 * powSum 2 n 1 = (n : ℝ) * (n + 1) * (2 * n + 1) := hf2
    nlinarith
  have hsp : Icc 3 (3 * n) = Icc 3 (n + 2) ∪ Icc (n + 3) (3 * n) := by ext k; simp only [mem_Icc, mem_union]; omega
  have hd : Disjoint (Icc 3 (n + 2)) (Icc (n + 3) (3 * n)) :=
    disjoint_left.mpr fun _ h1 h2 => by simp only [mem_Icc] at h1 h2; omega
  rw [← sub_nonneg, hdiff, hsp, sum_union hd]
  have hlo : (∑ k ∈ Icc 3 (n + 2), c k) * r ^ (n + 2) ≤ ∑ k ∈ Icc 3 (n + 2), c k * r ^ k := by
    rw [sum_mul]; exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (mem_Icc.mp hk).2) (hclo k hk)
  have hhi : (∑ k ∈ Icc (n + 3) (3 * n), c k) * r ^ (n + 3) ≤ ∑ k ∈ Icc (n + 3) (3 * n), c k * r ^ k := by
    rw [sum_mul]; exact sum_le_sum fun k hk => by nlinarith [pow_le_pow_of_le_one hr0.le hr1 (mem_Icc.mp hk).1, hchi k hk]
  have hss : ∑ k ∈ Icc 3 (n + 2), c k + ∑ k ∈ Icc (n + 3) (3 * n), c k = ∑ k ∈ Icc 3 (3 * n), c k := by
    rw [← sum_union hd, ← hsp]
  nlinarith [sum_nonneg hclo, pow_le_pow_of_le_one hr0.le hr1 (by omega : n + 2 ≤ n + 3), pow_nonneg hr0.le (n + 3)]
lemma le_R000_2 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r ^ 2 * powSum 2 n r ≤ (r + 1) * (powSum 0 n r) ^ 3 := by
  rcases eq_or_lt_of_le hr1 with rfl | hlt
  · have ⟨h0, h2, _, _⟩ := powSum_at_one n; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [h0]; nlinarith
  have h1r : 0 < 1 - r := sub_pos.mpr hlt
  cases n with
  | zero => omega
  | succ N =>
    have hsplit : ∑ k ∈ range (2 * (N + 1)), (if k < N + 1 then (((N + 1 : ℝ) + k + 1) ^ 2 - 3 * ((k : ℝ) + 1) ^ 2)
        else (2 * (N + 1 : ℝ) - k - 1) ^ 2) * r ^ k ≥ 0 := sum_nonneg fun k _ => by
      refine mul_nonneg ?_ (pow_nonneg hr0.le k)
      split_ifs with h
      · have hk : (k : ℝ) ≤ N := by exact_mod_cast (by omega : k ≤ N)
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith
      · exact sq_nonneg _
    suffices hid : (r + 1) * (powSum 0 (N + 1) r) ^ 3 - r ^ 2 * powSum 2 (N + 1) r =
        r ^ (N + 4) * ∑ k ∈ range (2 * (N + 1)),
          (if k < N + 1 then (((N + 1 : ℝ) + k + 1) ^ 2 - 3 * ((k : ℝ) + 1) ^ 2)
          else (2 * (N + 1 : ℝ) - k - 1) ^ 2) * r ^ k by
      linarith [mul_nonneg (pow_nonneg hr0.le (N + 4)) hsplit]
    have hne : (1 - r) ^ 3 ≠ 0 := pow_ne_zero 3 h1r.ne'
    apply mul_left_cancel₀ hne
    have hsum1 : r * ∑ k ∈ range (N + 1), (((N + 1 : ℝ) + k + 1) ^ 2 - 3 * ((k : ℝ) + 1) ^ 2) * r ^ k =
        (N + 1 : ℝ) ^ 2 * powSum 0 (N + 1) r + 2 * (N + 1 : ℝ) * powSum 1 (N + 1) r - 2 * powSum 2 (N + 1) r := by
      have := sum_range_succ_powSum 0 (N + 1) r
      have := sum_range_succ_powSum 1 (N + 1) r
      have := sum_range_succ_powSum 2 (N + 1) r
      calc _ = (N + 1 : ℝ) ^ 2 * (r * ∑ k ∈ range (N + 1), ((k : ℝ) + 1) ^ 0 * r ^ k) +
              2 * (N + 1 : ℝ) * (r * ∑ k ∈ range (N + 1), ((k : ℝ) + 1) ^ 1 * r ^ k) -
              2 * (r * ∑ k ∈ range (N + 1), ((k : ℝ) + 1) ^ 2 * r ^ k) := by
            simp_rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [sum_range_succ_powSum, sum_range_succ_powSum, sum_range_succ_powSum]
    have hsum2 : ∑ k ∈ range (N + 1), (2 * (N + 1 : ℝ) - ((N + 1 + k : ℕ) : ℝ) - 1) ^ 2 * r ^ k =
        (N : ℝ) ^ 2 * (1 + powSum 0 N r) - 2 * (N : ℝ) * powSum 1 N r + powSum 2 N r := by
      have e0 := sum_range_eq_powSum 0 N r
      have e1 := sum_range_eq_powSum 1 N r
      have e2 := sum_range_eq_powSum 2 N r
      simp only [↓reduceIte, one_ne_zero, zero_add, OfNat.ofNat_ne_zero] at e0 e1 e2
      calc _ = (N : ℝ) ^ 2 * (∑ k ∈ range (N + 1), (k : ℝ) ^ 0 * r ^ k) -
              2 * (N : ℝ) * (∑ k ∈ range (N + 1), (k : ℝ) ^ 1 * r ^ k) +
              (∑ k ∈ range (N + 1), (k : ℝ) ^ 2 * r ^ k) := by
            simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
            exact sum_congr rfl fun _ _ => by push_cast; ring
        _ = _ := by rw [e0, e1, e2]
    have hsp : ∑ k ∈ range (2 * (N + 1)), (if k < N + 1 then (((N + 1 : ℝ) + k + 1) ^ 2 - 3 * ((k : ℝ) + 1) ^ 2)
        else (2 * (N + 1 : ℝ) - k - 1) ^ 2) * r ^ k =
        (∑ k ∈ range (N + 1), (((N + 1 : ℝ) + k + 1) ^ 2 - 3 * ((k : ℝ) + 1) ^ 2) * r ^ k) +
        r ^ (N + 1) * ∑ k ∈ range (N + 1), (2 * (N + 1 : ℝ) - ((N + 1 + k : ℕ) : ℝ) - 1) ^ 2 * r ^ k := by
      rw [show 2 * (N + 1) = (N + 1) + (N + 1) by omega, sum_range_add, mul_sum]
      congr 1
      · exact sum_congr rfl fun k hk => by rw [if_pos (mem_range.mp hk)]
      · exact sum_congr rfl fun k _ => by rw [if_neg (by omega), pow_add]; ring
    rw [hsp, show r ^ (N + 4) = r ^ (N + 3) * r by rw [← pow_succ], mul_add, mul_add]
    rw [show r ^ (N + 3) * r * ∑ k ∈ range (N + 1), (((N + 1 : ℝ) + k + 1) ^ 2 - 3 * ((k : ℝ) + 1) ^ 2) * r ^ k =
        r ^ (N + 3) * (r * ∑ k ∈ range (N + 1), (((N + 1 : ℝ) + k + 1) ^ 2 - 3 * ((k : ℝ) + 1) ^ 2) * r ^ k) by ring,
      hsum1, hsum2]
    have p0 := powSum_zero_eq (N + 1) r; have p1 := powSum_one_eq (N + 1) r; have p2 := powSum_two_eq (N + 1) r
    have q0 := powSum_zero_eq N r; have q1 := powSum_one_eq N r; have q2 := powSum_two_eq N r
    have hX03 : (1 - r) ^ 3 * (powSum 0 (N + 1) r) ^ 3 = (r - r ^ (N + 2)) ^ 3 := by
      calc _ = ((1 - r) * powSum 0 (N + 1) r) ^ 3 := by ring
        _ = _ := by rw [p0]
    have hrhs : (1 - r) ^ 3 * (r ^ (N + 3) * ((N + 1 : ℝ) ^ 2 * powSum 0 (N + 1) r + 2 * (N + 1 : ℝ) * powSum 1 (N + 1) r -
          2 * powSum 2 (N + 1) r) + r ^ (N + 3) * r * r ^ (N + 1) * ((N : ℝ) ^ 2 * (1 + powSum 0 N r) - 2 * (N : ℝ) * powSum 1 N r + powSum 2 N r)) =
        r ^ (N + 3) * ((N + 1 : ℝ) ^ 2 * (1 - r) ^ 2 * ((1 - r) * powSum 0 (N + 1) r) +
          2 * (N + 1 : ℝ) * (1 - r) * ((1 - r) ^ 2 * powSum 1 (N + 1) r) -
          2 * ((1 - r) ^ 3 * powSum 2 (N + 1) r) +
          r * r ^ (N + 1) * ((N : ℝ) ^ 2 * (1 - r) ^ 3 + (N : ℝ) ^ 2 * (1 - r) ^ 2 * ((1 - r) * powSum 0 N r) -
            2 * (N : ℝ) * (1 - r) * ((1 - r) ^ 2 * powSum 1 N r) + (1 - r) ^ 3 * powSum 2 N r)) := by ring
    have hlhs : (1 - r) ^ 3 * ((r + 1) * powSum 0 (N + 1) r ^ 3 - r ^ 2 * powSum 2 (N + 1) r) =
        (r + 1) * ((1 - r) ^ 3 * powSum 0 (N + 1) r ^ 3) - r ^ 2 * ((1 - r) ^ 3 * powSum 2 (N + 1) r) := by ring
    rw [hlhs, hX03, p2, ← mul_add ((1 - r) ^ 3),
      show r ^ (N + 3) * ((N + 1 : ℝ) ^ 2 * powSum 0 (N + 1) r + 2 * (N + 1 : ℝ) * powSum 1 (N + 1) r - 2 * powSum 2 (N + 1) r) +
        r ^ (N + 3) * r * (r ^ (N + 1) * ((N : ℝ) ^ 2 * (1 + powSum 0 N r) - 2 * (N : ℝ) * powSum 1 N r + powSum 2 N r)) =
        r ^ (N + 3) * ((N + 1 : ℝ) ^ 2 * powSum 0 (N + 1) r + 2 * (N + 1 : ℝ) * powSum 1 (N + 1) r - 2 * powSum 2 (N + 1) r) +
          r ^ (N + 3) * r * r ^ (N + 1) * ((N : ℝ) ^ 2 * (1 + powSum 0 N r) - 2 * (N : ℝ) * powSum 1 N r + powSum 2 N r) by ring,
      hrhs, p0, p1, p2, q0, q1, q2]
    simp only [pow_add, pow_one]; push_cast; ring
lemma le_R02_3 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r * (r + 1) * powSum 3 n r ≤ (r ^ 2 + 4 * r + 1) * powSum 0 n r * powSum 2 n r := by
  rcases eq_or_lt_of_le hr1 with rfl | hlt
  · have ⟨h0, h2, h3, _⟩ := powSum_at_one n; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [h0]; nlinarith
  have h1r : 0 < 1 - r := sub_pos.mpr hlt
  cases n with
  | zero => omega
  | succ N =>
    have hnn : 0 ≤ ((N + 1 : ℝ) * (N + 2) ^ 2 - 1) + (N + 1 : ℝ) ^ 2 * r ^ (N + 1) +
        ∑ k ∈ Icc 1 N, ((N + 1 : ℝ) * (N + 2) * (2 * N + 3) - (2 * k + 1) * ((k : ℝ) ^ 2 + k + 1)) * r ^ k := by
      have hn1 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      refine add_nonneg (add_nonneg (by nlinarith) (by positivity)) (sum_nonneg fun k hk => ?_)
      have hk1 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk2 : (k : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hk).2
      have hm1 : (2 * (k : ℝ) + 1) ≤ 2 * N + 3 := by linarith
      have hm2 : (k : ℝ) ^ 2 + k + 1 ≤ (N + 1) * (N + 2) := by nlinarith
      exact mul_nonneg (by linarith [mul_le_mul hm1 hm2 (by positivity) (by positivity)]) (pow_nonneg hr0.le k)
    suffices hid : (r ^ 2 + 4 * r + 1) * powSum 0 (N + 1) r * powSum 2 (N + 1) r - r * (r + 1) * powSum 3 (N + 1) r =
        r ^ (N + 3) * (((N + 1 : ℝ) * (N + 2) ^ 2 - 1) + (N + 1 : ℝ) ^ 2 * r ^ (N + 1) +
          ∑ k ∈ Icc 1 N, ((N + 1 : ℝ) * (N + 2) * (2 * N + 3) - (2 * k + 1) * ((k : ℝ) ^ 2 + k + 1)) * r ^ k) by
      linarith [mul_nonneg (pow_nonneg hr0.le (N + 3)) hnn]
    apply mul_left_cancel₀ (pow_ne_zero 4 h1r.ne')
    have hsum : ∑ k ∈ Icc 1 N, ((N + 1 : ℝ) * (N + 2) * (2 * N + 3) - (2 * k + 1) * ((k : ℝ) ^ 2 + k + 1)) * r ^ k =
        ((N + 1 : ℝ) * (N + 2) * (2 * N + 3) - 1) * powSum 0 N r - 3 * powSum 1 N r - 3 * powSum 2 N r - 2 * powSum 3 N r := by
      simp only [powSum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [hsum]
    have p0 := powSum_zero_eq (N + 1) r; have p2 := powSum_two_eq (N + 1) r; have p3 := powSum_three_eq (N + 1) r
    have q0 := powSum_zero_eq N r; have q1 := powSum_one_eq N r; have q2 := powSum_two_eq N r; have q3 := powSum_three_eq N r
    rw [show (1 - r) ^ 4 * ((r ^ 2 + 4 * r + 1) * powSum 0 (N + 1) r * powSum 2 (N + 1) r - r * (r + 1) * powSum 3 (N + 1) r) =
        (r ^ 2 + 4 * r + 1) * ((1 - r) * powSum 0 (N + 1) r) * ((1 - r) ^ 3 * powSum 2 (N + 1) r) -
        r * (r + 1) * ((1 - r) ^ 4 * powSum 3 (N + 1) r) by ring,
      p0, p2, p3,
      show (1 - r) ^ 4 * (r ^ (N + 3) * (((N + 1 : ℝ) * (N + 2) ^ 2 - 1) + (N + 1 : ℝ) ^ 2 * r ^ (N + 1) +
          (((N + 1 : ℝ) * (N + 2) * (2 * N + 3) - 1) * powSum 0 N r - 3 * powSum 1 N r - 3 * powSum 2 N r - 2 * powSum 3 N r))) =
        r ^ (N + 3) * (((N + 1 : ℝ) * (N + 2) ^ 2 - 1) * (1 - r) ^ 4 + (N + 1 : ℝ) ^ 2 * r ^ (N + 1) * (1 - r) ^ 4 +
          ((N + 1 : ℝ) * (N + 2) * (2 * N + 3) - 1) * (1 - r) ^ 3 * ((1 - r) * powSum 0 N r) -
          3 * (1 - r) ^ 2 * ((1 - r) ^ 2 * powSum 1 N r) -
          3 * (1 - r) * ((1 - r) ^ 3 * powSum 2 N r) -
          2 * ((1 - r) ^ 4 * powSum 3 N r)) by ring,
      q0, q1, q2, q3]
    simp only [pow_add, pow_one]; push_cast; ring
lemma le_R002_4 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r ^ 2 * powSum 4 n r ≤ (r ^ 2 + 10 * r + 1) * (powSum 0 n r) ^ 2 * powSum 2 n r := by
  rcases eq_or_lt_of_le hr1 with rfl | hlt
  · have ⟨h0, h2, _, h4⟩ := powSum_at_one n; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [h0]
    have h2' : powSum 2 n 1 = n * (n + 1) * (2 * n + 1) / 6 := by linarith
    have h4' : powSum 4 n 1 = n * (n + 1) * (2 * n + 1) * (3 * n ^ 2 + 3 * n - 1) / 30 := by linarith
    rw [h2', h4']
    have hdiff : (1 ^ 2 + 10 * 1 + 1) * (n : ℝ) ^ 2 * (n * (n + 1) * (2 * n + 1) / 6) -
        1 ^ 2 * (n * (n + 1) * (2 * n + 1) * (3 * n ^ 2 + 3 * n - 1) / 30) =
        n * (n + 1) * (2 * n + 1) * (57 * n ^ 2 - 3 * n + 1) / 30 := by ring
    linarith [show 0 ≤ (n : ℝ) * (n + 1) * (2 * n + 1) * (57 * n ^ 2 - 3 * n + 1) / 30 by
      have : 0 ≤ 57 * (n : ℝ) ^ 2 - 3 * n + 1 := by nlinarith
      positivity]
  have h1r : 0 < 1 - r := sub_pos.mpr hlt
  cases n with
  | zero => omega
  | succ N =>
    let dlo : ℕ → ℝ := fun k => (N + 1 : ℝ) ^ 4 + 4 * (k + 1) * (N + 1) ^ 3 - 2 * ((k : ℝ) + 1) ^ 4 +
      (6 * k + 5) * (N + 1) ^ 2 + 2 * (k + 1) * (N + 1)
    let dhi : ℕ → ℝ := fun k => (2 * (N + 1 : ℝ) - 1 - k) ^ 2 * (2 * (N + 1 : ℝ) ^ 2 + ((k : ℝ) + 1) ^ 2) +
      2 * (N + 1 : ℝ) * (3 * (N + 1) + 1) * (2 * (N + 1) - 1 - k) + (N + 1 : ℝ) ^ 2
    have hnn : 0 ≤ (∑ k ∈ range (N + 1), dlo k * r ^ k) + r ^ (N + 1) * ∑ k ∈ range (N + 1), dhi (N + 1 + k) * r ^ k := by
      refine add_nonneg (sum_nonneg fun k hk => mul_nonneg ?_ (pow_nonneg hr0.le k))
        (mul_nonneg (pow_nonneg hr0.le _) (sum_nonneg fun k hk => mul_nonneg ?_ (pow_nonneg hr0.le k)))
      · have hk1 : (k : ℝ) + 1 ≤ N + 1 := by exact_mod_cast (mem_range.mp hk)
        have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        dsimp only [dlo]
        have h4 : ((k : ℝ) + 1) ^ 4 ≤ (N + 1 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hk1 4
        have h3 : ((k : ℝ) + 1) ^ 4 ≤ ((k : ℝ) + 1) * (N + 1 : ℝ) ^ 3 := by
          calc ((k : ℝ) + 1) ^ 4 = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 3 := by ring
            _ ≤ ((k : ℝ) + 1) * (N + 1 : ℝ) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hk1 3) (by linarith)
        have hpos1 : 0 ≤ (6 * (k : ℝ) + 5) * (N + 1 : ℝ) ^ 2 + 2 * (k + 1) * (N + 1) := by positivity
        have hpos2 : 0 ≤ ((k : ℝ) + 1) * (N + 1 : ℝ) ^ 3 := by positivity
        linarith
      · have hk1 : (k : ℝ) ≤ N := by exact_mod_cast (by have := mem_range.mp hk; omega : k ≤ N)
        have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        dsimp only [dhi]; push_cast
        have hsub : 0 ≤ 2 * ((N : ℝ) + 1) - 1 - ((N : ℝ) + 1 + k) := by linarith
        nlinarith [sq_nonneg (2 * ((N : ℝ) + 1) - 1 - ((N : ℝ) + 1 + k))]
    suffices hid : (r ^ 2 + 10 * r + 1) * (powSum 0 (N + 1) r) ^ 2 * powSum 2 (N + 1) r - r ^ 2 * powSum 4 (N + 1) r =
        r ^ (N + 4) * ((∑ k ∈ range (N + 1), dlo k * r ^ k) + r ^ (N + 1) * ∑ k ∈ range (N + 1), dhi (N + 1 + k) * r ^ k) by
      linarith [mul_nonneg (pow_nonneg hr0.le (N + 4)) hnn]
    apply mul_left_cancel₀ (pow_ne_zero 5 h1r.ne')
    have hs1 : r * ∑ k ∈ range (N + 1), dlo k * r ^ k =
        ((N + 1 : ℝ) ^ 4 + 5 * (N + 1) ^ 2) * powSum 0 (N + 1) r +
        (4 * (N + 1 : ℝ) ^ 3 + 6 * (N + 1) ^ 2 + 2 * (N + 1)) * powSum 1 (N + 1) r -
        6 * (N + 1 : ℝ) ^ 2 * powSum 0 (N + 1) r - 2 * powSum 4 (N + 1) r := by
      calc _ = ((N + 1 : ℝ) ^ 4 - (N + 1) ^ 2) * (r * ∑ k ∈ range (N + 1), ((k : ℝ) + 1) ^ 0 * r ^ k) +
              (4 * (N + 1 : ℝ) ^ 3 + 6 * (N + 1) ^ 2 + 2 * (N + 1)) * (r * ∑ k ∈ range (N + 1), ((k : ℝ) + 1) ^ 1 * r ^ k) -
              2 * (r * ∑ k ∈ range (N + 1), ((k : ℝ) + 1) ^ 4 * r ^ k) := by
            simp_rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by dsimp only [dlo]; ring
        _ = _ := by rw [sum_range_succ_powSum, sum_range_succ_powSum, sum_range_succ_powSum]; ring
    have hs2 : ∑ k ∈ range (N + 1), dhi (N + 1 + k) * r ^ k =
        (3 * (N : ℝ) ^ 4 + 14 * N ^ 3 + 21 * N ^ 2 + 10 * N + 1) * (1 + powSum 0 N r) +
        (-4 * (N : ℝ) ^ 3 - 18 * N ^ 2 - 26 * N - 8) * powSum 1 N r +
        6 * powSum 2 N r + 4 * powSum 3 N r + powSum 4 N r := by
      have e0 := sum_range_eq_powSum 0 N r; have e1 := sum_range_eq_powSum 1 N r
      have e2 := sum_range_eq_powSum 2 N r; have e3 := sum_range_eq_powSum 3 N r; have e4 := sum_range_eq_powSum 4 N r
      simp only [↓reduceIte, one_ne_zero, zero_add, OfNat.ofNat_ne_zero] at e0 e1 e2 e3 e4
      rw [← e0, ← e1, ← e2, ← e3, ← e4]
      simp_rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by dsimp only [dhi]; push_cast; simp only [pow_zero, pow_one, one_mul]; ring
    rw [show r ^ (N + 4) = r ^ (N + 3) * r by rw [← pow_succ], mul_add,
      show r ^ (N + 3) * r * ∑ k ∈ range (N + 1), dlo k * r ^ k = r ^ (N + 3) * (r * ∑ k ∈ range (N + 1), dlo k * r ^ k) by ring,
      hs1, hs2]
    have p0 := powSum_zero_eq (N + 1) r; have p1 := powSum_one_eq (N + 1) r; have p2 := powSum_two_eq (N + 1) r
    have p4 := powSum_four_eq (N + 1) r
    have q0 := powSum_zero_eq N r; have q1 := powSum_one_eq N r; have q2 := powSum_two_eq N r
    have q3 := powSum_three_eq N r; have q4 := powSum_four_eq N r
    have hX02 : (1 - r) ^ 2 * (powSum 0 (N + 1) r) ^ 2 = (r - r ^ (N + 2)) ^ 2 := by
      calc _ = ((1 - r) * powSum 0 (N + 1) r) ^ 2 := by ring
        _ = _ := by rw [p0]
    have hlhs : (1 - r) ^ 5 * ((r ^ 2 + 10 * r + 1) * (powSum 0 (N + 1) r) ^ 2 * powSum 2 (N + 1) r - r ^ 2 * powSum 4 (N + 1) r) =
        (r ^ 2 + 10 * r + 1) * ((1 - r) ^ 2 * (powSum 0 (N + 1) r) ^ 2) * ((1 - r) ^ 3 * powSum 2 (N + 1) r) -
        r ^ 2 * ((1 - r) ^ 5 * powSum 4 (N + 1) r) := by ring
    have hrhs : (1 - r) ^ 5 * (r ^ (N + 3) * (((N + 1 : ℝ) ^ 4 + 5 * (N + 1) ^ 2) * powSum 0 (N + 1) r +
          (4 * (N + 1 : ℝ) ^ 3 + 6 * (N + 1) ^ 2 + 2 * (N + 1)) * powSum 1 (N + 1) r -
          6 * (N + 1 : ℝ) ^ 2 * powSum 0 (N + 1) r - 2 * powSum 4 (N + 1) r) +
          r ^ (N + 3) * r * r ^ (N + 1) * ((3 * (N : ℝ) ^ 4 + 14 * N ^ 3 + 21 * N ^ 2 + 10 * N + 1) * (1 + powSum 0 N r) +
            (-4 * (N : ℝ) ^ 3 - 18 * N ^ 2 - 26 * N - 8) * powSum 1 N r +
            6 * powSum 2 N r + 4 * powSum 3 N r + powSum 4 N r)) =
        r ^ (N + 3) * (((N + 1 : ℝ) ^ 4 - (N + 1) ^ 2) * (1 - r) ^ 4 * ((1 - r) * powSum 0 (N + 1) r) +
          (4 * (N + 1 : ℝ) ^ 3 + 6 * (N + 1) ^ 2 + 2 * (N + 1)) * (1 - r) ^ 3 * ((1 - r) ^ 2 * powSum 1 (N + 1) r) -
          2 * ((1 - r) ^ 5 * powSum 4 (N + 1) r) +
          r * r ^ (N + 1) * ((3 * (N : ℝ) ^ 4 + 14 * N ^ 3 + 21 * N ^ 2 + 10 * N + 1) * (1 - r) ^ 5 +
            (3 * (N : ℝ) ^ 4 + 14 * N ^ 3 + 21 * N ^ 2 + 10 * N + 1) * (1 - r) ^ 4 * ((1 - r) * powSum 0 N r) +
            (-4 * (N : ℝ) ^ 3 - 18 * N ^ 2 - 26 * N - 8) * (1 - r) ^ 3 * ((1 - r) ^ 2 * powSum 1 N r) +
            6 * (1 - r) ^ 2 * ((1 - r) ^ 3 * powSum 2 N r) +
            4 * (1 - r) * ((1 - r) ^ 4 * powSum 3 N r) +
            ((1 - r) ^ 5 * powSum 4 N r))) := by ring
    rw [hlhs, hX02, p2, p4,
      show r ^ (N + 3) * (((N + 1 : ℝ) ^ 4 + 5 * (N + 1) ^ 2) * powSum 0 (N + 1) r +
          (4 * (N + 1 : ℝ) ^ 3 + 6 * (N + 1) ^ 2 + 2 * (N + 1)) * powSum 1 (N + 1) r -
          6 * (N + 1 : ℝ) ^ 2 * powSum 0 (N + 1) r - 2 * powSum 4 (N + 1) r) +
        r ^ (N + 3) * r * (r ^ (N + 1) * ((3 * (N : ℝ) ^ 4 + 14 * N ^ 3 + 21 * N ^ 2 + 10 * N + 1) * (1 + powSum 0 N r) +
          (-4 * (N : ℝ) ^ 3 - 18 * N ^ 2 - 26 * N - 8) * powSum 1 N r +
          6 * powSum 2 N r + 4 * powSum 3 N r + powSum 4 N r)) =
        r ^ (N + 3) * (((N + 1 : ℝ) ^ 4 + 5 * (N + 1) ^ 2) * powSum 0 (N + 1) r +
          (4 * (N + 1 : ℝ) ^ 3 + 6 * (N + 1) ^ 2 + 2 * (N + 1)) * powSum 1 (N + 1) r -
          6 * (N + 1 : ℝ) ^ 2 * powSum 0 (N + 1) r - 2 * powSum 4 (N + 1) r) +
          r ^ (N + 3) * r * r ^ (N + 1) * ((3 * (N : ℝ) ^ 4 + 14 * N ^ 3 + 21 * N ^ 2 + 10 * N + 1) * (1 + powSum 0 N r) +
            (-4 * (N : ℝ) ^ 3 - 18 * N ^ 2 - 26 * N - 8) * powSum 1 N r +
            6 * powSum 2 N r + 4 * powSum 3 N r + powSum 4 N r) by ring,
      hrhs, p0, p1, p4, q0, q1, q2, q3, q4]
    simp only [pow_add, pow_one]; push_cast; ring
lemma le_R22_04 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (r + 1) * powSum 0 n r * powSum 4 n r ≤ (r ^ 2 + 10 * r + 1) * (powSum 2 n r) ^ 2 := by
  rcases eq_or_lt_of_le hr1 with rfl | hlt
  · have ⟨h0, h2, _, h4⟩ := powSum_at_one n; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [h0]
    have h2' : powSum 2 n 1 = n * (n + 1) * (2 * n + 1) / 6 := by linarith
    have h4' : powSum 4 n 1 = n * (n + 1) * (2 * n + 1) * (3 * n ^ 2 + 3 * n - 1) / 30 := by linarith
    rw [h2', h4']
    have hdiff : (1 ^ 2 + 10 * 1 + 1) * (n * (n + 1) * (2 * n + 1) / 6) ^ 2 -
        (1 + 1) * n * (n * (n + 1) * (2 * n + 1) * (3 * n ^ 2 + 3 * n - 1) / 30) =
        (n : ℝ) ^ 2 * (n + 1) * (2 * n + 1) * (7 * n ^ 2 + 12 * n + 6) / 15 := by ring
    linarith [show 0 ≤ (n : ℝ) ^ 2 * (n + 1) * (2 * n + 1) * (7 * n ^ 2 + 12 * n + 6) / 15 by positivity]
  have h1r : 0 < 1 - r := sub_pos.mpr hlt
  cases n with
  | zero => omega
  | succ N =>
    let e : ℕ → ℝ := fun k => (N + 1 : ℝ) ^ 3 + 2 * ((N + 1 : ℝ) - k) *
      ((k : ℝ) * (N + 1) ^ 2 + (3 * (k : ℝ) ^ 2 + 4 * k + 2) * (N + 1) + ((k : ℝ) + 1) ^ 2 * (k + 2))
    have hnn : 0 ≤ ∑ k ∈ range (N + 2), e k * r ^ k := sum_nonneg fun k hk => by
      have hk1 : (k : ℝ) ≤ N + 1 := by exact_mod_cast (by have := mem_range.mp hk; omega : k ≤ N + 1)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      exact mul_nonneg (by
        dsimp only [e]
        have hp : 0 ≤ (k : ℝ) * (N + 1) ^ 2 + (3 * (k : ℝ) ^ 2 + 4 * k + 2) * (N + 1) + ((k : ℝ) + 1) ^ 2 * (k + 2) := by positivity
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ N + 1) 3]) (pow_nonneg hr0.le k)
    suffices hid : (r ^ 2 + 10 * r + 1) * (powSum 2 (N + 1) r) ^ 2 - (r + 1) * powSum 0 (N + 1) r * powSum 4 (N + 1) r =
        (N + 1 : ℝ) * r ^ (N + 3) * ∑ k ∈ range (N + 2), e k * r ^ k by
      linarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ N + 1) (pow_nonneg hr0.le (N + 3))) hnn]
    apply mul_left_cancel₀ (pow_ne_zero 6 h1r.ne')
    have hs : ∑ k ∈ range (N + 2), e k * r ^ k =
        ((N + 1 : ℝ) ^ 3 + 4 * (N + 1) ^ 2 + 4 * (N + 1)) * (1 + powSum 0 (N + 1) r) +
        (2 * (N + 1 : ℝ) ^ 3 + 8 * (N + 1) ^ 2 + 6 * (N + 1) - 4) * powSum 1 (N + 1) r +
        (4 * (N + 1 : ℝ) ^ 2 - 10) * powSum 2 (N + 1) r +
        (-4 * (N + 1 : ℝ) - 8) * powSum 3 (N + 1) r - 2 * powSum 4 (N + 1) r := by
      have e0 := sum_range_eq_powSum 0 (N + 1) r; have e1 := sum_range_eq_powSum 1 (N + 1) r
      have e2 := sum_range_eq_powSum 2 (N + 1) r; have e3 := sum_range_eq_powSum 3 (N + 1) r
      have e4 := sum_range_eq_powSum 4 (N + 1) r
      simp only [↓reduceIte, one_ne_zero, zero_add, OfNat.ofNat_ne_zero] at e0 e1 e2 e3 e4
      rw [← e0, ← e1, ← e2, ← e3, ← e4]
      simp_rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by dsimp only [e]; simp only [pow_zero, pow_one, one_mul]; ring
    rw [hs]
    have p0 := powSum_zero_eq (N + 1) r; have p1 := powSum_one_eq (N + 1) r; have p2 := powSum_two_eq (N + 1) r
    have p3 := powSum_three_eq (N + 1) r; have p4 := powSum_four_eq (N + 1) r
    have hX2_2 : (1 - r) ^ 6 * (powSum 2 (N + 1) r) ^ 2 = ((1 - r) ^ 3 * powSum 2 (N + 1) r) ^ 2 := by ring
    rw [show (1 - r) ^ 6 * ((r ^ 2 + 10 * r + 1) * (powSum 2 (N + 1) r) ^ 2 - (r + 1) * powSum 0 (N + 1) r * powSum 4 (N + 1) r) =
        (r ^ 2 + 10 * r + 1) * ((1 - r) ^ 6 * (powSum 2 (N + 1) r) ^ 2) -
        (r + 1) * ((1 - r) * powSum 0 (N + 1) r) * ((1 - r) ^ 5 * powSum 4 (N + 1) r) by ring,
      hX2_2, p0, p2, p4,
      show (1 - r) ^ 6 * ((N + 1 : ℝ) * r ^ (N + 3) * (((N + 1 : ℝ) ^ 3 + 4 * (N + 1) ^ 2 + 4 * (N + 1)) * (1 + powSum 0 (N + 1) r) +
          (2 * (N + 1 : ℝ) ^ 3 + 8 * (N + 1) ^ 2 + 6 * (N + 1) - 4) * powSum 1 (N + 1) r +
          (4 * (N + 1 : ℝ) ^ 2 - 10) * powSum 2 (N + 1) r +
          (-4 * (N + 1 : ℝ) - 8) * powSum 3 (N + 1) r - 2 * powSum 4 (N + 1) r)) =
        (N + 1 : ℝ) * r ^ (N + 3) * (((N + 1 : ℝ) ^ 3 + 4 * (N + 1) ^ 2 + 4 * (N + 1)) * (1 - r) ^ 6 +
          ((N + 1 : ℝ) ^ 3 + 4 * (N + 1) ^ 2 + 4 * (N + 1)) * (1 - r) ^ 5 * ((1 - r) * powSum 0 (N + 1) r) +
          (2 * (N + 1 : ℝ) ^ 3 + 8 * (N + 1) ^ 2 + 6 * (N + 1) - 4) * (1 - r) ^ 4 * ((1 - r) ^ 2 * powSum 1 (N + 1) r) +
          (4 * (N + 1 : ℝ) ^ 2 - 10) * (1 - r) ^ 3 * ((1 - r) ^ 3 * powSum 2 (N + 1) r) +
          (-4 * (N + 1 : ℝ) - 8) * (1 - r) ^ 2 * ((1 - r) ^ 4 * powSum 3 (N + 1) r) -
          2 * (1 - r) * ((1 - r) ^ 5 * powSum 4 (N + 1) r)) by ring,
      p0, p1, p2, p3, p4]
    simp only [pow_add, pow_one]; push_cast; ring
private lemma c_lo_nonneg (n k : ℕ) (hn : 1 ≤ n) (hk : k < n) :
    0 ≤ -12 * (k : ℝ) ^ 7 - 42 * k ^ 6 * n - 84 * k ^ 6 + 168 * k ^ 5 * n ^ 2 + 126 * k ^ 5 * n - 294 * k ^ 5 +
      420 * k ^ 4 * n ^ 2 + 315 * k ^ 4 * n - 630 * k ^ 4 + 1400 * k ^ 3 * n ^ 2 + 1680 * k ^ 3 * n - 798 * k ^ 3 +
      1680 * k ^ 2 * n ^ 2 + 2247 * k ^ 2 * n - 546 * k ^ 2 + 1372 * k * n ^ 2 + 1974 * k * n - 156 * k +
      420 * n ^ 2 + 630 * n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 ≤ (k : ℝ) / n := by positivity
  have hL1 : (k : ℝ) / n ≤ 1 := (div_le_one hn0).mpr (by exact_mod_cast hk.le)
  set L : ℝ := k / n
  have hkL : (k : ℝ) = L * n := by dsimp [L]; field_simp
  rw [hkL]
  have h7 : 0 ≤ -12 * L ^ 7 - 42 * L ^ 6 + 168 * L ^ 5 := by nlinarith [pow_nonneg hL0 5, pow_le_one₀ hL0 hL1 (n := 2)]
  have h6 : 0 ≤ -84 * L ^ 6 + 126 * L ^ 5 + 420 * L ^ 4 := by nlinarith [pow_nonneg hL0 4, pow_le_one₀ hL0 hL1 (n := 2)]
  have h5 : 0 ≤ -294 * L ^ 5 + 315 * L ^ 4 + 1400 * L ^ 3 := by nlinarith [pow_nonneg hL0 3, pow_le_one₀ hL0 hL1 (n := 2)]
  have h4 : 0 ≤ -630 * L ^ 4 + 1680 * L ^ 3 + 1680 * L ^ 2 := by nlinarith [pow_nonneg hL0 2, pow_le_one₀ hL0 hL1 (n := 2)]
  have h3 : 0 ≤ -798 * L ^ 3 + 2247 * L ^ 2 + 1372 * L := by nlinarith [hL0, pow_le_one₀ hL0 hL1 (n := 2)]
  have h2 : 0 ≤ -546 * L ^ 2 + 1974 * L + 420 := by nlinarith [hL0, hL1]
  have h1 : 0 ≤ 630 - 156 * L := by linarith
  have heq : -12 * (L * n) ^ 7 - 42 * (L * n) ^ 6 * n - 84 * (L * n) ^ 6 + 168 * (L * n) ^ 5 * n ^ 2 +
      126 * (L * n) ^ 5 * n - 294 * (L * n) ^ 5 + 420 * (L * n) ^ 4 * n ^ 2 + 315 * (L * n) ^ 4 * n -
      630 * (L * n) ^ 4 + 1400 * (L * n) ^ 3 * n ^ 2 + 1680 * (L * n) ^ 3 * n - 798 * (L * n) ^ 3 +
      1680 * (L * n) ^ 2 * n ^ 2 + 2247 * (L * n) ^ 2 * n - 546 * (L * n) ^ 2 + 1372 * (L * n) * n ^ 2 +
      1974 * (L * n) * n - 156 * (L * n) + 420 * n ^ 2 + 630 * n =
      (-12 * L ^ 7 - 42 * L ^ 6 + 168 * L ^ 5) * n ^ 7 + (-84 * L ^ 6 + 126 * L ^ 5 + 420 * L ^ 4) * n ^ 6 +
      (-294 * L ^ 5 + 315 * L ^ 4 + 1400 * L ^ 3) * n ^ 5 + (-630 * L ^ 4 + 1680 * L ^ 3 + 1680 * L ^ 2) * n ^ 4 +
      (-798 * L ^ 3 + 2247 * L ^ 2 + 1372 * L) * n ^ 3 + (-546 * L ^ 2 + 1974 * L + 420) * n ^ 2 +
      (630 - 156 * L) * n := by ring
  rw [heq]; positivity
private lemma c_hi_nonneg (n j : ℕ) (hn : 1 ≤ n) (hj : j < n) :
    0 ≤ (114 * (n : ℝ) ^ 7 + 966 * n ^ 6 + 2765 * n ^ 5 + 840 * n ^ 4 - 4739 * n ^ 3 - 3486 * n ^ 2 + 2490 * n + 2520) +
      (504 * (n : ℝ) ^ 6 + 1722 * n ^ 5 - 3150 * n ^ 4 - 11340 * n ^ 3 - 4060 * n ^ 2 + 10374 * n + 8220) * j +
      (-42 * (n : ℝ) ^ 5 - 3780 * n ^ 4 - 7980 * n ^ 3 + 1260 * n ^ 2 + 15561 * n + 11172) * j ^ 2 +
      (-1260 * (n : ℝ) ^ 4 - 2100 * n ^ 3 + 3640 * n ^ 2 + 11760 * n + 8358) * j ^ 3 +
      (210 * (n : ℝ) ^ 3 + 1890 * n ^ 2 + 4935 * n + 3780) * j ^ 4 +
      (336 * (n : ℝ) ^ 2 + 1134 * n + 1050) * j ^ 5 +
      (126 * (n : ℝ) + 168) * j ^ 6 + 12 * (j : ℝ) ^ 7 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set v : ℝ := (n : ℝ) - 1 - j
  have hv0 : 0 ≤ v := by
    dsimp [v]
    have hjR : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    linarith
  have hvn : v ≤ n := by dsimp [v]; linarith [Nat.cast_nonneg (α := ℝ) j]
  set L : ℝ := v / n; set u : ℝ := 1 - L
  have hL0 : 0 ≤ L := by positivity
  have hL1 : L ≤ 1 := (div_le_one hn0).mpr hvn
  have hu0 : 0 ≤ u := sub_nonneg.mpr hL1
  have hu1 : u ≤ 1 := by linarith
  have hjL : (j : ℝ) = n - 1 - L * n := by
    have : L * n = v := by dsimp [L]; field_simp
    dsimp [v] at this; linarith
  set p7 := -12 * L ^ 7 + 210 * L ^ 6 - 1344 * L ^ 5 + 4200 * L ^ 4 - 5880 * L ^ 3 + 2940 * L ^ 2
  set p6 := 84 * L ^ 6 - 882 * L ^ 5 + 3360 * L ^ 4 - 3360 * L ^ 3 - 2520 * L ^ 2 + 3780 * L
  set p5 := -294 * L ^ 5 + 2625 * L ^ 4 - 7000 * L ^ 3 + 7770 * L ^ 2 - 4200 * L + 2100
  set p4 := 630 * L ^ 4 - 3360 * L ^ 3 + 4620 * L ^ 2 + 840 * L - 1260
  set p3 := -798 * L ^ 3 + 2835 * L ^ 2 - 1736 * L + 630
  set p2 := 546 * L ^ 2 - 798 * L
  set p1 := -156 * L
  have hp7 : 0 ≤ p7 := by
    have : p7 = L ^ 2 * (114 + 732 * u + 1308 * u ^ 2 + 624 * u ^ 3 + 150 * u ^ 4 + 12 * u ^ 5) := by dsimp [p7, u]; ring
    rw [this]; positivity
  have hp6 : 0 ≤ p6 := by
    have : p6 = L * (462 + 2268 * u + u ^ 2 * (2268 - 672 * u - 462 * u ^ 2 - 84 * u ^ 3)) := by dsimp [p6, u]; ring
    rw [this]
    have hq : 0 ≤ 2268 - 672 * u - 462 * u ^ 2 - 84 * u ^ 3 := by
      have := pow_le_one₀ hu0 hu1 (n := 2); have := pow_le_one₀ hu0 hu1 (n := 3); nlinarith
    positivity
  have hp5 : 0 ≤ p5 := by
    have : p5 = (1001 - 420 * u ^ 2 - 560 * u ^ 3) + 630 * u + 1155 * u ^ 4 + 294 * u ^ 5 := by dsimp [p5, u]; ring
    rw [this]
    have := pow_le_one₀ hu0 hu1 (n := 2); have := pow_le_one₀ hu0 hu1 (n := 3); nlinarith [pow_nonneg hu0 4, pow_nonneg hu0 5]
  have hp54 : 0 ≤ p5 + p4 := by
    have : p5 + p4 = 840 * (1 - 2 * L + 2 * L ^ 2) ^ 2 + 7 * L ^ 2 * (810 - 520 * L - 15 * L ^ 2 - 42 * L ^ 3) := by dsimp [p5, p4]; ring
    rw [this]
    have := pow_le_one₀ hL0 hL1 (n := 2); have := pow_le_one₀ hL0 hL1 (n := 3); nlinarith [sq_nonneg (1 - 2 * L + 2 * L ^ 2), sq_nonneg L]
  have hp3 : 0 ≤ p3 := by
    have hsq : 0 ≤ 630 - 1736 * L + 2037 * L ^ 2 := by nlinarith [sq_nonneg (2037 * L - 868)]
    have : p3 ≥ 630 - 1736 * L + 2037 * L ^ 2 := by dsimp [p3]; nlinarith [mul_nonneg (pow_nonneg hL0 2) (sub_nonneg.mpr hL1)]
    linarith
  have hp321 : 0 ≤ p3 + p2 + p1 := by
    have hq : 0 ≤ 798 * L ^ 2 - 491 * L + 107 := by nlinarith [sq_nonneg (1596 * L - 491)]
    have : p3 + p2 + p1 = 523 * (1 - 2 * L) ^ 2 + (1 - L) * (798 * L ^ 2 - 491 * L + 107) := by dsimp [p3, p2, p1]; ring
    rw [this]; exact add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hL1) hq)
  have hrew : (114 * (n : ℝ) ^ 7 + 966 * n ^ 6 + 2765 * n ^ 5 + 840 * n ^ 4 - 4739 * n ^ 3 - 3486 * n ^ 2 + 2490 * n + 2520) +
      (504 * (n : ℝ) ^ 6 + 1722 * n ^ 5 - 3150 * n ^ 4 - 11340 * n ^ 3 - 4060 * n ^ 2 + 10374 * n + 8220) * j +
      (-42 * (n : ℝ) ^ 5 - 3780 * n ^ 4 - 7980 * n ^ 3 + 1260 * n ^ 2 + 15561 * n + 11172) * j ^ 2 +
      (-1260 * (n : ℝ) ^ 4 - 2100 * n ^ 3 + 3640 * n ^ 2 + 11760 * n + 8358) * j ^ 3 +
      (210 * (n : ℝ) ^ 3 + 1890 * n ^ 2 + 4935 * n + 3780) * j ^ 4 +
      (336 * (n : ℝ) ^ 2 + 1134 * n + 1050) * j ^ 5 +
      (126 * (n : ℝ) + 168) * j ^ 6 + 12 * (j : ℝ) ^ 7 =
      p7 * n ^ 7 + p6 * n ^ 6 + n ^ 4 * (p5 * (n - 1) + (p5 + p4)) +
      n ^ 2 * (p3 + p2 + p1) + p3 * n ^ 2 * (n - 1) + (156 * L) * n * (n - 1) := by
    rw [hjL]; dsimp [p7, p6, p5, p4, p3, p2, p1]; ring
  rw [hrew]
  have hn_sub : 0 ≤ (n : ℝ) - 1 := by linarith
  have t1 : 0 ≤ p7 * (n : ℝ) ^ 7 := mul_nonneg hp7 (pow_nonneg hn0.le 7)
  have t2 : 0 ≤ p6 * (n : ℝ) ^ 6 := mul_nonneg hp6 (pow_nonneg hn0.le 6)
  have t3 : 0 ≤ (n : ℝ) ^ 4 * (p5 * (n - 1) + (p5 + p4)) := mul_nonneg (pow_nonneg hn0.le 4) (add_nonneg (mul_nonneg hp5 hn_sub) hp54)
  have t4 : 0 ≤ (n : ℝ) ^ 2 * (p3 + p2 + p1) := mul_nonneg (sq_nonneg _) hp321
  have t5 : 0 ≤ p3 * (n : ℝ) ^ 2 * (n - 1) := mul_nonneg (mul_nonneg hp3 (sq_nonneg _)) hn_sub
  have t6 : 0 ≤ (156 * L) * (n : ℝ) * (n - 1) := mul_nonneg (mul_nonneg (by positivity) hn0.le) hn_sub
  linarith
lemma le_R222_033 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (r + 1) ^ 3 * powSum 0 n r * (powSum 3 n r) ^ 2 ≤ (r ^ 2 + 4 * r + 1) ^ 2 * (powSum 2 n r) ^ 3 := by
  rcases eq_or_lt_of_le hr1 with rfl | hlt
  · have ⟨h0, h2, h3, _⟩ := powSum_at_one n; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2' : powSum 2 n 1 = n * (n + 1) * (2 * n + 1) / 6 := by linarith
    have h3' : powSum 3 n 1 = n ^ 2 * (n + 1) ^ 2 / 4 := by linarith
    rw [h0, h2', h3']; nlinarith [sq_nonneg ((n : ℝ) * (n + 1)), pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]
  have h1r : 0 < 1 - r := sub_pos.mpr hlt
  cases n with
  | zero => omega
  | succ N =>
    set nR : ℝ := N + 1
    let clo : ℕ → ℝ := fun k => -12 * (k : ℝ) ^ 7 - 42 * k ^ 6 * nR - 84 * k ^ 6 + 168 * k ^ 5 * nR ^ 2 +
      126 * k ^ 5 * nR - 294 * k ^ 5 + 420 * k ^ 4 * nR ^ 2 + 315 * k ^ 4 * nR - 630 * k ^ 4 +
      1400 * k ^ 3 * nR ^ 2 + 1680 * k ^ 3 * nR - 798 * k ^ 3 + 1680 * k ^ 2 * nR ^ 2 + 2247 * k ^ 2 * nR -
      546 * k ^ 2 + 1372 * k * nR ^ 2 + 1974 * k * nR - 156 * k + 420 * nR ^ 2 + 630 * nR
    let cmid : ℝ := 114 * nR ^ 7 + 462 * nR ^ 6 + 1211 * nR ^ 5 + 1470 * nR ^ 4 + 301 * nR ^ 3 - 252 * nR ^ 2 - 156 * nR
    let chi : ℕ → ℝ := fun j =>
      (114 * nR ^ 7 + 966 * nR ^ 6 + 2765 * nR ^ 5 + 840 * nR ^ 4 - 4739 * nR ^ 3 - 3486 * nR ^ 2 + 2490 * nR + 2520) +
      (504 * nR ^ 6 + 1722 * nR ^ 5 - 3150 * nR ^ 4 - 11340 * nR ^ 3 - 4060 * nR ^ 2 + 10374 * nR + 8220) * j +
      (-42 * nR ^ 5 - 3780 * nR ^ 4 - 7980 * nR ^ 3 + 1260 * nR ^ 2 + 15561 * nR + 11172) * j ^ 2 +
      (-1260 * nR ^ 4 - 2100 * nR ^ 3 + 3640 * nR ^ 2 + 11760 * nR + 8358) * j ^ 3 +
      (210 * nR ^ 3 + 1890 * nR ^ 2 + 4935 * nR + 3780) * j ^ 4 +
      (336 * nR ^ 2 + 1134 * nR + 1050) * j ^ 5 +
      (126 * nR + 168) * j ^ 6 + 12 * (j : ℝ) ^ 7
    have hnn : 0 ≤ (∑ k ∈ range (N + 1), clo k * r ^ k) + cmid * r ^ (N + 1) +
        r ^ (N + 2) * (∑ j ∈ range (N + 1), chi j * r ^ j) + 210 * nR ^ 5 * r ^ (2 * N + 3) := by
      have hn1 : 1 ≤ nR := by dsimp [nR]; linarith [Nat.cast_nonneg (α := ℝ) N]
      have hmid : 0 ≤ cmid := by dsimp [cmid]; nlinarith [pow_nonneg (by linarith : 0 ≤ nR) 2, pow_nonneg (by linarith : 0 ≤ nR) 3, pow_nonneg (by linarith : 0 ≤ nR) 5]
      refine add_nonneg (add_nonneg (add_nonneg
        (sum_nonneg fun k hk => mul_nonneg (by simpa [clo, nR] using c_lo_nonneg (N + 1) k (by omega) (mem_range.mp hk)) (pow_nonneg hr0.le k))
        (mul_nonneg hmid (pow_nonneg hr0.le _)))
        (mul_nonneg (pow_nonneg hr0.le _) (sum_nonneg fun j hj => mul_nonneg (by simpa [chi, nR] using c_hi_nonneg (N + 1) j (by omega) (mem_range.mp hj)) (pow_nonneg hr0.le j))))
        (by positivity)
    suffices hid : 210 * ((r ^ 2 + 4 * r + 1) ^ 2 * (powSum 2 (N + 1) r) ^ 3 - (r + 1) ^ 3 * powSum 0 (N + 1) r * (powSum 3 (N + 1) r) ^ 2) =
        nR * r ^ (N + 4) * ((∑ k ∈ range (N + 1), clo k * r ^ k) + cmid * r ^ (N + 1) +
          r ^ (N + 2) * (∑ j ∈ range (N + 1), chi j * r ^ j) + 210 * nR ^ 5 * r ^ (2 * N + 3)) by
      have hpos : 0 ≤ nR * r ^ (N + 4) := by positivity
      linarith [mul_nonneg hpos hnn]
    apply mul_left_cancel₀ (pow_ne_zero 9 h1r.ne')
    have e0 := sum_range_eq_powSum 0 N r; have e1 := sum_range_eq_powSum 1 N r
    have e2 := sum_range_eq_powSum 2 N r; have e3 := sum_range_eq_powSum 3 N r
    have e4 := sum_range_eq_powSum 4 N r; have e5 := sum_range_eq_powSum 5 N r
    have e6 := sum_range_eq_powSum 6 N r; have e7 := sum_range_eq_powSum 7 N r
    simp only [↓reduceIte, one_ne_zero, zero_add, OfNat.ofNat_ne_zero] at e0 e1 e2 e3 e4 e5 e6 e7
    have hslo : ∑ k ∈ range (N + 1), clo k * r ^ k =
        (420 * nR ^ 2 + 630 * nR) * (1 + powSum 0 N r) +
        (1372 * nR ^ 2 + 1974 * nR - 156) * powSum 1 N r +
        (1680 * nR ^ 2 + 2247 * nR - 546) * powSum 2 N r +
        (1400 * nR ^ 2 + 1680 * nR - 798) * powSum 3 N r +
        (420 * nR ^ 2 + 315 * nR - 630) * powSum 4 N r +
        (168 * nR ^ 2 + 126 * nR - 294) * powSum 5 N r +
        (-42 * nR - 84) * powSum 6 N r - 12 * powSum 7 N r := by
      rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]
      simp_rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by dsimp only [clo]; ring
    have hshi : ∑ j ∈ range (N + 1), chi j * r ^ j =
        (114 * nR ^ 7 + 966 * nR ^ 6 + 2765 * nR ^ 5 + 840 * nR ^ 4 - 4739 * nR ^ 3 - 3486 * nR ^ 2 + 2490 * nR + 2520) * (1 + powSum 0 N r) +
        (504 * nR ^ 6 + 1722 * nR ^ 5 - 3150 * nR ^ 4 - 11340 * nR ^ 3 - 4060 * nR ^ 2 + 10374 * nR + 8220) * powSum 1 N r +
        (-42 * nR ^ 5 - 3780 * nR ^ 4 - 7980 * nR ^ 3 + 1260 * nR ^ 2 + 15561 * nR + 11172) * powSum 2 N r +
        (-1260 * nR ^ 4 - 2100 * nR ^ 3 + 3640 * nR ^ 2 + 11760 * nR + 8358) * powSum 3 N r +
        (210 * nR ^ 3 + 1890 * nR ^ 2 + 4935 * nR + 3780) * powSum 4 N r +
        (336 * nR ^ 2 + 1134 * nR + 1050) * powSum 5 N r +
        (126 * nR + 168) * powSum 6 N r + 12 * powSum 7 N r := by
      rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]
      simp_rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by dsimp only [chi]; ring
    rw [hslo, hshi]
    have p0 := powSum_zero_eq (N + 1) r; have p2 := powSum_two_eq (N + 1) r; have p3 := powSum_three_eq (N + 1) r
    have q0 := powSum_zero_eq N r; have q1 := powSum_one_eq N r; have q2 := powSum_two_eq N r; have q3 := powSum_three_eq N r
    have q4 := powSum_four_eq N r; have q5 := powSum_five_eq N r; have q6 := powSum_six_eq N r; have q7 := powSum_seven_eq N r
    set c0 := 420 * nR ^ 2 + 630 * nR; set c1 := 1372 * nR ^ 2 + 1974 * nR - 156
    set c2 := 1680 * nR ^ 2 + 2247 * nR - 546; set c3 := 1400 * nR ^ 2 + 1680 * nR - 798
    set c4 := 420 * nR ^ 2 + 315 * nR - 630; set c5 := 168 * nR ^ 2 + 126 * nR - 294
    set c6 := -42 * nR - 84
    set h0 := 114 * nR ^ 7 + 966 * nR ^ 6 + 2765 * nR ^ 5 + 840 * nR ^ 4 - 4739 * nR ^ 3 - 3486 * nR ^ 2 + 2490 * nR + 2520
    set h1 := 504 * nR ^ 6 + 1722 * nR ^ 5 - 3150 * nR ^ 4 - 11340 * nR ^ 3 - 4060 * nR ^ 2 + 10374 * nR + 8220
    set h2 := -42 * nR ^ 5 - 3780 * nR ^ 4 - 7980 * nR ^ 3 + 1260 * nR ^ 2 + 15561 * nR + 11172
    set h3 := -1260 * nR ^ 4 - 2100 * nR ^ 3 + 3640 * nR ^ 2 + 11760 * nR + 8358
    set h4 := 210 * nR ^ 3 + 1890 * nR ^ 2 + 4935 * nR + 3780
    set h5 := 336 * nR ^ 2 + 1134 * nR + 1050; set h6 := 126 * nR + 168
    set A2 := r + r ^ 2 - (nR + 1) ^ 2 * r ^ (N + 2) + (2 * nR ^ 2 + 2 * nR - 1) * r ^ (N + 3) - nR ^ 2 * r ^ (N + 4)
    set A3 := r + 4 * r ^ 2 + r ^ 3 - (nR + 1) ^ 3 * r ^ (N + 2) + (3 * nR ^ 3 + 6 * nR ^ 2 - 4) * r ^ (N + 3) -
      (3 * nR ^ 3 + 3 * nR ^ 2 - 3 * nR + 1) * r ^ (N + 4) + nR ^ 3 * r ^ (N + 5)
    have hX2_3 : (1 - r) ^ 9 * (powSum 2 (N + 1) r) ^ 3 = A2 ^ 3 := by
      have hp2' : (1 - r) ^ 3 * powSum 2 (N + 1) r = A2 := by simpa [nR, A2] using p2
      calc _ = ((1 - r) ^ 3 * powSum 2 (N + 1) r) ^ 3 := by ring
        _ = _ := by rw [hp2']
    have hX3_2 : (1 - r) ^ 8 * (powSum 3 (N + 1) r) ^ 2 = A3 ^ 2 := by
      have hp3' : (1 - r) ^ 4 * powSum 3 (N + 1) r = A3 := by simpa [nR, A3] using p3
      calc _ = ((1 - r) ^ 4 * powSum 3 (N + 1) r) ^ 2 := by ring
        _ = _ := by rw [hp3']
    have hlhs : (1 - r) ^ 9 * (210 * ((r ^ 2 + 4 * r + 1) ^ 2 * (powSum 2 (N + 1) r) ^ 3 - (r + 1) ^ 3 * powSum 0 (N + 1) r * (powSum 3 (N + 1) r) ^ 2)) =
        210 * ((r ^ 2 + 4 * r + 1) ^ 2 * A2 ^ 3 - (r + 1) ^ 3 * (r - r ^ (N + 2)) * A3 ^ 2) := by
      calc _ = 210 * ((r ^ 2 + 4 * r + 1) ^ 2 * ((1 - r) ^ 9 * (powSum 2 (N + 1) r) ^ 3) -
              (r + 1) ^ 3 * ((1 - r) * powSum 0 (N + 1) r) * ((1 - r) ^ 8 * (powSum 3 (N + 1) r) ^ 2)) := by ring
        _ = _ := by rw [hX2_3, p0, hX3_2]
    rw [hlhs]
    have hfac : (1 - r) ^ 9 * (nR * r ^ (N + 4) * (c0 * (1 + powSum 0 N r) + c1 * powSum 1 N r + c2 * powSum 2 N r + c3 * powSum 3 N r +
        c4 * powSum 4 N r + c5 * powSum 5 N r + c6 * powSum 6 N r - 12 * powSum 7 N r + cmid * r ^ (N + 1) +
        r ^ (N + 2) * (h0 * (1 + powSum 0 N r) + h1 * powSum 1 N r + h2 * powSum 2 N r + h3 * powSum 3 N r +
          h4 * powSum 4 N r + h5 * powSum 5 N r + h6 * powSum 6 N r + 12 * powSum 7 N r) + 210 * nR ^ 5 * r ^ (2 * N + 3))) =
        nR * r ^ (N + 4) * ((1 - r) ^ 9 * (c0 + cmid * r ^ (N + 1) + h0 * r ^ (N + 2) + 210 * nR ^ 5 * r ^ (2 * N + 3)) +
          (c0 + h0 * r ^ (N + 2)) * (1 - r) ^ 8 * ((1 - r) * powSum 0 N r) +
          (c1 + h1 * r ^ (N + 2)) * (1 - r) ^ 7 * ((1 - r) ^ 2 * powSum 1 N r) +
          (c2 + h2 * r ^ (N + 2)) * (1 - r) ^ 6 * ((1 - r) ^ 3 * powSum 2 N r) +
          (c3 + h3 * r ^ (N + 2)) * (1 - r) ^ 5 * ((1 - r) ^ 4 * powSum 3 N r) +
          (c4 + h4 * r ^ (N + 2)) * (1 - r) ^ 4 * ((1 - r) ^ 5 * powSum 4 N r) +
          (c5 + h5 * r ^ (N + 2)) * (1 - r) ^ 3 * ((1 - r) ^ 6 * powSum 5 N r) +
          (c6 + h6 * r ^ (N + 2)) * (1 - r) ^ 2 * ((1 - r) ^ 7 * powSum 6 N r) +
          (-12 + 12 * r ^ (N + 2)) * (1 - r) * ((1 - r) ^ 8 * powSum 7 N r)) := by ring
    rw [hfac, q0, q1, q2, q3, q4, q5, q6, q7]
    simp only [show ∀ a : ℕ, r ^ (N + a) = r ^ N * r ^ a from fun a => pow_add r N a,
      show r ^ (2 * N + 3) = r ^ N * r ^ N * r ^ 3 by rw [← pow_add, ← pow_add]; congr 1; omega]
    have hN : (N : ℝ) = nR - 1 := by dsimp [nR]; ring
    rw [hN]
    dsimp only [A2, A3, c0, c1, c2, c3, c4, c5, c6, cmid, h0, h1, h2, h3, h4, h5, h6]
    ring
lemma leRDerivative1 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (1 - r ^ n) * (1 - r ^ (((n : ℝ) - 1) / 2)) / (1 - r) ^ 2 ≤
      ((1 - r ^ n) - n * r ^ (n - 1) * (1 - r)) / (1 - r) ^ 2 ∧
    ((1 - r ^ n) - n * r ^ (n - 1) * (1 - r)) / (1 - r) ^ 2 ≤
      (1 - r ^ n) ^ 2 / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hden : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1r
  have hsq : r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) = r := by rw [← Real.rpow_add hr0]; norm_num
  constructor
  · rw [div_le_div_iff_of_pos_right hden]
    set a := r ^ (-(1 / 2 : ℝ)); set b := r ^ (1 / 2 : ℝ)
    have ha : 0 < a := Real.rpow_pos_of_pos hr0 _
    have hb : 0 < b := Real.rpow_pos_of_pos hr0 _
    have hab : a * b = 1 := by dsimp [a, b]; rw [← Real.rpow_add hr0]; norm_num
    have hdiff : 0 < a - b := by
      have : b < 1 := Real.rpow_lt_one hr0.le hr1 (by norm_num)
      have : 1 < a := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr0 hr1 (by norm_num)
      linarith
    have htel : ∑ k ∈ range n, r ^ ((n : ℝ) / 2 - (k : ℝ) - 1 / 2) * (a - b) =
        r ^ (-(n : ℝ) / 2) - r ^ ((n : ℝ) / 2) := by
      calc ∑ k ∈ range n, r ^ ((n : ℝ) / 2 - (k : ℝ) - 1 / 2) * (a - b)
          = ∑ k ∈ range n, (r ^ ((n : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) - r ^ ((n : ℝ) / 2 - (k : ℝ))) :=
            sum_congr rfl fun k _ => by
              dsimp [a, b]; rw [mul_sub, ← Real.rpow_add hr0, ← Real.rpow_add hr0]; push_cast
              congr 1 <;> congr 1 <;> ring
        _ = r ^ ((n : ℝ) / 2 - (n : ℝ)) - r ^ ((n : ℝ) / 2 - (0 : ℕ)) := by
            simpa using Finset.sum_range_sub (fun k : ℕ => r ^ ((n : ℝ) / 2 - (k : ℝ))) n
        _ = r ^ (-(n : ℝ) / 2) - r ^ ((n : ℝ) / 2) := by congr 1 <;> congr 1 <;> ring
    have hge : (n : ℝ) ≤ ∑ k ∈ range n, r ^ ((n : ℝ) / 2 - (k : ℝ) - 1 / 2) := by
      have hrev : ∑ k ∈ range n, r ^ ((n : ℝ) / 2 - ((n - 1 - k : ℕ) : ℝ) - 1 / 2) =
          ∑ k ∈ range n, r ^ ((n : ℝ) / 2 - (k : ℝ) - 1 / 2) :=
        Finset.sum_range_reflect (fun k => r ^ ((n : ℝ) / 2 - (k : ℝ) - 1 / 2)) n
      have h2 : 2 * (n : ℝ) ≤ ∑ k ∈ range n,
          (r ^ ((n : ℝ) / 2 - (k : ℝ) - 1 / 2) + r ^ ((n : ℝ) / 2 - ((n - 1 - k : ℕ) : ℝ) - 1 / 2)) := by
        calc 2 * (n : ℝ) = ∑ _k ∈ range n, (2 : ℝ) := by simp [mul_comm]
          _ ≤ _ := sum_le_sum fun k hk => by
              have hlt : k ≤ n - 1 := by have := mem_range.mp hk; omega
              set x := r ^ ((n : ℝ) / 2 - (k : ℝ) - 1 / 2)
              have hx : 0 < x := Real.rpow_pos_of_pos hr0 _
              have hy : r ^ ((n : ℝ) / 2 - ((n - 1 - k : ℕ) : ℝ) - 1 / 2) = x⁻¹ := by
                dsimp [x]; rw [← Real.rpow_neg hr0.le]; congr 1
                rw [Nat.cast_sub hlt, Nat.cast_sub hn]; push_cast; ring
              rw [hy]; have : 0 ≤ (x - 1) ^ 2 := sq_nonneg _; field_simp [hx.ne']; linarith
      rw [sum_add_distrib, hrev] at h2; linarith
    have hmain : (n : ℝ) * (a - b) ≤ r ^ (-(n : ℝ) / 2) - r ^ ((n : ℝ) / 2) := by
      rw [← htel, ← sum_mul]; exact mul_le_mul_of_nonneg_right hge hdiff.le
    have hfac : (1 - r ^ n) - n * r ^ (n - 1) * (1 - r) - (1 - r ^ n) * (1 - r ^ (((n : ℝ) - 1) / 2)) =
        r ^ ((n : ℝ) - 1 / 2) * (r ^ (-(n : ℝ) / 2) - r ^ ((n : ℝ) / 2) - (n : ℝ) * (a - b)) := by
      have h1r_eq : 1 - r = b * (a - b) := by
        dsimp [a, b]; rw [mul_sub, ← Real.rpow_add hr0, ← Real.rpow_add hr0]; norm_num
      have hrn : r ^ n = r ^ (n : ℝ) := (Real.rpow_natCast r n).symm
      have hrn1 : r ^ (n - 1) = r ^ ((n : ℝ) - 1) := by
        rw [← Real.rpow_natCast r (n - 1), Nat.cast_sub hn]; push_cast; rfl
      rw [h1r_eq, hrn, hrn1]
      have e1 : r ^ ((n : ℝ) - 1 / 2) * r ^ (-(n : ℝ) / 2) = r ^ (((n : ℝ) - 1) / 2) := by
        rw [← Real.rpow_add hr0]; congr 1; ring
      have e2 : r ^ ((n : ℝ) - 1 / 2) * r ^ ((n : ℝ) / 2) = r ^ (n : ℝ) * r ^ (((n : ℝ) - 1) / 2) := by
        rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]; congr 1; ring
      have e3 : r ^ ((n : ℝ) - 1 / 2) = r ^ ((n : ℝ) - 1) * b := by
        dsimp [b]; rw [← Real.rpow_add hr0]; congr 1; ring
      symm
      calc r ^ ((n : ℝ) - 1 / 2) * (r ^ (-(n : ℝ) / 2) - r ^ ((n : ℝ) / 2) - n * (a - b))
          = r ^ ((n : ℝ) - 1 / 2) * r ^ (-(n : ℝ) / 2) - r ^ ((n : ℝ) - 1 / 2) * r ^ ((n : ℝ) / 2) - n * (r ^ ((n : ℝ) - 1 / 2) * (a - b)) := by ring
        _ = r ^ (((n : ℝ) - 1) / 2) - r ^ (n : ℝ) * r ^ (((n : ℝ) - 1) / 2) - n * (r ^ ((n : ℝ) - 1) * b * (a - b)) := by rw [e1, e2, e3]
        _ = (1 - r ^ (n : ℝ)) - n * r ^ ((n : ℝ) - 1) * (b * (a - b)) - (1 - r ^ (n : ℝ)) * (1 - r ^ (((n : ℝ) - 1) / 2)) := by ring
    linarith [mul_nonneg (Real.rpow_nonneg hr0.le ((n : ℝ) - 1 / 2)) (sub_nonneg.mpr hmain)]
  · rw [div_le_div_iff_of_pos_right hden]
    have hsum : (1 - r ^ n) = (1 - r) * ∑ k ∈ range n, r ^ k := by rw [mul_comm]; exact (geom_sum_mul_neg r n).symm
    have hle : ∑ k ∈ range n, r ^ k ≤ n := by
      calc ∑ k ∈ range n, r ^ k ≤ ∑ _k ∈ range n, (1 : ℝ) := sum_le_sum fun k _ => pow_le_one₀ hr0.le hr1.le
        _ = n := by simp
    have hmul : 1 - r ^ n ≤ (n : ℝ) * (1 - r) := by rw [hsum]; nlinarith
    have hrn1 : r ^ n = r ^ (n - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hn]
    have : r ^ n * (1 - r ^ n) ≤ (n : ℝ) * r ^ (n - 1) * (1 - r) := by
      calc r ^ n * (1 - r ^ n) ≤ r ^ n * ((n : ℝ) * (1 - r)) := mul_le_mul_of_nonneg_left hmul (pow_nonneg hr0.le n)
        _ = r * ((n : ℝ) * r ^ (n - 1) * (1 - r)) := by rw [hrn1]; ring
        _ ≤ 1 * ((n : ℝ) * r ^ (n - 1) * (1 - r)) := mul_le_mul_of_nonneg_right hr1.le (by positivity)
        _ = _ := one_mul _
    nlinarith
lemma leRRational1 (n : ℕ) (hn : 6924 ≤ n) {r : ℝ} (hr0 : Real.exp (-Real.sqrt (2 / Real.sqrt 3 / n)) < r) (hr1 : r < 1) :
    24 ≤ (1 - r ^ ((n : ℝ) / 12)) * (1 - r ^ (((n : ℝ) - 12) / 24)) / ((1 - r) * (1 - r ^ n)) := by
  have hr_pos : 0 < r := lt_trans (Real.exp_pos _) hr0
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hnr : 0 < 1 - r ^ n := sub_pos.mpr (pow_lt_one₀ hr_pos.le hr1 (by omega))
  have hr_lb : Real.exp (-1 / 72 : ℝ) < r := by
    refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hr0
    rw [show (-1 / 72 : ℝ) = -(1 / 72) by norm_num, neg_le_neg_iff]
    have hsq3 : (1.7 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hval : 2 / Real.sqrt 3 / (n : ℝ) ≤ (1 / 72 : ℝ) ^ 2 := by
      have hnR : (6924 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : 2 / Real.sqrt 3 ≤ 2 / 1.7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq3.le
      calc 2 / Real.sqrt 3 / (n : ℝ) ≤ (2 / 1.7) / 6924 := div_le_div₀ (by positivity) h1 (by norm_num) hnR
        _ ≤ (1 / 72 : ℝ) ^ 2 := by norm_num
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, hval⟩)
  have h1 : 1 - r ^ (288 : ℕ) ≤ 1 - r ^ (((n : ℝ) - 12) / 24) := by
    have hexp1 : ((288 : ℕ) : ℝ) ≤ ((n : ℝ) - 12) / 24 := by
      have : (6924 : ℝ) ≤ n := by exact_mod_cast hn
      norm_num; linarith
    have : r ^ (((n : ℝ) - 12) / 24) ≤ r ^ ((288 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr_pos hr1.le hexp1
    rw [Real.rpow_natCast] at this; linarith
  have h2 : (1 - r ^ (48 : ℕ)) / (1 - r ^ (576 : ℕ)) ≤ (1 - r ^ ((n : ℝ) / 12)) / (1 - r ^ n) := by
    set x := r ^ ((n : ℝ) / 12); set y := r ^ (48 : ℕ)
    have hx0 : 0 < x := Real.rpow_pos_of_pos hr_pos _
    have hy0 : 0 < y := pow_pos hr_pos _
    have hxy : x ≤ y := by
      rw [show y = r ^ ((48 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
      have hexp2 : ((48 : ℕ) : ℝ) ≤ (n : ℝ) / 12 := by
        have : (6924 : ℝ) ≤ n := by exact_mod_cast hn
        norm_num; linarith
      exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr1.le hexp2
    have hy1 : y < 1 := pow_lt_one₀ hr_pos.le hr1 (by omega)
    have hx1 : x < 1 := lt_of_le_of_lt hxy hy1
    have h12x : x ^ 12 = r ^ n := by
      rw [← Real.rpow_natCast x 12, ← Real.rpow_mul hr_pos.le]; norm_num [show (n : ℝ) / 12 * 12 = n by ring]
    have h12y : y ^ 12 = r ^ (576 : ℕ) := by dsimp [y]; rw [← pow_mul]
    rw [← h12x, ← h12y]
    have hg : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) / (1 - t ^ 12) = (∑ k ∈ range 12, t ^ k)⁻¹ := fun t ht0 ht1 => by
      have hs : 0 < ∑ k ∈ range 12, t ^ k := sum_pos (fun _ _ => pow_pos ht0 _) ⟨0, by simp⟩
      have hm : (1 - t) * ∑ k ∈ range 12, t ^ k = 1 - t ^ 12 := by rw [mul_comm]; exact geom_sum_mul_neg t 12
      field_simp [hs.ne', (sub_pos.mpr (pow_lt_one₀ ht0.le ht1 (by omega : 12 ≠ 0))).ne']; linarith
    rw [hg y hy0 hy1, hg x hx0 hx1]
    exact inv_anti₀ (sum_pos (fun _ _ => pow_pos hx0 _) ⟨0, by simp⟩) (sum_le_sum fun k _ => pow_le_pow_left₀ hx0.le hxy k)
  have h576 : 1 - r ^ (576 : ℕ) = (1 - r ^ (288 : ℕ)) * (1 + r ^ (288 : ℕ)) := by
    rw [show (576 : ℕ) = 288 * 2 by norm_num, pow_mul]; ring
  have h288_pos : 0 < 1 - r ^ (288 : ℕ) := sub_pos.mpr (pow_lt_one₀ hr_pos.le hr1 (by omega))
  have hstep : (1 - r ^ (48 : ℕ)) / ((1 - r) * (1 + r ^ (288 : ℕ))) ≤
      (1 - r ^ ((n : ℝ) / 12)) * (1 - r ^ (((n : ℝ) - 12) / 24)) / ((1 - r) * (1 - r ^ n)) := by
    have hmul := mul_le_mul h2 h1 h288_pos.le (div_nonneg (sub_pos.mpr (Real.rpow_lt_one hr_pos.le hr1 (by positivity))).le hnr.le)
    have hmul2 := div_le_div_of_nonneg_right hmul h1r.le
    rw [h576] at hmul2
    calc (1 - r ^ (48 : ℕ)) / ((1 - r) * (1 + r ^ (288 : ℕ)))
        = (1 - r ^ (48 : ℕ)) / ((1 - r ^ (288 : ℕ)) * (1 + r ^ (288 : ℕ))) * (1 - r ^ (288 : ℕ)) / (1 - r) := by
          field_simp [h288_pos.ne', h1r.ne', (by positivity : 0 < 1 + r ^ (288 : ℕ)).ne']
      _ ≤ (1 - r ^ ((n : ℝ) / 12)) / (1 - r ^ n) * (1 - r ^ (((n : ℝ) - 12) / 24)) / (1 - r) := hmul2
      _ = _ := by field_simp [hnr.ne', h1r.ne']
  refine le_trans ?_ hstep
  rw [le_div_iff₀ (mul_pos h1r (by positivity))]
  let f : ℝ → ℝ := fun t => (1 - t ^ 48) - 24 * (1 - t) * (1 + t ^ 288)
  suffices hanti : AntitoneOn f (Set.Icc (Real.exp (-1 / 72 : ℝ)) 1) by
    have hge := hanti ⟨hr_lb.le, hr1.le⟩ ⟨by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 / 72 : ℝ) ≤ 0)], le_rfl⟩ hr1.le
    dsimp [f] at hge; norm_num at hge; linarith
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop) (by fun_prop) fun t ht => ?_
  rw [interior_Icc] at ht
  have ht0 : 0 < t := lt_trans (Real.exp_pos _) ht.1
  have ht1 : t < 1 := ht.2
  have hd : HasDerivAt f (24 * (1 - 2 * t ^ 48 + t ^ 288) - 48 * (1 - t) * (t ^ 47 + 144 * t ^ 287)) t := by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 48 t))
    have h2 := ((hasDerivAt_const t (24 : ℝ)).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)))
    have h3 := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 288 t))
    have h4 := h1.sub (h2.mul h3)
    have heq : (0 - (48 : ℝ) * t ^ 47 - ((0 * (1 - t) + 24 * (0 - 1)) * (1 + t ^ 288) + 24 * (1 - t) * (0 + (288 : ℝ) * t ^ 287))) =
        24 * (1 - 2 * t ^ 48 + t ^ 288) - 48 * (1 - t) * (t ^ 47 + 144 * t ^ 287) := by ring
    exact heq ▸ h4
  rw [hd.deriv]
  have h1 : 24 * (1 - 2 * t ^ 48 + t ^ 288) - 48 * (1 - t) * (t ^ 47 + 144 * t ^ 287) ≤ 24 * t ^ 48 * (t ^ (-48 : ℤ) + t ^ 240 - 2) := by
    have hnn : 0 ≤ 48 * (1 - t) * (t ^ 47 + 144 * t ^ 287) := by positivity
    have heq : t ^ 48 * (t ^ (-48 : ℤ) + t ^ 240 - 2) = 1 - 2 * t ^ 48 + t ^ 288 := by
      have hz : t ^ (48 : ℕ) * t ^ (-48 : ℤ) = 1 := by rw [← zpow_natCast t 48, ← zpow_add₀ ht0.ne']; norm_num
      have hp : t ^ (48 : ℕ) * t ^ (240 : ℕ) = t ^ (288 : ℕ) := by rw [← pow_add]
      linarith
    linarith
  refine le_trans h1 (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
  have hlog : -1 / 72 ≤ Real.log t ∧ Real.log t ≤ 0 :=
    ⟨by rw [← Real.log_exp (-1 / 72 : ℝ)]; exact Real.log_le_log (Real.exp_pos _) ht.1.le, Real.log_nonpos ht0.le ht1.le⟩
  set s := -Real.log t
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1 / 72 := by linarith
  have hconv : Real.exp (48 * s) + Real.exp (-240 * s) - 2 ≤ 0 := by
    have hexp_c : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
    have := hexp_c.2 (Set.mem_univ (48 * (1 / 72 : ℝ))) (Set.mem_univ 0) (by linarith : 0 ≤ 72 * s) (by linarith : 0 ≤ 1 - 72 * s) (by ring)
    have h1s : (72 * s) • (48 * (1 / 72 : ℝ)) + (1 - 72 * s) • (0 : ℝ) = 48 * s := by simp [smul_eq_mul]; ring
    rw [h1s] at this; simp only [smul_eq_mul, Real.exp_zero] at this
    have h2 := hexp_c.2 (Set.mem_univ (-240 * (1 / 72 : ℝ))) (Set.mem_univ 0) (by linarith : 0 ≤ 72 * s) (by linarith : 0 ≤ 1 - 72 * s) (by ring)
    have h2s : (72 * s) • (-240 * (1 / 72 : ℝ)) + (1 - 72 * s) • (0 : ℝ) = -240 * s := by simp [smul_eq_mul]; ring
    rw [h2s] at h2; simp only [smul_eq_mul, Real.exp_zero] at h2
    have he1 : Real.exp (2 / 3 : ℝ) < 1.95 := by
      have := Real.exp_bound (x := 2 / 3) (n := 6) (by norm_num) (by norm_num)
      have hb : ∑ m ∈ range 6, (2 / 3 : ℝ) ^ m / (m.factorial : ℝ) + |2 / 3| ^ 6 * (7 / ((Nat.factorial 6 : ℝ) * 6)) ≤ 1.949 := by norm_num [Finset.sum_range_succ, Nat.factorial]
      rw [abs_le] at this; linarith
    have he2 : Real.exp (-10 / 3 : ℝ) < 0.05 := by
      have : Real.exp (10 / 3 : ℝ) > 20 := by
        have hsum := Real.sum_le_exp_of_nonneg (x := 10 / 3) (by norm_num) 6
        have hb : (20 : ℝ) < ∑ m ∈ range 6, (10 / 3 : ℝ) ^ m / (m.factorial : ℝ) := by norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith
      rw [show (-10 / 3 : ℝ) = -(10 / 3) by norm_num, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    have hnorm : Real.exp (48 * (1 / 72 : ℝ)) + Real.exp (-240 * (1 / 72 : ℝ)) - 2 ≤ 0 := by norm_num at he1 he2 ⊢; linarith
    nlinarith
  have htz1 : t ^ (-48 : ℤ) = Real.exp (48 * s) := by
    rw [show t = Real.exp (-s) by dsimp [s]; rw [neg_neg, Real.exp_log ht0], ← Real.rpow_intCast, ← Real.exp_mul]; congr 1; push_cast; ring
  have htz2 : t ^ (240 : ℕ) = Real.exp (-240 * s) := by
    rw [show t = Real.exp (-s) by dsimp [s]; rw [neg_neg, Real.exp_log ht0], ← Real.exp_nat_mul]; congr 1; ring
  rw [htz1, htz2]; exact hconv
end

section

noncomputable def alpha : ℝ := 2 / √3
lemma alpha_pos : 0 < alpha := by dsimp [alpha]; positivity
lemma alpha_lt : alpha < 1.15471 := by
  dsimp [alpha]; rw [div_lt_iff₀ (by positivity)]
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sqrt_nonneg 3]
lemma alpha_gt : 1.1547 < alpha := by
  dsimp [alpha]; rw [lt_div_iff₀ (by positivity)]
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sqrt_nonneg 3]
noncomputable def r0 (n : ℕ) : ℝ := exp (-√(alpha / n))
noncomputable def theta0 (n : ℕ) (r : ℝ) : ℝ :=
  if r < 1 then (1 - r) / (3 * (1 - r ^ n)) else 1 / (3 * n)
def j0 (n : ℕ) : ℕ := Nat.log 2 n
noncomputable def lam (n : ℕ) (r : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 n, r ^ k
lemma lam_eq_div {n : ℕ} {r : ℝ} (hr1 : r ≠ 1) : lam n r = (r - r ^ (n + 1)) / (1 - r) := by
  dsimp [lam]
  have h : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [h, Finset.sum_image (fun _ _ _ _ h => by omega)]
  have : ∑ j ∈ Finset.range n, r ^ (j + 1) = r * ∑ j ∈ Finset.range n, r ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
  rw [this, geom_sum_eq hr1]; field_simp [sub_ne_zero.mpr hr1]; ring
lemma lam_one (n : ℕ) : lam n 1 = n := by simp [lam]
lemma lam_pos {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) : 0 < lam n r :=
  Finset.sum_pos (fun k _ => pow_pos hr k) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
lemma lam_mono {n : ℕ} {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : lam n r ≤ lam n s :=
  Finset.sum_le_sum fun k _ => pow_le_pow_left₀ hr hrs k
lemma r0_pos (n : ℕ) : 0 < r0 n := exp_pos _
lemma r0_lt_one {n : ℕ} (hn : 1 ≤ n) : r0 n < 1 := by
  dsimp [r0]; rw [exp_lt_one_iff]; have := alpha_pos; have : 0 < √(alpha / n) := sqrt_pos.mpr (by positivity); linarith
lemma r0_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : r0 m ≤ r0 n := by
  dsimp [r0]; apply exp_le_exp.mpr; apply neg_le_neg; apply sqrt_le_sqrt
  exact div_le_div_of_nonneg_left alpha_pos.le (by positivity) (by exact_mod_cast hmn)
lemma r0_7000_bounds : 0.9872384 < r0 7000 ∧ r0 7000 < 0.987239 := by
  have hs_lo : 0.0128435 < √(alpha / 7000) := by
    have h1 : (0.0128435 : ℝ) ^ 2 < alpha / 7000 := by
      rw [lt_div_iff₀ (by norm_num)]; linarith [alpha_gt]
    nlinarith [sq_sqrt (by have := alpha_pos; positivity : (0 : ℝ) ≤ alpha / 7000), sqrt_nonneg (alpha / 7000)]
  have hs_hi : √(alpha / 7000) < 0.01284363 := by
    have h1 : alpha / 7000 < (0.01284363 : ℝ) ^ 2 := by
      rw [div_lt_iff₀ (by norm_num)]; linarith [alpha_lt]
    nlinarith [sq_sqrt (by have := alpha_pos; positivity : (0 : ℝ) ≤ alpha / 7000), sqrt_nonneg (alpha / 7000)]
  have he_lo : (1.0129263 : ℝ) < exp 0.0128435 := by
    have h := Real.sum_le_exp_of_nonneg (x := 0.0128435) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have he_hi : exp 0.01284363 < 1.0129265 := by
    have h := Real.exp_bound (x := 0.01284363) (n := 5) (by norm_num) (by norm_num)
    rw [abs_le] at h; norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  dsimp [r0]; rw [exp_neg]
  constructor
  · have h1 : exp √(alpha / 7000) < exp 0.01284363 := exp_lt_exp.mpr hs_hi
    have h2 : (exp 0.01284363)⁻¹ < (exp √(alpha / 7000))⁻¹ := inv_strictAnti₀ (exp_pos _) h1
    have h3 : (0.9872384 : ℝ) < (1.0129265 : ℝ)⁻¹ := by norm_num
    have h4 : (1.0129265 : ℝ)⁻¹ < (exp 0.01284363)⁻¹ := inv_strictAnti₀ (exp_pos _) he_hi
    linarith
  · have h1 : exp 0.0128435 < exp √(alpha / 7000) := exp_lt_exp.mpr hs_lo
    have h2 : (exp √(alpha / 7000))⁻¹ < (exp 0.0128435)⁻¹ := inv_strictAnti₀ (exp_pos _) h1
    have h3 : (1.0129263 : ℝ)⁻¹ < (0.987239 : ℝ) := by norm_num
    have h4 : (exp 0.0128435)⁻¹ < (1.0129263 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he_lo
    linarith
lemma lam_gt_77 {n : ℕ} (hn : 7000 < n) {r : ℝ} (hr0 : r0 n < r) : 77.36 < lam n r := by
  have hrm : r0 7000 ≤ r := le_trans (r0_mono (by norm_num) hn.le) hr0.le
  have hsub : lam 7000 (r0 7000) ≤ lam n r := by
    calc lam 7000 (r0 7000) ≤ lam 7000 r := lam_mono (r0_pos 7000).le hrm
      _ ≤ lam n r := Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, le_trans (Finset.mem_Icc.mp hk).2 hn.le⟩)
          (fun k _ _ => pow_nonneg (le_trans (r0_pos 7000).le hrm) k)
  refine lt_of_lt_of_le ?_ hsub
  have hb := r0_7000_bounds
  rw [lam_eq_div (r0_lt_one (by norm_num)).ne]
  have hp : r0 7000 ^ 7001 < 0.000001 := by
    calc r0 7000 ^ 7001 ≤ (0.987239 : ℝ) ^ 7001 := pow_le_pow_left₀ (r0_pos 7000).le hb.2.le _
      _ ≤ exp (-0.0127 * 7001) := by
          have : (0.987239 : ℝ) ≤ exp (-0.0127) := by
            have := add_one_le_exp (-0.0127 : ℝ); linarith
          calc _ ≤ (exp (-0.0127)) ^ 7001 := pow_le_pow_left₀ (by norm_num) this _
            _ = _ := by rw [← exp_nat_mul]; congr 1; norm_num
      _ ≤ exp (-15) := exp_le_exp.mpr (by norm_num)
      _ < 0.000001 := by
          rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
          have h := Real.sum_le_exp_of_nonneg (x := (15 : ℝ)) (by norm_num) 15
          norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  rw [lt_div_iff₀ (by linarith [hb.2])]
  nlinarith [hb.1, hb.2, hp]
lemma theta0_eq_div_lam {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    theta0 n r = r / (3 * lam n r) := by
  dsimp [theta0]
  split_ifs with h
  · rw [lam_eq_div h.ne]
    have h1 : 1 - r ≠ 0 := by linarith
    have h2 : 1 - r ^ n ≠ 0 := by linarith [pow_lt_one₀ hr0.le h (by omega : n ≠ 0)]
    have h3 : r - r ^ (n + 1) = r * (1 - r ^ n) := by rw [pow_succ']; ring
    rw [h3]; field_simp [hr0.ne', h1, h2]
  · rw [le_antisymm hr1 (not_lt.mp h), lam_one]
noncomputable def f_P (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * (2 * r ^ (2 * k) + r ^ k) / (1 + r ^ k + r ^ (2 * k))
noncomputable def g_P (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
lemma polyDEF_P_zero_eval {n : ℕ} (hn : 2 ≤ n) (z : ℂ) :
    (polyD_P n 0).eval₂ (Int.castRingHom ℂ) z = ∏ k ∈ Finset.Icc 2 (n - 1), (1 + z ^ k + z ^ (2 * k)) := by
  rw [polyD_P_zero n hn]
  simp only [Polynomial.eval₂_finsetProd, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X]
lemma f_P_zero (n : ℕ) : f_P n 0 = 0 := by
  dsimp [f_P]; refine Finset.sum_eq_zero fun k hk => ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have h2k0 : 2 * k ≠ 0 := by omega
  simp [zero_pow hk0, zero_pow h2k0]
lemma f_P_one {n : ℕ} (hn : 2 ≤ n) : f_P n 1 = ((n ^ 2 - n - 2 : ℕ) : ℝ) / 2 := by
  dsimp [f_P]
  have h1 : ∀ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * (2 * (1 : ℝ) ^ (2 * k) + (1 : ℝ) ^ k) / (1 + (1 : ℝ) ^ k + (1 : ℝ) ^ (2 * k)) = (k : ℝ) := fun k _ => by norm_num
  rw [Finset.sum_congr rfl h1]
  have hsum : 2 * ∑ k ∈ Finset.Icc 2 (n - 1), k = n ^ 2 - n - 2 := by
    have ha : ∑ k ∈ Finset.range n, k = ∑ k ∈ Finset.Icc 2 (n - 1), k + 1 := by
      have : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [this, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
    have hg := Finset.sum_range_id n
    have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have : n * (n - 1) = n ^ 2 - n := by rw [Nat.mul_sub_left_distrib, mul_one, sq]
    omega
  have hcast : ((2 * ∑ k ∈ Finset.Icc 2 (n - 1), k : ℕ) : ℝ) = ((n ^ 2 - n - 2 : ℕ) : ℝ) := congr_arg Nat.cast hsum
  push_cast at hcast; linarith
lemma f_P_hasDerivAt (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (f_P n) (g_P n r / r) r := by
  dsimp only [f_P, g_P]; rw [Finset.sum_div]
  refine HasDerivAt.fun_sum fun k hk => ?_
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hden : 0 < 1 + r ^ k + r ^ (2 * k) := by positivity
  have hn := ((hasDerivAt_pow (𝕜 := ℝ) (2 * k) r).const_mul 2 |>.add (hasDerivAt_pow (𝕜 := ℝ) k r)).const_mul (k : ℝ)
  have hd := ((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_pow (𝕜 := ℝ) k r)).add (hasDerivAt_pow (𝕜 := ℝ) (2 * k) r)
  refine (hn.div hd hden.ne').congr_deriv ?_
  have hp2 : r ^ (2 * k) = r ^ k * r ^ k := by rw [← pow_add, two_mul]
  have hp1 : r ^ (k - 1) * r = r ^ k := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hp21 : r ^ (2 * k - 1) * r = r ^ (2 * k) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hnum : (2 * (2 * (k : ℝ)) * r ^ (2 * k - 1) + (k : ℝ) * r ^ (k - 1)) * (1 + r ^ k + r ^ (2 * k)) -
      (2 * r ^ (2 * k) + r ^ k) * ((k : ℝ) * r ^ (k - 1) + 2 * (k : ℝ) * r ^ (2 * k - 1)) =
      (k : ℝ) * (r ^ (k - 1) + 4 * r ^ (2 * k - 1) + r ^ (k - 1) * r ^ (2 * k)) := by
    have h2k1 : r ^ (2 * k - 1) = r ^ (k - 1) * r ^ k := by rw [← pow_add]; congr 1; omega
    rw [h2k1, hp2]; ring
  have hmul : (k : ℝ) * (r ^ (k - 1) + 4 * r ^ (2 * k - 1) + r ^ (k - 1) * r ^ (2 * k)) * r =
      (k : ℝ) * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) := by
    have h2k1 : r ^ (2 * k - 1) * r = r ^ k * r ^ k := by rw [hp21, hp2]
    have h3 : r ^ (k - 1) * r ^ (2 * k) * r = r ^ k * r ^ (2 * k) := by rw [mul_right_comm, hp1]
    calc _ = (k : ℝ) * ((r ^ (k - 1) * r) + 4 * (r ^ (2 * k - 1) * r) + r ^ (k - 1) * r ^ (2 * k) * r) := by ring
      _ = (k : ℝ) * (r ^ k + 4 * (r ^ k * r ^ k) + r ^ k * r ^ (2 * k)) := by rw [hp1, h2k1, h3]
      _ = (k : ℝ) * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) := by rw [← hp2]; ring
  dsimp only [Pi.add_apply]; push_cast
  rw [div_div, div_eq_div_iff (pow_ne_zero 2 hden.ne') (mul_ne_zero (pow_ne_zero 2 hden.ne') hr.ne')]
  calc ((k : ℝ) * (2 * (2 * (k : ℝ) * r ^ (2 * k - 1)) + (k : ℝ) * r ^ (k - 1)) * (1 + r ^ k + r ^ (2 * k)) -
          (k : ℝ) * (2 * r ^ (2 * k) + r ^ k) * (0 + (k : ℝ) * r ^ (k - 1) + 2 * (k : ℝ) * r ^ (2 * k - 1))) *
          ((1 + r ^ k + r ^ (2 * k)) ^ 2 * r)
      = (k : ℝ) * (((2 * (2 * (k : ℝ)) * r ^ (2 * k - 1) + (k : ℝ) * r ^ (k - 1)) * (1 + r ^ k + r ^ (2 * k)) -
          (2 * r ^ (2 * k) + r ^ k) * ((k : ℝ) * r ^ (k - 1) + 2 * (k : ℝ) * r ^ (2 * k - 1))) * r) *
          (1 + r ^ k + r ^ (2 * k)) ^ 2 := by ring
    _ = (k : ℝ) * ((k : ℝ) * (r ^ (k - 1) + 4 * r ^ (2 * k - 1) + r ^ (k - 1) * r ^ (2 * k)) * r) *
          (1 + r ^ k + r ^ (2 * k)) ^ 2 := by rw [hnum]
    _ = (k : ℝ) * ((k : ℝ) * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k))) * (1 + r ^ k + r ^ (2 * k)) ^ 2 := by rw [hmul]
    _ = (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) * (1 + r ^ k + r ^ (2 * k)) ^ 2 := by ring
lemma g_P_pos {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) : 0 < g_P n r :=
  Finset.sum_pos (fun k hk => by
    have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 0 < k)
    have hden : 0 < 1 + r ^ k + r ^ (2 * k) := by positivity
    exact div_pos (mul_pos (mul_pos (pow_pos hk_pos 2) (pow_pos hr k)) (by positivity)) (pow_pos hden 2))
    ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
lemma f_P_strictMonoOn {n : ℕ} (hn : 3 ≤ n) : StrictMonoOn (f_P n) (Set.Ici 0) := by
  have hcont : ContinuousOn (f_P n) (Set.Ici 0) :=
    continuousOn_finsetSum _ fun k _ => ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx => by have : 0 ≤ x := hx; positivity
  exact strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun r hr => by
    have hr0 : 0 < r := by simpa [interior_Ici] using hr
    rw [(f_P_hasDerivAt n hr0).deriv]; exact div_pos (g_P_pos hn hr0) hr0
lemma f_P_r0_lt {n : ℕ} (hn : 3 ≤ n) : f_P n (r0 n) < n := by
  have hr0 := r0_pos n; have hr1 := r0_lt_one (by omega : 1 ≤ n)
  have hfrac : ∀ x : ℝ, 0 ≤ x → (2 * x ^ 2 + x) / (1 + x + x ^ 2) ≤ alpha * x := fun x hx => by
    rw [div_le_iff₀ (by positivity)]
    by_cases hx0 : x = 0; · simp [hx0]
    have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hsq : (1 + 2 * x) ^ 2 ≤ (alpha * (1 + x + x ^ 2)) ^ 2 := by
      have ha : alpha ^ 2 = 4 / 3 := by dsimp [alpha]; rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      rw [mul_pow, ha]; nlinarith [sq_nonneg (2 * x ^ 2 + 2 * x - 1)]
    have h1 : 1 + 2 * x ≤ alpha * (1 + x + x ^ 2) :=
      le_of_sq_le_sq hsq (mul_nonneg alpha_pos.le (by positivity))
    calc 2 * x ^ 2 + x = x * (1 + 2 * x) := by ring
      _ ≤ x * (alpha * (1 + x + x ^ 2)) := mul_le_mul_of_nonneg_left h1 hx
      _ = _ := by ring
  have h1 : f_P n (r0 n) ≤ alpha * ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * r0 n ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
    rw [show r0 n ^ (2 * k) = (r0 n ^ k) ^ 2 by rw [← pow_mul, mul_comm]]
    calc (k : ℝ) * (2 * (r0 n ^ k) ^ 2 + r0 n ^ k) / (1 + r0 n ^ k + (r0 n ^ k) ^ 2)
        = (k : ℝ) * ((2 * (r0 n ^ k) ^ 2 + r0 n ^ k) / (1 + r0 n ^ k + (r0 n ^ k) ^ 2)) := by ring
      _ ≤ (k : ℝ) * (alpha * r0 n ^ k) := mul_le_mul_of_nonneg_left (hfrac _ (pow_nonneg hr0.le k)) (Nat.cast_nonneg k)
      _ = _ := by ring
  have hsum_lt : ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * r0 n ^ k < r0 n / (1 - r0 n) ^ 2 := by
    have hs : HasSum (fun k : ℕ => (k : ℝ) * r0 n ^ k) (r0 n / (1 - r0 n) ^ 2) := by
      have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := r0 n) (by rw [Real.norm_of_nonneg hr0.le]; exact hr1)
      exact h
    have hlt_sub : ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * r0 n ^ k < ∑ k ∈ insert 1 (Finset.Icc 2 (n - 1)), (k : ℝ) * r0 n ^ k := by
      rw [Finset.sum_insert (by simp)]; norm_num; linarith
    exact lt_of_lt_of_le hlt_sub ((hs.summable.sum_le_tsum _ fun k _ => by positivity).trans_eq hs.tsum_eq)
  have hlog_ineq : r0 n / (1 - r0 n) ^ 2 < 1 / (log (r0 n)) ^ 2 := by
    have hpos_l : 0 < -log (r0 n) := by rw [neg_pos]; exact log_neg hr0 hr1
    have h1r : 0 < 1 - r0 n := by linarith
    have hsh : -log (r0 n) < (1 - r0 n) / √(r0 n) := by
      set t : ℝ := -log (r0 n) / 2
      have ht : 0 < t := by positivity
      have hs : t < sinh t := by
        have hmono : StrictMonoOn (fun s : ℝ => sinh s - s) (Set.Ici 0) :=
          strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun s hs => by
            have hs0 : 0 < s := by simpa [interior_Ici] using hs
            have hd : HasDerivAt (fun u : ℝ => sinh u - u) (cosh s - 1) s := (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)
            rw [hd.deriv, Real.cosh_eq]
            have hne : exp (s / 2) - exp (-s / 2) ≠ 0 := sub_ne_zero.mpr (exp_lt_exp.mpr (by linarith)).ne'
            have hpos : 0 < (exp (s / 2) - exp (-s / 2)) ^ 2 := sq_pos_of_ne_zero hne
            have heq : exp s + exp (-s) - 2 = (exp (s / 2) - exp (-s / 2)) ^ 2 := by
              have h1 : exp (s / 2) ^ 2 = exp s := by rw [← exp_nat_mul]; congr 1; ring
              have h2 : exp (-s / 2) ^ 2 = exp (-s) := by rw [← exp_nat_mul]; congr 1; ring
              have h3 : exp (s / 2) * exp (-s / 2) = 1 := by rw [← exp_add]; simp [show s / 2 + -s / 2 = 0 by ring]
              linarith [sub_sq (exp (s / 2)) (exp (-s / 2))]
            linarith
        have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht; simpa using this
      rw [Real.sinh_eq] at hs
      have he : exp (-t) = √(r0 n) := by
        dsimp [t]; rw [neg_div, neg_neg, show log (r0 n) / 2 = log (r0 n) * (1 / 2) by ring, exp_mul, exp_log hr0, ← sqrt_eq_rpow]
      have he2 : exp t = (√(r0 n))⁻¹ := by rw [show t = -(-t) by ring, exp_neg, he]
      rw [he, he2] at hs
      have : (√(r0 n))⁻¹ - √(r0 n) = (1 - r0 n) / √(r0 n) := by
        field_simp [(sqrt_pos.mpr hr0).ne']; linarith [sq_sqrt hr0.le]
      dsimp only [t] at hs; linarith
    have hsq := pow_lt_pow_left₀ hsh hpos_l.le (by norm_num : 2 ≠ 0)
    rw [div_pow, sq_sqrt hr0.le, neg_sq] at hsq
    have hlog2_pos : 0 < (log (r0 n)) ^ 2 := sq_pos_of_ne_zero (log_neg hr0 hr1).ne
    rw [div_lt_div_iff₀ (sq_pos_of_pos h1r) hlog2_pos]
    rw [lt_div_iff₀ hr0] at hsq; linarith
  have hlog_eq : alpha * (1 / (log (r0 n)) ^ 2) = n := by
    dsimp [r0]; rw [log_exp, neg_sq, sq_sqrt (by have := alpha_pos; positivity)]
    field_simp [alpha_pos.ne']
  calc f_P n (r0 n) ≤ alpha * ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * r0 n ^ k := h1
    _ < alpha * (r0 n / (1 - r0 n) ^ 2) := mul_lt_mul_of_pos_left hsum_lt alpha_pos
    _ < alpha * (1 / (log (r0 n)) ^ 2) := mul_lt_mul_of_pos_left hlog_ineq alpha_pos
    _ = n := hlog_eq
lemma exists_saddle {n m : ℕ} (hn : 3 ≤ n) (hm1 : n ≤ m) (hm2 : 2 * m ≤ n ^ 2 - n - 2) :
    ∃ r : ℝ, r0 n < r ∧ r ≤ 1 ∧ f_P n r = m := by
  have hcont : ContinuousOn (f_P n) (Set.Icc (r0 n) 1) :=
    continuousOn_finsetSum _ fun k _ => ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx => by have : 0 < x := lt_of_lt_of_le (r0_pos n) hx.1; positivity
  have hlo : f_P n (r0 n) < (m : ℝ) := lt_of_lt_of_le (f_P_r0_lt hn) (by exact_mod_cast hm1)
  have hhi : (m : ℝ) ≤ f_P n 1 := by
    rw [f_P_one (by omega)]; linarith [show (2 : ℝ) * m ≤ (n ^ 2 - n - 2 : ℕ) by exact_mod_cast hm2]
  have hmem : (m : ℝ) ∈ Set.Icc (f_P n (r0 n)) (f_P n 1) := ⟨hlo.le, hhi⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (r0_lt_one (by omega)).le hcont hmem
  refine ⟨r, lt_of_le_of_ne hr_mem.1 ?_, hr_mem.2, hr_eq⟩
  rintro rfl; linarith
lemma g_P_bounds {n : ℕ} (hn : 7000 < n) {r : ℝ} (hr0 : r0 n < r) (hr1 : r ≤ 1) :
    (2 / 3 - 1 / 360 : ℝ) * powSum 2 n r < g_P n r ∧ g_P n r < (6 / 5 : ℝ) * powSum 2 n r := by
  have hrp : 0 < r := lt_trans (r0_pos n) hr0
  have hfrac_hi : ∀ x : ℝ, 0 ≤ x → (1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2 < 6 / 5 := fun x hx => by
    rw [div_lt_iff₀ (by positivity)]
    have hid : 6 * (1 + x + x ^ 2) ^ 2 - 5 * (1 + 4 * x + x ^ 2) =
        6 * (x - 1 / 4) ^ 4 + 18 * x * (x - 1 / 4) ^ 2 + (79 / 4) * (x - 1 / 4 + 9 / 316) ^ 2 + 75 / 10112 := by ring
    have hnn1 : 0 ≤ 6 * (x - 1 / 4) ^ 4 := by positivity
    have hnn2 : 0 ≤ 18 * x * (x - 1 / 4) ^ 2 := by positivity
    have hnn3 : 0 ≤ (79 / 4) * (x - 1 / 4 + 9 / 316) ^ 2 := by positivity
    linarith
  have hfrac_lo : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (2 / 3 : ℝ) ≤ (1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2 := fun x hx hx1 => by
    rw [le_div_iff₀ (by positivity)]
    have hid : 3 * (1 + 4 * x + x ^ 2) - 2 * (1 + x + x ^ 2) ^ 2 = (1 - x) * (1 + 9 * x + 6 * x ^ 2 + 2 * x ^ 3) := by ring
    have hnn : 0 ≤ (1 - x) * (1 + 9 * x + 6 * x ^ 2 + 2 * x ^ 3) := mul_nonneg (by linarith) (by positivity)
    linarith
  constructor
  · have h1 : (2 / 3 : ℝ) * ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k ≤ g_P n r := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
      rw [show r ^ (2 * k) = (r ^ k) ^ 2 by rw [← pow_mul, mul_comm]]
      have hf := hfrac_lo (r ^ k) (pow_nonneg hrp.le k) (pow_le_one₀ hrp.le hr1)
      calc (2 / 3 : ℝ) * ((k : ℝ) ^ 2 * r ^ k) ≤ (1 + 4 * r ^ k + (r ^ k) ^ 2) / (1 + r ^ k + (r ^ k) ^ 2) ^ 2 * ((k : ℝ) ^ 2 * r ^ k) :=
            mul_le_mul_of_nonneg_right hf (by positivity)
        _ = _ := by ring
    have hsplit : powSum 2 n r = r + (∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k) + (n : ℝ) ^ 2 * r ^ n := by
      dsimp [powSum]
      have hset : Finset.Icc 1 n = insert 1 (insert n (Finset.Icc 2 (n - 1))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]; norm_num; ring
    have h2 : (r + (n : ℝ) ^ 2 * r ^ n) < (1 / 360 : ℝ) * powSum 2 n r := by
      have hp_rn : (n : ℝ) ^ 2 * r ^ n ≤ (1 / 720 : ℝ) * powSum 2 n r := by
        have hsum2 : (n : ℝ) ^ 3 / 3 ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 := by
          have hnat : 6 * ∑ k ∈ Finset.Icc 1 n, k ^ 2 = n * (n + 1) * (2 * n + 1) := by
            clear * -; induction n with | zero => simp | succ m ih =>
              rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext k; simp; omega,
                Finset.sum_insert (by simp)]; linarith [show 6 * (m + 1) ^ 2 + m * (m + 1) * (2 * m + 1) = (m + 1) * (m + 2) * (2 * m + 3) by ring]
          have hcast : ((6 * ∑ k ∈ Finset.Icc 1 n, k ^ 2 : ℕ) : ℝ) = ((n * (n + 1) * (2 * n + 1) : ℕ) : ℝ) := congr_arg Nat.cast hnat
          push_cast at hcast; nlinarith
        have hlb : r ^ n * ((n : ℝ) ^ 3 / 3) ≤ powSum 2 n r :=
          calc r ^ n * ((n : ℝ) ^ 3 / 3) ≤ r ^ n * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hsum2 (pow_nonneg hrp.le n)
            _ = ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * r ^ n := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
            _ ≤ powSum 2 n r := Finset.sum_le_sum fun k hk =>
                mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hrp.le hr1 (Finset.mem_Icc.mp hk).2) (sq_nonneg _)
        have hn7 : (7000 : ℝ) < n := by exact_mod_cast hn
        have hnc : (n : ℝ) ^ 2 ≤ (1 / 720 : ℝ) * ((n : ℝ) ^ 3 / 3) := by nlinarith
        calc (n : ℝ) ^ 2 * r ^ n ≤ ((1 / 720 : ℝ) * ((n : ℝ) ^ 3 / 3)) * r ^ n := mul_le_mul_of_nonneg_right hnc (pow_nonneg hrp.le n)
          _ = (1 / 720 : ℝ) * (r ^ n * ((n : ℝ) ^ 3 / 3)) := by ring
          _ ≤ (1 / 720 : ℝ) * powSum 2 n r := mul_le_mul_of_nonneg_left hlb (by norm_num)
      have hp_r : r < (1 / 720 : ℝ) * powSum 2 n r := by
        have hlam := lam_gt_77 hn hr0
        have h2_000 := le_R2_000 n (by omega) hrp hr1
        have h0_eq : powSum 0 n r = lam n r := by dsimp [powSum, lam]; simp
        rw [h0_eq] at h2_000
        have hl3 : (77.36 : ℝ) ^ 3 ≤ lam n r ^ 3 := pow_le_pow_left₀ (by norm_num) hlam.le 3
        have hr2_le : r ^ 2 ≤ 1 := by nlinarith
        have hps_lb : (77.36 : ℝ) ^ 3 ≤ 3 * powSum 2 n r := by nlinarith [powSum_nonneg 2 n hrp.le]
        nlinarith
      linarith
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k := Finset.sum_nonneg fun _ _ => by positivity
    have hr_pos : 0 < r + (n : ℝ) ^ 2 * r ^ n := by positivity
    have hps_pos : 0 < powSum 2 n r := by linarith
    linarith
  · dsimp only [g_P, powSum]; rw [Finset.mul_sum]
    have hsub : Finset.Icc 2 (n - 1) ⊆ Finset.Icc 1 n := fun k hk =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega, by have := (Finset.mem_Icc.mp hk).2; omega⟩
    calc ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
        < ∑ k ∈ Finset.Icc 2 (n - 1), (6 / 5 : ℝ) * ((k : ℝ) ^ 2 * r ^ k) :=
          Finset.sum_lt_sum_of_nonempty ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun k hk => by
            rw [show r ^ (2 * k) = (r ^ k) ^ 2 by rw [← pow_mul, mul_comm]]
            have hf := hfrac_hi (r ^ k) (pow_nonneg hrp.le k)
            have hkpos : 0 < (k : ℝ) ^ 2 * r ^ k := by
              have : 0 < (k : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 0 < k)
              positivity
            calc _ = ((1 + 4 * r ^ k + (r ^ k) ^ 2) / (1 + r ^ k + (r ^ k) ^ 2) ^ 2) * ((k : ℝ) ^ 2 * r ^ k) := by ring
              _ < (6 / 5 : ℝ) * ((k : ℝ) ^ 2 * r ^ k) := mul_lt_mul_of_pos_right hf hkpos
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (6 / 5 : ℝ) * ((k : ℝ) ^ 2 * r ^ k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
private lemma hasSum_sinh_eq (t : ℝ) :
    HasSum (fun m : ℕ => t ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) (sinh t) := by
  have ha := NormedSpace.expSeries_div_hasSum_exp t
  have hb := NormedSpace.expSeries_div_hasSum_exp (-t)
  rw [← Real.exp_eq_exp_ℝ] at ha hb
  have hsub : HasSum (fun k : ℕ => (t ^ k - (-t) ^ k) / (2 * (k.factorial : ℝ))) (sinh t) := by
    rw [Real.sinh_eq]
    have h := (ha.sub hb).div_const 2
    exact h.congr_fun fun k => by ring
  have hinj : Function.Injective (fun m : ℕ => 2 * m + 1) := fun _ _ h => by dsimp at h; omega
  have hiff := hinj.hasSum_iff (a := sinh t) (f := fun k : ℕ => (t ^ k - (-t) ^ k) / (2 * (k.factorial : ℝ)))
    (fun k hk => by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have : (-t) ^ (m + m) = t ^ (m + m) := by rw [← two_mul, pow_mul, pow_mul, neg_sq]
        simp [this]
      · exact absurd ⟨m, rfl⟩ hk)
  exact (hiff.mpr hsub).congr_fun fun m => by
    change t ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) = (t ^ (2 * m + 1) - (-t) ^ (2 * m + 1)) / (2 * ((2 * m + 1).factorial : ℝ))
    rw [pow_succ, pow_succ, show (-t) ^ (2 * m) = t ^ (2 * m) by rw [pow_mul, pow_mul, neg_sq]]; ring
private lemma hasSum_cosh_eq (t : ℝ) :
    HasSum (fun m : ℕ => t ^ (2 * m) / ((2 * m).factorial : ℝ)) (cosh t) := by
  have ha := NormedSpace.expSeries_div_hasSum_exp t
  have hb := NormedSpace.expSeries_div_hasSum_exp (-t)
  rw [← Real.exp_eq_exp_ℝ] at ha hb
  have hadd : HasSum (fun k : ℕ => (t ^ k + (-t) ^ k) / (2 * (k.factorial : ℝ))) (cosh t) := by
    rw [Real.cosh_eq]
    have h := (ha.add hb).div_const 2
    exact h.congr_fun fun k => by ring
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun _ _ h => by dsimp at h; omega
  have hiff := hinj.hasSum_iff (a := cosh t) (f := fun k : ℕ => (t ^ k + (-t) ^ k) / (2 * (k.factorial : ℝ)))
    (fun k hk => by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact absurd ⟨m, by dsimp; omega⟩ hk
      · have : (-t) ^ (2 * m + 1) = -(t ^ (2 * m + 1)) := by
          rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq]; ring
        simp [this])
  exact (hiff.mpr hadd).congr_fun fun m => by
    change t ^ (2 * m) / ((2 * m).factorial : ℝ) = (t ^ (2 * m) + (-t) ^ (2 * m)) / (2 * ((2 * m).factorial : ℝ))
    rw [show (-t) ^ (2 * m) = t ^ (2 * m) by rw [pow_mul, pow_mul, neg_sq]]; ring
private lemma x_cube_cosh_le_sinh_cube {x : ℝ} (hx : 0 ≤ x) : x ^ 3 * cosh x ≤ sinh x ^ 3 := by
  have hs_id : sinh x ^ 3 = (sinh (3 * x) - 3 * sinh x) / 4 := by
    simp only [Real.sinh_eq]
    have e3 : exp (3 * x) = exp x ^ 3 := by rw [← exp_nat_mul]; norm_num
    have em3 : exp (-(3 * x)) = exp (-x) ^ 3 := by rw [← exp_nat_mul]; congr 1; ring
    rw [e3, em3]; have h1 : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
    have : (exp x - exp (-x)) ^ 3 = exp x ^ 3 - exp (-x) ^ 3 - 3 * (exp x * exp (-x)) * (exp x - exp (-x)) := by ring
    rw [h1] at this; linarith
  rw [hs_id, ← sub_nonneg]
  have hs3 : HasSum (fun m : ℕ => (((3 : ℝ) ^ (2 * m + 1) - 3) / (4 * ((2 * m + 1).factorial : ℝ))) * x ^ (2 * m + 1))
      ((sinh (3 * x) - 3 * sinh x) / 4) := by
    have h := ((hasSum_sinh_eq (3 * x)).sub ((hasSum_sinh_eq x).mul_left 3)).div_const 4
    exact h.congr_fun fun m => by rw [mul_pow]; ring
  have hs3_sh : HasSum (fun m : ℕ => (((3 : ℝ) ^ (2 * (m + 1) + 1) - 3) / (4 * ((2 * (m + 1) + 1).factorial : ℝ))) * x ^ (2 * (m + 1) + 1))
      ((sinh (3 * x) - 3 * sinh x) / 4) := by
    have h := (hasSum_nat_add_iff' 1).mpr hs3
    simpa [Finset.sum_range_one] using h
  have hc_sh : HasSum (fun m : ℕ => (1 / ((2 * m).factorial : ℝ)) * x ^ (2 * (m + 1) + 1)) (x ^ 3 * cosh x) :=
    ((hasSum_cosh_eq x).mul_left (x ^ 3)).congr_fun fun m => by
      have : x ^ 3 * x ^ (2 * m) = x ^ (2 * (m + 1) + 1) := by rw [← pow_add]; congr 1; omega
      calc _ = (x ^ 3 * x ^ (2 * m)) / ((2 * m).factorial : ℝ) := by rw [this]; ring
        _ = _ := by ring
  have hcoef : ∀ m : ℕ, 1 ≤ m → 4 * (2 * m + 3) * (2 * m + 2) * (2 * m + 1) ≤ 3 ^ (2 * m + 3) - 3 := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hp : 3 ^ (2 * (k + 1) + 3) = 9 * 3 ^ (2 * k + 3) := by
        rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by omega, pow_add]; ring
      have hge3 : 3 ≤ 3 ^ (2 * k + 3) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 2 * k + 3))
      have ih' : 4 * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) + 3 ≤ 3 ^ (2 * k + 3) := by omega
      have hq : (2 * k + 5) * (2 * k + 4) ≤ 9 * (2 * k + 2) * (2 * k + 1) := by nlinarith
      have hstep1 : 4 * (2 * (k + 1) + 3) * (2 * (k + 1) + 2) * (2 * (k + 1) + 1) ≤
          9 * (4 * (2 * k + 3) * (2 * k + 2) * (2 * k + 1)) := by
        calc 4 * (2 * (k + 1) + 3) * (2 * (k + 1) + 2) * (2 * (k + 1) + 1)
            = 4 * (2 * k + 3) * ((2 * k + 5) * (2 * k + 4)) := by ring
          _ ≤ 4 * (2 * k + 3) * (9 * (2 * k + 2) * (2 * k + 1)) := Nat.mul_le_mul_left _ hq
          _ = 9 * (4 * (2 * k + 3) * (2 * k + 2) * (2 * k + 1)) := by ring
      omega
  have hdiff := hs3_sh.sub hc_sh
  refine hdiff.nonneg fun m => ?_
  cases m with
  | zero => norm_num
  | succ k =>
    have hfac : ((2 * (k + 2) + 1).factorial : ℝ) =
        ((2 * (k + 1) + 3 : ℕ) : ℝ) * ((2 * (k + 1) + 2 : ℕ) : ℝ) * ((2 * (k + 1) + 1 : ℕ) : ℝ) * ((2 * (k + 1)).factorial : ℝ) := by
      have h1 : 2 * (k + 2) + 1 = (2 * (k + 1) + 2) + 1 := by omega
      have h2 : 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 := by omega
      have h3 : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ, h3, Nat.factorial_succ]; push_cast; ring
    have hc_r : (4 : ℝ) * (2 * (k + 1) + 3) * (2 * (k + 1) + 2) * (2 * (k + 1) + 1) ≤ (3 : ℝ) ^ (2 * (k + 1) + 3) - 3 := by
      have := hcoef (k + 1) (by omega)
      have hge3 : 3 ≤ 3 ^ (2 * (k + 1) + 3) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 2 * (k + 1) + 3))
      have hcast : ((4 * (2 * (k + 1) + 3) * (2 * (k + 1) + 2) * (2 * (k + 1) + 1) : ℕ) : ℝ) ≤ ((3 ^ (2 * (k + 1) + 3) - 3 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hge3] at hcast; push_cast at hcast; linarith
    have hcoeff_nn : 1 / ((2 * (k + 1)).factorial : ℝ) ≤
        ((3 : ℝ) ^ (2 * (k + 2) + 1) - 3) / (4 * ((2 * (k + 2) + 1).factorial : ℝ)) := by
      rw [hfac, div_le_div_iff₀ (by positivity) (by positivity)]
      rw [show 2 * (k + 2) + 1 = 2 * (k + 1) + 3 by omega]
      push_cast at hc_r ⊢
      nlinarith [Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos (2 * (k + 1)))]
    have := mul_le_mul_of_nonneg_right hcoeff_nn (pow_nonneg hx (2 * (k + 2) + 1))
    linarith
lemma leIneqRB1 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {b : ℕ} (hb : 2 ≤ b) :
    (1 + r ^ ((b : ℝ) / 3)) * (1 + r ^ b) / (2 * (r ^ ((b : ℝ) / 3) + r ^ b)) ≤
    (1 - r ^ (b + 1)) * (1 - r ^ (b - 1)) / (r ^ (b - 1) * ((b : ℝ) ^ 2 - 1) * (1 - r) ^ 2) := by
  set z : ℝ := -((b : ℝ) / 2) * log r
  have hz : 0 < z := by
    have hl : 0 < -log r := neg_pos.mpr (log_neg hr0 hr1)
    have hbp : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    dsimp only [z]; nlinarith
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hbm1 : (b : ℝ) ^ 2 - 1 ≠ 0 := by
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  have hsinh_eq : ∀ a : ℝ, (1 - r ^ a) / r ^ (a / 2) = 2 * sinh (-(a / 2) * log r) := fun a => by
    rw [Real.sinh_eq, rpow_def_of_pos hr0, rpow_def_of_pos hr0, show -(a / 2) * log r = -(log r * (a / 2)) by ring,
      neg_neg, exp_neg]; field_simp [(exp_pos _).ne']
    rw [← exp_nat_mul]; congr 1; ring
  have hcosh_eq : ∀ a : ℝ, (1 + r ^ a) / r ^ (a / 2) = 2 * cosh (-(a / 2) * log r) := fun a => by
    rw [Real.cosh_eq, rpow_def_of_pos hr0, rpow_def_of_pos hr0, show -(a / 2) * log r = -(log r * (a / 2)) by ring,
      neg_neg, exp_neg]; field_simp [(exp_pos _).ne']
    rw [← exp_nat_mul]; congr 1; ring
  have hL : (1 + r ^ ((b : ℝ) / 3)) * (1 + r ^ b) / (2 * (r ^ ((b : ℝ) / 3) + r ^ b)) =
      cosh (z / 3) * cosh z / cosh (2 * z / 3) := by
    have h1 := hcosh_eq ((b : ℝ) / 3)
    have h2 := hcosh_eq (b : ℝ)
    have h3 := hcosh_eq (2 * (b : ℝ) / 3)
    rw [show -((b : ℝ) / 3 / 2) * log r = z / 3 by dsimp [z]; ring] at h1
    rw [show -((b : ℝ) / 2) * log r = z by dsimp [z]] at h2
    rw [show -(2 * (b : ℝ) / 3 / 2) * log r = 2 * z / 3 by dsimp [z]; ring] at h3
    rw [rpow_natCast] at h2
    have hden3 : r ^ ((b : ℝ) / 3) + r ^ b = r ^ ((b : ℝ) / 3) * (1 + r ^ (2 * (b : ℝ) / 3)) := by
      rw [mul_add, mul_one, ← rpow_natCast r b, ← rpow_add hr0, show (b : ℝ) / 3 + 2 * b / 3 = b by ring]
    rw [hden3]
    have hpow : r ^ ((b : ℝ) / 3) * r ^ (2 * (b : ℝ) / 3 / 2) = r ^ ((b : ℝ) / 3 / 2) * r ^ ((b : ℝ) / 2) := by
      rw [← rpow_add hr0, ← rpow_add hr0]; congr 1; ring
    have hcpos : 0 < cosh (2 * z / 3) := cosh_pos _
    have h1' : 1 + r ^ ((b : ℝ) / 3) = 2 * cosh (z / 3) * r ^ ((b : ℝ) / 3 / 2) :=
      (div_eq_iff (rpow_pos_of_pos hr0 _).ne').mp h1
    have h2' : 1 + r ^ b = 2 * cosh z * r ^ ((b : ℝ) / 2) :=
      (div_eq_iff (rpow_pos_of_pos hr0 _).ne').mp h2
    have h3' : 1 + r ^ (2 * (b : ℝ) / 3) = 2 * cosh (2 * z / 3) * r ^ (2 * (b : ℝ) / 3 / 2) :=
      (div_eq_iff (rpow_pos_of_pos hr0 _).ne').mp h3
    rw [h1', h2', h3']
    have hne1 : r ^ ((b : ℝ) / 3) ≠ 0 := (rpow_pos_of_pos hr0 _).ne'
    have hne2 : r ^ (2 * (b : ℝ) / 3 / 2) ≠ 0 := (rpow_pos_of_pos hr0 _).ne'
    calc (2 * cosh (z / 3) * r ^ ((b : ℝ) / 3 / 2)) * (2 * cosh z * r ^ ((b : ℝ) / 2)) /
          (2 * (r ^ ((b : ℝ) / 3) * (2 * cosh (2 * z / 3) * r ^ (2 * (b : ℝ) / 3 / 2))))
        = (cosh (z / 3) * cosh z / cosh (2 * z / 3)) *
          ((r ^ ((b : ℝ) / 3 / 2) * r ^ ((b : ℝ) / 2)) / (r ^ ((b : ℝ) / 3) * r ^ (2 * (b : ℝ) / 3 / 2))) := by
            field_simp [hcpos.ne', hne1, hne2]
      _ = cosh (z / 3) * cosh z / cosh (2 * z / 3) := by
          rw [← hpow, div_self (mul_ne_zero hne1 hne2), mul_one]
  have hR : (1 - r ^ (b + 1)) * (1 - r ^ (b - 1)) / (r ^ (b - 1) * ((b : ℝ) ^ 2 - 1) * (1 - r) ^ 2) =
      sinh (z + z / b) * sinh (z - z / b) / (((b : ℝ) ^ 2 - 1) * sinh (z / b) ^ 2) := by
    have hs1 := hsinh_eq ((b : ℝ) + 1)
    have hs2 := hsinh_eq ((b : ℝ) - 1)
    have hs0 := hsinh_eq 1
    rw [show -(((b : ℝ) + 1) / 2) * log r = z + z / b by dsimp [z]; field_simp [hbr]; ring,
      show r ^ ((b : ℝ) + 1) = r ^ (b + 1) by rw [← Nat.cast_add_one, rpow_natCast]] at hs1
    rw [show -(((b : ℝ) - 1) / 2) * log r = z - z / b by dsimp [z]; field_simp [hbr]; ring,
      show r ^ ((b : ℝ) - 1) = r ^ (b - 1) by rw [show ((b : ℝ) - 1) = ((b - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; norm_num, rpow_natCast]] at hs2
    rw [show -(1 / 2 : ℝ) * log r = z / b by dsimp [z]; field_simp [hbr], rpow_one] at hs0
    have ha1 : 1 - r ^ (b + 1) = 2 * sinh (z + z / b) * r ^ (((b : ℝ) + 1) / 2) := by
      have := (div_eq_iff (rpow_pos_of_pos hr0 _).ne').mp hs1; exact this
    have ha2 : 1 - r ^ (b - 1) = 2 * sinh (z - z / b) * r ^ (((b : ℝ) - 1) / 2) := by
      have := (div_eq_iff (rpow_pos_of_pos hr0 _).ne').mp hs2; exact this
    have ha0 : 1 - r = 2 * sinh (z / b) * r ^ (1 / 2 : ℝ) := by field_simp [(rpow_pos_of_pos hr0 _).ne'] at hs0; linarith
    have hpow : r ^ (((b : ℝ) + 1) / 2) * r ^ (((b : ℝ) - 1) / 2) = r ^ (b - 1) * (r ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← rpow_add hr0, sq, ← rpow_add hr0, show (b - 1 : ℝ) = ((b - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; norm_num]
      rw [← rpow_natCast r (b - 1), ← rpow_add hr0]; congr 1; rw [Nat.cast_sub (by omega)]; norm_num; ring
    have hspos : 0 < sinh (z / b) := Real.sinh_pos_iff.mpr (by positivity)
    rw [ha1, ha2, ha0, mul_pow, mul_pow]
    have hmul : (2 * sinh (z + z / b) * r ^ (((b : ℝ) + 1) / 2)) * (2 * sinh (z - z / b) * r ^ (((b : ℝ) - 1) / 2)) =
        4 * sinh (z + z / b) * sinh (z - z / b) * (r ^ (b - 1) * (r ^ (1 / 2 : ℝ)) ^ 2) := by rw [← hpow]; ring
    rw [hmul]; field_simp [hbm1, hspos.ne', hr0.ne', (rpow_pos_of_pos hr0 _).ne']; ring
  rw [hL, hR]
  have hb2 : cosh (z / 3) * cosh z / cosh (2 * z / 3) ≤ sinh (z + z / 2) * sinh (z - z / 2) / (3 * sinh (z / 2) ^ 2) := by
    have hshpos : 0 < sinh (z / 2) := Real.sinh_pos_iff.mpr (by positivity)
    have hchpos : 0 < cosh (2 * z / 3) := cosh_pos _
    set u : ℝ := cosh (z / 3)
    have hu1 : 1 ≤ u := one_le_cosh _
    have hch2 : cosh (2 * z / 3) = 2 * u ^ 2 - 1 := by
      dsimp [u]; rw [show 2 * z / 3 = 2 * (z / 3) by ring, Real.cosh_two_mul]
      have := cosh_sq_sub_sinh_sq (z / 3); linarith
    have hch3 : cosh z = 4 * u ^ 3 - 3 * u := by
      have hz3 : cosh z = cosh (3 * (z / 3)) := by congr 1; ring
      rw [hz3]; dsimp [u]; rw [Real.cosh_eq, Real.cosh_eq]
      have e3 : exp (3 * (z / 3)) = exp (z / 3) ^ 3 := by rw [← exp_nat_mul]; norm_num
      have em3 : exp (-(3 * (z / 3))) = exp (-(z / 3)) ^ 3 := by rw [← exp_nat_mul]; congr 1; ring
      rw [e3, em3]; have h1 : exp (z / 3) * exp (-(z / 3)) = 1 := by rw [← exp_add]; simp
      have : (exp (z / 3) + exp (-(z / 3))) ^ 3 = exp (z / 3) ^ 3 + exp (-(z / 3)) ^ 3 + 3 * (exp (z / 3) * exp (-(z / 3))) * (exp (z / 3) + exp (-(z / 3))) := by ring
      rw [h1] at this
      calc (exp (z / 3) ^ 3 + exp (-(z / 3)) ^ 3) / 2
          = ((exp (z / 3) + exp (-(z / 3))) ^ 3 - 3 * (exp (z / 3) + exp (-(z / 3)))) / 2 := by linarith
        _ = 4 * ((exp (z / 3) + exp (-(z / 3))) / 2) ^ 3 - 3 * ((exp (z / 3) + exp (-(z / 3))) / 2) := by ring
    have hsh_rat : sinh (z + z / 2) * sinh (z - z / 2) / (3 * sinh (z / 2) ^ 2) = (1 + 2 * cosh z) / 3 := by
      rw [show z + z / 2 = 3 * (z / 2) by ring, show z - z / 2 = z / 2 by ring]
      have hs3 : sinh (3 * (z / 2)) = sinh (z / 2) * (2 * cosh z + 1) := by
        rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq]
        have e3 : exp (3 * (z / 2)) = exp (z / 2) ^ 3 := by rw [← exp_nat_mul]; norm_num
        have em3 : exp (-(3 * (z / 2))) = exp (-(z / 2)) ^ 3 := by rw [← exp_nat_mul]; congr 1; ring
        have e2 : exp z = exp (z / 2) ^ 2 := by rw [← exp_nat_mul]; congr 1; ring
        have em2 : exp (-z) = exp (-(z / 2)) ^ 2 := by rw [← exp_nat_mul]; congr 1; ring
        rw [e3, em3, e2, em2]; have h1 : exp (z / 2) * exp (-(z / 2)) = 1 := by rw [← exp_add]; simp
        have : (exp (z / 2) - exp (-(z / 2))) * (exp (z / 2) ^ 2 + exp (-(z / 2)) ^ 2 + exp (z / 2) * exp (-(z / 2))) = exp (z / 2) ^ 3 - exp (-(z / 2)) ^ 3 := by ring
        rw [h1] at this
        calc (exp (z / 2) ^ 3 - exp (-(z / 2)) ^ 3) / 2
            = (exp (z / 2) - exp (-(z / 2))) / 2 * (exp (z / 2) ^ 2 + exp (-(z / 2)) ^ 2 + 1) := by rw [← this]; ring
          _ = (exp (z / 2) - exp (-(z / 2))) / 2 * (2 * ((exp (z / 2) ^ 2 + exp (-(z / 2)) ^ 2) / 2) + 1) := by ring
      rw [hs3]; field_simp [hshpos.ne']; ring
    rw [hsh_rat, div_le_div_iff₀ hchpos (by norm_num), hch2, hch3]
    have hid : (2 * u ^ 2 - 1) * (1 + 2 * (4 * u ^ 3 - 3 * u)) - 3 * (u * (4 * u ^ 3 - 3 * u)) =
        (u - 1) ^ 2 * (2 * u + 1) * (8 * u ^ 2 + 6 * u - 1) := by ring
    have hnn : 0 ≤ (u - 1) ^ 2 * (2 * u + 1) * (8 * u ^ 2 + 6 * u - 1) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by nlinarith [hu1])
    linarith
  set F : ℝ → ℝ := fun x => if x = 0 then 0 else log (sinh x / x)
  have hsinh_div_pos : ∀ x : ℝ, 0 < x → 0 < sinh x / x := fun x hx => div_pos (Real.sinh_pos_iff.mpr hx) hx
  have hF_d1 : ∀ x : ℝ, 0 < x → HasDerivAt F (cosh x / sinh x - 1 / x) x := fun x hx => by
    have h1 : HasDerivAt (fun t : ℝ => log (sinh t / t)) ((cosh x * x - sinh x) / x ^ 2 / (sinh x / x)) x :=
      ((Real.hasDerivAt_sinh x).div (hasDerivAt_id x) hx.ne').log (hsinh_div_pos x hx).ne' |>.congr_deriv (by simp [mul_comm])
    have h2 : HasDerivAt F ((cosh x * x - sinh x) / x ^ 2 / (sinh x / x)) x :=
      h1.congr_of_eventuallyEq (by filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht; simp [F, (Set.mem_Ioi.mp ht).ne'])
    exact h2.congr_deriv (by field_simp [(Real.sinh_pos_iff.mpr hx).ne', hx.ne'])
  have hF_d2 : ∀ x : ℝ, 0 < x → HasDerivAt (fun t : ℝ => cosh t / sinh t - 1 / t) (1 / x ^ 2 - 1 / sinh x ^ 2) x := fun x hx => by
    have hsh := (Real.sinh_pos_iff.mpr hx).ne'
    have h1 := ((Real.hasDerivAt_cosh x).div (Real.hasDerivAt_sinh x) hsh).sub ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hx.ne')
    exact h1.congr_deriv (by have := cosh_sq_sub_sinh_sq x; dsimp only [id_eq]; field_simp [hsh, hx.ne']; linear_combination -this * x ^ 2)
  have hF_d3 : ∀ x : ℝ, 0 < x → HasDerivAt (fun t : ℝ => 1 / t ^ 2 - 1 / sinh t ^ 2) (2 * (cosh x / sinh x ^ 3 - 1 / x ^ 3)) x := fun x hx => by
    have hsh := (Real.sinh_pos_iff.mpr hx).ne'
    have h1 := ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_pow (𝕜 := ℝ) 2 x) (pow_ne_zero 2 hx.ne')).sub
      ((hasDerivAt_const x (1 : ℝ)).div ((Real.hasDerivAt_sinh x).pow 2) (pow_ne_zero 2 hsh))
    exact h1.congr_deriv (by dsimp only [Pi.pow_apply]; field_simp [hsh, hx.ne']; push_cast; ring)
  have hF_d2_anti : AntitoneOn (fun t : ℝ => 1 / t ^ 2 - 1 / sinh t ^ 2) (Set.Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x hx => (hF_d3 x (Set.mem_Ioi.mp hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hF_d3 x (by simpa [interior_Ioi] using hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 < x := by simpa [interior_Ioi] using hx
        rw [(hF_d3 x hx0).deriv]
        have hsh := Real.sinh_pos_iff.mpr hx0
        have := x_cube_cosh_le_sinh_cube hx0.le
        have : cosh x / sinh x ^ 3 ≤ 1 / x ^ 3 := by rw [div_le_div_iff₀ (pow_pos hsh 3) (pow_pos hx0 3)]; linarith
        linarith)
  have hF1_zero : Filter.Tendsto (fun x : ℝ => cosh x / sinh x - 1 / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hbd : ∀ x : ℝ, 0 < x → x ≤ 1 → 0 ≤ cosh x / sinh x - 1 / x ∧ cosh x / sinh x - 1 / x ≤ x := fun x hx hx1 => by
      have hsh : 0 < sinh x := Real.sinh_pos_iff.mpr hx
      constructor
      · rw [sub_nonneg, div_le_div_iff₀ hx hsh]
        have hm : StrictMonoOn (fun u : ℝ => u * cosh u - sinh u) (Set.Ici 0) :=
          strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun u hu => by
            have hu0 : 0 < u := by simpa [interior_Ici] using hu
            have hd : HasDerivAt (fun s : ℝ => s * cosh s - sinh s) (u * sinh u) u :=
              (((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)).sub (Real.hasDerivAt_sinh u)).congr_deriv (by dsimp only [id_eq]; ring)
            rw [hd.deriv]; exact mul_pos hu0 (Real.sinh_pos_iff.mpr hu0)
        have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx; simp at this; linarith
      · rw [sub_le_iff_le_add, show x + 1 / x = (1 + x ^ 2) / x by field_simp [hx.ne']; ring, div_le_div_iff₀ hsh hx]
        have hm : StrictMonoOn (fun u : ℝ => (1 + u ^ 2) * sinh u - u * cosh u) (Set.Ici 0) :=
          strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun u hu => by
            have hu0 : 0 < u := by simpa [interior_Ici] using hu
            have hd : HasDerivAt (fun s : ℝ => (1 + s ^ 2) * sinh s - s * cosh s) (u * (sinh u + u * cosh u)) u :=
              ((((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow (𝕜 := ℝ) 2 u)).mul (Real.hasDerivAt_sinh u)).sub
                ((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u))).congr_deriv (by dsimp only [id_eq, Pi.add_apply, Pi.pow_apply]; push_cast; ring)
            rw [hd.deriv]; exact mul_pos hu0 (add_pos (Real.sinh_pos_iff.mpr hu0) (mul_pos hu0 (cosh_pos u)))
        have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx; simp at this; linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (continuousAt_id (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx; exact (hbd x hx.1 hx.2.le).1
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx; exact (hbd x hx.1 hx.2.le).2
  have hF1_sub_anti : ∀ d : ℝ, 0 < d → AntitoneOn (fun s : ℝ => (cosh (s + d) / sinh (s + d) - 1 / (s + d)) - (cosh s / sinh s - 1 / s)) (Set.Ioi 0) := fun d hd =>
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun s hs => by
        have hs0 : 0 < s := Set.mem_Ioi.mp hs
        have d1 := (hF_d2 (s + d) (by linarith)).comp s ((hasDerivAt_id s).add_const d)
        exact (d1.sub (hF_d2 s hs0)).continuousAt.continuousWithinAt)
      (fun s hs => by
        have hs0 : 0 < s := by simpa [interior_Ioi] using hs
        exact (((hF_d2 (s + d) (by linarith)).comp s ((hasDerivAt_id s).add_const d)).sub (hF_d2 s hs0)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs0 : 0 < s := by simpa [interior_Ioi] using hs
        have hdv : HasDerivAt (fun s : ℝ => (cosh (s + d) / sinh (s + d) - 1 / (s + d)) - (cosh s / sinh s - 1 / s))
            ((1 / (s + d) ^ 2 - 1 / sinh (s + d) ^ 2) - (1 / s ^ 2 - 1 / sinh s ^ 2)) s := by
          have d1 : HasDerivAt (fun t : ℝ => cosh (t + d) / sinh (t + d) - 1 / (t + d))
              (1 / (s + d) ^ 2 - 1 / sinh (s + d) ^ 2) s := by
            have hcomp := (hF_d2 (s + d) (by linarith)).comp s ((hasDerivAt_id s).add_const d)
            exact hcomp.congr_deriv (by ring)
          exact d1.sub (hF_d2 s hs0)
        rw [hdv.deriv]
        linarith [hF_d2_anti hs0 (by linarith : 0 < s + d) (by linarith)])
  have hF1_sub_le : ∀ s d : ℝ, 0 < s → 0 < d →
      (cosh (s + d) / sinh (s + d) - 1 / (s + d)) - (cosh s / sinh s - 1 / s) ≤ cosh d / sinh d - 1 / d := fun s d hs hd => by
    have htend : Filter.Tendsto (fun u : ℝ => (cosh (u + d) / sinh (u + d) - 1 / (u + d)) - (cosh u / sinh u - 1 / u))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (cosh d / sinh d - 1 / d)) := by
      have h1 : Filter.Tendsto (fun u : ℝ => cosh (u + d) / sinh (u + d) - 1 / (u + d))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (cosh d / sinh d - 1 / d)) := by
        have hc : ContinuousAt (fun u : ℝ => cosh (u + d) / sinh (u + d) - 1 / (u + d)) 0 :=
          ((hF_d2 d hd).continuousAt).comp_of_eq (continuousAt_id.add continuousAt_const) (by ring)
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h1.sub hF1_zero
    exact ge_of_tendsto htend (by filter_upwards [Ioo_mem_nhdsGT hs] with u hu; exact hF1_sub_anti d hd hu.1 hs hu.2.le)
  let logL : ℝ → ℝ := fun t => F (z + t) + F (z - t) - 2 * F t
  have hlogL_anti : AntitoneOn logL (Set.Ioc 0 (z / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Ioc 0 (z / 2))
      (fun t ht => by
        have ht0 : 0 < t := ht.1; have htz : t ≤ z / 2 := ht.2
        have d1 := (hF_d1 (z + t) (by linarith)).comp t ((hasDerivAt_id t).const_add z)
        have d2 := (hF_d1 (z - t) (by linarith)).comp t ((hasDerivAt_id t).const_sub z)
        have d3 := (hF_d1 t ht0).const_mul 2
        exact ((d1.add d2).sub d3).continuousAt.continuousWithinAt)
      (fun t ht => by
        have ht0 : 0 < t := (by simpa [interior_Ioc] using ht : t ∈ Set.Ioo 0 (z / 2)).1
        have htz : t < z / 2 := (by simpa [interior_Ioc] using ht : t ∈ Set.Ioo 0 (z / 2)).2
        have d1 := (hF_d1 (z + t) (by linarith)).comp t ((hasDerivAt_id t).const_add z)
        have d2 := (hF_d1 (z - t) (by linarith)).comp t ((hasDerivAt_id t).const_sub z)
        have d3 := (hF_d1 t ht0).const_mul 2
        exact ((d1.add d2).sub d3).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : 0 < t := (by simpa [interior_Ioc] using ht : t ∈ Set.Ioo 0 (z / 2)).1
        have htz : t < z / 2 := (by simpa [interior_Ioc] using ht : t ∈ Set.Ioo 0 (z / 2)).2
        have d1 := (hF_d1 (z + t) (by linarith)).comp t ((hasDerivAt_id t).const_add z)
        have d2 := (hF_d1 (z - t) (by linarith)).comp t ((hasDerivAt_id t).const_sub z)
        have d3 := (hF_d1 t ht0).const_mul 2
        have hd : HasDerivAt logL
            ((cosh (z + t) / sinh (z + t) - 1 / (z + t)) - (cosh (z - t) / sinh (z - t) - 1 / (z - t)) - 2 * (cosh t / sinh t - 1 / t)) t :=
          ((d1.add d2).sub d3).congr_deriv (by ring)
        rw [hd.deriv]
        have s1 := hF1_sub_le (z - t) (2 * t) (by linarith) (by linarith)
        rw [show z - t + 2 * t = z + t by ring] at s1
        have s2 := hF1_sub_le t t ht0 ht0
        rw [show t + t = 2 * t by ring] at s2
        linarith)
  have hzb_mem : z / b ∈ Set.Ioc 0 (z / 2) := ⟨by positivity, div_le_div_of_nonneg_left hz.le (by norm_num) (by exact_mod_cast hb)⟩
  have hz2_mem : z / 2 ∈ Set.Ioc 0 (z / 2) := ⟨by positivity, le_rfl⟩
  have hmono_log := hlogL_anti hzb_mem hz2_mem hzb_mem.2
  have hexp_L : ∀ t : ℝ, 0 < t → t ≤ z / 2 →
      exp (logL t) = sinh (z + t) * sinh (z - t) / (((z / t) ^ 2 - 1) * sinh t ^ 2) := fun t ht htz => by
    dsimp only [logL, F]
    rw [if_neg (by linarith : z + t ≠ 0), if_neg (by linarith : z - t ≠ 0), if_neg ht.ne',
      show log (sinh (z + t) / (z + t)) + log (sinh (z - t) / (z - t)) - 2 * log (sinh t / t) =
        log ((sinh (z + t) / (z + t)) * (sinh (z - t) / (z - t)) / (sinh t / t) ^ 2) by
          rw [log_div (mul_pos (hsinh_div_pos _ (by linarith)) (hsinh_div_pos _ (by linarith))).ne' (pow_pos (hsinh_div_pos _ ht) 2).ne',
            log_mul (hsinh_div_pos _ (by linarith)).ne' (hsinh_div_pos _ (by linarith)).ne', log_pow]; ring,
      exp_log (div_pos (mul_pos (hsinh_div_pos _ (by linarith)) (hsinh_div_pos _ (by linarith))) (pow_pos (hsinh_div_pos _ ht) 2))]
    have hsh := (Real.sinh_pos_iff.mpr ht).ne'
    have hzpt : z + t ≠ 0 := by linarith
    have hzmt : z - t ≠ 0 := by linarith
    have hbm : (z / t) ^ 2 - 1 ≠ 0 := by have : 1 < z / t := (one_lt_div ht).mpr (by linarith); nlinarith
    have hz2t2 : z ^ 2 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [ht.ne', hsh, hzpt, hzmt, hbm, hz2t2]; ring
  have hmono := exp_le_exp.mpr hmono_log
  rw [hexp_L (z / 2) hz2_mem.1 hz2_mem.2, hexp_L (z / b) hzb_mem.1 hzb_mem.2,
    show z / (z / (b : ℝ)) = (b : ℝ) by field_simp [hz.ne', hbr],
    show z / (z / 2) = 2 by field_simp [hz.ne']] at hmono
  norm_num at hmono
  exact le_trans hb2 hmono
private lemma smono_Ici {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (hf0 : f 0 = 0)
    (hpos : ∀ t, 0 < t → 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have h := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t).deriv]; exact hpos t (by simpa [interior_Ici] using ht))
  simpa [hf0] using h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
private lemma santi_Ici {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (hf0 : f 0 = 0)
    (hneg : ∀ t, 0 < t → f' t ≤ 0) {x : ℝ} (hx : 0 ≤ x) : f x ≤ 0 := by
  have h := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t).deriv]; exact hneg t (by simpa [interior_Ici] using ht))
  simpa [hf0] using h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
private lemma s_sin_le_t1 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x := by
  linarith [santi_Ici (f := fun s => sin s - s) (f' := fun t => cos t - 1)
    (fun t => (hasDerivAt_sin t).sub (hasDerivAt_id t)) (by simp) (fun t _ => by linarith [cos_le_one t]) hx]
private lemma s_cos_ge_t2 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ cos x := by
  linarith [smono_Ici (f := fun s => cos s - (1 - s ^ 2 / 2)) (f' := fun t => t - sin t)
    (fun t => ((hasDerivAt_cos t).sub ((hasDerivAt_const t 1).sub ((hasDerivAt_pow (𝕜 := ℝ) 2 t).div_const 2))).congr_deriv (by ring))
    (by simp) (fun t ht => by linarith [s_sin_le_t1 ht.le]) hx]
private lemma s_sin_ge_t3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  linarith [smono_Ici (f := fun s => sin s - (s - s ^ 3 / 6)) (f' := fun t => cos t - (1 - t ^ 2 / 2))
    (fun t => ((hasDerivAt_sin t).sub ((hasDerivAt_id t).sub ((hasDerivAt_pow (𝕜 := ℝ) 3 t).div_const 6))).congr_deriv (by ring))
    (by simp) (fun t ht => by linarith [s_cos_ge_t2 ht.le]) hx]
private lemma s_cos_le_t4 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  linarith [santi_Ici (f := fun s => cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24)) (f' := fun t => (t - t ^ 3 / 6) - sin t)
    (fun t => ((hasDerivAt_cos t).sub (((hasDerivAt_const t 1).sub ((hasDerivAt_pow (𝕜 := ℝ) 2 t).div_const 2)).add ((hasDerivAt_pow (𝕜 := ℝ) 4 t).div_const 24))).congr_deriv (by ring))
    (by simp) (fun t ht => by linarith [s_sin_ge_t3 ht.le]) hx]
private lemma s_sin_le_t5 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  linarith [santi_Ici (f := fun s => sin s - (s - s ^ 3 / 6 + s ^ 5 / 120)) (f' := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24))
    (fun t => ((hasDerivAt_sin t).sub (((hasDerivAt_id t).sub ((hasDerivAt_pow (𝕜 := ℝ) 3 t).div_const 6)).add ((hasDerivAt_pow (𝕜 := ℝ) 5 t).div_const 120))).congr_deriv (by ring))
    (by simp) (fun t ht => by linarith [s_cos_le_t4 ht.le]) hx]
private lemma s_cos_ge_t6 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  linarith [smono_Ici (f := fun s => cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - sin t)
    (fun t => ((hasDerivAt_cos t).sub ((((hasDerivAt_const t 1).sub ((hasDerivAt_pow (𝕜 := ℝ) 2 t).div_const 2)).add ((hasDerivAt_pow (𝕜 := ℝ) 4 t).div_const 24)).sub ((hasDerivAt_pow (𝕜 := ℝ) 6 t).div_const 720))).congr_deriv (by ring))
    (by simp) (fun t ht => by linarith [s_sin_le_t5 ht.le]) hx]
private lemma s_sin_ge_t7 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  linarith [smono_Ici (f := fun s => sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)) (f' := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t => ((hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub ((hasDerivAt_pow (𝕜 := ℝ) 3 t).div_const 6)).add ((hasDerivAt_pow (𝕜 := ℝ) 5 t).div_const 120)).sub ((hasDerivAt_pow (𝕜 := ℝ) 7 t).div_const 5040))).congr_deriv (by ring))
    (by simp) (fun t ht => by linarith [s_cos_ge_t6 ht.le]) hx]
private lemma s_cos_le_t8 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  linarith [santi_Ici (f := fun s => cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320)) (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) - sin t)
    (fun t => ((hasDerivAt_cos t).sub (((((hasDerivAt_const t 1).sub ((hasDerivAt_pow (𝕜 := ℝ) 2 t).div_const 2)).add ((hasDerivAt_pow (𝕜 := ℝ) 4 t).div_const 24)).sub ((hasDerivAt_pow (𝕜 := ℝ) 6 t).div_const 720)).add ((hasDerivAt_pow (𝕜 := ℝ) 8 t).div_const 40320))).congr_deriv (by ring))
    (by simp) (fun t ht => by linarith [s_sin_ge_t7 ht.le]) hx]
private lemma chebyshev_trig_bound {nr t y : ℝ} (hn2 : 2 ≤ nr) (ht_pos : 0 < t)
    (ht_le_max : t ≤ √(15 / 8)) (hy_def : y = t / nr) :
    sin t ^ 2 * (1 + 3 / nr ^ 2 * (cos y / sin y) ^ 2) ≤ 3 - 2 * sin y ^ 2 := by
  have hy_pos : 0 < y := by rw [hy_def]; exact div_pos ht_pos (by linarith)
  have hy_lt : y < 0.7 := by
    have : √(15 / 8) < 1.37 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 15 / 8), sqrt_nonneg (15 / 8)]
    rw [hy_def, div_lt_iff₀ (by linarith)]; linarith
  have hsiny_pos : 0 < sin y := sin_pos_of_pos_of_lt_pi hy_pos (by linarith [pi_gt_three])
  have hsin2_ub : ∀ u : ℝ, 0 ≤ u → sin u ^ 2 ≤ u ^ 2 - u ^ 4 / 3 + 2 * u ^ 6 / 45 := fun u hu => by
    have h6 := s_cos_ge_t6 (by linarith : 0 ≤ 2 * u)
    rw [cos_two_mul'] at h6; linarith [sin_sq_add_cos_sq u]
  have hcot_ub : cos y / sin y ≤ 1 / y - y / 3 - y ^ 3 / 45 := by
    rw [div_le_iff₀ hsiny_pos]
    have hs7 := s_sin_ge_t7 hy_pos.le
    have hc8 := s_cos_le_t8 hy_pos.le
    have hp_pos : 0 < 1 - y ^ 2 / 3 - y ^ 4 / 45 := by nlinarith [pow_le_pow_left₀ hy_pos.le hy_lt.le 2, pow_le_pow_left₀ hy_pos.le hy_lt.le 4]
    have hmul : (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040) * (1 - y ^ 2 / 3 - y ^ 4 / 45) ≥
        y * (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) := by
      have hy2 : y ^ 2 ≤ 0.49 := by nlinarith [hy_pos, hy_lt]
      have hdiff : (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040) * (1 - y ^ 2 / 3 - y ^ 4 / 45) -
          y * (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) =
          y ^ 7 * (2 / 945 - y ^ 2 * (29 / 201600) + y ^ 4 / 226800) := by ring
      have hpos_f : 0 ≤ 2 / 945 - y ^ 2 * (29 / 201600) + y ^ 4 / 226800 := by
        have : 0 ≤ y ^ 4 := by positivity
        linarith only [hy2, this]
      rw [ge_iff_le, ← sub_nonneg, hdiff]; exact mul_nonneg (pow_nonneg hy_pos.le 7) hpos_f
    have h1 := mul_le_mul_of_nonneg_right hs7 hp_pos.le
    have h2 := mul_le_mul_of_nonneg_left hc8 hy_pos.le
    have hdiv : y * cos y ≤ (1 - y ^ 2 / 3 - y ^ 4 / 45) * sin y := by linarith
    have heq : (1 / y - y / 3 - y ^ 3 / 45) * sin y = ((1 - y ^ 2 / 3 - y ^ 4 / 45) * sin y) / y := by field_simp [hy_pos.ne']
    rw [heq, le_div_iff₀ hy_pos]; linarith
  have hcot_nn : 0 ≤ cos y / sin y := div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩) hsiny_pos.le
  have hcsq : (cos y / sin y) ^ 2 ≤ (1 / y - y / 3 - y ^ 3 / 45) ^ 2 := pow_le_pow_left₀ hcot_nn hcot_ub 2
  have hs2t := hsin2_ub t ht_pos.le
  have hs2y := hsin2_ub y hy_pos.le
  have hpoly : 3 - 2 * (y ^ 2 - y ^ 4 / 3 + 2 * y ^ 6 / 45) -
      (t ^ 2 - t ^ 4 / 3 + 2 * t ^ 6 / 45) * (1 + 3 / nr ^ 2 * (1 / y - y / 3 - y ^ 3 / 45) ^ 2) ≥ 0 := by
    rw [hy_def]
    have hfac : 3 - 2 * ((t / nr) ^ 2 - (t / nr) ^ 4 / 3 + 2 * (t / nr) ^ 6 / 45) -
        (t ^ 2 - t ^ 4 / 3 + 2 * t ^ 6 / 45) * (1 + 3 / nr ^ 2 * (1 / (t / nr) - (t / nr) / 3 - (t / nr) ^ 3 / 45) ^ 2) =
        t ^ 4 * ((nr ^ 2 - 1) * (3 * nr ^ 2 - 7) / (15 * nr ^ 4) -
          (nr ^ 2 - 2) * (2 * nr ^ 4 - 3) / (45 * nr ^ 6) * t ^ 2 -
          (6 * nr ^ 4 - 10 * nr ^ 2 + 1) / (675 * nr ^ 8) * t ^ 4 -
          (4 * nr ^ 2 - 1) / (2025 * nr ^ 8) * t ^ 6 -
          2 / (30375 * nr ^ 8) * t ^ 8) := by field_simp [ht_pos.ne', (by linarith : nr ≠ 0)]; ring
    rw [hfac]
    have ht2 : t ^ 2 ≤ 15 / 8 := by
      have := pow_le_pow_left₀ ht_pos.le ht_le_max 2; rwa [sq_sqrt (by norm_num : (0 : ℝ) ≤ 15 / 8)] at this
    have ht4 : t ^ 4 ≤ (15 / 8 : ℝ) ^ 2 := by simpa [show (t ^ 2) ^ 2 = t ^ 4 by ring] using pow_le_pow_left₀ (sq_nonneg t) ht2 2
    have ht6 : t ^ 6 ≤ (15 / 8 : ℝ) ^ 3 := by simpa [show (t ^ 2) ^ 3 = t ^ 6 by ring] using pow_le_pow_left₀ (sq_nonneg t) ht2 3
    have ht8 : t ^ 8 ≤ (15 / 8 : ℝ) ^ 4 := by simpa [show (t ^ 2) ^ 4 = t ^ 8 by ring] using pow_le_pow_left₀ (sq_nonneg t) ht2 4
    have hn4 : (4 : ℝ) ≤ nr ^ 2 := by nlinarith
    have hc1 : 0 ≤ (nr ^ 2 - 2) * (2 * nr ^ 4 - 3) / (45 * nr ^ 6) :=
      div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
    have hc2 : 0 ≤ (6 * nr ^ 4 - 10 * nr ^ 2 + 1) / (675 * nr ^ 8) :=
      div_nonneg (by nlinarith) (by positivity)
    have hc3 : 0 ≤ (4 * nr ^ 2 - 1) / (2025 * nr ^ 8) :=
      div_nonneg (by linarith) (by positivity)
    set u : ℝ := nr ^ 2 - 4
    have hu0 : 0 ≤ u := by linarith
    have hlow : (nr ^ 2 - 1) * (3 * nr ^ 2 - 7) / (15 * nr ^ 4) -
        (nr ^ 2 - 2) * (2 * nr ^ 4 - 3) / (45 * nr ^ 6) * (15 / 8) -
        (6 * nr ^ 4 - 10 * nr ^ 2 + 1) / (675 * nr ^ 8) * (15 / 8) ^ 2 -
        (4 * nr ^ 2 - 1) / (2025 * nr ^ 8) * (15 / 8) ^ 3 -
        2 / (30375 * nr ^ 8) * (15 / 8) ^ 4 =
        (11770560 + 19934208 * u + 11325440 * u ^ 2 + 2686976 * u ^ 3 + 229376 * u ^ 4) / (1966080 * nr ^ 8) := by
      dsimp only [u]; field_simp [(by linarith : nr ≠ 0)]; ring
    have hpos_br : 0 ≤ (11770560 + 19934208 * u + 11325440 * u ^ 2 + 2686976 * u ^ 3 + 229376 * u ^ 4) / (1966080 * nr ^ 8) :=
      div_nonneg (by positivity) (by positivity)
    have hbr_ge : 0 ≤ (nr ^ 2 - 1) * (3 * nr ^ 2 - 7) / (15 * nr ^ 4) -
        (nr ^ 2 - 2) * (2 * nr ^ 4 - 3) / (45 * nr ^ 6) * t ^ 2 -
        (6 * nr ^ 4 - 10 * nr ^ 2 + 1) / (675 * nr ^ 8) * t ^ 4 -
        (4 * nr ^ 2 - 1) / (2025 * nr ^ 8) * t ^ 6 -
        2 / (30375 * nr ^ 8) * t ^ 8 := by
      have m1 := mul_le_mul_of_nonneg_left ht2 hc1
      have m2 := mul_le_mul_of_nonneg_left ht4 hc2
      have m3 := mul_le_mul_of_nonneg_left ht6 hc3
      have m4 := mul_le_mul_of_nonneg_left ht8 (by positivity : 0 ≤ 2 / (30375 * nr ^ 8))
      linarith only [hlow, hpos_br, m1, m2, m3, m4]
    exact mul_nonneg (pow_nonneg ht_pos.le 4) hbr_ge
  have hmul_ub : sin t ^ 2 * (1 + 3 / nr ^ 2 * (cos y / sin y) ^ 2) ≤
      (t ^ 2 - t ^ 4 / 3 + 2 * t ^ 6 / 45) * (1 + 3 / nr ^ 2 * (1 / y - y / 3 - y ^ 3 / 45) ^ 2) :=
    mul_le_mul hs2t (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcsq (by positivity))) (by positivity) (le_trans (sq_nonneg _) hs2t)
  linarith only [hpoly, hmul_ub, hs2y]
private lemma chebyshev_rat_eq {nr x y : ℝ} (hn : nr ≠ 0) (hsiny : sin y ≠ 0)
    (hx_sin : 1 - x = 2 * sin y ^ 2) (hx_cos : 1 + x = 2 * cos y ^ 2)
    (hden_pos : 0 < nr ^ 2 * (1 - x) + 3 * (1 + x)) :
    (-nr ^ 2 * (1 - x) * (2 * x + 3) + 3 * (1 + x)) / (nr ^ 2 * (1 - x) + 3 * (1 + x)) =
      1 - (6 - 4 * sin y ^ 2) / (1 + 3 / nr ^ 2 * (cos y / sin y) ^ 2) := by
  have hden_eq : nr ^ 2 * (1 - x) + 3 * (1 + x) =
      (2 * nr ^ 2 * sin y ^ 2) * (1 + 3 / nr ^ 2 * (cos y / sin y) ^ 2) := by
    rw [hx_sin, hx_cos]; field_simp [hsiny, hn]
  have hnum_lhs : -nr ^ 2 * (1 - x) * (2 * x + 3) + 3 * (1 + x) =
      (nr ^ 2 * (1 - x) + 3 * (1 + x)) - 2 * nr ^ 2 * (1 - x) * (x + 2) := by ring
  rw [hnum_lhs, sub_div, div_self hden_pos.ne', hden_eq, hx_sin,
    show x + 2 = 3 - 2 * sin y ^ 2 by linarith only [hx_sin]]
  congr 1
  have hpos_f : 2 * nr ^ 2 * sin y ^ 2 ≠ 0 := by positivity
  calc 2 * nr ^ 2 * (2 * sin y ^ 2) * (3 - 2 * sin y ^ 2) /
        ((2 * nr ^ 2 * sin y ^ 2) * (1 + 3 / nr ^ 2 * (cos y / sin y) ^ 2))
      = (2 * nr ^ 2 * sin y ^ 2) * (6 - 4 * sin y ^ 2) /
        ((2 * nr ^ 2 * sin y ^ 2) * (1 + 3 / nr ^ 2 * (cos y / sin y) ^ 2)) := by ring
    _ = (6 - 4 * sin y ^ 2) / (1 + 3 / nr ^ 2 * (cos y / sin y) ^ 2) :=
        mul_div_mul_left _ _ hpos_f
private lemma n_mul_arcsin_antitone :
    AntitoneOn (fun u : ℝ => u * arcsin √(3 / (2 * u ^ 2))) (Set.Ici 2) :=
  antitoneOn_of_deriv_nonpos (convex_Ici 2)
    (fun u hu => by
      have hu2 : (2 : ℝ) ≤ u := hu
      exact (continuousAt_id.mul (continuous_arcsin.continuousAt.comp (continuous_sqrt.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) (by dsimp; nlinarith))))).continuousWithinAt)
    (fun u hu => by
      have hu2 : (2 : ℝ) < u := by simpa [interior_Ici] using hu
      have harg_pos : 0 < 3 / (2 * u ^ 2) := by positivity
      have harg_lt : 3 / (2 * u ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      have hs_lt : √(3 / (2 * u ^ 2)) < 1 := by nlinarith [sq_sqrt harg_pos.le, sqrt_nonneg (3 / (2 * u ^ 2))]
      have hds := (hasDerivAt_const u (3 : ℝ)).div ((hasDerivAt_pow (𝕜 := ℝ) 2 u).const_mul 2) (by nlinarith)
      have hdr := hds.sqrt harg_pos.ne'
      exact ((hasDerivAt_id u).mul ((Real.hasDerivAt_arcsin (by linarith [sqrt_nonneg (3 / (2 * u ^ 2))]) hs_lt.ne).comp u hdr)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      have hu2 : (2 : ℝ) < u := by simpa [interior_Ici] using hu
      have harg_pos : 0 < 3 / (2 * u ^ 2) := by positivity
      have harg_lt : 3 / (2 * u ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      have hs_pos : 0 < √(3 / (2 * u ^ 2)) := sqrt_pos.mpr harg_pos
      have hs_lt : √(3 / (2 * u ^ 2)) < 1 := by nlinarith [sq_sqrt harg_pos.le, hs_pos]
      have hds := (hasDerivAt_const u (3 : ℝ)).div ((hasDerivAt_pow (𝕜 := ℝ) 2 u).const_mul 2) (by nlinarith)
      have hdr : HasDerivAt (fun v : ℝ => √(3 / (2 * v ^ 2)))
          ((0 * (2 * u ^ 2) - 3 * (2 * (2 * u))) / (2 * u ^ 2) ^ 2 / (2 * √(3 / (2 * u ^ 2)))) u :=
        (hds.sqrt harg_pos.ne').congr_deriv (by dsimp only [Pi.div_apply]; push_cast; ring)
      have hd_as : HasDerivAt (fun v : ℝ => arcsin √(3 / (2 * v ^ 2)))
          ((√(1 - (√(3 / (2 * u ^ 2))) ^ 2))⁻¹ *
            ((0 * (2 * u ^ 2) - 3 * (2 * (2 * u))) / (2 * u ^ 2) ^ 2 / (2 * √(3 / (2 * u ^ 2))))) u := by
        have hcomp := (Real.hasDerivAt_arcsin (by linarith [hs_pos]) hs_lt.ne).comp u hdr
        exact hcomp.congr_deriv (by simp only [one_div])
      have hd : HasDerivAt (fun v : ℝ => v * arcsin √(3 / (2 * v ^ 2)))
          (1 * arcsin √(3 / (2 * u ^ 2)) + u * ((√(1 - (√(3 / (2 * u ^ 2))) ^ 2))⁻¹ *
            ((0 * (2 * u ^ 2) - 3 * (2 * (2 * u))) / (2 * u ^ 2) ^ 2 / (2 * √(3 / (2 * u ^ 2)))))) u :=
        (hasDerivAt_id u).mul hd_as
      rw [hd.deriv]
      set φ := arcsin √(3 / (2 * u ^ 2))
      have hφ0 : 0 < φ := arcsin_pos.mpr hs_pos
      have hφpi2 : φ < π / 2 := arcsin_lt_pi_div_two.mpr hs_lt
      have hsinφ : sin φ = √(3 / (2 * u ^ 2)) := sin_arcsin (by linarith) hs_lt.le
      have hcosφ : cos φ = √(1 - 3 / (2 * u ^ 2)) := by
        have := sin_sq_add_cos_sq φ; rw [hsinφ, sq_sqrt harg_pos.le] at this
        have hc0 : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith, hφpi2.le⟩
        have hcsq : cos φ ^ 2 = 1 - 3 / (2 * u ^ 2) := by linarith
        rw [← hcsq, sqrt_sq hc0]
      have htan_eq : tan φ = √(3 / (2 * u ^ 2)) / √(1 - 3 / (2 * u ^ 2)) := by rw [tan_eq_sin_div_cos, hsinφ, hcosφ]
      have hderiv_eq : 1 * φ + u * ((√(1 - (√(3 / (2 * u ^ 2))) ^ 2))⁻¹ *
          ((0 * (2 * u ^ 2) - 3 * (2 * (2 * u))) / (2 * u ^ 2) ^ 2 / (2 * √(3 / (2 * u ^ 2))))) = φ - tan φ := by
        rw [sq_sqrt harg_pos.le, htan_eq]
        have h1_pos : 0 < 1 - 3 / (2 * u ^ 2) := by linarith
        have hs1_ne : √(1 - 3 / (2 * u ^ 2)) ≠ 0 := (sqrt_pos.mpr h1_pos).ne'
        have hsq3 : √(3 / (2 * u ^ 2)) ^ 2 = 3 / (2 * u ^ 2) := sq_sqrt harg_pos.le
        have hu_ne : u ≠ 0 := by linarith
        have hterm : u * ((√(1 - 3 / (2 * u ^ 2)))⁻¹ *
            ((0 * (2 * u ^ 2) - 3 * (2 * (2 * u))) / (2 * u ^ 2) ^ 2 / (2 * √(3 / (2 * u ^ 2))))) =
            -(√(3 / (2 * u ^ 2)) / √(1 - 3 / (2 * u ^ 2))) := by
          have hs_ne : √(3 / (2 * u ^ 2)) ≠ 0 := hs_pos.ne'
          have hnum_s : (0 * (2 * u ^ 2) - 3 * (2 * (2 * u))) / (2 * u ^ 2) ^ 2 = -3 / u ^ 3 := by
            field_simp [hu_ne]; ring
          rw [hnum_s]
          calc u * ((√(1 - 3 / (2 * u ^ 2)))⁻¹ * (-3 / u ^ 3 / (2 * √(3 / (2 * u ^ 2)))))
              = -(3 / (2 * u ^ 2)) / (√(3 / (2 * u ^ 2)) * √(1 - 3 / (2 * u ^ 2))) := by
                field_simp [hs1_ne, hs_ne, hu_ne]
            _ = -(√(3 / (2 * u ^ 2)) ^ 2) / (√(3 / (2 * u ^ 2)) * √(1 - 3 / (2 * u ^ 2))) := by rw [hsq3]
            _ = -(√(3 / (2 * u ^ 2)) / √(1 - 3 / (2 * u ^ 2))) := by field_simp [hs1_ne, hs_ne]
        linarith
      rw [hderiv_eq]; linarith [Real.lt_tan hφ0 hφpi2])
lemma leIneqChebyshev {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    (-(n : ℝ) ^ 2 * (1 - cos θ) * (2 * cos θ + 3) + 3 * (1 + cos θ)) /
      ((n : ℝ) ^ 2 * (1 - cos θ) + 3 * (1 + cos θ)) ≤ cos (n * θ) := by
  by_cases hn1 : n = 1
  · subst hn1; simp
    have hden : 0 < (1 - cos θ) + 3 * (1 + cos θ) := by linarith [neg_one_le_cos θ, cos_le_one θ]
    rw [div_le_iff₀ hden]; nlinarith [neg_one_le_cos θ, cos_le_one θ]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  set x : ℝ := cos θ
  have hx_lo : -1 ≤ x := neg_one_le_cos θ
  have hx_hi : x ≤ 1 := cos_le_one θ
  have hden_pos : 0 < (n : ℝ) ^ 2 * (1 - x) + 3 * (1 + x) := by
    by_cases hx1 : x = 1
    · rw [hx1]; norm_num
    · have : 0 < 1 - x := by linarith [lt_of_le_of_ne hx_hi hx1]
      have : 0 ≤ 3 * (1 + x) := by linarith
      positivity
  by_cases hx_cut : x ≤ 1 - 3 / (n : ℝ) ^ 2
  · have hle : (-(n : ℝ) ^ 2 * (1 - x) * (2 * x + 3) + 3 * (1 + x)) /
        ((n : ℝ) ^ 2 * (1 - x) + 3 * (1 + x)) ≤ -1 := by
      rw [div_le_iff₀ hden_pos]
      have h1 : 3 ≤ (n : ℝ) ^ 2 * (1 - x) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).mp (by linarith : 3 / (n : ℝ) ^ 2 ≤ 1 - x); linarith
      nlinarith
    exact le_trans hle (neg_one_le_cos _)
  push Not at hx_cut
  set α : ℝ := arccos x
  have hcos_α : cos α = x := cos_arccos hx_lo hx_hi
  have hα0 : 0 ≤ α := arccos_nonneg x
  have hαpi : α ≤ π := arccos_le_pi x
  have hcos_nα : cos (n * α) = cos (n * θ) := by
    have := Real.cos_eq_cos_iff.mp hcos_α
    rcases this with ⟨k, hk | hk⟩
    · have : (n : ℝ) * α = n * θ + (n * (-k) : ℤ) * (2 * π) := by
        have hk' : α = θ - 2 * π * k := by linarith [hk]
        rw [hk']; push_cast; ring
      rw [this, cos_add_int_mul_two_pi]
    · have : (n : ℝ) * α = -(n * θ) + (n * k : ℤ) * (2 * π) := by
        have hk' : α = -θ + 2 * π * k := by linarith [hk]
        rw [hk']; push_cast; ring
      rw [this, cos_add_int_mul_two_pi, cos_neg]
  rw [← hcos_nα]
  set t : ℝ := (n : ℝ) * α / 2
  have ht0 : 0 ≤ t := by positivity
  by_cases ht_zero : t = 0
  · have hα_zero : α = 0 := by
      have : (n : ℝ) * α = 0 := by dsimp only [t] at ht_zero; linarith
      exact (mul_eq_zero.mp this).resolve_left (by linarith)
    rw [hα_zero, show x = 1 by rw [← hcos_α, hα_zero, cos_zero]]; norm_num
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
  have hsin_α2 : sin (α / 2) = √((1 - x) / 2) := by
    have h1 : 0 ≤ sin (α / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsq : sin (α / 2) ^ 2 = (1 - x) / 2 := by
      have := cos_two_mul' (α / 2); rw [show 2 * (α / 2) = α by ring, hcos_α] at this
      linarith [sin_sq_add_cos_sq (α / 2)]
    rw [← hsq, sqrt_sq h1]
  have hsin_ub : sin (α / 2) ≤ √(3 / (2 * (n : ℝ) ^ 2)) := by
    rw [hsin_α2]; apply sqrt_le_sqrt; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).mp (by linarith : 1 - x < 3 / (n : ℝ) ^ 2); linarith
  have hα2_le_asin : α / 2 ≤ arcsin √(3 / (2 * (n : ℝ) ^ 2)) := by
    rw [← arcsin_sin (x := α / 2) (by linarith [pi_pos]) (by linarith [pi_pos])]; exact arcsin_le_arcsin hsin_ub
  have ht_le_max : t ≤ √(15 / 8) := by
    have h1 : t ≤ 2 * arcsin √(3 / 8) := by
      have hm := n_mul_arcsin_antitone (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn2) hn2
      calc t = (n : ℝ) * (α / 2) := by dsimp [t]; ring
        _ ≤ (n : ℝ) * arcsin √(3 / (2 * (n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hα2_le_asin (by linarith)
        _ ≤ 2 * arcsin √(3 / (2 * (2 : ℝ) ^ 2)) := hm
        _ = _ := by norm_num
    have h2 : 2 * arcsin √(3 / 8) ≤ √(15 / 8) := by
      rw [show 2 * arcsin √(3 / 8) ≤ √(15 / 8) ↔ arcsin √(3 / 8) ≤ √(15 / 8) / 2 by constructor <;> intro h <;> linarith]
      have harg_le : √(15 / 8) / 2 ≤ π / 2 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 15 / 8), sqrt_nonneg (15 / 8), pi_gt_three]
      have harg_nn : 0 ≤ √(15 / 8) / 2 := div_nonneg (sqrt_nonneg _) (by norm_num)
      rw [← arcsin_sin (by linarith [pi_pos]) harg_le]
      apply arcsin_le_arcsin
      have hs := s_sin_ge_t3 harg_nn
      have hsq : (√(15 / 8) / 2) ^ 2 = 15 / 32 := by rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 15 / 8)]; norm_num
      have hlb : (√(15 / 8) / 2 - (√(15 / 8) / 2) ^ 3 / 6) ^ 2 ≥ 3 / 8 := by
        rw [show (√(15 / 8) / 2 - (√(15 / 8) / 2) ^ 3 / 6) ^ 2 = (√(15 / 8) / 2) ^ 2 * (1 - (√(15 / 8) / 2) ^ 2 / 6) ^ 2 by ring, hsq]; norm_num
      have hnn : 0 ≤ √(15 / 8) / 2 - (√(15 / 8) / 2) ^ 3 / 6 := by
        rw [show √(15 / 8) / 2 - (√(15 / 8) / 2) ^ 3 / 6 = (√(15 / 8) / 2) * (1 - (√(15 / 8) / 2) ^ 2 / 6) by ring, hsq]
        exact mul_nonneg harg_nn (by norm_num)
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 8), sqrt_nonneg (3 / 8), hs, hlb, hnn]
    exact le_trans h1 h2
  set y : ℝ := t / n
  have hy_pos : 0 < y := div_pos ht_pos (by linarith)
  have hy_eq : y = α / 2 := by dsimp [y, t]; field_simp [(by linarith : (n : ℝ) ≠ 0)]
  have hy_lt : y < 0.7 := by
    have : √(15 / 8) < 1.37 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 15 / 8), sqrt_nonneg (15 / 8)]
    dsimp [y]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hsiny_pos : 0 < sin y := sin_pos_of_pos_of_lt_pi hy_pos (by linarith [pi_gt_three])
  have hx_sin : 1 - x = 2 * sin y ^ 2 := by
    rw [hy_eq, hsin_α2, sq_sqrt (by linarith)]; ring
  have hx_cos : 1 + x = 2 * cos y ^ 2 := by linarith only [sin_sq_add_cos_sq y, hx_sin]
  have hna : (n : ℝ) * α = 2 * t := by change (n : ℝ) * α = 2 * ((n : ℝ) * α / 2); ring
  have hcos2t : cos (2 * t) = 1 - 2 * sin t ^ 2 := by rw [cos_two_mul']; linarith only [sin_sq_add_cos_sq t]
  rw [hna, hcos2t]
  have htrig := chebyshev_trig_bound hn2 ht_pos ht_le_max rfl
  rw [chebyshev_rat_eq (by linarith only [hn2]) hsiny_pos.ne' hx_sin hx_cos hden_pos]
  have hd2 : 0 < 1 + 3 / (n : ℝ) ^ 2 * (cos y / sin y) ^ 2 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
  have hstep : 2 * sin t ^ 2 ≤ (6 - 4 * sin y ^ 2) / (1 + 3 / (n : ℝ) ^ 2 * (cos y / sin y) ^ 2) := by
    rw [le_div_iff₀ hd2]; linarith only [htrig]
  linarith only [hstep]
end

section
open MeasureTheory Filter Topology
private lemma choose_3j1_le (j : ℕ) : (Nat.choose (3 * j + 1) j : ℝ) * (4 / 27 : ℝ) ^ j ≤ 1 := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hrec : ((k + 1) * (2 * k + 3) * (2 * k + 2) : ℕ) * Nat.choose (3 * (k + 1) + 1) (k + 1) =
        ((3 * k + 4) * (3 * k + 3) * (3 * k + 2) : ℕ) * Nat.choose (3 * k + 1) k := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 3 * (k + 1) + 1 by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k + 1 by omega)
      have hf1 : (3 * (k + 1) + 1).factorial = (3 * k + 4) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1).factorial := by
        rw [show 3 * (k + 1) + 1 = (3 * k + 3) + 1 by omega, Nat.factorial_succ,
          show 3 * k + 3 = (3 * k + 2) + 1 by omega, Nat.factorial_succ,
          show 3 * k + 2 = (3 * k + 1) + 1 by omega, Nat.factorial_succ]; ring
      have hf2 : (3 * (k + 1) + 1 - (k + 1)).factorial = (2 * k + 3) * (2 * k + 2) * (3 * k + 1 - k).factorial := by
        rw [show 3 * (k + 1) + 1 - (k + 1) = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
          show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
          show 3 * k + 1 - k = 2 * k + 1 by omega]; ring
      have hf3 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      rw [hf1, hf2, hf3] at h1
      have hpos : 0 < k.factorial * (3 * k + 1 - k).factorial := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      exact Nat.eq_of_mul_eq_mul_right hpos (by
        calc ((k + 1) * (2 * k + 3) * (2 * k + 2)) * Nat.choose (3 * (k + 1) + 1) (k + 1) * (k.factorial * (3 * k + 1 - k).factorial)
            = Nat.choose (3 * (k + 1) + 1) (k + 1) * ((k + 1) * k.factorial) * ((2 * k + 3) * (2 * k + 2) * (3 * k + 1 - k).factorial) := by ring
          _ = (3 * k + 4) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1).factorial := h1
          _ = (3 * k + 4) * (3 * k + 3) * (3 * k + 2) * (Nat.choose (3 * k + 1) k * k.factorial * (3 * k + 1 - k).factorial) := by rw [← h2]
          _ = ((3 * k + 4) * (3 * k + 3) * (3 * k + 2)) * Nat.choose (3 * k + 1) k * (k.factorial * (3 * k + 1 - k).factorial) := by ring)
    have hrecR : ((k + 1 : ℝ) * (2 * k + 3) * (2 * k + 2)) * (Nat.choose (3 * (k + 1) + 1) (k + 1) : ℝ) =
        ((3 * k + 4 : ℝ) * (3 * k + 3) * (3 * k + 2)) * (Nat.choose (3 * k + 1) k : ℝ) := by exact_mod_cast hrec
    have hrat : ((3 * k + 4 : ℝ) * (3 * k + 3) * (3 * k + 2)) * (4 / 27) ≤ (k + 1 : ℝ) * (2 * k + 3) * (2 * k + 2) := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith
    have hden_pos : 0 < ((k + 1 : ℝ) * (2 * k + 3) * (2 * k + 2)) := by positivity
    have hch_eq : (Nat.choose (3 * (k + 1) + 1) (k + 1) : ℝ) =
        (((3 * k + 4 : ℝ) * (3 * k + 3) * (3 * k + 2)) / ((k + 1 : ℝ) * (2 * k + 3) * (2 * k + 2))) *
          (Nat.choose (3 * k + 1) k : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne']
      calc (Nat.choose (3 * (k + 1) + 1) (k + 1) : ℝ) * ((k + 1 : ℝ) * (2 * k + 3) * (2 * k + 2))
          = ((k + 1 : ℝ) * (2 * k + 3) * (2 * k + 2)) * (Nat.choose (3 * (k + 1) + 1) (k + 1) : ℝ) := by ring
        _ = ((3 * k + 4 : ℝ) * (3 * k + 3) * (3 * k + 2)) * (Nat.choose (3 * k + 1) k : ℝ) := hrecR
    calc (Nat.choose (3 * (k + 1) + 1) (k + 1) : ℝ) * (4 / 27 : ℝ) ^ (k + 1)
        = ((((3 * k + 4 : ℝ) * (3 * k + 3) * (3 * k + 2)) * (4 / 27)) / ((k + 1 : ℝ) * (2 * k + 3) * (2 * k + 2))) *
            ((Nat.choose (3 * k + 1) k : ℝ) * (4 / 27 : ℝ) ^ k) := by
              rw [hch_eq, pow_succ]; ring
      _ ≤ 1 * 1 := mul_le_mul ((div_le_one hden_pos).mpr hrat) ih (by positivity) (by norm_num)
      _ = 1 := one_mul 1
private lemma choose_3j1_step (k : ℕ) :
    (Nat.choose (3 * (k + 1) + 1) (k + 1) : ℝ) / (Nat.choose (3 * k + 1) k : ℝ) =
    (3 * k + 4 : ℝ) * (3 * k + 2) * 3 / (2 * (k + 1) * (2 * k + 3)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 3 * (k + 1) + 1 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k + 1 by omega)
  have hc_pos : 0 < (Nat.choose (3 * k + 1) k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ 3 * k + 1)
  have hrec : ((k + 1) * (2 * k + 3) * (2 * k + 2) : ℕ) * Nat.choose (3 * (k + 1) + 1) (k + 1) =
      ((3 * k + 4) * (3 * k + 3) * (3 * k + 2) : ℕ) * Nat.choose (3 * k + 1) k := by
    have hf1 : (3 * (k + 1) + 1).factorial = (3 * k + 4) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1).factorial := by
      rw [show 3 * (k + 1) + 1 = (3 * k + 3) + 1 by omega, Nat.factorial_succ,
        show 3 * k + 3 = (3 * k + 2) + 1 by omega, Nat.factorial_succ,
        show 3 * k + 2 = (3 * k + 1) + 1 by omega, Nat.factorial_succ]; ring
    have hf2 : (3 * (k + 1) + 1 - (k + 1)).factorial = (2 * k + 3) * (2 * k + 2) * (3 * k + 1 - k).factorial := by
      rw [show 3 * (k + 1) + 1 - (k + 1) = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
        show 3 * k + 1 - k = 2 * k + 1 by omega]; ring
    rw [hf1, hf2, Nat.factorial_succ k] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (by
      calc ((k + 1) * (2 * k + 3) * (2 * k + 2)) * Nat.choose (3 * (k + 1) + 1) (k + 1) * (k.factorial * (3 * k + 1 - k).factorial)
          = Nat.choose (3 * (k + 1) + 1) (k + 1) * ((k + 1) * k.factorial) * ((2 * k + 3) * (2 * k + 2) * (3 * k + 1 - k).factorial) := by ring
        _ = (3 * k + 4) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1).factorial := h1
        _ = (3 * k + 4) * (3 * k + 3) * (3 * k + 2) * (Nat.choose (3 * k + 1) k * k.factorial * (3 * k + 1 - k).factorial) := by rw [← h2]
        _ = ((3 * k + 4) * (3 * k + 3) * (3 * k + 2)) * Nat.choose (3 * k + 1) k * (k.factorial * (3 * k + 1 - k).factorial) := by ring)
  have hrecR : ((k + 1 : ℝ) * (2 * k + 3) * (2 * k + 2)) * (Nat.choose (3 * (k + 1) + 1) (k + 1) : ℝ) =
      ((3 * k + 4 : ℝ) * (3 * k + 3) * (3 * k + 2)) * (Nat.choose (3 * k + 1) k : ℝ) := by exact_mod_cast hrec
  rw [div_eq_div_iff hc_pos.ne' (by positivity)]
  have : (2 * k + 2 : ℝ) = 2 * (k + 1) := by ring
  have : (3 * k + 3 : ℝ) = 3 * (k + 1) := by ring
  nlinarith
set_option maxHeartbeats 400000 in
private lemma tail_choose_sum_bounds :
    (∑ j ∈ Finset.range 13, (Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) < 1.185 ∧
    (∀ n : ℕ, 7000 < n → ∑ j ∈ Finset.Icc 0 (j0 n), (Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j < 1.185) ∧
    (∀ n : ℕ, 7000 < n → 1 + (1.04 : ℝ) * ∑ j ∈ Finset.Icc 1 (j0 n), (6 * j + 1) / (27 ^ j * (3 * j + 1)) * (Nat.choose (3 * j + 1) j : ℝ) < 1.342) := by
  have hrat : ∀ j : ℕ, (Nat.choose (3 * (j + 1) + 1) (j + 1) : ℝ) / 27 ^ (j + 1) ≤
      (1 / 4 : ℝ) * ((Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) := fun j => by
    have hc_pos : 0 < (Nat.choose (3 * j + 1) j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j ≤ 3 * j + 1)
    have hs := choose_3j1_step j
    have hq : (Nat.choose (3 * (j + 1) + 1) (j + 1) : ℝ) =
        ((3 * j + 4 : ℝ) * (3 * j + 2) * 3 / (2 * (j + 1) * (2 * j + 3))) * (Nat.choose (3 * j + 1) j : ℝ) := by
      rw [← hs]; field_simp [hc_pos.ne']
    rw [hq, pow_succ]
    have hbd : (3 * j + 4 : ℝ) * (3 * j + 2) * 3 / (2 * (j + 1) * (2 * j + 3)) / 27 ≤ 1 / 4 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j; nlinarith
    calc _ = ((3 * j + 4 : ℝ) * (3 * j + 2) * 3 / (2 * (j + 1) * (2 * j + 3)) / 27) * ((Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) := by ring
      _ ≤ (1 / 4) * ((Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) := mul_le_mul_of_nonneg_right hbd (by positivity)
  have hsumD : ∀ M : ℕ, ∑ j ∈ Finset.Icc 0 M, (Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j < 1.185 := fun M => by
    have htail : ∀ j : ℕ, (Nat.choose (3 * (j + 5) + 1) (j + 5) : ℝ) / 27 ^ (j + 5) ≤
        ((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (1 / 4 : ℝ) ^ j := fun j => by
      induction j with
      | zero => simp
      | succ k ih =>
        calc _ ≤ (1 / 4 : ℝ) * ((Nat.choose (3 * (k + 5) + 1) (k + 5) : ℝ) / 27 ^ (k + 5)) := by
              rw [show k + 1 + 5 = (k + 5) + 1 by omega]; exact hrat (k + 5)
          _ ≤ (1 / 4) * (((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (1 / 4 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = _ := by rw [pow_succ]; ring
    have hge : ∑ j ∈ Finset.Icc 0 M, (Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j ≤
        (∑ j ∈ Finset.range 5, (Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) + ((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (4 / 3) := by
      have hsub : Finset.Icc 0 M ⊆ Finset.range 5 ∪ (Finset.range (M + 1)).image (· + 5) := fun j hj => by
        by_cases h5 : j < 5
        · exact Finset.mem_union_left _ (Finset.mem_range.mpr h5)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j - 5, Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega), by omega⟩)
      calc _ ≤ ∑ j ∈ Finset.range 5 ∪ (Finset.range (M + 1)).image (· + 5), (Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (∑ j ∈ Finset.range 5, (Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) +
              ∑ j ∈ (Finset.range (M + 1)).image (· + 5), (Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j := by
            rw [Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
              rw [Finset.mem_range] at hj1; rcases Finset.mem_image.mp hj2 with ⟨k, _, rfl⟩; omega)]
        _ = (∑ j ∈ Finset.range 5, (Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) +
              ∑ k ∈ Finset.range (M + 1), (Nat.choose (3 * (k + 5) + 1) (k + 5) : ℝ) / 27 ^ (k + 5) := by
            rw [Finset.sum_image fun _ _ _ _ h => by omega]
        _ ≤ (∑ j ∈ Finset.range 5, (Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) +
              ∑ k ∈ Finset.range (M + 1), ((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (1 / 4 : ℝ) ^ k :=
            add_le_add le_rfl (Finset.sum_le_sum fun k _ => htail k)
        _ ≤ (∑ j ∈ Finset.range 5, (Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) +
              ((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (4 / 3) := by
            apply add_le_add le_rfl; rw [← Finset.mul_sum]; apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
            have : 0 ≤ (1 / 4 : ℝ) ^ (M + 1) := by positivity
            rw [show ((1 / 4 : ℝ) ^ (M + 1) - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ (M + 1)) by ring]
            linarith
    have hnum : (∑ j ∈ Finset.range 5, (Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) + ((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (4 / 3) < 1.185 := by
      norm_num [Finset.sum_range_succ, Nat.choose]
    linarith
  have hsumE : ∀ M : ℕ, 1 + (1.04 : ℝ) * ∑ j ∈ Finset.Icc 1 M, (6 * j + 1) / (27 ^ j * (3 * j + 1)) * (Nat.choose (3 * j + 1) j : ℝ) < 1.342 := fun M => by
    have htail : ∀ j : ℕ, (6 * (j + 5) + 1 : ℝ) / (27 ^ (j + 5) * (3 * (j + 5) + 1)) * (Nat.choose (3 * (j + 5) + 1) (j + 5) : ℝ) ≤
        (2 * (Nat.choose 16 5 : ℝ) / 27 ^ 5) * (1 / 4 : ℝ) ^ j := fun j => by
      have hc : (Nat.choose (3 * (j + 5) + 1) (j + 5) : ℝ) / 27 ^ (j + 5) ≤ ((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (1 / 4 : ℝ) ^ j := by
        induction j with
        | zero => simp
        | succ k ih =>
          calc _ ≤ (1 / 4 : ℝ) * ((Nat.choose (3 * (k + 5) + 1) (k + 5) : ℝ) / 27 ^ (k + 5)) := by
                rw [show k + 1 + 5 = (k + 5) + 1 by omega]; exact hrat (k + 5)
            _ ≤ (1 / 4) * (((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (1 / 4 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
            _ = _ := by rw [pow_succ]; ring
      have hf : (6 * ((j + 5 : ℕ) : ℝ) + 1) / (3 * ((j + 5 : ℕ) : ℝ) + 1) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      calc (6 * (j + 5 : ℝ) + 1) / (27 ^ (j + 5) * (3 * (j + 5 : ℝ) + 1)) * (Nat.choose (3 * (j + 5) + 1) (j + 5) : ℝ)
          = ((6 * ((j + 5 : ℕ) : ℝ) + 1) / (3 * ((j + 5 : ℕ) : ℝ) + 1)) * ((Nat.choose (3 * (j + 5) + 1) (j + 5) : ℝ) / 27 ^ (j + 5)) := by
              rw [Nat.cast_add, Nat.cast_ofNat]
              have hd1 : (27 : ℝ) ^ (j + 5) ≠ 0 := by positivity
              have hd2 : (3 * ((j : ℝ) + 5) + 1) ≠ 0 := by positivity
              field_simp [hd1, hd2]
        _ ≤ 2 * (((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (1 / 4 : ℝ) ^ j) := mul_le_mul hf hc (by positivity) (by norm_num)
        _ = (2 * (Nat.choose 16 5 : ℝ) / 27 ^ 5) * (1 / 4 : ℝ) ^ j := by ring
    have hge : ∑ j ∈ Finset.Icc (1 : ℕ) M, (6 * (j : ℝ) + 1) / (27 ^ j * (3 * (j : ℝ) + 1)) * (Nat.choose (3 * j + 1) j : ℝ) ≤
        (∑ j ∈ Finset.Icc (1 : ℕ) 4, (6 * (j : ℝ) + 1) / (27 ^ j * (3 * (j : ℝ) + 1)) * (Nat.choose (3 * j + 1) j : ℝ)) +
        (2 * (Nat.choose 16 5 : ℝ) / 27 ^ 5) * (4 / 3) := by
      have hsub : Finset.Icc (1 : ℕ) M ⊆ Finset.Icc (1 : ℕ) 4 ∪ (Finset.range (M + 1)).image (· + 5) := fun j hj => by
        by_cases h5 : j < 5
        · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by omega⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j - 5, Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega), by omega⟩)
      calc _ ≤ (∑ j ∈ Finset.Icc (1 : ℕ) 4, (6 * (j : ℝ) + 1) / (27 ^ j * (3 * (j : ℝ) + 1)) * (Nat.choose (3 * j + 1) j : ℝ)) +
              ∑ k ∈ Finset.range (M + 1), (2 * (Nat.choose 16 5 : ℝ) / 27 ^ 5) * (1 / 4 : ℝ) ^ k := by
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) ?_
            rw [Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
              rw [Finset.mem_Icc] at hj1; rcases Finset.mem_image.mp hj2 with ⟨k, _, rfl⟩; omega)]
            rw [Finset.sum_image fun _ _ _ _ h => by omega]
            exact add_le_add le_rfl (Finset.sum_le_sum fun k _ => by have := htail k; push_cast at this ⊢; exact this)
        _ ≤ _ := by
            apply add_le_add le_rfl; rw [← Finset.mul_sum]; apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
            have : 0 ≤ (1 / 4 : ℝ) ^ (M + 1) := by positivity
            rw [show ((1 / 4 : ℝ) ^ (M + 1) - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ (M + 1)) by ring]
            linarith
    have hIcc4 : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
    have hnum : 1 + (1.04 : ℝ) * ((∑ j ∈ Finset.Icc (1 : ℕ) 4, (6 * (j : ℝ) + 1) / (27 ^ j * (3 * (j : ℝ) + 1)) * (Nat.choose (3 * j + 1) j : ℝ)) +
        (2 * (Nat.choose 16 5 : ℝ) / 27 ^ 5) * (4 / 3)) < 1.342 := by
      rw [hIcc4, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num [Nat.choose]
    linarith
  refine ⟨?_, fun n _ => hsumD (j0 n), fun n _ => hsumE (j0 n)⟩
  have h := hsumD 12
  simpa [show Finset.range 13 = Finset.Icc 0 12 by decide] using h
private lemma tildeD_ub1 {n j : ℕ} (hj : 6 * j + 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    tildeD n j r / tildeD n 0 r ≤ (Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j := by
  induction j with
  | zero => simp [div_self (tildeD_evalR_pos n 0 (by omega) hr0 hr1).ne']
  | succ k ih =>
    have h1 := tildeD_ratio1 n (k + 1) (by omega) hj hr0 hr1
    rw [Nat.add_sub_cancel] at h1
    push_cast at h1
    have hih := ih (by omega)
    have hp0 := tildeD_evalR_pos n 0 (by omega) hr0 hr1
    have hpk := tildeD_evalR_pos n k (by omega) hr0 hr1
    have hstep := choose_3j1_step k
    have hc_pos : 0 < (Nat.choose (3 * k + 1) k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ 3 * k + 1)
    have hrat_eq : ((3 * (k + 1) - 1 : ℝ) * (3 * (k + 1) + 1)) / (18 * (k + 1) * (2 * (k + 1) + 1)) =
        ((Nat.choose (3 * (k + 1) + 1) (k + 1) : ℝ) / 27 ^ (k + 1)) / ((Nat.choose (3 * k + 1) k : ℝ) / 27 ^ k) := by
      rw [div_div_div_eq, pow_succ, show (3 * (k + 1) - 1 : ℝ) = 3 * k + 2 by ring,
        show (3 * (k + 1) + 1 : ℝ) = 3 * k + 4 by ring, show (2 * (k + 1) + 1 : ℝ) = 2 * k + 3 by ring]
      have : (Nat.choose (3 * (k + 1) + 1) (k + 1) : ℝ) =
          ((3 * k + 4 : ℝ) * (3 * k + 2) * 3 / (2 * (k + 1) * (2 * k + 3))) * (Nat.choose (3 * k + 1) k : ℝ) := by
        rw [← hstep]; field_simp [hc_pos.ne']
      rw [this]; field_simp [hc_pos.ne']; ring
    have h1' : tildeD n (k + 1) r / tildeD n k r ≤
        ((Nat.choose (3 * (k + 1) + 1) (k + 1) : ℝ) / 27 ^ (k + 1)) / ((Nat.choose (3 * k + 1) k : ℝ) / 27 ^ k) := by
      rw [← hrat_eq]; exact h1
    calc tildeD n (k + 1) r / tildeD n 0 r
        = (tildeD n (k + 1) r / tildeD n k r) * (tildeD n k r / tildeD n 0 r) := by field_simp [hpk.ne', hp0.ne']
      _ ≤ (((Nat.choose (3 * (k + 1) + 1) (k + 1) : ℝ) / 27 ^ (k + 1)) / ((Nat.choose (3 * k + 1) k : ℝ) / 27 ^ k)) *
            ((Nat.choose (3 * k + 1) k : ℝ) / 27 ^ k) :=
          mul_le_mul h1' hih (div_nonneg (tildeD_evalR_pos n k (by omega) hr0 hr1).le hp0.le) (by positivity)
      _ = _ := by field_simp [hc_pos.ne']
private lemma tildeE_ub1 {n j : ℕ} (hj : 6 * j + 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    tildeE n j r / tildeE n 0 r ≤
    (if j = 0 then (1 : ℝ) else r ^ (-3 : ℝ)) *
      ((6 * j + 1 : ℝ) / (3 * j + 1)) * ((Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) := by
  induction j with
  | zero => simp [div_self (tildeE_evalR_pos n 0 (by omega) hr0 hr1).ne']
  | succ k ih =>
    have h1 := tildeE_ratio1 n (k + 1) (by omega) hj hr0 hr1
    rw [Nat.add_sub_cancel] at h1
    have hih := ih (by omega)
    have hp0 := tildeE_evalR_pos n 0 (by omega) hr0 hr1
    have hpk := tildeE_evalR_pos n k (by omega) hr0 hr1
    have hstep := choose_3j1_step k
    have hc_pos : 0 < (Nat.choose (3 * k + 1) k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ 3 * k + 1)
    have hrat_eq : ((3 * ((k + 1 : ℕ) : ℝ) - 1) * (3 * ((k + 1 : ℕ) : ℝ) - 2) * (6 * ((k + 1 : ℕ) : ℝ) + 1)) /
          (18 * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * (6 * ((k + 1 : ℕ) : ℝ) - 5)) =
        (((6 * ((k + 1 : ℕ) : ℝ) + 1) / (3 * ((k + 1 : ℕ) : ℝ) + 1)) / ((6 * (k : ℝ) + 1) / (3 * (k : ℝ) + 1))) *
          (((Nat.choose (3 * (k + 1) + 1) (k + 1) : ℝ) / 27 ^ (k + 1)) / ((Nat.choose (3 * k + 1) k : ℝ) / 27 ^ k)) := by
      have : (Nat.choose (3 * (k + 1) + 1) (k + 1) : ℝ) =
          ((3 * (k : ℝ) + 4) * (3 * k + 2) * 3 / (2 * (k + 1) * (2 * k + 3))) * (Nat.choose (3 * k + 1) k : ℝ) := by
        rw [← hstep]; field_simp [hc_pos.ne']
      rw [this, pow_succ]; push_cast
      rw [show 3 * ((k : ℝ) + 1) - 1 = 3 * k + 2 by ring,
        show 3 * ((k : ℝ) + 1) - 2 = 3 * k + 1 by ring,
        show 6 * ((k : ℝ) + 1) + 1 = 6 * k + 7 by ring,
        show 3 * ((k : ℝ) + 1) + 1 = 3 * k + 4 by ring,
        show 2 * ((k : ℝ) + 1) + 1 = 2 * k + 3 by ring,
        show 6 * ((k : ℝ) + 1) - 5 = 6 * k + 1 by ring]
      field_simp [hc_pos.ne']; ring
    have hfac : (if k + 1 = 1 then r ^ (-3 : ℝ) else 1) * (if k = 0 then (1 : ℝ) else r ^ (-3 : ℝ)) = r ^ (-3 : ℝ) := by
      by_cases hk : k = 0
      · subst hk; simp
      · simp [hk]
    rw [if_neg (Nat.succ_ne_zero k)]
    calc tildeE n (k + 1) r / tildeE n 0 r
        = (tildeE n (k + 1) r / tildeE n k r) * (tildeE n k r / tildeE n 0 r) := by field_simp [hpk.ne', hp0.ne']
      _ ≤ ((if k + 1 = 1 then r ^ (-3 : ℝ) else 1) *
              (((3 * ((k + 1 : ℕ) : ℝ) - 1) * (3 * ((k + 1 : ℕ) : ℝ) - 2) * (6 * ((k + 1 : ℕ) : ℝ) + 1)) /
                (18 * ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * (6 * ((k + 1 : ℕ) : ℝ) - 5)))) *
            ((if k = 0 then (1 : ℝ) else r ^ (-3 : ℝ)) *
              ((6 * (k : ℝ) + 1) / (3 * (k : ℝ) + 1)) * ((Nat.choose (3 * k + 1) k : ℝ) / 27 ^ k)) :=
          mul_le_mul h1 hih (div_nonneg hpk.le hp0.le) (by
            have h1' : 0 ≤ (if k + 1 = 1 then r ^ (-3 : ℝ) else 1) := by split_ifs <;> positivity
            have h2' : 0 ≤ 3 * ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
            have h3' : 0 ≤ 3 * ((k + 1 : ℕ) : ℝ) - 2 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
            have h4' : 0 ≤ 6 * ((k + 1 : ℕ) : ℝ) - 5 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
            exact mul_nonneg h1' (div_nonneg (by positivity) (by positivity)))
      _ = ((if k + 1 = 1 then r ^ (-3 : ℝ) else 1) * (if k = 0 then (1 : ℝ) else r ^ (-3 : ℝ))) *
            ((6 * ((k + 1 : ℕ) : ℝ) + 1) / (3 * ((k + 1 : ℕ) : ℝ) + 1)) *
            ((Nat.choose (3 * (k + 1) + 1) (k + 1) : ℝ) / 27 ^ (k + 1)) := by
          rw [hrat_eq]; field_simp [hc_pos.ne']
      _ = _ := by rw [hfac]
private lemma leIneqTailAux {r θ : ℝ} (hr : 0 < r) :
    ‖1 + (r : ℂ) * Complex.exp (θ * Complex.I) + (r : ℂ) ^ 2 * Complex.exp (2 * θ * Complex.I)‖ / (1 + r + r ^ 2) ≤
    exp (-2 * r / (1 + r ^ 2) * sin (θ / 2) ^ 2) := by
  set s : ℝ := sin (θ / 2) ^ 2
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 := sin_sq_le_one _
  have hcos : cos θ = 1 - 2 * s := by
    have h := cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
    have hsc := sin_sq_add_cos_sq (θ / 2); dsimp [s]; linarith
  have hns : ‖1 + (r : ℂ) * Complex.exp (θ * Complex.I) + (r : ℂ) ^ 2 * Complex.exp (2 * θ * Complex.I)‖ ^ 2 =
      1 + (2 - 4 * s) * r + (3 - 16 * s + 16 * s ^ 2) * r ^ 2 + (2 - 4 * s) * r ^ 3 + r ^ 4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (1 + (r : ℂ) * Complex.exp (θ * Complex.I) + (r : ℂ) ^ 2 * Complex.exp (2 * θ * Complex.I)).re =
        1 + r * cos θ + r ^ 2 * cos (2 * θ) := by
      rw [show (r : ℂ) ^ 2 = ((r ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        show (2 : ℂ) * θ * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.add_re, Complex.add_re, Complex.one_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
    have him : (1 + (r : ℂ) * Complex.exp (θ * Complex.I) + (r : ℂ) ^ 2 * Complex.exp (2 * θ * Complex.I)).im =
        r * sin θ + r ^ 2 * sin (2 * θ) := by
      rw [show (r : ℂ) ^ 2 = ((r ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        show (2 : ℂ) * θ * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.add_im, Complex.add_im, Complex.one_im, zero_add,
        Complex.im_ofReal_mul, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
    rw [hre, him, cos_two_mul, sin_two_mul]
    have hsc : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
    calc (1 + r * cos θ + r ^ 2 * (2 * cos θ ^ 2 - 1)) * (1 + r * cos θ + r ^ 2 * (2 * cos θ ^ 2 - 1)) +
          (r * sin θ + r ^ 2 * (2 * sin θ * cos θ)) * (r * sin θ + r ^ 2 * (2 * sin θ * cos θ))
        = (1 + r * cos θ + r ^ 2 * (2 * cos θ ^ 2 - 1)) ^ 2 + r ^ 2 * (1 + 2 * r * cos θ) ^ 2 * sin θ ^ 2 := by ring
      _ = (1 + r * cos θ + r ^ 2 * (2 * cos θ ^ 2 - 1)) ^ 2 + r ^ 2 * (1 + 2 * r * cos θ) ^ 2 * (1 - cos θ ^ 2) := by rw [hsc]
      _ = 1 + (2 - 4 * s) * r + (3 - 16 * s + 16 * s ^ 2) * r ^ 2 + (2 - 4 * s) * r ^ 3 + r ^ 4 := by rw [hcos]; ring
  have h1 : ‖1 + (r : ℂ) * Complex.exp (θ * Complex.I) + (r : ℂ) ^ 2 * Complex.exp (2 * θ * Complex.I)‖ / (1 + r + r ^ 2) ≤
      (1 - r * s + r ^ 2) / (1 + r * s + r ^ 2) := by
    have hnum_nn : 0 ≤ 1 - r * s + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2), hs1]
    apply le_of_sq_le_sq _ (div_nonneg hnum_nn (by positivity))
    rw [div_pow, div_pow, hns, div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : (1 + r + r ^ 2) ^ 2 * (1 - r * s + r ^ 2) ^ 2 -
        (1 + r * s + r ^ 2) ^ 2 * (1 + (2 - 4 * s) * r + (3 - 16 * s + 16 * s ^ 2) * r ^ 2 + (2 - 4 * s) * r ^ 3 + r ^ 4) =
        4 * r ^ 2 * s * (1 - s) * ((1 + r ^ 2) * (2 - r + 2 * r ^ 2 + 7 * r * s) + 4 * r ^ 2 * s ^ 2) := by ring
    have hnn : 0 ≤ 2 - r + 2 * r ^ 2 + 7 * r * s := by nlinarith [sq_nonneg (r - 1 / 4)]
    have hpos : 0 ≤ 4 * r ^ 2 * s * (1 - s) * ((1 + r ^ 2) * (2 - r + 2 * r ^ 2 + 7 * r * s) + 4 * r ^ 2 * s ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hs0) (by linarith)) (by positivity)
    linarith
  have h2 : (1 - r * s + r ^ 2) / (1 + r * s + r ^ 2) ≤ exp (-2 * r / (1 + r ^ 2) * s) := by
    set x : ℝ := 2 * r * s / (1 + r ^ 2)
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (1 - r)]
    have hrew : (1 - r * s + r ^ 2) / (1 + r * s + r ^ 2) = (1 - x / 2) / (1 + x / 2) := by
      dsimp [x]; field_simp [(by positivity : 1 + r ^ 2 ≠ 0)]; ring
    rw [hrew, show -2 * r / (1 + r ^ 2) * s = -x by dsimp [x]; ring]
    have haux : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t / 2) * exp t ≤ 1 + t / 2 := fun t ht0 ht1 => by
      have hd : ∀ u : ℝ, HasDerivAt (fun v => (1 + v / 2) * exp (-v) - (1 - v / 2)) ((1 / 2 - (1 + u / 2)) * exp (-u) + 1 / 2) u := fun u => by
        have h1 := (((hasDerivAt_id u).div_const 2).const_add 1).mul (hasDerivAt_neg u).exp
        have h2 := ((hasDerivAt_id u).div_const 2).const_sub 1
        exact (h1.sub h2).congr_deriv (by simp only [id_eq]; ring)
      have hge0 : 0 ≤ (1 + t / 2) * exp (-t) - (1 - t / 2) := by
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun u _ => (hd u).continuousAt.continuousWithinAt)
          (fun u _ => (hd u).differentiableAt.differentiableWithinAt) (fun u hu => by
            rw [interior_Icc] at hu; rw [(hd u).deriv]
            have h1 : (1 / 2 - (1 + u / 2)) * exp (-u) + 1 / 2 = (exp u - 1 - u) / (2 * exp u) := by
              have he : exp u ≠ 0 := (exp_pos u).ne'
              rw [show 1 / 2 - (1 + u / 2) = -(1 + u) / 2 by ring, exp_neg]; field_simp [he]; ring
            rw [h1]; exact div_nonneg (by linarith [add_one_le_exp u]) (by positivity))
        have h0 := hmono (Set.left_mem_Icc.mpr (by norm_num)) ⟨ht0, ht1⟩ ht0
        simpa using h0
      have := mul_le_mul_of_nonneg_right (by linarith : 1 - t / 2 ≤ (1 + t / 2) * exp (-t)) (exp_pos t).le
      rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this; exact this
    rw [exp_neg, show (1 - x / 2) / (1 + x / 2) = ((1 + x / 2) / (1 - x / 2))⁻¹ by rw [inv_div]]
    exact inv_anti₀ (exp_pos x) (by rw [le_div_iff₀ (by linarith)]; linarith [haux x hx0 hx1])
  linarith
private lemma tanh_div_antitone : ∀ {u v : ℝ}, 0 < u → u ≤ v → tanh v / v ≤ tanh u / u := fun {u v} hu huv => by
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun s => tanh s / s) ((t - sinh t * cosh t) / (t ^ 2 * cosh t ^ 2)) t := fun t ht => by
    have hsinh := Real.hasDerivAt_sinh t
    have hcosh := Real.hasDerivAt_cosh t
    have htanh : HasDerivAt tanh (1 / cosh t ^ 2) t := by
      rw [show tanh = fun s => sinh s / cosh s by ext s; exact tanh_eq_sinh_div_cosh s]
      refine (hsinh.div hcosh (cosh_pos t).ne').congr_deriv ?_
      have := cosh_sq_sub_sinh_sq t; field_simp [(cosh_pos t).ne']; linarith
    refine (htanh.div (hasDerivAt_id t) ht.ne').congr_deriv ?_
    simp only [id_eq]; rw [tanh_eq_sinh_div_cosh]; field_simp [ht.ne', (cosh_pos t).ne']
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (by simpa [interior_Ioi] using ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht' : 0 < t := by simpa [interior_Ioi] using ht
      rw [(hd t ht').deriv]; apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have h1 : 2 * t ≤ sinh (2 * t) := by
        have hhd : ∀ s : ℝ, HasDerivAt (fun w => sinh w - w) (cosh s - 1) s := fun s =>
          (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)
        have hge : 0 ≤ sinh (2 * t) - 2 * t := by
          have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s _ => (hhd s).continuousAt.continuousWithinAt)
            (fun s _ => (hhd s).differentiableAt.differentiableWithinAt)
            (fun s _ => by rw [(hhd s).deriv]; linarith [one_le_cosh s])
          simpa using hm (Set.mem_Ici.mpr le_rfl) (by linarith : (0 : ℝ) ≤ 2 * t) (by linarith)
        linarith
      rw [sinh_two_mul] at h1; linarith)
  exact hanti hu (lt_of_lt_of_le hu huv) huv
set_option maxHeartbeats 400000 in
private lemma leIneqSineSum {a b : ℕ} (hb : 2 ≤ b) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) (hθ : |θ| < π) :
    let κ := (1 - r ^ b) * (1 - r ^ ((b : ℝ) / 3)) / ((1 + r ^ b) * (1 + r ^ ((b : ℝ) / 3)))
    ∑ m ∈ Finset.Icc a (a + b - 1), r ^ (m - a) * sin ((m : ℝ) * θ / 2) ^ 2 ≥
    (1 / 2 : ℝ) * ((1 - r ^ b) / (1 - r)) *
      (1 - √((1 + κ * ((1 + r ^ b) ^ 2 / (1 - r ^ b) ^ 2) * tan (θ / 2) ^ 2) /
        (1 + κ * ((1 + r) ^ 2 / (1 - r) ^ 2) * tan (θ / 2) ^ 2))) := by
  intro κ
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1rb : 0 < 1 - r ^ b := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))
  have h1rb3 : 0 < 1 - r ^ ((b : ℝ) / 3) := sub_pos.mpr (rpow_lt_one hr0.le hr1 (by positivity))
  have hκ0 : 0 < κ := by dsimp [κ]; positivity
  have hκ1 : κ < 1 := by dsimp [κ]; rw [div_lt_one (by positivity)]; nlinarith [pow_pos hr0 b, rpow_pos_of_pos hr0 ((b : ℝ) / 3)]
  have hden_t : 0 < 1 - 2 * r * cos θ + r ^ 2 := by
    have : 1 - 2 * r * cos θ + r ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - cos θ) := by ring
    nlinarith [cos_le_one θ]
  have hcos_h : 0 < 1 + cos θ := by
    have h1 := cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h1
    have hcp : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hθ).1], by linarith [(abs_lt.mp hθ).2]⟩
    nlinarith
  have htan_eq : tan (θ / 2) ^ 2 = (1 - cos θ) / (1 + cos θ) := by
    rw [tan_eq_sin_div_cos, div_pow, show sin (θ / 2) ^ 2 = (1 - cos θ) / 2 by
        have := cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this; linarith [sin_sq_add_cos_sq (θ / 2)],
      show cos (θ / 2) ^ 2 = (1 + cos θ) / 2 by
        have := cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this; linarith]
    field_simp
  have hsum_eq : ∑ m ∈ Finset.Icc a (a + b - 1), r ^ (m - a) * sin ((m : ℝ) * θ / 2) ^ 2 =
      (1 / 2 : ℝ) * ((1 - r ^ b) / (1 - r) -
        ((Complex.exp ((a : ℝ) * θ * Complex.I) * (1 - (r : ℂ) ^ b * Complex.exp ((b : ℝ) * θ * Complex.I))) / (1 - (r : ℂ) * Complex.exp (θ * Complex.I))).re) := by
    have hgeom : ∑ k ∈ Finset.range b, ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ k =
        (1 - (r : ℂ) ^ b * Complex.exp ((b : ℝ) * θ * Complex.I)) / (1 - (r : ℂ) * Complex.exp (θ * Complex.I)) := by
      have hne : 1 - (r : ℂ) * Complex.exp (θ * Complex.I) ≠ 0 := by
        intro h0; have := congrArg (‖·‖) (sub_eq_zero.mp h0); simp [abs_of_pos hr0] at this; linarith
      rw [geom_sum_eq (fun h => hne (by rw [h, sub_self]))]
      have hpow_eq : ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ b = (r : ℂ) ^ b * Complex.exp ((b : ℝ) * θ * Complex.I) := by
        rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
      rw [hpow_eq, ← neg_div_neg_eq, neg_sub, neg_sub]
    have hre : ∀ k : ℕ, (Complex.exp ((a : ℝ) * θ * Complex.I) * ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ k).re =
        r ^ k * cos (((a + k : ℕ) : ℝ) * θ) := fun k => by
      rw [mul_pow, ← Complex.exp_nat_mul, show Complex.exp ((a : ℝ) * θ * Complex.I) * ((r : ℂ) ^ k * Complex.exp (↑k * (θ * Complex.I))) =
        ((r ^ k : ℝ) : ℂ) * Complex.exp ((((a + k : ℕ) : ℝ) * θ : ℝ) * Complex.I) by
        push_cast; rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring,
        Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hre_sum : ((Complex.exp ((a : ℝ) * θ * Complex.I) * (1 - (r : ℂ) ^ b * Complex.exp ((b : ℝ) * θ * Complex.I))) / (1 - (r : ℂ) * Complex.exp (θ * Complex.I))).re =
        ∑ k ∈ Finset.range b, r ^ k * cos (((a + k : ℕ) : ℝ) * θ) := by
      rw [mul_div_assoc, ← hgeom, Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ => hre k
    rw [hre_sum]
    have hgR : (1 - r ^ b) / (1 - r) = ∑ k ∈ Finset.range b, r ^ k := by
      rw [geom_sum_eq hr1.ne]; field_simp [h1r.ne', sub_ne_zero.mpr hr1.ne]; ring
    rw [hgR, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_nbij (· - a) (fun m hm => by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
      (fun x hx y hy h => by rw [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp only at h; omega)
      (fun k hk => ⟨k + a, by rw [Finset.mem_coe, Finset.mem_range] at hk; rw [Finset.mem_coe, Finset.mem_Icc]; omega, Nat.add_sub_cancel k a⟩)
      (fun m hm => by
        simp at hm
        rw [show a + (m - a) = m by omega]
        have hc := cos_two_mul ((m : ℝ) * θ / 2)
        rw [show 2 * ((m : ℝ) * θ / 2) = (m : ℝ) * θ by ring] at hc
        have hs : 1 - cos ((m : ℝ) * θ) = 2 * sin ((m : ℝ) * θ / 2) ^ 2 := by
          linarith [sin_sq_add_cos_sq ((m : ℝ) * θ / 2)]
        rw [show r ^ (m - a) - r ^ (m - a) * cos ((m : ℝ) * θ) = r ^ (m - a) * (1 - cos ((m : ℝ) * θ)) by ring, hs]; ring)
  have h26a : ∑ m ∈ Finset.Icc a (a + b - 1), r ^ (m - a) * sin ((m : ℝ) * θ / 2) ^ 2 ≥
      (1 / 2 : ℝ) * ((1 - r ^ b) / (1 - r) - √((1 - 2 * r ^ b * cos ((b : ℝ) * θ) + r ^ (2 * b)) / (1 - 2 * r * cos θ + r ^ 2))) := by
    rw [hsum_eq]; apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hre_le := Complex.re_le_norm ((Complex.exp ((a : ℝ) * θ * Complex.I) * (1 - (r : ℂ) ^ b * Complex.exp ((b : ℝ) * θ * Complex.I))) / (1 - (r : ℂ) * Complex.exp (θ * Complex.I)))
    have hn_eq : ‖(Complex.exp ((a : ℝ) * θ * Complex.I) * (1 - (r : ℂ) ^ b * Complex.exp ((b : ℝ) * θ * Complex.I))) / (1 - (r : ℂ) * Complex.exp (θ * Complex.I))‖ =
        √((1 - 2 * r ^ b * cos ((b : ℝ) * θ) + r ^ (2 * b)) / (1 - 2 * r * cos θ + r ^ 2)) := by
      have h1 : ∀ (ρ : ℝ) (φ : ℝ), ‖1 - (ρ : ℂ) * Complex.exp (φ * Complex.I)‖ ^ 2 = 1 - 2 * ρ * cos φ + ρ ^ 2 := fun ρ φ => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        nlinarith [sin_sq_add_cos_sq φ]
      rw [norm_div, norm_mul,
        show ((a : ℝ) : ℂ) * θ * Complex.I = (((a : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      have hsq : (‖1 - (r : ℂ) ^ b * Complex.exp ((b : ℝ) * θ * Complex.I)‖ / ‖1 - (r : ℂ) * Complex.exp (θ * Complex.I)‖) ^ 2 =
          (1 - 2 * r ^ b * cos ((b : ℝ) * θ) + r ^ (2 * b)) / (1 - 2 * r * cos θ + r ^ 2) := by
        rw [div_pow, show (r : ℂ) ^ b = ((r ^ b : ℝ) : ℂ) by push_cast; rfl,
          show ((b : ℝ) : ℂ) * θ * Complex.I = (((b : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          h1 (r ^ b) ((b : ℝ) * θ), h1 r θ, show (r ^ b) ^ 2 = r ^ (2 * b) by rw [← pow_mul, mul_comm]]
      rw [← hsq, sqrt_sq (by positivity)]
    linarith
  have h26f : κ ≤ (b : ℝ) ^ 2 / 3 * ((1 - r) ^ 2 / (1 + r) ^ 2) := by
    by_cases hb2 : b = 2
    · subst hb2; dsimp [κ]
      have hc : r ^ ((2 : ℝ) / 3) = (r ^ (1 / 3 : ℝ)) ^ 2 := by rw [← rpow_natCast, ← rpow_mul hr0.le]; norm_num
      set t : ℝ := r ^ (1 / 3 : ℝ)
      have ht0 : 0 < t := rpow_pos_of_pos hr0 _
      have ht1 : t < 1 := rpow_lt_one hr0.le hr1 (by norm_num)
      have hr_t : r = t ^ 3 := by dsimp [t]; rw [← rpow_natCast, ← rpow_mul hr0.le]; norm_num
      rw [hc, hr_t, show (t ^ 3) ^ 2 = t ^ 6 by ring]
      rw [div_le_iff₀ (by positivity)]
      have hfac : ((2 : ℕ) : ℝ) ^ 2 / 3 * ((1 - t ^ 3) ^ 2 / (1 + t ^ 3) ^ 2) * ((1 + t ^ 6) * (1 + t ^ 2)) - (1 - t ^ 6) * (1 - t ^ 2) =
          (1 - t) ^ 4 * (1 + 4 * t + 17 * t ^ 2 + 34 * t ^ 3 + 49 * t ^ 4 + 54 * t ^ 5 + 49 * t ^ 6 + 34 * t ^ 7 + 17 * t ^ 8 + 4 * t ^ 9 + t ^ 10) /
            (3 * (1 + t ^ 3) ^ 2) := by
        have hd : 1 + t ^ 3 ≠ 0 := by positivity
        norm_num; field_simp [hd]; ring
      have hnn : 0 ≤ (1 - t) ^ 4 * (1 + 4 * t + 17 * t ^ 2 + 34 * t ^ 3 + 49 * t ^ 4 + 54 * t ^ 5 + 49 * t ^ 6 + 34 * t ^ 7 + 17 * t ^ 8 + 4 * t ^ 9 + t ^ 10) /
            (3 * (1 + t ^ 3) ^ 2) := by positivity
      linarith
    · have hb3 : 3 ≤ b := by omega
      set x : ℝ := -log r / 2
      have hx0 : 0 < x := by dsimp [x]; linarith [log_neg hr0 hr1]
      have ht_eq : ∀ u : ℝ, (1 - r ^ u) / (1 + r ^ u) = tanh (u * x) := fun u => by
        have hru : r ^ u = exp (-2 * u * x) := by dsimp [x]; rw [rpow_def_of_pos hr0]; congr 1; ring
        rw [hru, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
        rw [show -2 * u * x = -(u * x) - u * x by ring, exp_sub, exp_neg]
        have he : exp (u * x) ≠ 0 := (exp_pos _).ne'
        field_simp [he]
      have h1 : tanh ((b : ℝ) * x) / ((b : ℝ) * x) ≤ tanh x / x :=
        tanh_div_antitone hx0 (by
          have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
          nlinarith)
      have h2 : tanh ((b : ℝ) / 3 * x) / ((b : ℝ) / 3 * x) ≤ tanh x / x :=
        tanh_div_antitone hx0 (by
          have hb3' : (3 : ℝ) ≤ b := by exact_mod_cast hb3
          nlinarith)
      have hκ_t : κ = tanh ((b : ℝ) * x) * tanh ((b : ℝ) / 3 * x) := by
        dsimp [κ]
        rw [← div_mul_div_comm, show r ^ b = r ^ (b : ℝ) from (rpow_natCast r b).symm, ht_eq (b : ℝ), ht_eq ((b : ℝ) / 3)]
      have htx : (1 - r) / (1 + r) = tanh x := by simpa using ht_eq 1
      rw [hκ_t, show (1 - r) ^ 2 / (1 + r) ^ 2 = tanh x ^ 2 by rw [← div_pow, htx]]
      have hm1 : tanh ((b : ℝ) * x) ≤ (b : ℝ) * tanh x := by
        have := (div_le_div_iff₀ (by positivity) hx0).mp h1; nlinarith
      have hm2 : tanh ((b : ℝ) / 3 * x) ≤ ((b : ℝ) / 3) * tanh x := by
        have := (div_le_div_iff₀ (by positivity) hx0).mp h2; nlinarith
      have htb_nn : 0 ≤ tanh ((b : ℝ) / 3 * x) := by
        rw [← ht_eq ((b : ℝ) / 3)]; exact div_nonneg h1rb3.le (by positivity)
      have htx_nn : 0 ≤ tanh x := by rw [← htx]; exact div_nonneg h1r.le (by positivity)
      calc _ ≤ ((b : ℝ) * tanh x) * (((b : ℝ) / 3) * tanh x) := mul_le_mul hm1 hm2 htb_nn (by positivity)
        _ = (b : ℝ) ^ 2 / 3 * tanh x ^ 2 := by ring
  have h26d : r ^ (b - 1) * ((1 - r) ^ 2 * (1 + cos θ) + κ * (1 + r) ^ 2 * (1 - cos θ)) /
      ((1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1))) ≤
      ((1 + cos θ) + (b : ℝ) ^ 2 * (1 - cos θ) / 3) / ((b : ℝ) ^ 2 - 1) := by
    have hrb1 := leIneqRB1 hr0 hr1 hb
    have h1 : (1 - r) ^ 2 * (1 + cos θ) + κ * (1 + r) ^ 2 * (1 - cos θ) ≤
        (1 - r) ^ 2 * ((1 + cos θ) + (b : ℝ) ^ 2 * (1 - cos θ) / 3) := by
      have : κ * (1 + r) ^ 2 ≤ (b : ℝ) ^ 2 / 3 * (1 - r) ^ 2 := by
        have := mul_le_mul_of_nonneg_right h26f (sq_nonneg (1 + r))
        field_simp [(by positivity : 1 + r ≠ 0)] at this; linarith
      nlinarith [cos_le_one θ]
    have hden_pos : 0 < (1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1)) :=
      mul_pos (mul_pos (sub_pos.mpr hκ1) (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))))
        (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega)))
    have h2 : (1 - r ^ (b - 1)) * (1 - r ^ (b + 1)) = (1 - r ^ (b - 1)) * (1 - r ^ (b + 1)) := rfl
    have hrb1' : r ^ (b - 1) * (1 - r) ^ 2 / ((1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1))) ≤ 1 / ((b : ℝ) ^ 2 - 1) := by
      have hb_pos : 0 < (b : ℝ) ^ 2 - 1 := by
        have hb2' : (2 : ℝ) ≤ b := by exact_mod_cast hb
        nlinarith
      have hrb_eq : 1 - κ = 2 * (r ^ b + r ^ ((b : ℝ) / 3)) / ((1 + r ^ b) * (1 + r ^ ((b : ℝ) / 3))) := by
        dsimp [κ]; have hd : (1 + r ^ b) * (1 + r ^ ((b : ℝ) / 3)) ≠ 0 := by positivity
        rw [one_sub_div hd]; ring
      have hinv : (1 - κ)⁻¹ = (1 + r ^ ((b : ℝ) / 3)) * (1 + r ^ b) / (2 * (r ^ ((b : ℝ) / 3) + r ^ b)) := by
        rw [hrb_eq, inv_div]; ring
      have hmul := mul_le_mul_of_nonneg_left hrb1 (by
        have hd1 : 0 < 1 - r ^ (b - 1) := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))
        have hd2 : 0 < 1 - r ^ (b + 1) := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))
        positivity : 0 ≤ r ^ (b - 1) * (1 - r) ^ 2 / ((1 - r ^ (b - 1)) * (1 - r ^ (b + 1))))
      have hLHS : r ^ (b - 1) * (1 - r) ^ 2 / ((1 - r ^ (b - 1)) * (1 - r ^ (b + 1))) *
          ((1 + r ^ ((b : ℝ) / 3)) * (1 + r ^ b) / (2 * (r ^ ((b : ℝ) / 3) + r ^ b))) =
          r ^ (b - 1) * (1 - r) ^ 2 / ((1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1))) := by
        have hd1 : 1 - r ^ (b - 1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))).ne'
        have hd2 : 1 - r ^ (b + 1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))).ne'
        have hdk : 1 - κ ≠ 0 := (sub_pos.mpr hκ1).ne'
        rw [← hinv]; field_simp [hd1, hd2, hdk]
      have hRHS : r ^ (b - 1) * (1 - r) ^ 2 / ((1 - r ^ (b - 1)) * (1 - r ^ (b + 1))) *
          ((1 - r ^ (b + 1)) * (1 - r ^ (b - 1)) / (r ^ (b - 1) * ((b : ℝ) ^ 2 - 1) * (1 - r) ^ 2)) =
          1 / ((b : ℝ) ^ 2 - 1) := by
        have hd1 : 1 - r ^ (b - 1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))).ne'
        have hd2 : 1 - r ^ (b + 1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))).ne'
        field_simp [hd1, hd2, hb_pos.ne', hr0.ne', h1r.ne']
      rwa [hLHS, hRHS] at hmul
    calc _ ≤ r ^ (b - 1) * ((1 - r) ^ 2 * ((1 + cos θ) + (b : ℝ) ^ 2 * (1 - cos θ) / 3)) /
              ((1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1))) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hden_pos.le
      _ = (r ^ (b - 1) * (1 - r) ^ 2 / ((1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1)))) *
            ((1 + cos θ) + (b : ℝ) ^ 2 * (1 - cos θ) / 3) := by ring
      _ ≤ (1 / ((b : ℝ) ^ 2 - 1)) * ((1 + cos θ) + (b : ℝ) ^ 2 * (1 - cos θ) / 3) :=
            mul_le_mul_of_nonneg_right hrb1' (by nlinarith [cos_le_one θ])
      _ = _ := by ring
  have h26b : cos θ - cos ((b : ℝ) * θ) ≤ (1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1)) * sin θ ^ 2 /
      (r ^ (b - 1) * ((1 - r) ^ 2 * (1 + cos θ) + κ * (1 + r) ^ 2 * (1 - cos θ))) := by
    have hch : cos θ - cos ((b : ℝ) * θ) ≤ ((b : ℝ) ^ 2 - 1) * sin θ ^ 2 / ((1 + cos θ) + (b : ℝ) ^ 2 * (1 - cos θ) / 3) := by
      have hch0 := leIneqChebyshev (by omega : 1 ≤ b) θ
      have hden : 0 < (b : ℝ) ^ 2 * (1 - cos θ) + 3 * (1 + cos θ) := by
        have := cos_le_one θ; have := neg_one_le_cos θ; have : (2 : ℝ) ≤ b := by exact_mod_cast hb
        nlinarith
      have hsc : sin θ ^ 2 = (1 - cos θ) * (1 + cos θ) := by linarith [sin_sq_add_cos_sq θ]
      have h1 : cos θ - (-(b : ℝ) ^ 2 * (1 - cos θ) * (2 * cos θ + 3) + 3 * (1 + cos θ)) /
          ((b : ℝ) ^ 2 * (1 - cos θ) + 3 * (1 + cos θ)) =
          ((b : ℝ) ^ 2 - 1) * sin θ ^ 2 / ((1 + cos θ) + (b : ℝ) ^ 2 * (1 - cos θ) / 3) := by
        rw [hsc, show (1 + cos θ) + (b : ℝ) ^ 2 * (1 - cos θ) / 3 = ((b : ℝ) ^ 2 * (1 - cos θ) + 3 * (1 + cos θ)) / 3 by ring]
        field_simp [hden.ne']; ring
      linarith
    have hnum_nn : 0 ≤ (1 + cos θ) + (b : ℝ) ^ 2 * (1 - cos θ) / 3 := by nlinarith [cos_le_one θ]
    have hb2_pos : 0 < (b : ℝ) ^ 2 - 1 := by
      have hb2' : (2 : ℝ) ≤ b := by exact_mod_cast hb
      nlinarith
    have hLHS_pos : 0 < r ^ (b - 1) * ((1 - r) ^ 2 * (1 + cos θ) + κ * (1 + r) ^ 2 * (1 - cos θ)) := by
      have : 0 ≤ κ * (1 + r) ^ 2 * (1 - cos θ) := mul_nonneg (by positivity) (by linarith [cos_le_one θ])
      positivity
    have hinv : ((b : ℝ) ^ 2 - 1) / ((1 + cos θ) + (b : ℝ) ^ 2 * (1 - cos θ) / 3) ≤
        (1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1)) /
        (r ^ (b - 1) * ((1 - r) ^ 2 * (1 + cos θ) + κ * (1 + r) ^ 2 * (1 - cos θ))) := by
      rw [div_le_div_iff₀ (by nlinarith [cos_le_one θ]) hLHS_pos]
      have hden_pos : 0 < (1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1)) :=
        mul_pos (mul_pos (sub_pos.mpr hκ1) (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))))
          (sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega)))
      rw [div_le_div_iff₀ hden_pos hb2_pos] at h26d
      linarith
    calc cos θ - cos ((b : ℝ) * θ) ≤ ((b : ℝ) ^ 2 - 1) * sin θ ^ 2 / ((1 + cos θ) + (b : ℝ) ^ 2 * (1 - cos θ) / 3) := hch
      _ = (((b : ℝ) ^ 2 - 1) / ((1 + cos θ) + (b : ℝ) ^ 2 * (1 - cos θ) / 3)) * sin θ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
      _ = _ := by ring
  have hsqrt_le : √((1 - 2 * r ^ b * cos ((b : ℝ) * θ) + r ^ (2 * b)) / (1 - 2 * r * cos θ + r ^ 2)) ≤
      ((1 - r ^ b) / (1 - r)) * √((1 + κ * ((1 + r ^ b) ^ 2 / (1 - r ^ b) ^ 2) * tan (θ / 2) ^ 2) /
        (1 + κ * ((1 + r) ^ 2 / (1 - r) ^ 2) * tan (θ / 2) ^ 2)) := by
    have hsq : (1 - 2 * r ^ b * cos ((b : ℝ) * θ) + r ^ (2 * b)) / (1 - 2 * r * cos θ + r ^ 2) ≤
        ((1 - r ^ b) ^ 2 + κ * (1 + r ^ b) ^ 2 * tan (θ / 2) ^ 2) /
        ((1 - r) ^ 2 + κ * (1 + r) ^ 2 * tan (θ / 2) ^ 2) := by
      rw [htan_eq]
      have hrew : ((1 - r ^ b) ^ 2 + κ * (1 + r ^ b) ^ 2 * ((1 - cos θ) / (1 + cos θ))) /
          ((1 - r) ^ 2 + κ * (1 + r) ^ 2 * ((1 - cos θ) / (1 + cos θ))) =
          ((1 - r ^ b) ^ 2 * (1 + cos θ) + κ * (1 + r ^ b) ^ 2 * (1 - cos θ)) /
          ((1 - r) ^ 2 * (1 + cos θ) + κ * (1 + r) ^ 2 * (1 - cos θ)) := by
        field_simp [hcos_h.ne']
      rw [hrew, div_le_div_iff₀ hden_t (by have : 0 ≤ κ * (1 + r) ^ 2 * (1 - cos θ) := mul_nonneg (by positivity) (by linarith [cos_le_one θ]); positivity)]
      have hden_b : 0 < r ^ (b - 1) * ((1 - r) ^ 2 * (1 + cos θ) + κ * (1 + r) ^ 2 * (1 - cos θ)) := by
        have : 0 ≤ κ * (1 + r) ^ 2 * (1 - cos θ) := mul_nonneg (by positivity) (by linarith [cos_le_one θ]); positivity
      rw [le_div_iff₀ hden_b] at h26b
      have hsc := sin_sq_add_cos_sq θ
      have hid : ((1 - r ^ b) ^ 2 * (1 + cos θ) + κ * (1 + r ^ b) ^ 2 * (1 - cos θ)) * (1 - 2 * r * cos θ + r ^ 2) -
          (1 - 2 * r ^ b * cos ((b : ℝ) * θ) + r ^ (2 * b)) * ((1 - r) ^ 2 * (1 + cos θ) + κ * (1 + r) ^ 2 * (1 - cos θ)) =
          2 * r * ((1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1)) * sin θ ^ 2 -
            (cos θ - cos ((b : ℝ) * θ)) * (r ^ (b - 1) * ((1 - r) ^ 2 * (1 + cos θ) + κ * (1 + r) ^ 2 * (1 - cos θ)))) := by
        have hp1 : r ^ (b - 1) * r = r ^ b := by rw [← pow_succ, show b - 1 + 1 = b by omega]
        have hp2 : r ^ (b + 1) = r ^ b * r := pow_succ r b
        have hp3 : r ^ (2 * b) = r ^ b * r ^ b := by rw [two_mul, pow_add]
        rw [hp3, hp2, ← hp1, show sin θ ^ 2 = 1 - cos θ ^ 2 by linarith [hsc]]; ring
      have hnn_b : 0 ≤ (1 - κ) * (1 - r ^ (b - 1)) * (1 - r ^ (b + 1)) * sin θ ^ 2 -
          (cos θ - cos ((b : ℝ) * θ)) * (r ^ (b - 1) * ((1 - r) ^ 2 * (1 + cos θ) + κ * (1 + r) ^ 2 * (1 - cos θ))) := by
        linarith [h26b]
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * r) hnn_b]
    have hrew2 : ((1 - r ^ b) ^ 2 + κ * (1 + r ^ b) ^ 2 * tan (θ / 2) ^ 2) /
        ((1 - r) ^ 2 + κ * (1 + r) ^ 2 * tan (θ / 2) ^ 2) =
        ((1 - r ^ b) / (1 - r)) ^ 2 * ((1 + κ * ((1 + r ^ b) ^ 2 / (1 - r ^ b) ^ 2) * tan (θ / 2) ^ 2) /
          (1 + κ * ((1 + r) ^ 2 / (1 - r) ^ 2) * tan (θ / 2) ^ 2)) := by
      field_simp [h1r.ne', h1rb.ne']
    rw [hrew2] at hsq
    calc _ ≤ √(((1 - r ^ b) / (1 - r)) ^ 2 * ((1 + κ * ((1 + r ^ b) ^ 2 / (1 - r ^ b) ^ 2) * tan (θ / 2) ^ 2) /
              (1 + κ * ((1 + r) ^ 2 / (1 - r) ^ 2) * tan (θ / 2) ^ 2))) := sqrt_le_sqrt hsq
      _ = _ := by rw [sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  linarith [h26a, hsqrt_le]
private noncomputable def phiStar (n : ℕ) (r ρ : ℝ) : ℝ :=
  (5 / 12 : ℝ) * (1 - √((1 + 1e-4) / (1 + ρ ^ 2))) * ((1 - r ^ ((n : ℝ) / 12)) / (1 - r))
set_option maxHeartbeats 800000 in
private lemma leIneqTails1_params {n : ℕ} (hn : 7000 < n) {r ρ : ℝ} (hr0 : r0 n < r) (hr1 : r < 1)
    (hρ_lo : 1 / 3 ≤ ρ) (hρ_hi : ρ ≤ 3 / 2) (hj0_le : 6 * j0 n + 2 ≤ n) (hb_ge2 : 2 ≤ n - 6 * j0 n - 2) :
    let a : ℕ := 3 * j0 n + 2
    let b : ℕ := n - 6 * j0 n - 2
    let κ := (1 - r ^ b) * (1 - r ^ ((b : ℝ) / 3)) / ((1 + r ^ b) * (1 + r ^ ((b : ℝ) / 3)))
    let c := κ * (1 + r) ^ 2 / (4 * (1 - r ^ n) ^ 2)
    let x := (1 - r) ^ 2 * (1 + r ^ b) ^ 2 / ((1 + r) ^ 2 * (1 - r ^ b) ^ 2) * ρ ^ 2
    x ≤ 1e-4 ∧
    (5 / 12 : ℝ) ≤ ((b : ℝ) / n) ^ 3 * (r ^ a / (1 + r ^ (2 * a))) * ((1 + r) ^ 2 / 4) ∧
    (b : ℝ) ^ 3 / n ^ 3 * ((1 + r) ^ 2 / 4) * ((1 - r ^ ((n : ℝ) / 12)) / (1 - r)) ≤ ((1 - r ^ b) / (1 - r)) * c := by
  intro a b κ c x
  have hrp : 0 < r := lt_trans (r0_pos n) hr0
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1rn : 0 < 1 - r ^ n := sub_pos.mpr (pow_lt_one₀ hrp.le hr1 (by omega))
  have hlog2 : (0.69 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have h7000_log : log (7000 : ℝ) / log 2 ≤ 12.79 := by
    rw [div_le_iff₀ (log_pos (by norm_num))]
    have h12 : (7000 : ℝ) ^ (19 : ℕ) ≤ (2 : ℝ) ^ (243 : ℕ) := by norm_num
    have h13 : (7000 : ℝ) ≤ (2 : ℝ) ^ (12.79 : ℝ) := by
      have h13' : (7000 : ℝ) ≤ (2 : ℝ) ^ (243 / 19 : ℝ) := by
        have := rpow_le_rpow (by positivity) h12 (by norm_num : (0 : ℝ) ≤ 1 / 19)
        rw [← rpow_natCast (7000 : ℝ) 19, ← rpow_mul (by norm_num),
          show ((19 : ℕ) : ℝ) * (1 / 19) = 1 by norm_num, rpow_one,
          ← rpow_natCast (2 : ℝ) 243, ← rpow_mul (by norm_num),
          show ((243 : ℕ) : ℝ) * (1 / 19) = 243 / 19 by norm_num] at this
        exact this
      exact le_trans h13' (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
    have := log_le_log (by norm_num) h13; rwa [log_rpow (by norm_num)] at this
  have hb_rat : (0.9887 : ℝ) ≤ (b : ℝ) / n := by
    set u : ℝ := log ((n : ℝ) / 7000)
    have hu0 : 0 ≤ u := log_nonneg (by rw [one_le_div (by norm_num)]; exact_mod_cast hn.le)
    have hpow : (2 : ℝ) ^ j0 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hj0_le : (j0 n : ℝ) ≤ log (n : ℝ) / log 2 := by
      rw [le_div_iff₀ (log_pos (by norm_num))]; have := log_le_log (by positivity) hpow; rwa [log_pow] at this
    have hlogn : log (n : ℝ) = log 7000 + u := by dsimp [u]; rw [log_div (by positivity) (by norm_num)]; ring
    have hne : (n : ℝ) = 7000 * exp u := by dsimp [u]; rw [exp_log (by positivity)]; field_simp
    have hnum : ((6 * j0 n + 2 : ℕ) : ℝ) ≤ 78.74 * (1 + u) := by
      push_cast; rw [hlogn, add_div] at hj0_le
      have h2 : u / log 2 ≤ u / 0.69 := div_le_div_of_nonneg_left hu0 (by norm_num) hlog2.le
      have h3 : u / 0.69 ≤ 1.45 * u := by rw [div_le_iff₀ (by norm_num)]; linarith
      linarith [hj0_le, h7000_log, h2, h3]
    have hrat : ((6 * j0 n + 2 : ℕ) : ℝ) / n ≤ 78.74 / 7000 := by
      rw [hne, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [add_one_le_exp u]
    have hbeq : (b : ℝ) / n = 1 - ((6 * j0 n + 2 : ℕ) : ℝ) / n := by
      have : (b : ℝ) = (n : ℝ) - ((6 * j0 n + 2 : ℕ) : ℝ) := by dsimp [b]; push_cast [Nat.cast_sub (by omega : 6 * j0 n ≤ n), Nat.cast_sub (by omega : 2 ≤ n - 6 * j0 n)]; ring
      rw [this, sub_div, div_self (by positivity)]
    linarith
  have hrat_x : (1 - r) * (1 + r ^ b) / ((1 + r) * (1 - r ^ b)) ≤ 1 / 150 := by
    by_cases hrb_c : r ^ b ≤ 1 / 100
    · have hr_lb : (0.987238 : ℝ) ≤ r := by linarith [r0_7000_bounds.1, r0_mono (by norm_num) hn.le, hr0]
      have h1 : (1 - r) / (1 + r) ≤ 0.006423 := by rw [div_le_iff₀ (by positivity)]; linarith
      have h2 : (1 + r ^ b) / (1 - r ^ b) ≤ 101 / 99 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      calc _ = ((1 - r) / (1 + r)) * ((1 + r ^ b) / (1 - r ^ b)) := (div_mul_div_comm _ _ _ _).symm
        _ ≤ 0.006423 * (101 / 99) := mul_le_mul h1 h2 (div_nonneg (by positivity) (by linarith)) (by norm_num)
        _ ≤ 1 / 150 := by norm_num
    · push Not at hrb_c
      set t : ℝ := -log r
      have ht0 : 0 < t := by dsimp [t]; linarith [log_neg hrp hr1]
      have hbt : (b : ℝ) * t ≤ 4.61 := by
        have h1 : exp (-(b : ℝ) * t) = r ^ b := by dsimp [t]; rw [show -(b : ℝ) * -log r = (b : ℝ) * log r by ring, exp_nat_mul, exp_log hrp]
        have h2 := log_lt_log (by norm_num : (0 : ℝ) < 1 / 100) (h1 ▸ hrb_c)
        rw [log_exp, one_div, log_inv] at h2
        have hlog100 : log (100 : ℝ) < 4.61 := by
          have h100 : (100 : ℝ) < exp 4.61 := by
            have h1' : (2.5141 : ℝ) ≤ exp 0.922 := by
              have := Real.sum_le_exp_of_nonneg (x := (0.922 : ℝ)) (by norm_num) 7
              have hs : (2.5141 : ℝ) ≤ ∑ m ∈ Finset.range 7, (0.922 : ℝ) ^ m / m.factorial := by
                norm_num [Finset.sum_range_succ, Nat.factorial]
              linarith
            have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.5141) h1' 5
            rw [← exp_nat_mul, show ((5 : ℕ) : ℝ) * 0.922 = 4.61 by norm_num] at hp
            linarith [(by norm_num : (100 : ℝ) < (2.5141 : ℝ) ^ 5)]
          have := log_lt_log (by norm_num) h100; rwa [log_exp] at this
        linarith
      set u : ℝ := (b : ℝ) * t / 2
      have hu0 : 0 < u := by positivity
      have hu_bd : u ≤ 2.305 := by dsimp [u]; linarith
      have h1r_le : 1 - r ≤ t := by
        have := add_one_le_exp (-t); rw [show exp (-t) = r by dsimp [t]; simp [exp_log hrp]] at this; linarith
      have hrb_eq : r ^ b = exp (-2 * u) := by dsimp [u, t]; rw [show -2 * ((b : ℝ) * -log r / 2) = (b : ℝ) * log r by ring, exp_nat_mul, exp_log hrp]
      have hth : u * (1 + exp (-2 * u)) ≤ (u + 1) * (1 - exp (-2 * u)) := by
        have h1 := add_one_le_exp (2 * u)
        have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (-2 * u)).le
        rw [← exp_add, show 2 * u + -2 * u = 0 by ring, exp_zero] at h2
        linarith
      have hb_lb : (6900 : ℝ) ≤ b := by
        have : (7000 : ℝ) < n := by exact_mod_cast hn
        have := mul_le_mul_of_nonneg_right hb_rat (by linarith : (0 : ℝ) ≤ n)
        rw [div_mul_cancel₀ _ (by linarith)] at this; linarith
      have h1rb_pos : 0 < 1 - r ^ b := sub_pos.mpr (pow_lt_one₀ (n := b) hrp.le hr1 (by omega))
      have hrb_nn : 0 ≤ 1 + r ^ b := by linarith [pow_nonneg hrp.le b]
      calc _ ≤ t * (1 + r ^ b) / (1 * (1 - r ^ b)) :=
              div_le_div₀ (mul_nonneg ht0.le hrb_nn) (mul_le_mul_of_nonneg_right h1r_le hrb_nn) (by rw [one_mul]; exact h1rb_pos) (by nlinarith)
        _ = (2 / (b : ℝ)) * (u * (1 + exp (-2 * u)) / (1 - exp (-2 * u))) := by rw [hrb_eq]; dsimp [u]; field_simp [(by positivity : (b : ℝ) ≠ 0), (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith : -2 * u < 0))).ne']
        _ ≤ (2 / (b : ℝ)) * (u + 1) := mul_le_mul_of_nonneg_left ((div_le_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith : -2 * u < 0)))).mpr hth) (by positivity)
        _ ≤ (2 / 6900) * 3.305 := mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb_lb) (by linarith) (by linarith) (by norm_num)
        _ ≤ 1 / 150 := by norm_num
  have hx_ub : x ≤ 1e-4 := by
    have h1 : (1 - r) ^ 2 * (1 + r ^ b) ^ 2 / ((1 + r) ^ 2 * (1 - r ^ b) ^ 2) ≤ (1 / 150 : ℝ) ^ 2 := by
      have hnn : 0 ≤ (1 - r) * (1 + r ^ b) / ((1 + r) * (1 - r ^ b)) :=
        div_nonneg (mul_nonneg h1r.le (by positivity)) (mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ hrp.le hr1.le)))
      have := pow_le_pow_left₀ hnn hrat_x 2; simpa [div_pow, mul_pow] using this
    have h2 : ρ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hρ_hi 2
    dsimp [x]; nlinarith
  have hfac_lb : (5 / 12 : ℝ) ≤ ((b : ℝ) / n) ^ 3 * (r ^ a / (1 + r ^ (2 * a))) * ((1 + r) ^ 2 / 4) := by
    have ha_lb : (0.594 : ℝ) ≤ r ^ a := by
      set u : ℝ := log ((n : ℝ) / 7000)
      have hu0 : 0 ≤ u := log_nonneg (by rw [one_le_div (by norm_num)]; exact_mod_cast hn.le)
      have hpow : (2 : ℝ) ^ j0 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hj0_le : (j0 n : ℝ) ≤ log (n : ℝ) / log 2 := by
        rw [le_div_iff₀ (log_pos (by norm_num))]; have := log_le_log (by positivity) hpow; rwa [log_pow] at this
      have hlogn : log (n : ℝ) = log 7000 + u := by dsimp [u]; rw [log_div (by positivity) (by norm_num)]; ring
      have hsqn : √(n : ℝ) = √7000 * exp (u / 2) := by
        have : (n : ℝ) = 7000 * exp u := by dsimp [u]; rw [exp_log (by positivity)]; field_simp
        rw [this, sqrt_mul (by norm_num), show exp u = exp (u / 2) ^ 2 by rw [← exp_nat_mul]; congr 1; ring, sqrt_sq (exp_pos _).le]
      have hnum : (a : ℝ) ≤ 40.37 * (1 + u / 2) := by
        dsimp [a]; push_cast; rw [hlogn, add_div] at hj0_le
        have h2 : u / log 2 ≤ u / 0.69 := div_le_div_of_nonneg_left hu0 (by norm_num) hlog2.le
        have h3 : u / 0.69 ≤ 1.45 * u := by rw [div_le_iff₀ (by norm_num)]; linarith
        linarith [hj0_le, h7000_log, h2, h3]
      have ha_sq : (a : ℝ) / √(n : ℝ) ≤ 40.37 / √7000 := by
        rw [hsqn, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [add_one_le_exp (u / 2), sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7000)]
      have h70 : √(alpha / 7000) < 0.01285 := by
        have hlt_sq : alpha / 7000 < (0.01285 : ℝ) ^ 2 := by rw [div_lt_iff₀ (by norm_num)]; linarith [alpha_lt]
        rw [← sq_sqrt (div_nonneg alpha_pos.le (by norm_num))] at hlt_sq
        exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt_sq
      have hexp_ub : (a : ℝ) * √(alpha / n) ≤ 0.519 := by
        rw [sqrt_div alpha_pos.le]
        calc _ = ((a : ℝ) / √(n : ℝ)) * √alpha := by ring
          _ ≤ (40.37 / √7000) * √alpha := mul_le_mul_of_nonneg_right ha_sq (sqrt_nonneg _)
          _ = 40.37 * √(alpha / 7000) := by rw [sqrt_div alpha_pos.le]; ring
          _ ≤ 40.37 * 0.01285 := by linarith
          _ ≤ 0.519 := by norm_num
      have hr_exp : exp (-0.519) ≤ r ^ a := by
        calc _ ≤ exp (-(a : ℝ) * √(alpha / n)) := exp_le_exp.mpr (by linarith)
          _ = (r0 n) ^ a := by dsimp [r0]; rw [← exp_nat_mul]; congr 1; ring
          _ ≤ r ^ a := pow_le_pow_left₀ (r0_pos n).le hr0.le a
      have h0594 : (0.594 : ℝ) ≤ exp (-0.519) := by
        rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
        have hb := Real.exp_bound (x := (0.519 : ℝ)) (by norm_num : |(0.519 : ℝ)| ≤ 1) (n := 4) (by norm_num)
        have hs : ∑ m ∈ Finset.range 4, (0.519 : ℝ) ^ m / m.factorial ≤ 1.6770 := by norm_num [Finset.sum_range_succ, Nat.factorial]
        have he : |(0.519 : ℝ)| ^ 4 * (((4 : ℕ).succ : ℝ) / ((4 : ℕ).factorial * (4 : ℕ))) ≤ 0.0038 := by norm_num [Nat.factorial]
        have : exp 0.519 ≤ 1.6808 := by linarith [(abs_le.mp hb).2]
        linarith [show (0.594 : ℝ)⁻¹ > 1.6808 by norm_num]
      linarith
    have hra_rat : (0.439 : ℝ) ≤ r ^ a / (1 + r ^ (2 * a)) := by
      rw [show r ^ (2 * a) = (r ^ a) ^ 2 by rw [← pow_mul, mul_comm], le_div_iff₀ (by positivity)]
      have h1ra : r ^ a ≤ 1 := pow_le_one₀ hrp.le hr1.le
      have hprod : 0 ≤ (r ^ a - 0.594) * (1 - 0.439 * (r ^ a + 0.594)) := mul_nonneg (by linarith) (by linarith)
      linarith [hprod, (by norm_num : (0.594 : ℝ) - 0.439 * (1 + 0.594 ^ 2) > 0)]
    have hr_lb : (0.987238 : ℝ) ≤ r := by linarith [r0_7000_bounds.1, r0_mono (by norm_num) hn.le, hr0]
    have h1r2 : (0.98727 : ℝ) ≤ (1 + r) ^ 2 / 4 :=
      calc (0.98727 : ℝ) ≤ (1 + 0.987238) ^ 2 / 4 := by norm_num
        _ ≤ (1 + r) ^ 2 / 4 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith [hr_lb]) 2) (by norm_num)
    have hb3 : (0.9887 : ℝ) ^ 3 ≤ ((b : ℝ) / n) ^ 3 := pow_le_pow_left₀ (by norm_num) hb_rat 3
    calc (5 / 12 : ℝ) ≤ 0.9887 ^ 3 * 0.439 * 0.98727 := by norm_num
      _ ≤ ((b : ℝ) / n) ^ 3 * (r ^ a / (1 + r ^ (2 * a))) * ((1 + r) ^ 2 / 4) :=
          mul_le_mul (mul_le_mul hb3 hra_rat (by norm_num) (pow_nonneg (div_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg n)) 3)) h1r2 (by norm_num)
            (mul_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg n)) 3) (div_nonneg (pow_nonneg hrp.le a) (by linarith [pow_nonneg hrp.le (2 * a)])))
  have hsub1 : (b : ℝ) ^ 3 / n ^ 3 * ((1 + r) ^ 2 / 4) * ((1 - r ^ ((n : ℝ) / 12)) / (1 - r)) ≤
      ((1 - r ^ b) / (1 - r)) * c := by
    dsimp [c, κ]
    have h1 : ∀ u v : ℝ, 0 < u → u ≤ v → u / v ≤ (1 - r ^ u) / (1 - r ^ v) := fun u v hu huv => by
      have hv : 0 < v := lt_of_lt_of_le hu huv
      have hconc : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 - r ^ v) * s ≤ 1 - r ^ (v * s) := fun s hs0 hs1 => by
        have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (v * log r)) (by linarith : 0 ≤ 1 - s) hs0 (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, exp_zero] at hconv
        rw [rpow_def_of_pos hrp, rpow_def_of_pos hrp, show log r * v = v * log r by ring, show log r * (v * s) = s * (v * log r) by ring]
        linarith
      have hstep := hconc (u / v) (div_nonneg hu.le hv.le) ((div_le_one hv).mpr huv)
      rw [show v * (u / v) = u by field_simp [hv.ne']] at hstep
      have hstep' := mul_le_mul_of_nonneg_right hstep hv.le
      rw [mul_assoc, div_mul_cancel₀ _ hv.ne'] at hstep'
      rw [div_le_div_iff₀ hv (sub_pos.mpr (rpow_lt_one hrp.le hr1 hv))]
      linarith
    have hbn_r : (b : ℝ) ≤ n := by exact_mod_cast (by omega : b ≤ n)
    have hb1 := h1 (b : ℝ) n (by positivity) hbn_r
    have hb2 := h1 ((b : ℝ) / 12) ((n : ℝ) / 12) (by positivity) (by linarith)
    rw [rpow_natCast, rpow_natCast] at hb1
    have hfact : 1 - r ^ ((b : ℝ) / 3) = (1 - r ^ ((b : ℝ) / 12)) * (1 + r ^ ((b : ℝ) / 12)) * (1 + r ^ ((b : ℝ) / 6)) := by
      have h6 : r ^ ((b : ℝ) / 6) = (r ^ ((b : ℝ) / 12)) ^ 2 := by rw [← rpow_natCast, ← rpow_mul hrp.le]; ring_nf
      have h3 : r ^ ((b : ℝ) / 3) = (r ^ ((b : ℝ) / 12)) ^ 4 := by rw [← rpow_natCast, ← rpow_mul hrp.le]; ring_nf
      rw [h3, h6]; ring
    have hratio_ge : 1 ≤ (1 + r ^ ((b : ℝ) / 12)) * (1 + r ^ ((b : ℝ) / 6)) / ((1 + r ^ b) * (1 + r ^ ((b : ℝ) / 3))) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      have hb_nn : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
      have h12 : r ^ b ≤ r ^ ((b : ℝ) / 6) := by rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_ge hrp hr1.le (by linarith)
      have h3' : r ^ ((b : ℝ) / 3) ≤ r ^ ((b : ℝ) / 12) := rpow_le_rpow_of_exponent_ge hrp hr1.le (by linarith)
      rw [mul_comm (1 + r ^ b)]
      exact mul_le_mul (by linarith [h3']) (by linarith [h12]) (by positivity) (by positivity)
    rw [show (1 - r ^ b) / (1 - r) * ((1 - r ^ b) * (1 - r ^ ((b : ℝ) / 3)) / ((1 + r ^ b) * (1 + r ^ ((b : ℝ) / 3))) * (1 + r) ^ 2 / (4 * (1 - r ^ n) ^ 2)) =
      ((1 - r ^ b) / (1 - r ^ n)) ^ 2 * ((1 - r ^ ((b : ℝ) / 12)) / (1 - r)) *
      ((1 + r ^ ((b : ℝ) / 12)) * (1 + r ^ ((b : ℝ) / 6)) / ((1 + r ^ b) * (1 + r ^ ((b : ℝ) / 3)))) * ((1 + r) ^ 2 / 4) by
        rw [hfact]; field_simp [(by positivity : 1 + r ^ b ≠ 0), (by positivity : 1 + r ^ ((b : ℝ) / 3) ≠ 0), h1r.ne', h1rn.ne']]
    have hb2' : (b : ℝ) / n * ((1 - r ^ ((n : ℝ) / 12)) / (1 - r)) ≤ (1 - r ^ ((b : ℝ) / 12)) / (1 - r) := by
      have : (b : ℝ) / n = ((b : ℝ) / 12) / ((n : ℝ) / 12) := by ring
      rw [this]
      have h1rn12 : 0 < 1 - r ^ ((n : ℝ) / 12) := sub_pos.mpr (rpow_lt_one hrp.le hr1 (by positivity))
      have hm := mul_le_mul_of_nonneg_right hb2 (div_nonneg h1rn12.le h1r.le)
      rwa [show (1 - r ^ ((b : ℝ) / 12)) / (1 - r ^ ((n : ℝ) / 12)) * ((1 - r ^ ((n : ℝ) / 12)) / (1 - r)) =
        (1 - r ^ ((b : ℝ) / 12)) / (1 - r) by field_simp [h1rn12.ne', h1r.ne']] at hm
    have hb1_sq : ((b : ℝ) / n) ^ 2 ≤ ((1 - r ^ b) / (1 - r ^ n)) ^ 2 := pow_le_pow_left₀ (by positivity) hb1 2
    have h1rn12_nn : 0 ≤ (1 - r ^ ((n : ℝ) / 12)) / (1 - r) :=
      div_nonneg (sub_pos.mpr (rpow_lt_one hrp.le hr1 (by positivity))).le h1r.le
    have h12 := mul_le_mul hb1_sq hb2' (mul_nonneg (by positivity) h1rn12_nn)
      (pow_nonneg (div_nonneg (sub_pos.mpr (pow_lt_one₀ (n := b) hrp.le hr1 (by omega))).le h1rn.le) 2)
    have h1rb12_nn : 0 ≤ (1 - r ^ ((b : ℝ) / 12)) / (1 - r) :=
      div_nonneg (sub_pos.mpr (rpow_lt_one hrp.le hr1 (by positivity))).le h1r.le
    calc (b : ℝ) ^ 3 / n ^ 3 * ((1 + r) ^ 2 / 4) * ((1 - r ^ ((n : ℝ) / 12)) / (1 - r))
        = ((b : ℝ) / n) ^ 2 * ((b : ℝ) / n * ((1 - r ^ ((n : ℝ) / 12)) / (1 - r))) * 1 * ((1 + r) ^ 2 / 4) := by ring
      _ ≤ ((1 - r ^ b) / (1 - r ^ n)) ^ 2 * ((1 - r ^ ((b : ℝ) / 12)) / (1 - r)) *
          ((1 + r ^ ((b : ℝ) / 12)) * (1 + r ^ ((b : ℝ) / 6)) / ((1 + r ^ b) * (1 + r ^ ((b : ℝ) / 3)))) * ((1 + r) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h12 hratio_ge zero_le_one
            (mul_nonneg (pow_nonneg (div_nonneg (sub_pos.mpr (pow_lt_one₀ (n := b) hrp.le hr1 (by omega))).le h1rn.le) 2) h1rb12_nn)) (by positivity)
  exact ⟨hx_ub, hfac_lb, hsub1⟩
set_option maxHeartbeats 800000 in
private lemma leIneqTails1 {n j : ℕ} (hn : 7000 < n) (hj : j ≤ j0 n) {r θ : ℝ}
    (hr0 : r0 n < r) (hr1 : r < 1) (hθ : |θ| ≤ π) (hρ : 1 / 3 ≤ |θ| * (1 - r ^ n) / (1 - r))
    (hρ_ub : |θ| * (1 - r ^ n) / (1 - r) ≤ 3 / 2 ∨ True) :
    ‖(polyD_P n j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * Complex.I))‖ / tildeD n j r ≤
      exp (-phiStar n r (min (|θ| * (1 - r ^ n) / (1 - r)) (3 / 2))) ∧
    ‖(polyE_P n j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * Complex.I))‖ / tildeE n j r ≤
      exp (-phiStar n r (min (|θ| * (1 - r ^ n) / (1 - r)) (3 / 2))) ∧
    ‖(polyF_P n j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * Complex.I))‖ / tildeF n j r ≤
      exp (-phiStar n r (min (|θ| * (1 - r ^ n) / (1 - r)) (3 / 2))) := by
  have hrp : 0 < r := lt_trans (r0_pos n) hr0
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1rn : 0 < 1 - r ^ n := sub_pos.mpr (pow_lt_one₀ hrp.le hr1 (by omega))
  set a : ℕ := 3 * j0 n + 2
  set b : ℕ := n - 6 * j0 n - 2
  set ρ : ℝ := min (|θ| * (1 - r ^ n) / (1 - r)) (3 / 2)
  have hρ_lo : 1 / 3 ≤ ρ := le_min hρ (by norm_num)
  have hρ_hi : ρ ≤ 3 / 2 := min_le_right _ _
  have hj0_le : 6 * j0 n + 2 ≤ n := by
    have hpow : 2 ^ j0 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h1 : ∀ k : ℕ, 12 ≤ k → 6 * k + 2 ≤ 2 ^ k := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
          have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          omega
    have h12 : 12 ≤ j0 n := by
      have : Nat.log 2 4096 ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
      have : Nat.log 2 4096 = 12 := by decide
      dsimp [j0]; omega
    exact le_trans (h1 _ h12) hpow
  have hb_ge2 : 2 ≤ b := by
    have hpow : 2 ^ j0 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h1 : ∀ k : ℕ, 12 ≤ k → 6 * k + 4 ≤ 2 ^ k := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
          have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          omega
    have h12 : 12 ≤ j0 n := by
      have : Nat.log 2 4096 ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
      have : Nat.log 2 4096 = 12 := by decide
      dsimp [j0]; omega
    have := le_trans (h1 _ h12) hpow; omega
  have hprod_bound : ∏ m ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
      (‖1 + ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ m + ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) ≤
      exp (-phiStar n r ρ) := by
    have hsub : Finset.Icc a (a + b - 1) ⊆ Finset.Icc (3 * j + 2) (n - 3 * j - 1) := fun m hm => by
      simp only [Finset.mem_Icc] at hm ⊢; exact ⟨by omega, by omega⟩
    have h1 : ∏ m ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
          (‖1 + ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ m + ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) ≤
        ∏ m ∈ Finset.Icc a (a + b - 1),
          (‖1 + ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ m + ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) := by
      have hdisj : Disjoint (Finset.Icc a (a + b - 1)) (Finset.Icc (3 * j + 2) (n - 3 * j - 1) \ Finset.Icc a (a + b - 1)) :=
        disjoint_sdiff_self_right
      rw [← Finset.union_sdiff_of_subset hsub, Finset.prod_union hdisj]
      refine mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => div_nonneg (norm_nonneg _) (by positivity))
        (Finset.prod_le_one (fun _ _ => div_nonneg (norm_nonneg _) (by positivity)) fun m _ => ?_)
      rw [div_le_one (by positivity)]
      calc _ ≤ ‖1 + ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ m‖ + ‖((r : ℂ) * Complex.exp (θ * Complex.I)) ^ (2 * m)‖ := norm_add_le _ _
        _ ≤ 1 + ‖((r : ℂ) * Complex.exp (θ * Complex.I)) ^ m‖ + ‖((r : ℂ) * Complex.exp (θ * Complex.I)) ^ (2 * m)‖ := by
            have := norm_add_le (1 : ℂ) (((r : ℂ) * Complex.exp (θ * Complex.I)) ^ m)
            simp only [norm_one] at this; linarith
        _ = 1 + r ^ m + r ^ (2 * m) := by simp [norm_pow, abs_of_pos hrp]
    have h2 : ∏ m ∈ Finset.Icc a (a + b - 1),
        (‖1 + ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ m + ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) ≤
        exp (-(2 * r ^ a / (1 + r ^ (2 * a))) * ∑ m ∈ Finset.Icc a (a + b - 1), r ^ (m - a) * sin ((m : ℝ) * θ / 2) ^ 2) := by
      calc _ ≤ ∏ m ∈ Finset.Icc a (a + b - 1), exp (-2 * r ^ m / (1 + r ^ (2 * m)) * sin ((m : ℝ) * θ / 2) ^ 2) :=
              Finset.prod_le_prod (fun _ _ => div_nonneg (norm_nonneg _) (by positivity)) fun m _ => by
                have hm := leIneqTailAux (r := r ^ m) (θ := (m : ℝ) * θ) (pow_pos hrp m)
                rw [show ((r ^ m : ℝ) : ℂ) * Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I) = ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ m by
                  rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 2; ring,
                  show ((r ^ m : ℝ) : ℂ) ^ 2 * Complex.exp (2 * (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I) = ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ (2 * m) by
                  rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; rw [← pow_mul, mul_comm m 2]; congr 2; ring,
                  show (r ^ m) ^ 2 = r ^ (2 * m) by rw [← pow_mul, mul_comm]] at hm
                exact hm
        _ = exp (∑ m ∈ Finset.Icc a (a + b - 1), (-2 * r ^ m / (1 + r ^ (2 * m)) * sin ((m : ℝ) * θ / 2) ^ 2)) := (exp_sum ..).symm
        _ ≤ _ := exp_le_exp.mpr (by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm => ?_
            have hma : a ≤ m := (Finset.mem_Icc.mp hm).1
            have hrm_eq : r ^ m = r ^ a * r ^ (m - a) := by rw [← pow_add, show a + (m - a) = m by omega]
            have hden : 1 + r ^ (2 * m) ≤ 1 + r ^ (2 * a) := by linarith [pow_le_pow_of_le_one hrp.le hr1.le (by omega : 2 * a ≤ 2 * m)]
            have hrat : r ^ a / (1 + r ^ (2 * a)) * r ^ (m - a) ≤ r ^ m / (1 + r ^ (2 * m)) := by
              rw [hrm_eq, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
            have := mul_le_mul_of_nonneg_left hrat (by positivity : 0 ≤ 2 * sin ((m : ℝ) * θ / 2) ^ 2)
            have hneg := neg_le_neg this
            rw [show -2 * r ^ m / (1 + r ^ (2 * m)) * sin ((m : ℝ) * θ / 2) ^ 2 =
                  -(2 * sin ((m : ℝ) * θ / 2) ^ 2 * (r ^ m / (1 + r ^ (2 * m)))) by ring,
                show -(2 * r ^ a / (1 + r ^ (2 * a))) * (r ^ (m - a) * sin ((m : ℝ) * θ / 2) ^ 2) =
                  -(2 * sin ((m : ℝ) * θ / 2) ^ 2 * (r ^ a / (1 + r ^ (2 * a)) * r ^ (m - a))) by ring]
            exact hneg)
    have hexp_ge : phiStar n r ρ ≤ (2 * r ^ a / (1 + r ^ (2 * a))) * ∑ m ∈ Finset.Icc a (a + b - 1), r ^ (m - a) * sin ((m : ℝ) * θ / 2) ^ 2 := by
      have hsin_lb : ∑ m ∈ Finset.Icc a (a + b - 1), r ^ (m - a) * sin ((m : ℝ) * θ / 2) ^ 2 ≥
          (1 / 2 : ℝ) * ((1 - r ^ b) / (1 - r)) *
            (1 - √((1 + ((1 - r ^ b) * (1 - r ^ ((b : ℝ) / 3)) / ((1 + r ^ b) * (1 + r ^ ((b : ℝ) / 3)))) *
                ((1 + r ^ b) ^ 2 / (1 - r ^ b) ^ 2) * (ρ / 2 * (1 - r) / (1 - r ^ n)) ^ 2) /
              (1 + ((1 - r ^ b) * (1 - r ^ ((b : ℝ) / 3)) / ((1 + r ^ b) * (1 + r ^ ((b : ℝ) / 3)))) *
                ((1 + r) ^ 2 / (1 - r) ^ 2) * (ρ / 2 * (1 - r) / (1 - r ^ n)) ^ 2))) := by
        set κ := (1 - r ^ b) * (1 - r ^ ((b : ℝ) / 3)) / ((1 + r ^ b) * (1 + r ^ ((b : ℝ) / 3)))
        set u0 := ρ / 2 * (1 - r) / (1 - r ^ n)
        have hrb_gt : 1 - r < 1 - r ^ b := by linarith [pow_lt_pow_right_of_lt_one₀ hrp hr1 (by omega : 1 < b)]
        have hfrac_mono : ∀ t1 t2 : ℝ, 0 ≤ t1 → t1 ≤ t2 →
            (1 + κ * ((1 + r ^ b) ^ 2 / (1 - r ^ b) ^ 2) * t2) / (1 + κ * ((1 + r) ^ 2 / (1 - r) ^ 2) * t2) ≤
            (1 + κ * ((1 + r ^ b) ^ 2 / (1 - r ^ b) ^ 2) * t1) / (1 + κ * ((1 + r) ^ 2 / (1 - r) ^ 2) * t1) := fun t1 t2 ht1 h12 => by
          have hκp : 0 < κ := by
            dsimp [κ]
            exact div_pos (mul_pos (sub_pos.mpr (pow_lt_one₀ hrp.le hr1 (by omega))) (sub_pos.mpr (rpow_lt_one hrp.le hr1 (by positivity)))) (by positivity)
          have hxlt : (1 + r ^ b) ^ 2 / (1 - r ^ b) ^ 2 ≤ (1 + r) ^ 2 / (1 - r) ^ 2 := by
            have h1 : 1 + r ^ b ≤ 1 + r := by linarith [pow_le_pow_of_le_one hrp.le hr1.le (by omega : 1 ≤ b)]
            have h2 : (1 + r ^ b) ^ 2 ≤ (1 + r) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
            have h3 : (1 - r) ^ 2 ≤ (1 - r ^ b) ^ 2 := pow_le_pow_left₀ h1r.le hrb_gt.le 2
            exact div_le_div₀ (by positivity) h2 (by positivity) h3
          have ht2p : 0 < 1 + κ * ((1 + r) ^ 2 / (1 - r) ^ 2) * t2 := add_pos_of_pos_of_nonneg one_pos (by have : 0 ≤ t2 := le_trans ht1 h12; positivity)
          have ht1p : 0 < 1 + κ * ((1 + r) ^ 2 / (1 - r) ^ 2) * t1 := add_pos_of_pos_of_nonneg one_pos (by positivity)
          rw [div_le_div_iff₀ ht2p ht1p]
          have hdiff : 0 ≤ κ * (t2 - t1) * ((1 + r) ^ 2 / (1 - r) ^ 2 - (1 + r ^ b) ^ 2 / (1 - r ^ b) ^ 2) :=
            mul_nonneg (mul_nonneg hκp.le (sub_nonneg.mpr h12)) (sub_nonneg.mpr hxlt)
          linarith
        have hθ_ge : u0 ≤ |θ| / 2 := by
          dsimp [u0]
          have : ρ ≤ |θ| * (1 - r ^ n) / (1 - r) := min_le_left _ _
          have := mul_le_mul_of_nonneg_right this (div_nonneg h1r.le (by positivity : 0 ≤ 2 * (1 - r ^ n)))
          field_simp [h1r.ne', h1rn.ne'] at this ⊢; linarith
        by_cases hlt : |θ| < π
        · have hs := leIneqSineSum (a := a) hb_ge2 hrp hr1 θ hlt
          have htan_ge : u0 ^ 2 ≤ tan (θ / 2) ^ 2 := by
            have htan_abs : |θ| / 2 ≤ |tan (θ / 2)| := by
              have hpos : 0 ≤ |θ| / 2 := by positivity
              have hpi2 : |θ| / 2 < π / 2 := by linarith
              rw [show |tan (θ / 2)| = tan (|θ| / 2) by
                rcases le_or_gt 0 θ with h | h
                · rw [abs_of_nonneg h, abs_of_nonneg (tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by rw [abs_of_nonneg h] at hpi2; linarith))]
                · rw [abs_of_neg h, show -θ / 2 = -(θ / 2) by ring, tan_neg, abs_of_neg (by
                    have hpos_t : 0 < tan (-θ / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by rw [abs_of_neg h] at hpi2; linarith)
                    rw [show -θ / 2 = -(θ / 2) by ring, tan_neg] at hpos_t
                    linarith)]]
              exact le_tan hpos hpi2
            have := pow_le_pow_left₀ (by positivity) (le_trans hθ_ge htan_abs) 2
            rwa [sq_abs] at this
          have hm := sqrt_le_sqrt (hfrac_mono (u0 ^ 2) (tan (θ / 2) ^ 2) (sq_nonneg _) htan_ge)
          have hsub_le := sub_le_sub_left hm 1
          have hmul_le := mul_le_mul_of_nonneg_left hsub_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (div_nonneg (sub_nonneg.mpr (pow_le_one₀ (n := b) hrp.le hr1.le)) h1r.le))
          linarith [hs, hmul_le]
        · have heq_pi : |θ| = π := le_antisymm hθ (not_lt.mp hlt)
          have hcont : Continuous fun t : ℝ => ∑ m ∈ Finset.Icc a (a + b - 1), r ^ (m - a) * sin ((m : ℝ) * t / 2) ^ 2 := by fun_prop
          have ht_l : Tendsto (fun t : ℝ => ∑ m ∈ Finset.Icc a (a + b - 1), r ^ (m - a) * sin ((m : ℝ) * t / 2) ^ 2) (𝓝[<] θ)
              (𝓝 (∑ m ∈ Finset.Icc a (a + b - 1), r ^ (m - a) * sin ((m : ℝ) * θ / 2) ^ 2)) := hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ s in 𝓝[<] π, (1 / 2 : ℝ) * ((1 - r ^ b) / (1 - r)) *
              (1 - √((1 + κ * ((1 + r ^ b) ^ 2 / (1 - r ^ b) ^ 2) * u0 ^ 2) / (1 + κ * ((1 + r) ^ 2 / (1 - r) ^ 2) * u0 ^ 2))) ≤
              ∑ m ∈ Finset.Icc a (a + b - 1), r ^ (m - a) * sin ((m : ℝ) * s / 2) ^ 2 := by
            have hu0_lt : 2 * u0 < π := by
              have h1 : 1 - r ≤ 1 - r ^ n := by linarith [pow_le_pow_of_le_one hrp.le hr1.le (by omega : 1 ≤ n)]
              have h2 : (1 - r) / (1 - r ^ n) ≤ 1 := (div_le_one h1rn).mpr h1
              have h3 : 2 * u0 = ρ * ((1 - r) / (1 - r ^ n)) := by dsimp [u0]; ring
              nlinarith [pi_gt_three]
            filter_upwards [Ioo_mem_nhdsLT hu0_lt] with s hs
            have hs_pos : 0 < s := by
              have hu0_pos : 0 < u0 := by dsimp [u0]; positivity
              linarith [hs.1]
            have hss := leIneqSineSum (a := a) hb_ge2 hrp hr1 s (by rw [abs_of_pos hs_pos]; exact hs.2)
            have htan_ge : u0 ^ 2 ≤ tan (s / 2) ^ 2 := by
              have h1 := le_tan (by linarith : 0 ≤ s / 2) (by linarith [hs.2] : s / 2 < π / 2)
              have h2 : u0 ≤ tan (s / 2) := le_trans (by linarith [hs.1]) h1
              exact pow_le_pow_left₀ (by positivity) h2 2
            have hm := sqrt_le_sqrt (hfrac_mono (u0 ^ 2) (tan (s / 2) ^ 2) (sq_nonneg _) htan_ge)
            have hsub_le := sub_le_sub_left hm 1
            have hmul_le := mul_le_mul_of_nonneg_left hsub_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (div_nonneg (sub_nonneg.mpr (pow_le_one₀ (n := b) hrp.le hr1.le)) h1r.le))
            linarith [hss, hmul_le]
          have hlim : Tendsto (fun s : ℝ => ∑ m ∈ Finset.Icc a (a + b - 1), r ^ (m - a) * sin ((m : ℝ) * s / 2) ^ 2) (𝓝[<] π)
              (𝓝 (∑ m ∈ Finset.Icc a (a + b - 1), r ^ (m - a) * sin ((m : ℝ) * θ / 2) ^ 2)) := by
            have hsame : ∑ m ∈ Finset.Icc a (a + b - 1), r ^ (m - a) * sin ((m : ℝ) * π / 2) ^ 2 =
                ∑ m ∈ Finset.Icc a (a + b - 1), r ^ (m - a) * sin ((m : ℝ) * θ / 2) ^ 2 :=
              Finset.sum_congr rfl fun m _ => by
                rcases (abs_eq pi_pos.le).mp heq_pi with rfl | rfl
                · rfl
                · simp only [mul_neg, neg_div, sin_neg, neg_sq]
            rw [← hsame]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          exact ge_of_tendsto hlim hev
      set κ := (1 - r ^ b) * (1 - r ^ ((b : ℝ) / 3)) / ((1 + r ^ b) * (1 + r ^ ((b : ℝ) / 3)))
      set c := κ * (1 + r) ^ 2 / (4 * (1 - r ^ n) ^ 2)
      set x := (1 - r) ^ 2 * (1 + r ^ b) ^ 2 / ((1 + r) ^ 2 * (1 - r ^ b) ^ 2) * ρ ^ 2
      set y := ρ ^ 2
      have hrb_gt : 1 - r < 1 - r ^ b := by linarith [pow_lt_pow_right_of_lt_one₀ hrp hr1 (by omega : 1 < b)]
      have hc0 : 0 < c := by
        dsimp [c, κ]
        exact div_pos (mul_pos (div_pos (mul_pos (sub_pos.mpr (pow_lt_one₀ hrp.le hr1 (by omega))) (sub_pos.mpr (rpow_lt_one hrp.le hr1 (by positivity)))) (by positivity)) (by positivity)) (by positivity)
      have hc1 : c ≤ 1 := by
        have h1 : (1 + r) ^ 2 ≤ 4 := by nlinarith
        have h2 : 1 - r ^ b ≤ 1 - r ^ n := by linarith [pow_le_pow_of_le_one hrp.le hr1.le (by omega : b ≤ n)]
        have h3 : 1 - r ^ ((b : ℝ) / 3) ≤ 1 - r ^ n := by
          rw [← rpow_natCast r n]
          have hbn : (b : ℝ) / 3 ≤ n := by
            have : (b : ℝ) ≤ 3 * n := by exact_mod_cast (by omega : b ≤ 3 * n)
            linarith
          linarith [rpow_le_rpow_of_exponent_ge hrp hr1.le hbn]
        have h4 : (1 + r ^ b) * (1 + r ^ ((b : ℝ) / 3)) ≥ 1 := by nlinarith [pow_nonneg hrp.le b, rpow_nonneg hrp.le ((b : ℝ) / 3)]
        have hm := mul_le_mul h2 h3 (sub_nonneg.mpr (rpow_le_one hrp.le hr1.le (by positivity))) h1rn.le
        have h1_4 : (1 + r) ^ 2 * ((1 - r ^ b) * (1 - r ^ ((b : ℝ) / 3))) ≤ 4 * ((1 - r ^ n) * (1 - r ^ n)) :=
          mul_le_mul h1 hm (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hrp.le hr1.le)) (sub_nonneg.mpr (rpow_le_one hrp.le hr1.le (by positivity)))) (by norm_num)
        have h4_le : 4 * (1 - r ^ n) ^ 2 ≤ 4 * (1 - r ^ n) ^ 2 * ((1 + r ^ b) * (1 + r ^ ((b : ℝ) / 3))) :=
          le_mul_of_one_le_right (by positivity) h4
        have heq_c : c = ((1 + r) ^ 2 * ((1 - r ^ b) * (1 - r ^ ((b : ℝ) / 3)))) / (4 * (1 - r ^ n) ^ 2 * ((1 + r ^ b) * (1 + r ^ ((b : ℝ) / 3)))) := by
          dsimp only [c, κ]
          field_simp [(by positivity : (1 + r ^ b) * (1 + r ^ ((b : ℝ) / 3)) ≠ 0), h1rn.ne']
        rw [heq_c, div_le_one (by positivity)]; linarith
      have hx_le_y : x ≤ y := by
        dsimp [x, y]
        have : (1 - r) ^ 2 * (1 + r ^ b) ^ 2 / ((1 + r) ^ 2 * (1 - r ^ b) ^ 2) ≤ 1 := by
          have hd_pos : 0 < (1 + r) ^ 2 * (1 - r ^ b) ^ 2 :=
            mul_pos (pow_pos (by positivity) 2) (pow_pos (sub_pos.mpr (pow_lt_one₀ hrp.le hr1 (by omega))) 2)
          rw [div_le_one hd_pos]
          have h1 : (1 + r ^ b) ^ 2 ≤ (1 + r) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith [pow_le_pow_of_le_one hrp.le hr1.le (by omega : 1 ≤ b)]) 2
          have h2 : (1 - r) ^ 2 ≤ (1 - r ^ b) ^ 2 := pow_le_pow_left₀ h1r.le hrb_gt.le 2
          nlinarith
        nlinarith [sq_nonneg ρ]
      have hsqrt_c : c * (1 - √((1 + x) / (1 + y))) ≤ 1 - √((1 + c * x) / (1 + c * y)) := by
        set S := √((1 + x) / (1 + y))
        set T := √((1 + c * x) / (1 + c * y))
        have hS2 : S ^ 2 = (1 + x) / (1 + y) := sq_sqrt (by dsimp [x]; positivity)
        have hT2 : T ^ 2 = (1 + c * x) / (1 + c * y) := sq_sqrt (by dsimp [x]; positivity)
        have hS_sub : 1 - S = (y - x) / ((1 + y) * (1 + S)) := by
          rw [eq_div_iff (by positivity)]
          have hxy : (1 + y) * S ^ 2 = 1 + x := by rw [hS2]; field_simp [(by positivity : 1 + y ≠ 0)]
          nlinarith [hxy]
        have hT_sub : 1 - T = c * (y - x) / ((1 + c * y) * (1 + T)) := by
          rw [eq_div_iff (by positivity)]
          have hxy : (1 + c * y) * T ^ 2 = 1 + c * x := by rw [hT2]; field_simp [(by positivity : 1 + c * y ≠ 0)]
          nlinarith [hxy]
        have hT_le : (1 + c * y) * (1 + T) ≤ (1 + y) * (1 + S) := by
          have h1' : 1 + c * y ≤ 1 + y := by nlinarith [sq_nonneg ρ]
          have h2' : (1 + c * y) * T ≤ (1 + y) * S := by
            apply le_of_sq_le_sq _ (by positivity)
            rw [mul_pow, mul_pow, hT2, hS2,
              show (1 + c * y) ^ 2 * ((1 + c * x) / (1 + c * y)) = (1 + c * y) * (1 + c * x) by field_simp [(by positivity : 1 + c * y ≠ 0)],
              show (1 + y) ^ 2 * ((1 + x) / (1 + y)) = (1 + y) * (1 + x) by field_simp [(by positivity : 1 + y ≠ 0)]]
            have hx0 : 0 ≤ x := by dsimp [x]; positivity
            have hy0 : 0 ≤ y := by dsimp [y]; positivity
            have hcx : 0 ≤ (1 - c) * (x + y + (1 + c) * x * y) := by
              exact mul_nonneg (sub_nonneg.mpr hc1) (by positivity)
            linarith
          linarith
        rw [hT_sub, hS_sub, mul_div_assoc']
        exact div_le_div_of_nonneg_left (by nlinarith) (by positivity) hT_le
      obtain ⟨hx_ub, hfac_lb, hsub1⟩ := leIneqTails1_params hn hr0 hr1 hρ_lo hρ_hi hj0_le hb_ge2
      have hh_nn : 0 ≤ 1 - √((1 + 1e-4) / (1 + ρ ^ 2)) := by
        rw [sub_nonneg]; rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt (by rw [div_le_one (by positivity)]; nlinarith)
      have hh_le : 1 - √((1 + 1e-4) / (1 + ρ ^ 2)) ≤ 1 - √((1 + x) / (1 + y)) := by
        have : (1 + x) / (1 + y) ≤ (1 + 1e-4) / (1 + ρ ^ 2) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith [sqrt_le_sqrt this]
      have harg_eq : (1 + (1 - r ^ b) * (1 - r ^ ((b : ℝ) / 3)) / ((1 + r ^ b) * (1 + r ^ ((b : ℝ) / 3))) *
            ((1 + r ^ b) ^ 2 / (1 - r ^ b) ^ 2) * (ρ / 2 * (1 - r) / (1 - r ^ n)) ^ 2) /
          (1 + (1 - r ^ b) * (1 - r ^ ((b : ℝ) / 3)) / ((1 + r ^ b) * (1 + r ^ ((b : ℝ) / 3))) *
            ((1 + r) ^ 2 / (1 - r) ^ 2) * (ρ / 2 * (1 - r) / (1 - r ^ n)) ^ 2) =
          (1 + c * x) / (1 + c * y) := by
        dsimp [c, κ, x, y]
        field_simp [h1r.ne', h1rn.ne', (sub_pos.mpr (pow_lt_one₀ (n := b) hrp.le hr1 (by omega))).ne', (by positivity : 1 + r ≠ 0), (by positivity : 1 + r ^ b ≠ 0), (by positivity : 1 + r ^ ((b : ℝ) / 3) ≠ 0)]
        ring
      rw [harg_eq] at hsin_lb
      have h1rn12_nn : 0 ≤ (1 - r ^ ((n : ℝ) / 12)) / (1 - r) :=
        div_nonneg (sub_pos.mpr (rpow_lt_one hrp.le hr1 (show 0 < (n : ℝ) / 12 by positivity))).le h1r.le
      have h1rb_nn : 0 ≤ (1 - r ^ b) / (1 - r) :=
        div_nonneg (sub_pos.mpr (pow_lt_one₀ (n := b) hrp.le hr1 (by omega))).le h1r.le
      calc phiStar n r ρ
          = (5 / 12 : ℝ) * ((1 - r ^ ((n : ℝ) / 12)) / (1 - r)) * (1 - √((1 + 1e-4) / (1 + ρ ^ 2))) := by dsimp [phiStar]; ring
        _ ≤ (((b : ℝ) / n) ^ 3 * (r ^ a / (1 + r ^ (2 * a))) * ((1 + r) ^ 2 / 4)) * ((1 - r ^ ((n : ℝ) / 12)) / (1 - r)) * (1 - √((1 + x) / (1 + y))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfac_lb h1rn12_nn) hh_le hh_nn
              (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by positivity)) h1rn12_nn)
        _ = (r ^ a / (1 + r ^ (2 * a))) * ((b : ℝ) ^ 3 / n ^ 3 * ((1 + r) ^ 2 / 4) * ((1 - r ^ ((n : ℝ) / 12)) / (1 - r))) * (1 - √((1 + x) / (1 + y))) := by ring
        _ ≤ (r ^ a / (1 + r ^ (2 * a))) * (((1 - r ^ b) / (1 - r)) * c) * (1 - √((1 + x) / (1 + y))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub1 (by positivity)) (le_trans hh_nn hh_le)
        _ = (2 * r ^ a / (1 + r ^ (2 * a))) * ((1 / 2 : ℝ) * ((1 - r ^ b) / (1 - r)) * (c * (1 - √((1 + x) / (1 + y))))) := by ring
        _ ≤ (2 * r ^ a / (1 + r ^ (2 * a))) * ((1 / 2 : ℝ) * ((1 - r ^ b) / (1 - r)) * (1 - √((1 + c * x) / (1 + c * y)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_c (mul_nonneg (by norm_num) h1rb_nn)) (by positivity)
        _ ≤ (2 * r ^ a / (1 + r ^ (2 * a))) * ∑ m ∈ Finset.Icc a (a + b - 1), r ^ (m - a) * sin ((m : ℝ) * θ / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hsin_lb (by positivity)
    calc _ ≤ ∏ m ∈ Finset.Icc a (a + b - 1), ‖1 + ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ m + ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m)) := h1
      _ ≤ exp (-(2 * r ^ a / (1 + r ^ (2 * a))) * ∑ m ∈ Finset.Icc a (a + b - 1), r ^ (m - a) * sin ((m : ℝ) * θ / 2) ^ 2) := h2
      _ ≤ exp (-phiStar n r ρ) := exp_le_exp.mpr (by linarith [hexp_ge])
  have hj0_l : 6 * j + 2 ≤ n := le_trans (by omega) hj0_le
  refine ⟨?_, ?_, ?_⟩
  · have hD := norm_polyD_P_le_tildeD_prod n j r hrp.le θ hj0_l
    rw [div_le_iff₀ (tildeD_evalR_pos n j (by omega) hrp hr1)]
    exact le_trans hD (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hprod_bound (tildeD_evalR_pos n j (by omega) hrp hr1).le)
  · have hE := norm_polyE_P_le_tildeE_prod n j r hrp.le θ hj0_l
    rw [div_le_iff₀ (tildeE_evalR_pos n j (by omega) hrp hr1)]
    exact le_trans hE (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hprod_bound (tildeE_evalR_pos n j (by omega) hrp hr1).le)
  · have hF := norm_polyF_P_le_tildeF_prod n j r hrp.le θ hj0_l
    have hFp : 0 < tildeF n j r := by rw [tildeF, if_pos (by omega)]; exact mul_pos (pow_pos hrp _) (tildeE_evalR_pos n j (by omega) hrp hr1)
    rw [div_le_iff₀ hFp]
    exact le_trans hF (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hprod_bound hFp.le)
private lemma leTailMono {n : ℕ} (hn : 7000 < n) {r : ℝ} (hr0 : r0 n < r) (hr1 : r < 1) :
    ((1 - r ^ n) / (1 - r)) ^ (3 / 2 : ℝ) * exp (-phiStar n r (3 / 2)) ≤
      ((1 - (r0 n) ^ n) / (1 - r0 n)) ^ (3 / 2 : ℝ) * exp (-phiStar n (r0 n) (3 / 2)) ∧
    ∀ ρ : ℝ, 1 / 3 ≤ ρ → ρ ≤ 3 / 2 →
      ((1 - r ^ n) / (1 - r)) ^ (1 / 2 : ℝ) * exp (-phiStar n r ρ) ≤
        ((1 - (r0 n) ^ n) / (1 - r0 n)) ^ (1 / 2 : ℝ) * exp (-phiStar n (r0 n) ρ) := by
  have hmono : ∀ (p c_lo : ℝ), 0 < p → p ≤ (24 : ℝ) * c_lo → ∀ ρ : ℝ, c_lo ≤ (5 / 12 : ℝ) * (1 - √((1 + 1e-4) / (1 + ρ ^ 2))) →
      AntitoneOn (fun s : ℝ => log (((1 - s ^ n) / (1 - s)) ^ p * exp (-phiStar n s ρ))) (Set.Ico (r0 n) 1) := fun p c_lo hp hpc ρ hcρ => by
    have hd : ∀ s ∈ Set.Ico (r0 n) 1,
        HasDerivAt (fun t : ℝ => p * log ((1 - t ^ n) / (1 - t)) - phiStar n t ρ)
          (p * (deriv (fun t : ℝ => (1 - t ^ n) / (1 - t)) s / ((1 - s ^ n) / (1 - s))) -
            (5 / 12 : ℝ) * (1 - √((1 + 1e-4) / (1 + ρ ^ 2))) * deriv (fun t : ℝ => (1 - t ^ ((n : ℝ) / 12)) / (1 - t)) s) s := fun s hs => by
      have hs0 : 0 < s := lt_of_lt_of_le (r0_pos n) hs.1
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      have h1sn : 0 < 1 - s ^ n := sub_pos.mpr (pow_lt_one₀ hs0.le hs.2 (by omega))
      have hd1 : DifferentiableAt ℝ (fun t : ℝ => (1 - t ^ n) / (1 - t)) s :=
        ((differentiableAt_const _).sub (differentiableAt_pow n)).div ((differentiableAt_const _).sub differentiableAt_id) h1s.ne'
      have hd2 : DifferentiableAt ℝ (fun t : ℝ => (1 - t ^ ((n : ℝ) / 12)) / (1 - t)) s :=
        ((differentiableAt_const _).sub ((differentiableAt_id).rpow_const (Or.inl hs0.ne'))).div ((differentiableAt_const _).sub differentiableAt_id) h1s.ne'
      exact ((hd1.hasDerivAt.log (div_pos h1sn h1s).ne').const_mul p).sub (hd2.hasDerivAt.const_mul _)
    have hlog_eq : ∀ s ∈ Set.Ico (r0 n) 1,
        log (((1 - s ^ n) / (1 - s)) ^ p * exp (-phiStar n s ρ)) = p * log ((1 - s ^ n) / (1 - s)) - phiStar n s ρ := fun s hs => by
      have hs0 : 0 < s := lt_of_lt_of_le (r0_pos n) hs.1
      have hqp : 0 < (1 - s ^ n) / (1 - s) := div_pos (sub_pos.mpr (pow_lt_one₀ hs0.le hs.2 (by omega))) (sub_pos.mpr hs.2)
      rw [log_mul (rpow_pos_of_pos hqp p).ne' (exp_pos _).ne', log_rpow hqp, log_exp]; ring
    refine (antitoneOn_of_deriv_nonpos (convex_Ico (r0 n) 1)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (by rw [interior_Ico] at hs; exact ⟨hs.1.le, hs.2⟩)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Ico] at hs
        have hs' : s ∈ Set.Ico (r0 n) 1 := ⟨hs.1.le, hs.2⟩
        have hs0 : 0 < s := lt_of_lt_of_le (r0_pos n) hs'.1
        rw [(hd s hs').deriv]
        have hd_n := leRDerivative1 n (by omega) hs0 hs.2
        have hr_12 := leRRational1 n (by omega) hs.1 hs.2
        have h1s : 0 < 1 - s := sub_pos.mpr hs.2
        have h1sn : 0 < 1 - s ^ n := sub_pos.mpr (pow_lt_one₀ hs0.le hs.2 (by omega))
        have hqp : 0 < (1 - s ^ n) / (1 - s) := div_pos h1sn h1s
        have h12_d : 24 * ((1 - s ^ n) / (1 - s)) ≤ deriv (fun t : ℝ => (1 - t ^ ((n : ℝ) / 12)) / (1 - t)) s := by
          have hp_ge1 : (1 : ℝ) ≤ (n : ℝ) / 12 := by
            have h12n : (12 : ℝ) ≤ n := by exact_mod_cast (by omega : 12 ≤ n)
            linarith
          set p : ℝ := (n : ℝ) / 12
          have hderiv_eq : deriv (fun t : ℝ => (1 - t ^ p) / (1 - t)) s = ((1 - s ^ p) - p * s ^ (p - 1) * (1 - s)) / (1 - s) ^ 2 := by
            have h1 := (((hasDerivAt_id s).rpow_const (p := p) (Or.inl hs0.ne')).const_sub 1).div
              ((hasDerivAt_id s).const_sub 1) h1s.ne'
            exact (h1.congr_deriv (by simp only [id_eq]; ring)).deriv
          rw [hderiv_eq]
          have hsinh_ge : ∀ t : ℝ, 0 ≤ t → p * sinh t ≤ sinh (p * t) := fun t ht0 => by
            have hfd : ∀ u : ℝ, HasDerivAt (fun v => sinh (p * v) - p * sinh v) (p * (cosh (p * u) - cosh u)) u := fun u => by
              have ha := (Real.hasDerivAt_sinh (p * u)).comp u ((hasDerivAt_id u).const_mul p)
              have hb := (Real.hasDerivAt_sinh u).const_mul p
              exact (ha.sub hb).congr_deriv (by ring)
            have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun u _ => (hfd u).continuousAt.continuousWithinAt)
              (fun u _ => (hfd u).differentiableAt.differentiableWithinAt) (fun u hu => by
                rw [interior_Ici] at hu; rw [(hfd u).deriv]
                have hcle : cosh u ≤ cosh (p * u) := by
                  have hpu : u ≤ p * u := le_mul_of_one_le_left hu.le hp_ge1
                  rw [cosh_le_cosh, abs_of_pos hu, abs_of_pos (lt_of_lt_of_le hu hpu)]
                  exact hpu
                exact mul_nonneg (by linarith) (by linarith))
            have h0 := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht0) ht0
            simp at h0; linarith
          have hreal_bd : (1 - s ^ p) * (1 - s ^ ((p - 1) / 2)) ≤ (1 - s ^ p) - p * s ^ (p - 1) * (1 - s) := by
            set t : ℝ := -log s / 2
            have ht0 : 0 ≤ t := by dsimp [t]; linarith [log_neg hs0 hs.2]
            have hsh := hsinh_ge t ht0
            have hsr : ∀ u : ℝ, s ^ u = exp (-2 * u * t) := fun u => by dsimp [t]; rw [rpow_def_of_pos hs0]; congr 1; ring
            have he1 : 2 * s ^ ((p - 1) / 2) * sinh (p * t) = s ^ ((p - 1) / 2) * (exp (p * t) - exp (-p * t)) := by rw [sinh_eq]; ring
            have hlhs : p * s ^ (p - 1) * (1 - s) = 2 * s ^ (p - 1 / 2) * (p * sinh t) := by
              rw [sinh_eq, hsr (p - 1), hsr (p - 1 / 2)]
              nth_rw 1 [show s = exp (-2 * 1 * t) by simpa using hsr 1]
              have ha : exp (-2 * (p - 1) * t) = exp (-2 * (p - 1 / 2) * t) * exp t := by rw [← exp_add]; congr 1; ring
              have hb : exp (-2 * (p - 1) * t) * exp (-2 * 1 * t) = exp (-2 * (p - 1 / 2) * t) * exp (-t) := by rw [← exp_add, ← exp_add]; congr 1; ring
              rw [mul_sub (p * exp _), mul_one, mul_assoc p, hb, ha]; ring
            have hrhs : s ^ ((p - 1) / 2) * (1 - s ^ p) = 2 * s ^ (p - 1 / 2) * sinh (p * t) := by
              rw [sinh_eq, hsr ((p - 1) / 2), hsr p, hsr (p - 1 / 2)]
              have ha : exp (-2 * ((p - 1) / 2) * t) = exp (-2 * (p - 1 / 2) * t) * exp (p * t) := by rw [← exp_add]; congr 1; ring
              have hb : exp (-2 * ((p - 1) / 2) * t) * exp (-2 * p * t) = exp (-2 * (p - 1 / 2) * t) * exp (-(p * t)) := by rw [← exp_add, ← exp_add]; congr 1; ring
              rw [mul_sub, mul_one, hb, ha]; ring
            have hmul := mul_le_mul_of_nonneg_left hsh (by positivity : 0 ≤ 2 * s ^ (p - 1 / 2))
            linarith [hlhs, hrhs, hmul]
          have h1 : (1 - s ^ p) * (1 - s ^ ((p - 1) / 2)) / (1 - s) ^ 2 ≤ ((1 - s ^ p) - p * s ^ (p - 1) * (1 - s)) / (1 - s) ^ 2 :=
            div_le_div_of_nonneg_right hreal_bd (by positivity)
          have h2 : 24 * ((1 - s ^ n) / (1 - s)) ≤ (1 - s ^ p) * (1 - s ^ ((p - 1) / 2)) / (1 - s) ^ 2 := by
            rw [show ((n : ℝ) - 12) / 24 = (p - 1) / 2 by dsimp [p]; ring] at hr_12
            have := mul_le_mul_of_nonneg_right hr_12 (div_nonneg h1sn.le h1s.le)
            have heq1 : (1 - s ^ p) * (1 - s ^ ((p - 1) / 2)) / ((1 - s) * (1 - s ^ n)) * ((1 - s ^ n) / (1 - s)) =
                (1 - s ^ p) * (1 - s ^ ((p - 1) / 2)) / (1 - s) ^ 2 := by field_simp [h1s.ne', h1sn.ne']
            rw [heq1] at this; exact this
          exact le_trans h2 h1
        have hlog_d : deriv (fun t : ℝ => (1 - t ^ n) / (1 - t)) s / ((1 - s ^ n) / (1 - s)) ≤ (1 - s ^ n) / (1 - s) := by
          have hderiv_eq : deriv (fun t : ℝ => (1 - t ^ n) / (1 - t)) s = ((1 - s ^ n) - n * s ^ (n - 1) * (1 - s)) / (1 - s) ^ 2 := by
            have h1 := ((hasDerivAt_pow n s).const_sub 1).div ((hasDerivAt_id s).const_sub 1) h1s.ne'
            exact (h1.congr_deriv (by simp only [id_eq]; ring)).deriv
          rw [hderiv_eq, div_le_iff₀ hqp]
          have heq : (1 - s ^ n) / (1 - s) * ((1 - s ^ n) / (1 - s)) = (1 - s ^ n) ^ 2 / (1 - s) ^ 2 := by rw [← sq, div_pow]
          rw [heq]; exact hd_n.2
        have h1' : p * (deriv (fun t : ℝ => (1 - t ^ n) / (1 - t)) s / ((1 - s ^ n) / (1 - s))) ≤ p * ((1 - s ^ n) / (1 - s)) :=
          mul_le_mul_of_nonneg_left hlog_d hp.le
        have h2' : 24 * c_lo * ((1 - s ^ n) / (1 - s)) ≤ (5 / 12 : ℝ) * (1 - √((1 + 1e-4) / (1 + ρ ^ 2))) * deriv (fun t : ℝ => (1 - t ^ ((n : ℝ) / 12)) / (1 - t)) s := by
          have hc0 : 0 ≤ c_lo := by linarith
          calc 24 * c_lo * ((1 - s ^ n) / (1 - s)) = c_lo * (24 * ((1 - s ^ n) / (1 - s))) := by ring
            _ ≤ ((5 / 12 : ℝ) * (1 - √((1 + 1e-4) / (1 + ρ ^ 2)))) * deriv (fun t : ℝ => (1 - t ^ ((n : ℝ) / 12)) / (1 - t)) s :=
              mul_le_mul hcρ h12_d (by positivity) (le_trans hc0 hcρ)
        linarith [h1', h2', mul_le_mul_of_nonneg_right hpc hqp.le])).congr fun s hs => (hlog_eq s hs).symm
  have h1 : AntitoneOn (fun s : ℝ => log (((1 - s ^ n) / (1 - s)) ^ (3 / 2 : ℝ) * exp (-phiStar n s (3 / 2)))) (Set.Ico (r0 n) 1) :=
    hmono (3 / 2) (1 / 6) (by norm_num) (by norm_num) (3 / 2) (by
      have : √((1 + 1e-4) / (1 + (3 / 2 : ℝ) ^ 2)) ≤ 0.6 := by
        have : (1 + 1e-4) / (1 + (3 / 2 : ℝ) ^ 2) ≤ (0.6 : ℝ) ^ 2 := by norm_num
        nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ (1 + 1e-4) / (1 + (3 / 2 : ℝ) ^ 2)), sqrt_nonneg ((1 + 1e-4) / (1 + (3 / 2 : ℝ) ^ 2))]
      linarith)
  constructor
  · have hle := h1 ⟨le_rfl, r0_lt_one (by omega)⟩ ⟨hr0.le, hr1⟩ hr0.le
    have hqp_pos : 0 < (1 - r0 n ^ n) / (1 - r0 n) :=
      div_pos (sub_pos.mpr (pow_lt_one₀ (r0_pos n).le (r0_lt_one (by omega)) (by omega))) (sub_pos.mpr (r0_lt_one (by omega)))
    have hqp_r : 0 < (1 - r ^ n) / (1 - r) :=
      div_pos (sub_pos.mpr (pow_lt_one₀ (lt_trans (r0_pos n) hr0).le hr1 (by omega))) (sub_pos.mpr hr1)
    exact (log_le_log_iff (by positivity) (by positivity)).mp hle
  · intro ρ hρ0 hρ1
    have h2 : AntitoneOn (fun s : ℝ => log (((1 - s ^ n) / (1 - s)) ^ (1 / 2 : ℝ) * exp (-phiStar n s ρ))) (Set.Ico (r0 n) 1) :=
      hmono (1 / 2) (1 / 48) (by norm_num) (by norm_num) ρ (by
        have hsq : √((1 + 1e-4) / (1 + ρ ^ 2)) ≤ 0.95 := by
          have h1' : (1 + 1e-4) / (1 + ρ ^ 2) ≤ (1 + 1e-4) / (1 + (1 / 3 : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
          have h2' : (1 + 1e-4) / (1 + (1 / 3 : ℝ) ^ 2) ≤ (0.95 : ℝ) ^ 2 := by norm_num
          nlinarith [sq_sqrt (by positivity : (0 : ℝ) ≤ (1 + 1e-4) / (1 + ρ ^ 2)), sqrt_nonneg ((1 + 1e-4) / (1 + ρ ^ 2))]
        linarith)
    have := h2 ⟨le_rfl, r0_lt_one (by omega)⟩ ⟨hr0.le, hr1⟩ hr0.le
    have hqp_pos : 0 < (1 - r0 n ^ n) / (1 - r0 n) :=
      div_pos (sub_pos.mpr (pow_lt_one₀ (r0_pos n).le (r0_lt_one (by omega)) (by omega))) (sub_pos.mpr (r0_lt_one (by omega)))
    have hqp_r : 0 < (1 - r ^ n) / (1 - r) :=
      div_pos (sub_pos.mpr (pow_lt_one₀ (lt_trans (r0_pos n) hr0).le hr1 (by omega))) (sub_pos.mpr hr1)
    exact (log_le_log_iff (by positivity) (by positivity)).mp this
private lemma phiStar_7000_lb {n : ℕ} (hn : 7000 < n) {ρ : ℝ} (hρ0 : 1 / 3 ≤ ρ) :
    32.6 * (1 - √((1 + 1e-4) / (1 + ρ ^ 2))) ≤ phiStar n (r0 n) ρ := by
  have hrm : (0.987238 : ℝ) < r0 n := lt_trans (by norm_num) (lt_of_lt_of_le r0_7000_bounds.1 (r0_mono (by norm_num) hn.le))
  have hrp : 0 < r0 n := r0_pos n
  have h1rn : (5 / 12 : ℝ) * ((1 - (r0 n) ^ ((n : ℝ) / 12)) / (1 - r0 n)) ≥ 32.6 := by
    have hpow_le : (r0 n) ^ ((n : ℝ) / 12) ≤ (r0 7000) ^ ((7000 : ℝ) / 12) := by
      dsimp [r0]; rw [← exp_mul, ← exp_mul]; apply exp_le_exp.mpr
      have hn7 : (7000 : ℝ) < n := by exact_mod_cast hn
      have hsq : √(alpha / 7000) * 7000 ≤ √(alpha / n) * n := by
        have : (√(alpha / 7000) * 7000) ^ 2 ≤ (√(alpha / n) * n) ^ 2 := by
          rw [mul_pow, mul_pow, sq_sqrt (div_nonneg alpha_pos.le (by norm_num)), sq_sqrt (div_nonneg alpha_pos.le (by positivity))]
          field_simp [(by positivity : (n : ℝ) ≠ 0)]; nlinarith [alpha_pos]
        exact le_of_sq_le_sq this (mul_nonneg (sqrt_nonneg _) (by positivity))
      linarith
    have h70 : (r0 7000) ^ ((7000 : ℝ) / 12) ≤ 0.0006 := by
      dsimp [r0]; rw [← exp_mul]
      have harg : -√(alpha / 7000) * (7000 / 12) ≤ -7.45 := by
        have h1 : 0.01284 < √(alpha / 7000) := by
          have : (0.01284 : ℝ) ^ 2 < alpha / 7000 := by rw [lt_div_iff₀ (by norm_num)]; linarith [alpha_gt]
          nlinarith [sq_sqrt (by positivity : (0 : ℝ) ≤ alpha / 7000), sqrt_nonneg (alpha / 7000)]
        linarith
      calc _ ≤ exp (-7.45) := exp_le_exp.mpr harg
        _ ≤ 0.0006 := by
            rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
            have h1 := Real.sum_le_exp_of_nonneg (x := (7.45 : ℝ)) (by norm_num) 14
            have h2 : (1 / 0.0006 : ℝ) ≤ ∑ m ∈ Finset.range 14, (7.45 : ℝ) ^ m / m.factorial := by
              norm_num [Finset.sum_range_succ, Nat.factorial]
            linarith
    have h1r0_ub : 1 - r0 n ≤ 1 - r0 7000 := by linarith [r0_mono (by norm_num) hn.le]
    have h1r0_lt : 1 - r0 7000 < 0.012762 := by linarith [r0_7000_bounds.1]
    have hfrac : (1 - 0.0006 : ℝ) / 0.012762 ≤ (1 - (r0 n) ^ ((n : ℝ) / 12)) / (1 - r0 n) :=
      calc (1 - 0.0006 : ℝ) / 0.012762
          ≤ (1 - (r0 n) ^ ((n : ℝ) / 12)) / 0.012762 := div_le_div_of_nonneg_right (by linarith) (by norm_num)
        _ ≤ (1 - (r0 n) ^ ((n : ℝ) / 12)) / (1 - r0 n) := div_le_div_of_nonneg_left (by linarith) (sub_pos.mpr (r0_lt_one (by omega))) (by linarith)
    linarith [mul_le_mul_of_nonneg_left hfrac (by norm_num : (0 : ℝ) ≤ 5 / 12),
      (by norm_num : (32.6 : ℝ) ≤ (5 / 12) * ((1 - 0.0006) / 0.012762))]
  have hh_nn : 0 ≤ 1 - √((1 + 1e-4) / (1 + ρ ^ 2)) := by
    rw [sub_nonneg, show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt (by rw [div_le_one (by positivity)]; nlinarith)
  dsimp [phiStar]; nlinarith
set_option maxHeartbeats 400000 in
private lemma tail_integral_ub :
    ∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), exp (-(32.6 : ℝ) * (1 - √((1 + 1e-4) / (1 + ρ ^ 2)))) < 0.01818 := by
  set h : ℝ → ℝ := fun ρ => 1 - √((1 + 1e-4) / (1 + ρ ^ 2))
  set hp : ℝ → ℝ := fun t => √(1 + 1e-4) * t * (1 + t ^ 2) ^ (-(3 : ℝ) / 2)
  have hh_d1 : ∀ ρ : ℝ, HasDerivAt h (hp ρ) ρ := fun ρ => by
    have h1 : h = fun t => 1 - √(1 + 1e-4) * (1 + t ^ 2) ^ (-(1 : ℝ) / 2) := by
      ext t; dsimp [h]; rw [sqrt_div (by norm_num), sqrt_eq_rpow (1 + t ^ 2),
        show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, rpow_neg (by positivity), div_eq_mul_inv]
    rw [h1]
    have hd := ((hasDerivAt_const ρ (1 : ℝ)).add (hasDerivAt_pow 2 ρ)).rpow_const (p := -(1 : ℝ) / 2) (Or.inl (by positivity : (1 + ρ ^ 2 : ℝ) ≠ 0))
    exact ((hasDerivAt_const ρ (1 : ℝ)).sub (hd.const_mul (√(1 + 1e-4)))).congr_deriv (by
      dsimp [hp]; rw [show -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 by norm_num]; ring)
  have hh_d2 : ∀ ρ : ℝ, HasDerivAt hp (√(1 + 1e-4) * (1 - 2 * ρ ^ 2) * (1 + ρ ^ 2) ^ (-(5 : ℝ) / 2)) ρ := fun ρ => by
    have h1 := ((hasDerivAt_id ρ).const_mul (√(1 + 1e-4))).mul
      (((hasDerivAt_const ρ (1 : ℝ)).add (hasDerivAt_pow 2 ρ)).rpow_const (p := -(3 : ℝ) / 2) (Or.inl (by positivity : (1 + ρ ^ 2 : ℝ) ≠ 0)))
    refine h1.congr_deriv ?_
    have hr_sp : (1 + ρ ^ 2) ^ (-(3 : ℝ) / 2) = (1 + ρ ^ 2) * (1 + ρ ^ 2) ^ (-(5 : ℝ) / 2) := by
      rw [show -(3 : ℝ) / 2 = 1 + -(5 : ℝ) / 2 by norm_num, rpow_add (by positivity), rpow_one]
    simp only [Pi.add_apply, id_eq]
    rw [hr_sp, show -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 by norm_num]; ring
  have hhp_mono : MonotoneOn hp (Set.Icc (0 : ℝ) 0.707) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 0.707)
      (fun ρ _ => (hh_d2 ρ).continuousAt.continuousWithinAt)
      (fun ρ _ => (hh_d2 ρ).differentiableAt.differentiableWithinAt)
      (fun ρ hρ => by
        rw [interior_Icc] at hρ; rw [(hh_d2 ρ).deriv]
        exact mul_nonneg (mul_nonneg (sqrt_nonneg _) (by nlinarith [hρ.1, hρ.2])) (rpow_nonneg (by positivity) _))
  have htan_conv : ∀ t ∈ Set.Icc (0 : ℝ) 0.707, ∀ ρ ∈ Set.Icc (0 : ℝ) 0.707, h t + hp t * (ρ - t) ≤ h ρ := fun t ht ρ hρ => by
    have hd : ∀ s : ℝ, HasDerivAt (fun x => h x - (h t + hp t * (x - t))) (hp s - hp t) s := fun s =>
      ((hh_d1 s).sub ((hasDerivAt_const s (h t)).add (((hasDerivAt_id s).sub_const t).const_mul (hp t)))).congr_deriv (by ring)
    rcases le_or_gt t ρ with htr | hrt
    · have hm := monotoneOn_of_deriv_nonneg (convex_Icc t ρ)
        (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [interior_Icc] at hs; rw [(hd s).deriv]; linarith [hhp_mono ht ⟨by linarith [ht.1, hs.1], by linarith [hρ.2, hs.2]⟩ hs.1.le])
      have := hm (Set.left_mem_Icc.mpr htr) (Set.right_mem_Icc.mpr htr) htr; simp at this; linarith
    · have ha := antitoneOn_of_deriv_nonpos (convex_Icc ρ t)
        (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [interior_Icc] at hs; rw [(hd s).deriv]; linarith [hhp_mono ⟨by linarith [hρ.1, hs.1], by linarith [ht.2, hs.2]⟩ ht hs.2.le])
      have := ha (Set.left_mem_Icc.mpr hrt.le) (Set.right_mem_Icc.mpr hrt.le) hrt.le; simp at this; linarith
  have hconc : ConcaveOn ℝ (Set.Icc (0.708 : ℝ) 1.5) h :=
    concaveOn_of_deriv2_nonpos (convex_Icc 0.708 1.5) (fun ρ _ => (hh_d1 ρ).continuousAt.continuousWithinAt)
      (fun ρ _ => (hh_d1 ρ).differentiableAt.differentiableWithinAt)
      (fun ρ _ => by rw [show deriv h = hp by ext t; exact (hh_d1 t).deriv]; exact (hh_d2 ρ).differentiableAt.differentiableWithinAt)
      (fun ρ hρ => by
        rw [interior_Icc] at hρ
        rw [Function.iterate_succ_apply', Function.iterate_one]
        rw [show deriv (deriv h) = fun t => √(1 + 1e-4) * (1 - 2 * t ^ 2) * (1 + t ^ 2) ^ (-(5 : ℝ) / 2) by
          ext t; rw [show deriv h = hp by ext s; exact (hh_d1 s).deriv]; exact (hh_d2 t).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) (by nlinarith [hρ.1, hρ.2])) (rpow_nonneg (by positivity) _))
  have hsec_conc : ∀ u v : ℝ, 0.708 ≤ u → u < v → v ≤ 1.5 → ∀ ρ ∈ Set.Icc u v,
      h u + (h v - h u) / (v - u) * (ρ - u) ≤ h ρ := fun u v hu huv hv ρ hρ => by
    have hvu : 0 < v - u := sub_pos.mpr huv
    have ha0 : 0 ≤ (v - ρ) / (v - u) := div_nonneg (by linarith [hρ.2]) hvu.le
    have hb0 : 0 ≤ (ρ - u) / (v - u) := div_nonneg (by linarith [hρ.1]) hvu.le
    have hab : (v - ρ) / (v - u) + (ρ - u) / (v - u) = 1 := by field_simp [hvu.ne']; ring
    have hc := hconc.2 ⟨hu, by linarith⟩ ⟨by linarith, hv⟩ ha0 hb0 hab
    simp only [smul_eq_mul] at hc
    rw [show (v - ρ) / (v - u) * u + (ρ - u) / (v - u) * v = ρ by field_simp [hvu.ne']; ring] at hc
    have : (v - ρ) / (v - u) * h u + (ρ - u) / (v - u) * h v = h u + (h v - h u) / (v - u) * (ρ - u) := by
      field_simp [hvu.ne']; ring
    linarith
  have hhp_sq : ∀ t : ℝ, 0 ≤ t → hp t ^ 2 = (1 + 1e-4) * t ^ 2 / (1 + t ^ 2) ^ 3 := fun t _ => by
    dsimp [hp]; rw [mul_pow, mul_pow, sq_sqrt (by norm_num), ← rpow_natCast (_ ^ _), ← rpow_mul (by positivity)]
    norm_num; rw [← div_eq_mul_inv]
  have hseg_int : ∀ (u v a b : ℝ), u ≤ v → 0 < b → (∀ ρ ∈ Set.Icc u v, a + b * ρ ≤ h ρ) →
      ∫ ρ in u..v, exp (-(32.6 : ℝ) * h ρ) ≤ (exp (-(32.6 : ℝ) * (a + b * u)) - exp (-(32.6 : ℝ) * (a + b * v))) / (32.6 * b) := fun u v a b huv hb hlb => by
    have hc1 : Continuous (fun ρ : ℝ => exp (-(32.6 : ℝ) * h ρ)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_iff_continuousAt.mpr fun ρ => (hh_d1 ρ).continuousAt))
    have hc2 : Continuous (fun ρ : ℝ => exp (-(32.6 : ℝ) * (a + b * ρ))) := by fun_prop
    have hm : ∫ ρ in u..v, exp (-(32.6 : ℝ) * h ρ) ≤ ∫ ρ in u..v, exp (-(32.6 : ℝ) * (a + b * ρ)) :=
      intervalIntegral.integral_mono_on huv (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _) fun ρ hρ => exp_le_exp.mpr (by linarith [hlb ρ hρ])
    have hdF : ∀ ρ : ℝ, HasDerivAt (fun t : ℝ => -exp (-(32.6 : ℝ) * (a + b * t)) / (32.6 * b)) (exp (-(32.6 : ℝ) * (a + b * ρ))) ρ := fun ρ => by
      have h1 := (((hasDerivAt_id ρ).const_mul b).const_add a).const_mul (-(32.6 : ℝ))
      exact ((h1.exp.neg).div_const (32.6 * b)).congr_deriv (by
        simp only [id_eq]; field_simp [(by positivity : 32.6 * b ≠ 0)])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v) (fun ρ _ => hdF ρ) (hc2.intervalIntegrable u v)
    calc ∫ ρ in u..v, exp (-(32.6 : ℝ) * h ρ)
        ≤ ∫ ρ in u..v, exp (-(32.6 : ℝ) * (a + b * ρ)) := hm
      _ = -exp (-(32.6 : ℝ) * (a + b * v)) / (32.6 * b) - -exp (-(32.6 : ℝ) * (a + b * u)) / (32.6 * b) := hftc
      _ = (exp (-(32.6 : ℝ) * (a + b * u)) - exp (-(32.6 : ℝ) * (a + b * v))) / (32.6 * b) := by ring
  have h1 := hseg_int (1 / 3) 0.48 (-0.0566) 0.32 (by norm_num) (by norm_num) fun ρ hρ => by
    have ht := htan_conv 0.40 (by norm_num) ρ ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    have hv : 0.07147 ≤ h 0.40 := by
      dsimp [h]; have : (1 + 1e-4 : ℝ) / (1 + 0.40 ^ 2) ≤ (0.92853 : ℝ) ^ 2 := by norm_num
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ (1 + 1e-4) / (1 + 0.40 ^ 2)), sqrt_nonneg ((1 + 1e-4) / (1 + 0.40 ^ 2))]
    have hs1 : (0.3201 : ℝ) ≤ hp 0.40 := by
      have := hhp_sq 0.40 (by norm_num); nlinarith [show (0.3201 : ℝ) ^ 2 ≤ (1 + 1e-4) * 0.40 ^ 2 / (1 + 0.40 ^ 2) ^ 3 by norm_num, (by dsimp [hp]; positivity : 0 ≤ hp 0.40)]
    have hs2 : hp 0.40 ≤ 0.3202 := by
      have := hhp_sq 0.40 (by norm_num); nlinarith [show (1 + 1e-4) * 0.40 ^ 2 / (1 + 0.40 ^ 2) ^ 3 ≤ (0.3202 : ℝ) ^ 2 by norm_num, (by dsimp [hp]; positivity : 0 ≤ hp 0.40)]
    nlinarith [hρ.1, hρ.2]
  have h2 := hseg_int 0.48 0.707 (-0.0829) 0.3754 (by norm_num) (by norm_num) fun ρ hρ => by
    have ht := htan_conv 0.58 (by norm_num) ρ ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    have hv : 0.13492 ≤ h 0.58 := by
      dsimp [h]; have : (1 + 1e-4 : ℝ) / (1 + 0.58 ^ 2) ≤ (0.86508 : ℝ) ^ 2 := by norm_num
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ (1 + 1e-4) / (1 + 0.58 ^ 2)), sqrt_nonneg ((1 + 1e-4) / (1 + 0.58 ^ 2))]
    have hs1 : (0.3754 : ℝ) ≤ hp 0.58 := by
      have := hhp_sq 0.58 (by norm_num); nlinarith [show (0.3754 : ℝ) ^ 2 ≤ (1 + 1e-4) * 0.58 ^ 2 / (1 + 0.58 ^ 2) ^ 3 by norm_num, (by dsimp [hp]; positivity : 0 ≤ hp 0.58)]
    have hs2 : hp 0.58 ≤ 0.3755 := by
      have := hhp_sq 0.58 (by norm_num); nlinarith [show (1 + 1e-4) * 0.58 ^ 2 / (1 + 0.58 ^ 2) ^ 3 ≤ (0.3755 : ℝ) ^ 2 by norm_num, (by dsimp [hp]; positivity : 0 ≤ hp 0.58)]
    nlinarith [hρ.1, hρ.2]
  have hc : Continuous fun ρ : ℝ => exp (-(32.6 : ℝ) * h ρ) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_iff_continuousAt.mpr fun ρ => (hh_d1 ρ).continuousAt))
  have hh_mono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → h u ≤ h v := fun u v hu huv => by
    dsimp [h]; have : (1 + 1e-4 : ℝ) / (1 + v ^ 2) ≤ (1 + 1e-4) / (1 + u ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    linarith [sqrt_le_sqrt this]
  have hgap : ∫ ρ in (0.707 : ℝ)..0.708, exp (-(32.6 : ℝ) * h ρ) ≤ 0.001 * exp (-(32.6 : ℝ) * 0.1834) := by
    have hm : ∫ ρ in (0.707 : ℝ)..0.708, exp (-(32.6 : ℝ) * h ρ) ≤ ∫ _ in (0.707 : ℝ)..0.708, exp (-(32.6 : ℝ) * 0.1834) :=
      intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _) intervalIntegrable_const fun ρ hρ => by
        have h7 : 0.1834 ≤ h 0.707 := by
          dsimp [h]; have : (1 + 1e-4 : ℝ) / (1 + 0.707 ^ 2) ≤ (0.8166 : ℝ) ^ 2 := by norm_num
          nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ (1 + 1e-4) / (1 + 0.707 ^ 2)), sqrt_nonneg ((1 + 1e-4) / (1 + 0.707 ^ 2))]
        exact exp_le_exp.mpr (by linarith [hh_mono 0.707 ρ (by norm_num) hρ.1])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have h3 := hseg_int 0.708 1.05 (-0.0785) 0.3698 (by norm_num) (by norm_num) fun ρ hρ => by
    have hs := hsec_conc 0.708 1.05 le_rfl (by norm_num) (by norm_num) ρ hρ
    have hv1 : 0.1838 ≤ h 0.708 := by
      dsimp [h]; have : (1 + 1e-4 : ℝ) / (1 + 0.708 ^ 2) ≤ (0.8162 : ℝ) ^ 2 := by norm_num
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ (1 + 1e-4) / (1 + 0.708 ^ 2)), sqrt_nonneg ((1 + 1e-4) / (1 + 0.708 ^ 2))]
    have hv1u : h 0.708 ≤ 0.18381 := by
      dsimp [h]; have : (0.81619 : ℝ) ^ 2 ≤ (1 + 1e-4) / (1 + 0.708 ^ 2) := by norm_num
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ (1 + 1e-4) / (1 + 0.708 ^ 2)), sqrt_nonneg ((1 + 1e-4) / (1 + 0.708 ^ 2))]
    have hv2 : 0.31031 ≤ h 1.05 := by
      dsimp [h]; have : (1 + 1e-4 : ℝ) / (1 + 1.05 ^ 2) ≤ (0.68969 : ℝ) ^ 2 := by norm_num
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ (1 + 1e-4) / (1 + 1.05 ^ 2)), sqrt_nonneg ((1 + 1e-4) / (1 + 1.05 ^ 2))]
    have hlo : 0.3698 ≤ (h 1.05 - h 0.708) / (1.05 - 0.708) := by rw [le_div_iff₀ (by norm_num)]; linarith
    nlinarith [hρ.1, hρ.2]
  have h4 := hseg_int 1.05 1.5 (-0.0049) 0.2998 (by norm_num) (by norm_num) fun ρ hρ => by
    have hs := hsec_conc 1.05 1.5 (by norm_num) (by norm_num) le_rfl ρ hρ
    have hv1 : 0.31031 ≤ h 1.05 := by
      dsimp [h]; have : (1 + 1e-4 : ℝ) / (1 + 1.05 ^ 2) ≤ (0.68969 : ℝ) ^ 2 := by norm_num
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ (1 + 1e-4) / (1 + 1.05 ^ 2)), sqrt_nonneg ((1 + 1e-4) / (1 + 1.05 ^ 2))]
    have hv1u : h 1.05 ≤ 0.31032 := by
      dsimp [h]; have : (0.68968 : ℝ) ^ 2 ≤ (1 + 1e-4) / (1 + 1.05 ^ 2) := by norm_num
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ (1 + 1e-4) / (1 + 1.05 ^ 2)), sqrt_nonneg ((1 + 1e-4) / (1 + 1.05 ^ 2))]
    have hv2 : 0.44527 ≤ h 1.5 := by
      dsimp [h]; have : (1 + 1e-4 : ℝ) / (1 + 1.5 ^ 2) ≤ (0.55473 : ℝ) ^ 2 := by norm_num
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ (1 + 1e-4) / (1 + 1.5 ^ 2)), sqrt_nonneg ((1 + 1e-4) / (1 + 1.5 ^ 2))]
    have hlo : 0.2998 ≤ (h 1.5 - h 1.05) / (1.5 - 1.05) := by rw [le_div_iff₀ (by norm_num)]; linarith
    nlinarith [hρ.1, hρ.2]
  have hsp : ∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), exp (-(32.6 : ℝ) * h ρ) =
      (∫ ρ in (1 / 3 : ℝ)..0.48, exp (-(32.6 : ℝ) * h ρ)) + (∫ ρ in (0.48 : ℝ)..0.707, exp (-(32.6 : ℝ) * h ρ)) +
      (∫ ρ in (0.707 : ℝ)..0.708, exp (-(32.6 : ℝ) * h ρ)) + (∫ ρ in (0.708 : ℝ)..1.05, exp (-(32.6 : ℝ) * h ρ)) +
      (∫ ρ in (1.05 : ℝ)..1.5, exp (-(32.6 : ℝ) * h ρ)) := by
    have a := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) (1 / 3) 0.48) (hc.intervalIntegrable (μ := volume) 0.48 0.707)
    have b := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) (1 / 3) 0.707) (hc.intervalIntegrable (μ := volume) 0.707 0.708)
    have c := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) (1 / 3) 0.708) (hc.intervalIntegrable (μ := volume) 0.708 1.05)
    have d := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) (1 / 3) 1.05) (hc.intervalIntegrable (μ := volume) 1.05 1.5)
    rw [show (3 / 2 : ℝ) = 1.5 by norm_num]; linarith
  have hexp_ub : ∀ x : ℝ, 0 ≤ x → exp (-x) ≤ (∑ m ∈ Finset.range 14, x ^ m / m.factorial)⁻¹ := fun x hx0 => by
    rw [exp_neg]; exact inv_anti₀ (by
      have := Finset.single_le_sum (f := fun m => x ^ m / m.factorial) (fun _ _ => by positivity) (Finset.mem_range.mpr (by norm_num : 0 < 14))
      linarith [show x ^ 0 / (0 : ℕ).factorial = 1 by simp]) (Real.sum_le_exp_of_nonneg hx0 14)
  have hexp_lb : ∀ x : ℝ, 0 ≤ x → x ≤ 8 → (∑ m ∈ Finset.range 6, (x / 8) ^ m / m.factorial + (x / 8) ^ 6 * (7 / (720 * 6)))⁻¹ ^ 8 ≤ exp (-x) := fun x hx0 hx8 => by
    have h1 := (abs_le.mp (Real.exp_bound (x := x / 8) (by rw [abs_of_nonneg (by positivity)]; linarith) (n := 6) (by norm_num))).2
    have h2 : exp (x / 8) ≤ ∑ m ∈ Finset.range 6, (x / 8) ^ m / m.factorial + (x / 8) ^ 6 * (7 / (720 * 6)) := by
      have : |x / 8| = x / 8 := abs_of_nonneg (by positivity)
      rw [this] at h1; norm_num [Nat.factorial] at h1; linarith
    have hp := pow_le_pow_left₀ (exp_pos _).le h2 8
    rw [← exp_nat_mul, show (8 : ℕ) * (x / 8) = x by ring] at hp
    rw [exp_neg, inv_pow]; exact inv_anti₀ (exp_pos x) hp
  have hb1u : exp (-(32.6 : ℝ) * (-0.0566 + 0.32 * (1 / 3))) ≤ 0.1956 := by
    have h1 := le_trans (exp_le_exp.mpr (by norm_num : -(32.6 : ℝ) * (-0.0566 + 0.32 * (1 / 3)) ≤ -1.632)) (hexp_ub 1.632 (by norm_num))
    exact le_trans h1 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hb1l : (0.0422 : ℝ) ≤ exp (-(32.6 : ℝ) * (-0.0566 + 0.32 * 0.48)) := by
    have h1 := le_trans (hexp_lb 3.163 (by norm_num) (by norm_num)) (exp_le_exp.mpr (by norm_num : -(3.163 : ℝ) ≤ -(32.6 : ℝ) * (-0.0566 + 0.32 * 0.48)))
    exact le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial]) h1
  have hb2u : exp (-(32.6 : ℝ) * (-0.0829 + 0.3754 * 0.48)) ≤ 0.0421 := by
    have h1 := le_trans (exp_le_exp.mpr (by norm_num : -(32.6 : ℝ) * (-0.0829 + 0.3754 * 0.48) ≤ -3.171)) (hexp_ub 3.171 (by norm_num))
    exact le_trans h1 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hb2l : (0.0025 : ℝ) ≤ exp (-(32.6 : ℝ) * (-0.0829 + 0.3754 * 0.707)) := by
    have h1 := le_trans (hexp_lb 5.951 (by norm_num) (by norm_num)) (exp_le_exp.mpr (by norm_num : -(5.951 : ℝ) ≤ -(32.6 : ℝ) * (-0.0829 + 0.3754 * 0.707)))
    exact le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial]) h1
  have hgu : exp (-(32.6 : ℝ) * 0.1834) ≤ 0.0026 := by
    have h1 := le_trans (exp_le_exp.mpr (by norm_num : -(32.6 : ℝ) * 0.1834 ≤ -5.978)) (hexp_ub 5.978 (by norm_num))
    exact le_trans h1 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hb3u : exp (-(32.6 : ℝ) * (-0.0785 + 0.3698 * 0.708)) ≤ 0.0026 := by
    have h1 := le_trans (exp_le_exp.mpr (by norm_num : -(32.6 : ℝ) * (-0.0785 + 0.3698 * 0.708) ≤ -5.975)) (hexp_ub 5.975 (by norm_num))
    exact le_trans h1 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hb4u : exp (-(32.6 : ℝ) * (-0.0049 + 0.2998 * 1.05)) ≤ 0.00005 := by
    have h1 := le_trans (exp_le_exp.mpr (by norm_num : -(32.6 : ℝ) * (-0.0049 + 0.2998 * 1.05) ≤ -10.1)) (hexp_ub 10.1 (by norm_num))
    exact le_trans h1 (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have he3 := (exp_pos (-(32.6 : ℝ) * (-0.0785 + 0.3698 * 1.05))).le
  have he4 := (exp_pos (-(32.6 : ℝ) * (-0.0049 + 0.2998 * 1.5))).le
  have h1' : ∫ ρ in (1 / 3 : ℝ)..0.48, exp (-(32.6 : ℝ) * h ρ) ≤ (0.1956 - 0.0422) / (32.6 * 0.32) :=
    le_trans h1 (div_le_div_of_nonneg_right (by linarith [hb1u, hb1l]) (by norm_num))
  have h2' : ∫ ρ in (0.48 : ℝ)..0.707, exp (-(32.6 : ℝ) * h ρ) ≤ (0.0421 - 0.0025) / (32.6 * 0.3754) :=
    le_trans h2 (div_le_div_of_nonneg_right (by linarith [hb2u, hb2l]) (by norm_num))
  have h3' : ∫ ρ in (0.708 : ℝ)..1.05, exp (-(32.6 : ℝ) * h ρ) ≤ 0.0026 / (32.6 * 0.3698) :=
    le_trans h3 (div_le_div_of_nonneg_right (by linarith [hb3u, he3]) (by norm_num))
  have h4' : ∫ ρ in (1.05 : ℝ)..1.5, exp (-(32.6 : ℝ) * h ρ) ≤ 0.00005 / (32.6 * 0.2998) :=
    le_trans h4 (div_le_div_of_nonneg_right (by linarith [hb4u, he4]) (by norm_num))
  have hgap' : ∫ ρ in (0.707 : ℝ)..0.708, exp (-(32.6 : ℝ) * h ρ) ≤ 0.001 * 0.0026 :=
    le_trans hgap (mul_le_mul_of_nonneg_left hgu (by norm_num))
  have hsum_num : ((0.1956 - 0.0422) / (32.6 * 0.32) + (0.0421 - 0.0025) / (32.6 * 0.3754) + 0.001 * 0.0026 + 0.0026 / (32.6 * 0.3698) + 0.00005 / (32.6 * 0.2998) : ℝ) < 0.01818 := by norm_num
  change ∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), exp (-(32.6 : ℝ) * h ρ) < 0.01818
  linarith [hsp, h1', h2', hgap', h3', h4', hsum_num]
set_option maxHeartbeats 800000 in
lemma leIneqTail {n : ℕ} (hn : 7000 < n) {r : ℝ} (hr0 : r0 n < r) (hr1 : r < 1) :
    let g := g_P n r
    (√(g / (2 * π)) * ∑ j ∈ Finset.Icc 0 (j0 n),
      ∫ θ in (theta0 n r)..(2 * π - theta0 n r),
        ‖(polyD_P n j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * Complex.I))‖ / tildeD n 0 r < 0.2375) ∧
    (√(g / (2 * π)) * ∑ j ∈ Finset.Icc 0 (j0 n),
      ∫ θ in (theta0 n r)..(2 * π - theta0 n r),
        ‖(polyE_P n j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * Complex.I))‖ / tildeE n 0 r < 0.2700) ∧
    (√(g / (2 * π)) * ∑ j ∈ Finset.Icc 0 (j0 n),
      ∫ θ in (theta0 n r)..(2 * π - theta0 n r),
        ‖(polyF_P n j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * Complex.I))‖ / tildeF n 0 r < 0.2665) := by
  intro g
  have hrp : 0 < r := lt_trans (r0_pos n) hr0
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1rn : 0 < 1 - r ^ n := sub_pos.mpr (pow_lt_one₀ hrp.le hr1 (by omega))
  set θ0 : ℝ := theta0 n r
  have hθ0_eq : θ0 = (1 - r) / (3 * (1 - r ^ n)) := by dsimp [θ0, theta0]; rw [if_pos hr1]
  have hθ0_pos : 0 < θ0 := by rw [hθ0_eq]; positivity
  have hθ0_le_pi : θ0 ≤ π := by
    rw [hθ0_eq, div_le_iff₀ (by positivity)]
    have h1 : (1 - r) / (1 - r ^ n) ≤ 1 := by rw [div_le_one h1rn]; linarith [pow_le_pow_of_le_one hrp.le hr1.le (by omega : 1 ≤ n)]
    have := (div_le_one h1rn).mp h1; nlinarith [pi_gt_three]
  set w : ℝ → ℝ := fun θ => exp (-phiStar n r (min ((if θ ≤ π then θ else 2 * π - θ) * (1 - r ^ n) / (1 - r)) (3 / 2)))
  have hw_cont : Continuous w := by
    refine Real.continuous_exp.comp (Continuous.neg ?_)
    have hphi : Continuous (fun ρ : ℝ => phiStar n r ρ) := by
      dsimp [phiStar]
      exact (continuous_const.mul (continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.div (continuous_const.add (continuous_pow 2)) fun ρ => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ρ)))))).mul continuous_const
    refine hphi.comp (Continuous.min ?_ continuous_const)
    exact ((Continuous.if_le continuous_id (continuous_const.sub continuous_id) (by fun_prop) (by fun_prop) fun θ hθ => by dsimp at hθ ⊢; linarith).mul continuous_const).div_const _
  have hpow_exp_anti : ∀ (p y : ℝ), 0 < p → p ≤ 32.6 * y → ∀ C' : ℝ, 32.6 ≤ C' →
      C' ^ p * exp (-C' * y) ≤ (32.6 : ℝ) ^ p * exp (-32.6 * y) := fun p y hp hpy C' hC => by
    have hd : ∀ s : ℝ, 0 < s → HasDerivAt (fun t : ℝ => p * log t - t * y) (p / s - y) s := fun s hs =>
      (((Real.hasDerivAt_log hs.ne').const_mul p).sub ((hasDerivAt_id s).mul_const y)).congr_deriv (by ring)
    have ha := antitoneOn_of_deriv_nonpos (convex_Ici (32.6 : ℝ))
      (fun s hs => (hd s (by have : (32.6 : ℝ) ≤ s := Set.mem_Ici.mp hs; linarith)).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (by rw [interior_Ici] at hs; have : (32.6 : ℝ) < s := Set.mem_Ioi.mp hs; linarith)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Ici] at hs
        have hs' : (32.6 : ℝ) < s := Set.mem_Ioi.mp hs
        rw [(hd s (by linarith)).deriv, sub_nonpos, div_le_iff₀ (by linarith)]
        nlinarith)
    have hlog := ha (Set.mem_Ici.mpr le_rfl) hC hC
    dsimp only at hlog
    rw [show p * log C' - C' * y = log (C' ^ p * exp (-C' * y)) by
          rw [log_mul (rpow_pos_of_pos (by linarith) p).ne' (exp_pos _).ne', log_rpow (by linarith), log_exp]; ring,
        show p * log 32.6 - 32.6 * y = log ((32.6 : ℝ) ^ p * exp (-32.6 * y)) by
          rw [log_mul (rpow_pos_of_pos (by norm_num) p).ne' (exp_pos _).ne', log_rpow (by norm_num), log_exp]; ring] at hlog
    exact (log_le_log_iff (by positivity) (by positivity)).mp hlog
  have hcore : √(g / (2 * π)) * (∫ θ in θ0..(2 * π - θ0), w θ) < 0.2004 := by
    have hsym : ∫ θ in θ0..(2 * π - θ0), w θ =
        2 * ∫ θ in θ0..π, exp (-phiStar n r (min (θ * (1 - r ^ n) / (1 - r)) (3 / 2))) := by
      have hsp := (intervalIntegral.integral_add_adjacent_intervals (hw_cont.intervalIntegrable (μ := volume) θ0 π) (hw_cont.intervalIntegrable (μ := volume) π (2 * π - θ0))).symm
      have h1 : ∫ θ in θ0..π, w θ = ∫ θ in θ0..π, exp (-phiStar n r (min (θ * (1 - r ^ n) / (1 - r)) (3 / 2))) :=
        intervalIntegral.integral_congr fun θ hθ => by rw [Set.uIcc_of_le hθ0_le_pi] at hθ; dsimp [w]; rw [if_pos hθ.2]
      have h2 : ∫ θ in π..(2 * π - θ0), w θ = ∫ θ in θ0..π, exp (-phiStar n r (min (θ * (1 - r ^ n) / (1 - r)) (3 / 2))) := by
        have hsub := intervalIntegral.integral_comp_sub_left w (2 * π) (a := θ0) (b := π)
        rw [show 2 * π - π = π by ring] at hsub; rw [← hsub]
        exact intervalIntegral.integral_congr fun θ hθ => by
          rw [Set.uIcc_of_le hθ0_le_pi] at hθ; dsimp [w]
          have hif : (if 2 * π - θ ≤ π then 2 * π - θ else 2 * π - (2 * π - θ)) = θ := by
            split_ifs with hle
            · linarith [hθ.2]
            · ring
          rw [hif]
      linarith
    rw [hsym]
    set Q : ℝ := (1 - r ^ n) / (1 - r)
    have hQ_pos : 0 < Q := div_pos h1rn h1r
    have hsub_rho : ∫ θ in θ0..π, exp (-phiStar n r (min (θ * Q) (3 / 2))) =
        Q⁻¹ * ∫ ρ in (1 / 3 : ℝ)..(π * Q), exp (-phiStar n r (min ρ (3 / 2))) := by
      have hcomp := intervalIntegral.integral_comp_mul_right (fun ρ : ℝ => exp (-phiStar n r (min ρ (3 / 2)))) hQ_pos.ne' (a := θ0) (b := π)
      have hlo : θ0 * Q = 1 / 3 := by dsimp [Q]; rw [hθ0_eq]; field_simp [h1r.ne', h1rn.ne']
      rw [hlo, smul_eq_mul] at hcomp; exact hcomp
    have hsplit_rho : ∫ ρ in (1 / 3 : ℝ)..(π * Q), exp (-phiStar n r (min ρ (3 / 2))) ≤
        (∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), exp (-phiStar n r ρ)) + π * Q * exp (-phiStar n r (3 / 2)) := by
      have hc : Continuous (fun ρ : ℝ => exp (-phiStar n r (min ρ (3 / 2)))) := by
        refine Real.continuous_exp.comp (Continuous.neg ?_)
        dsimp [phiStar]
        exact ((continuous_const.mul (continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.div (continuous_const.add ((continuous_id.min continuous_const).pow 2)) fun ρ => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)))))).mul continuous_const)
      by_cases h32 : 3 / 2 ≤ π * Q
      · have hsp := (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) (1 / 3) (3 / 2)) (hc.intervalIntegrable (μ := volume) (3 / 2) (π * Q))).symm
        have ha : ∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), exp (-phiStar n r (min ρ (3 / 2))) = ∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), exp (-phiStar n r ρ) :=
          intervalIntegral.integral_congr fun ρ hρ => by rw [Set.uIcc_of_le (by norm_num)] at hρ; rw [min_eq_left hρ.2]
        have hb : ∫ ρ in (3 / 2 : ℝ)..(π * Q), exp (-phiStar n r (min ρ (3 / 2))) ≤ π * Q * exp (-phiStar n r (3 / 2)) := by
          have : ∫ ρ in (3 / 2 : ℝ)..(π * Q), exp (-phiStar n r (min ρ (3 / 2))) = (π * Q - 3 / 2) * exp (-phiStar n r (3 / 2)) := by
            have hcg : ∫ ρ in (3 / 2 : ℝ)..(π * Q), exp (-phiStar n r (min ρ (3 / 2))) =
                ∫ _ in (3 / 2 : ℝ)..(π * Q), exp (-phiStar n r (3 / 2)) :=
              intervalIntegral.integral_congr fun ρ hρ => by rw [Set.uIcc_of_le h32] at hρ; rw [min_eq_right hρ.1]
            rw [hcg, intervalIntegral.integral_const, smul_eq_mul]
          rw [this]; nlinarith [exp_pos (-phiStar n r (3 / 2))]
        linarith
      · push Not at h32
        have hlo : 1 / 3 ≤ π * Q := by
          have : θ0 * Q = 1 / 3 := by dsimp [Q]; rw [hθ0_eq]; field_simp [h1r.ne', h1rn.ne']
          nlinarith
        have h1 : ∫ ρ in (1 / 3 : ℝ)..(π * Q), exp (-phiStar n r (min ρ (3 / 2))) ≤ ∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), exp (-phiStar n r (min ρ (3 / 2))) :=
          intervalIntegral.integral_mono_interval le_rfl hlo h32.le (Eventually.of_forall fun _ => (exp_pos _).le) (hc.intervalIntegrable _ _)
        have h2 : ∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), exp (-phiStar n r (min ρ (3 / 2))) = ∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), exp (-phiStar n r ρ) :=
          intervalIntegral.integral_congr fun ρ hρ => by rw [Set.uIcc_of_le (by norm_num)] at hρ; rw [min_eq_left hρ.2]
        linarith [show 0 ≤ π * Q * exp (-phiStar n r (3 / 2)) by positivity]
    have hg_ub : g < (12 / 5 : ℝ) * Q ^ 3 := by
      have hgb := (g_P_bounds hn hr0 hr1.le).2
      have h0002 := le_R000_2 n (by omega) hrp hr1.le
      have hQeq : powSum 0 n r = r * Q := by
        dsimp [powSum, Q]; rw [show ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 0 * r ^ k = ∑ k ∈ Finset.range n, r ^ (k + 1) by
          refine Finset.sum_nbij (· - 1) (fun k hk => by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
            (fun a ha b hb h => by rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega)
            (fun j hj => ⟨j + 1, by rw [Finset.mem_coe, Finset.mem_range] at hj; rw [Finset.mem_coe, Finset.mem_Icc]; omega, Nat.add_sub_cancel j 1⟩)
            (fun k hk => by simp only [Finset.mem_Icc] at hk; rw [pow_zero, one_mul, show k - 1 + 1 = k by omega])]
        simp_rw [pow_succ', ← Finset.mul_sum]; rw [geom_sum_eq hr1.ne]; field_simp [h1r.ne', sub_ne_zero.mpr hr1.ne]; ring
      rw [hQeq] at h0002
      have : powSum 2 n r ≤ 2 * Q ^ 3 := by
        have hr2p : 0 < r ^ 2 := pow_pos hrp 2
        have hstep : r ^ 2 * powSum 2 n r ≤ r ^ 2 * ((r + 1) * r * Q ^ 3) := by
          calc r ^ 2 * powSum 2 n r ≤ (r + 1) * (r * Q) ^ 3 := h0002
            _ = r ^ 2 * ((r + 1) * r * Q ^ 3) := by ring
        have hdiv : powSum 2 n r ≤ (r + 1) * r * Q ^ 3 := le_of_mul_le_mul_left hstep hr2p
        have h2 : (r + 1) * r ≤ 2 := by nlinarith
        exact le_trans hdiv (mul_le_mul_of_nonneg_right h2 (pow_nonneg hQ_pos.le 3))
      linarith
    have hsqrt_g : √(g / (2 * π)) * 2 < √(24 / (5 * π)) * Q ^ (3 / 2 : ℝ) := by
      have : (√(g / (2 * π)) * 2) ^ 2 < (√(24 / (5 * π)) * Q ^ (3 / 2 : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, sq_sqrt (div_nonneg (g_P_pos (by omega) hrp).le (by linarith [pi_pos])), sq_sqrt (div_nonneg (by norm_num) (by linarith [pi_pos])), ← rpow_natCast (Q ^ _), ← rpow_mul hQ_pos.le]
        norm_num; rw [show g / (2 * π) * 4 = 2 * g / π by ring, show 24 / (5 * π) * Q ^ 3 = 2 * ((12 / 5) * Q ^ 3) / π by ring]
        exact div_lt_div_of_pos_right (by linarith) pi_pos
      exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (sqrt_nonneg _) (rpow_nonneg hQ_pos.le _)) this
    have hmono := leTailMono hn hr0 hr1
    set Q0 : ℝ := (1 - (r0 n) ^ n) / (1 - r0 n)
    set C' : ℝ := (5 / 12 : ℝ) * ((1 - (r0 n) ^ ((n : ℝ) / 12)) / (1 - r0 n))
    have h1r0_p : 0 < 1 - r0 n := sub_pos.mpr (r0_lt_one (by omega))
    have hpow_le : (r0 n) ^ ((n : ℝ) / 12) ≤ 0.0006 := by
      have h1 : (r0 n) ^ ((n : ℝ) / 12) ≤ (r0 7000) ^ ((7000 : ℝ) / 12) := by
        dsimp [r0]; rw [← exp_mul, ← exp_mul]; apply exp_le_exp.mpr
        have hn7 : (7000 : ℝ) < n := by exact_mod_cast hn
        have hsq : √(alpha / 7000) * 7000 ≤ √(alpha / n) * n := by
          have : (√(alpha / 7000) * 7000) ^ 2 ≤ (√(alpha / n) * n) ^ 2 := by
            rw [mul_pow, mul_pow, sq_sqrt (div_nonneg alpha_pos.le (by norm_num)), sq_sqrt (div_nonneg alpha_pos.le (by positivity))]
            field_simp [(by positivity : (n : ℝ) ≠ 0)]; nlinarith [alpha_pos]
          exact le_of_sq_le_sq this (mul_nonneg (sqrt_nonneg _) (by positivity))
        linarith
      have h2 : (r0 7000) ^ ((7000 : ℝ) / 12) ≤ exp (-7.45) := by
        dsimp [r0]; rw [← exp_mul]; apply exp_le_exp.mpr
        have h3 : 0.01284 < √(alpha / 7000) := by
          have : (0.01284 : ℝ) ^ 2 < alpha / 7000 := by rw [lt_div_iff₀ (by norm_num)]; linarith [alpha_gt]
          nlinarith [sq_sqrt (by positivity : (0 : ℝ) ≤ alpha / 7000), sqrt_nonneg (alpha / 7000)]
        linarith
      have h3 : exp (-7.45) ≤ 0.0006 := by
        rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
        have h3_sum : (1 / 0.0006 : ℝ) ≤ ∑ m ∈ Finset.range 14, (7.45 : ℝ) ^ m / m.factorial := by norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith [Real.sum_le_exp_of_nonneg (x := (7.45 : ℝ)) (by norm_num) 14, h3_sum]
      linarith
    have hC'_ge : 32.6 ≤ C' := by
      dsimp [C']
      have h1r0_lt : 1 - r0 n < 0.012762 := by linarith [r0_7000_bounds.1, r0_mono (by norm_num) hn.le]
      have h1r0_pow_le1 : (r0 n) ^ ((n : ℝ) / 12) ≤ 1 := rpow_le_one (r0_pos n).le (r0_lt_one (by omega)).le (by positivity)
      have hfrac : (1 - 0.0006 : ℝ) / 0.012762 ≤ (1 - (r0 n) ^ ((n : ℝ) / 12)) / (1 - r0 n) :=
        calc (1 - 0.0006 : ℝ) / 0.012762
            ≤ (1 - (r0 n) ^ ((n : ℝ) / 12)) / 0.012762 := div_le_div_of_nonneg_right (by linarith) (by norm_num)
          _ ≤ (1 - (r0 n) ^ ((n : ℝ) / 12)) / (1 - r0 n) := div_le_div_of_nonneg_left (by linarith) h1r0_p (by linarith)
      linarith [mul_le_mul_of_nonneg_left hfrac (by norm_num : (0 : ℝ) ≤ 5 / 12),
        (by norm_num : (32.6 : ℝ) ≤ (5 / 12) * ((1 - 0.0006) / 0.012762))]
    have hQ0_le : Q0 ≤ 2.4017 * C' := by
      dsimp [Q0, C']
      have h1 : 1 - (r0 n) ^ n ≤ 1 := by linarith [pow_pos (r0_pos n) n]
      have h2 : (1 : ℝ) ≤ 2.4017 * (5 / 12) * (1 - (r0 n) ^ ((n : ℝ) / 12)) := by nlinarith
      calc _ ≤ 1 / (1 - r0 n) := div_le_div_of_nonneg_right h1 h1r0_p.le
        _ ≤ (2.4017 * (5 / 12) * (1 - (r0 n) ^ ((n : ℝ) / 12))) / (1 - r0 n) := div_le_div_of_nonneg_right h2 h1r0_p.le
        _ = _ := by ring
    have hQ0_pos : 0 < Q0 := div_pos (sub_pos.mpr (pow_lt_one₀ (r0_pos n).le (r0_lt_one (by omega)) (by omega))) h1r0_p
    have hphi_eq : ∀ ρ : ℝ, phiStar n (r0 n) ρ = C' * (1 - √((1 + 1e-4) / (1 + ρ ^ 2))) := fun ρ => by dsimp [phiStar, C']; ring
    have hI_bd : Q0 ^ (1 / 2 : ℝ) * (∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), exp (-phiStar n (r0 n) ρ)) ≤ √(2.4017 * 32.6) * 0.01818 := by
      have h1 : Q0 ^ (1 / 2 : ℝ) ≤ √2.4017 * C' ^ (1 / 2 : ℝ) := by
        rw [← sqrt_eq_rpow, ← sqrt_eq_rpow, ← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2.4017)]
        exact sqrt_le_sqrt hQ0_le
      have hc_sqrt : Continuous (fun ρ : ℝ => 1 - √((1 + 1e-4) / (1 + ρ ^ 2))) :=
        continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.div (continuous_const.add (continuous_pow 2)) fun _ => by positivity))
      have hc1 : Continuous (fun ρ : ℝ => exp (-phiStar n (r0 n) ρ)) :=
        Real.continuous_exp.comp (((continuous_const.mul hc_sqrt).mul continuous_const).neg)
      have hc2 : Continuous (fun ρ : ℝ => exp (-(32.6 : ℝ) * (1 - √((1 + 1e-4) / (1 + ρ ^ 2))))) :=
        Real.continuous_exp.comp (continuous_const.mul hc_sqrt)
      have h2 : C' ^ (1 / 2 : ℝ) * (∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), exp (-phiStar n (r0 n) ρ)) ≤
          (32.6 : ℝ) ^ (1 / 2 : ℝ) * (∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), exp (-(32.6 : ℝ) * (1 - √((1 + 1e-4) / (1 + ρ ^ 2))))) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by norm_num) ((hc1.const_mul _).intervalIntegrable _ _) ((hc2.const_mul _).intervalIntegrable _ _) fun ρ hρ => ?_
        rw [hphi_eq ρ, show -(C' * (1 - √((1 + 1e-4) / (1 + ρ ^ 2)))) = -C' * (1 - √((1 + 1e-4) / (1 + ρ ^ 2))) by ring]
        have hy : 0.05 ≤ 1 - √((1 + 1e-4) / (1 + ρ ^ 2)) := by
          have : (1 + 1e-4 : ℝ) / (1 + ρ ^ 2) ≤ (0.95 : ℝ) ^ 2 := by
            have : (1 + 1e-4 : ℝ) / (1 + ρ ^ 2) ≤ (1 + 1e-4) / (1 + (1 / 3 : ℝ) ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith [hρ.1])
            linarith [show (1 + 1e-4 : ℝ) / (1 + (1 / 3 : ℝ) ^ 2) ≤ (0.95 : ℝ) ^ 2 by norm_num]
          nlinarith [sq_sqrt (by positivity : (0 : ℝ) ≤ (1 + 1e-4) / (1 + ρ ^ 2)), sqrt_nonneg ((1 + 1e-4) / (1 + ρ ^ 2))]
        exact hpow_exp_anti (1 / 2) _ (by norm_num) (by linarith) C' hC'_ge
      calc _ ≤ (√2.4017 * C' ^ (1 / 2 : ℝ)) * (∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), exp (-phiStar n (r0 n) ρ)) :=
              mul_le_mul_of_nonneg_right h1 (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => (exp_pos _).le)
        _ = √2.4017 * (C' ^ (1 / 2 : ℝ) * ∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), exp (-phiStar n (r0 n) ρ)) := by ring
        _ ≤ √2.4017 * ((32.6 : ℝ) ^ (1 / 2 : ℝ) * 0.01818) :=
              mul_le_mul_of_nonneg_left (le_trans h2 (mul_le_mul_of_nonneg_left tail_integral_ub.le (by positivity))) (sqrt_nonneg _)
        _ = √(2.4017 * 32.6) * 0.01818 := by rw [← sqrt_eq_rpow, ← mul_assoc, ← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2.4017)]
    have hT_bd : Q0 ^ (3 / 2 : ℝ) * exp (-phiStar n (r0 n) (3 / 2)) ≤ (2.4017 * 32.6) ^ (3 / 2 : ℝ) * 0.0000005 := by
      have h1 : Q0 ^ (3 / 2 : ℝ) ≤ (2.4017 : ℝ) ^ (3 / 2 : ℝ) * C' ^ (3 / 2 : ℝ) := by
        rw [← mul_rpow (by norm_num) (by linarith)]; exact rpow_le_rpow hQ0_pos.le hQ0_le (by norm_num)
      have hy : 0.44525 ≤ 1 - √((1 + 1e-4) / (1 + (3 / 2 : ℝ) ^ 2)) := by
        have : (1 + 1e-4 : ℝ) / (1 + (3 / 2 : ℝ) ^ 2) ≤ (0.55475 : ℝ) ^ 2 := by norm_num
        nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ (1 + 1e-4) / (1 + (3 / 2 : ℝ) ^ 2)), sqrt_nonneg ((1 + 1e-4) / (1 + (3 / 2 : ℝ) ^ 2))]
      have h2 := hpow_exp_anti (3 / 2) (1 - √((1 + 1e-4) / (1 + (3 / 2 : ℝ) ^ 2))) (by norm_num) (by linarith [hy]) C' hC'_ge
      have h3 : exp (-(32.6 : ℝ) * (1 - √((1 + 1e-4) / (1 + (3 / 2 : ℝ) ^ 2)))) ≤ 0.0000005 := by
        have := exp_le_exp.mpr (by linarith : -(32.6 : ℝ) * (1 - √((1 + 1e-4) / (1 + (3 / 2 : ℝ) ^ 2))) ≤ -14.515)
        refine le_trans this ?_; rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
        have hs := Real.sum_le_exp_of_nonneg (x := (14.515 : ℝ)) (by norm_num) 26
        have hnum : (1 / 0.0000005 : ℝ) ≤ ∑ m ∈ Finset.range 26, (14.515 : ℝ) ^ m / m.factorial := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith
      calc _ ≤ ((2.4017 : ℝ) ^ (3 / 2 : ℝ) * C' ^ (3 / 2 : ℝ)) * exp (-C' * (1 - √((1 + 1e-4) / (1 + (3 / 2 : ℝ) ^ 2)))) := by
              rw [hphi_eq (3 / 2), show -(C' * (1 - √((1 + 1e-4) / (1 + (3 / 2 : ℝ) ^ 2)))) = -C' * (1 - √((1 + 1e-4) / (1 + (3 / 2 : ℝ) ^ 2))) by ring]
              exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le
        _ = (2.4017 : ℝ) ^ (3 / 2 : ℝ) * (C' ^ (3 / 2 : ℝ) * exp (-C' * _)) := by ring
        _ ≤ (2.4017 : ℝ) ^ (3 / 2 : ℝ) * ((32.6 : ℝ) ^ (3 / 2 : ℝ) * 0.0000005) :=
              mul_le_mul_of_nonneg_left (le_trans h2 (mul_le_mul_of_nonneg_left h3 (by positivity))) (by positivity)
        _ = _ := by rw [← mul_assoc, ← mul_rpow (by norm_num) (by norm_num)]
    have hnum_all : √(24 / (5 * π)) * (√(2.4017 * 32.6) * 0.01818 + π * (2.4017 * 32.6 : ℝ) ^ (3 / 2 : ℝ) * 0.0000005) < 0.2004 := by
      have hpi_lo : 3.1415 < π := Real.pi_gt_d4
      have hpi_hi : π < 3.1416 := Real.pi_lt_d4
      have hpref : √(24 / (5 * π)) < 1.2361 := by
        have : 24 / (5 * π) < (1.2361 : ℝ) ^ 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
        nlinarith [sq_sqrt (by positivity : (0 : ℝ) ≤ 24 / (5 * π)), sqrt_nonneg (24 / (5 * π))]
      have hq1 : √(2.4017 * 32.6) < 8.8485 := by
        have : 2.4017 * 32.6 < (8.8485 : ℝ) ^ 2 := by norm_num
        nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2.4017 * 32.6), sqrt_nonneg (2.4017 * 32.6)]
      have hq3 : (2.4017 * 32.6 : ℝ) ^ (3 / 2 : ℝ) < 693 := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add (by norm_num : (0 : ℝ) < 2.4017 * 32.6), rpow_one, ← sqrt_eq_rpow]
        nlinarith
      have hinner : √(2.4017 * 32.6) * 0.01818 + π * (2.4017 * 32.6 : ℝ) ^ (3 / 2 : ℝ) * 0.0000005 <
          8.8485 * 0.01818 + 3.1416 * 693 * 0.0000005 := by
        have ht1 : √(2.4017 * 32.6) * 0.01818 < 8.8485 * 0.01818 := by linarith
        have ht2 : π * (2.4017 * 32.6 : ℝ) ^ (3 / 2 : ℝ) < 3.1416 * 693 :=
          mul_lt_mul'' hpi_hi hq3 pi_pos.le (rpow_nonneg (by norm_num) _)
        linarith
      calc √(24 / (5 * π)) * (√(2.4017 * 32.6) * 0.01818 + π * (2.4017 * 32.6 : ℝ) ^ (3 / 2 : ℝ) * 0.0000005)
          < 1.2361 * (8.8485 * 0.01818 + 3.1416 * 693 * 0.0000005) :=
            mul_lt_mul'' hpref hinner (sqrt_nonneg _) (by positivity)
        _ < 0.2004 := by norm_num
    have hQ_comb : Q ^ (3 / 2 : ℝ) * (Q⁻¹ * ((∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), exp (-phiStar n r ρ)) + π * Q * exp (-phiStar n r (3 / 2)))) =
        (∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), Q ^ (1 / 2 : ℝ) * exp (-phiStar n r ρ)) + π * (Q ^ (3 / 2 : ℝ) * exp (-phiStar n r (3 / 2))) := by
      have h12 : Q ^ (3 / 2 : ℝ) * Q⁻¹ = Q ^ (1 / 2 : ℝ) := by
        rw [← rpow_neg_one, ← rpow_add hQ_pos]; norm_num
      rw [← mul_assoc, h12, mul_add, ← intervalIntegral.integral_const_mul]
      congr 1; rw [show Q ^ (1 / 2 : ℝ) * (π * Q * exp (-phiStar n r (3 / 2))) = π * ((Q ^ (1 / 2 : ℝ) * Q) * exp (-phiStar n r (3 / 2))) by ring,
        show Q ^ (1 / 2 : ℝ) * Q = Q ^ (3 / 2 : ℝ) by rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add hQ_pos, rpow_one]]
    have hI_mono : ∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), Q ^ (1 / 2 : ℝ) * exp (-phiStar n r ρ) ≤
        Q0 ^ (1 / 2 : ℝ) * ∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), exp (-phiStar n (r0 n) ρ) := by
      rw [← intervalIntegral.integral_const_mul]
      have hc_sqrt : Continuous (fun ρ : ℝ => 1 - √((1 + 1e-4) / (1 + ρ ^ 2))) :=
        continuous_const.sub (Real.continuous_sqrt.comp (continuous_const.div (continuous_const.add (continuous_pow 2)) fun ρ => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ρ))))
      have hc1 : Continuous (fun ρ : ℝ => exp (-phiStar n r ρ)) :=
        Real.continuous_exp.comp (((continuous_const.mul hc_sqrt).mul continuous_const).neg)
      have hc2 : Continuous (fun ρ : ℝ => exp (-phiStar n (r0 n) ρ)) :=
        Real.continuous_exp.comp (((continuous_const.mul hc_sqrt).mul continuous_const).neg)
      exact intervalIntegral.integral_mono_on (by norm_num) ((hc1.const_mul (Q ^ (1 / 2 : ℝ))).intervalIntegrable (1 / 3) (3 / 2)) ((hc2.const_mul (Q0 ^ (1 / 2 : ℝ))).intervalIntegrable (1 / 3) (3 / 2)) fun ρ hρ => hmono.2 ρ hρ.1 hρ.2
    have hsub_rho' : ∫ θ in θ0..π, exp (-phiStar n r (min (θ * (1 - r ^ n) / (1 - r)) (3 / 2))) =
        Q⁻¹ * ∫ ρ in (1 / 3 : ℝ)..(π * Q), exp (-phiStar n r (min ρ (3 / 2))) := by
      simpa only [Q, mul_div_assoc] using hsub_rho
    calc _ = (√(g / (2 * π)) * 2) * (Q⁻¹ * ∫ ρ in (1 / 3 : ℝ)..(π * Q), exp (-phiStar n r (min ρ (3 / 2)))) := by rw [hsub_rho']; ring
      _ ≤ (√(24 / (5 * π)) * Q ^ (3 / 2 : ℝ)) * (Q⁻¹ * ((∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), exp (-phiStar n r ρ)) + π * Q * exp (-phiStar n r (3 / 2)))) :=
          mul_le_mul hsqrt_g.le (mul_le_mul_of_nonneg_left hsplit_rho (inv_nonneg.mpr hQ_pos.le))
            (mul_nonneg (inv_nonneg.mpr hQ_pos.le) (intervalIntegral.integral_nonneg (by
              have hlo : θ0 * Q = 1 / 3 := by dsimp [Q]; rw [hθ0_eq]; field_simp [h1r.ne', h1rn.ne']
              nlinarith [hθ0_le_pi, hQ_pos]) fun _ _ => (exp_pos _).le)) (by positivity)
      _ = √(24 / (5 * π)) * ((∫ ρ in (1 / 3 : ℝ)..(3 / 2 : ℝ), Q ^ (1 / 2 : ℝ) * exp (-phiStar n r ρ)) + π * (Q ^ (3 / 2 : ℝ) * exp (-phiStar n r (3 / 2)))) := by rw [mul_assoc, hQ_comb]
      _ ≤ √(24 / (5 * π)) * (√(2.4017 * 32.6) * 0.01818 + π * ((2.4017 * 32.6) ^ (3 / 2 : ℝ) * 0.0000005)) :=
          mul_le_mul_of_nonneg_left (add_le_add (le_trans hI_mono hI_bd) (mul_le_mul_of_nonneg_left (le_trans hmono.1 hT_bd) pi_pos.le)) (sqrt_nonneg _)
      _ < 0.2004 := by linarith [hnum_all]
  have hsum_bd := tail_choose_sum_bounds
  have h0_eq : tildeE n 0 r = tildeD n 0 r := by
    rw [tildeE, tildeD, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    simp [qFC_comp_X3_evalR 0 hrp hr1, qBinom_comp_X3_evalR 1 0 (by omega) hrp hr1, qCyc]
    norm_num [Finset.sum_range_succ, qPoch_evalR, Finset.prod_Icc_succ_top]
    left
    have h3 : 1 - r ^ 3 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hrp.le hr1 (by norm_num))).ne'
    rw [div_self h3, mul_one]
  have hF0_eq : tildeF n 0 r = tildeE n 0 r := by rw [tildeF, if_pos (by omega)]; simp
  have hj0_ub : 6 * j0 n + 2 ≤ n := by
    have hpow : 2 ^ j0 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h1 : ∀ k : ℕ, 12 ≤ k → 6 * k + 2 ≤ 2 ^ k := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
    have h12 : 12 ≤ j0 n := by
      have : Nat.log 2 4096 ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
      have : Nat.log 2 4096 = 12 := by decide
      dsimp [j0]; omega
    exact le_trans (h1 _ h12) hpow
  have hwrap : ∀ (PF : ℕ → Polynomial ℤ) (TF : ℕ → ℝ) (S_ub : ℝ),
      (∀ j ∈ Finset.Icc 0 (j0 n), 0 < TF j) →
      (∀ j ∈ Finset.Icc 0 (j0 n), ∀ θ ∈ Set.Icc θ0 (2 * π - θ0),
        ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * Complex.I))‖ / TF j ≤ w θ) →
      (∑ j ∈ Finset.Icc 0 (j0 n), TF j / TF 0) < S_ub →
      √(g / (2 * π)) * ∑ j ∈ Finset.Icc 0 (j0 n),
        ∫ θ in θ0..(2 * π - θ0), ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * Complex.I))‖ / TF 0 < S_ub * 0.2004 := fun PF TF S_ub hpos hpt hS => by
    have hterm : ∀ j ∈ Finset.Icc 0 (j0 n),
        ∫ θ in θ0..(2 * π - θ0), ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * Complex.I))‖ / TF 0 ≤
        (TF j / TF 0) * ∫ θ in θ0..(2 * π - θ0), w θ := fun j hj => by
      rw [← intervalIntegral.integral_const_mul]
      have hc : Continuous fun θ : ℝ => ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * Complex.I))‖ / TF 0 :=
        (((PF j).continuous_eval₂ (Int.castRingHom ℂ)).comp (by fun_prop)).norm.div_const _
      exact intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable θ0 (2 * π - θ0)) ((hw_cont.const_mul _).intervalIntegrable θ0 (2 * π - θ0)) fun θ hθ => by
        have h1 := hpt j hj θ hθ
        have hm := mul_le_mul_of_nonneg_left h1 (div_nonneg (hpos j hj).le (hpos 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)).le)
        have heq : (TF j / TF 0) * (‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * Complex.I))‖ / TF j) =
            ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * Complex.I))‖ / TF 0 := by
          field_simp [(hpos j hj).ne', (hpos 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)).ne']
        rwa [heq] at hm
    have hsum_le : ∑ j ∈ Finset.Icc 0 (j0 n), ∫ θ in θ0..(2 * π - θ0), ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * Complex.I))‖ / TF 0 ≤
        (∑ j ∈ Finset.Icc 0 (j0 n), TF j / TF 0) * ∫ θ in θ0..(2 * π - θ0), w θ := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
    have hθ0_lt_pi : θ0 < π := by
      have h1 : (1 - r) / (1 - r ^ n) ≤ 1 := by rw [div_le_one h1rn]; linarith [pow_le_pow_of_le_one hrp.le hr1.le (by omega : 1 ≤ n)]
      have h2 : θ0 ≤ 1 / 3 := by
        rw [hθ0_eq, div_le_iff₀ (by positivity)]
        rw [div_le_one h1rn] at h1; linarith
      linarith [pi_gt_three]
    have hI_pos : 0 < ∫ θ in θ0..(2 * π - θ0), w θ :=
      intervalIntegral.integral_pos (by linarith) hw_cont.continuousOn (fun _ _ => (exp_pos _).le) ⟨θ0, ⟨le_rfl, by linarith⟩, exp_pos _⟩
    have hS_nn : 0 ≤ ∑ j ∈ Finset.Icc 0 (j0 n), TF j / TF 0 := Finset.sum_nonneg fun j hj => div_nonneg (hpos j hj).le (hpos 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)).le
    calc _ ≤ √(g / (2 * π)) * ((∑ j ∈ Finset.Icc 0 (j0 n), TF j / TF 0) * ∫ θ in θ0..(2 * π - θ0), w θ) :=
            mul_le_mul_of_nonneg_left hsum_le (sqrt_nonneg _)
      _ = (∑ j ∈ Finset.Icc 0 (j0 n), TF j / TF 0) * (√(g / (2 * π)) * ∫ θ in θ0..(2 * π - θ0), w θ) := by ring
      _ < S_ub * 0.2004 := by
          have hg_pos : 0 < √(g / (2 * π)) := sqrt_pos.mpr (div_pos (g_P_pos (n := n) (by omega) hrp) (by positivity))
          exact mul_lt_mul'' hS hcore hS_nn (mul_pos hg_pos hI_pos).le
  have hθ_red : ∀ θ ∈ Set.Icc θ0 (2 * π - θ0),
      let φ := if θ ≤ π then θ else θ - 2 * π
      |φ| ≤ π ∧ 1 / 3 ≤ |φ| * (1 - r ^ n) / (1 - r) ∧
      |φ| = (if θ ≤ π then θ else 2 * π - θ) ∧
      Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((φ : ℂ) * Complex.I) := fun θ hθ => by
    intro φ; dsimp only [φ]; split_ifs with hle
    · refine ⟨by rw [abs_of_nonneg (by linarith [hθ.1])]; exact hle,
        by rw [abs_of_nonneg (by linarith [hθ.1])]; have := mul_le_mul_of_nonneg_right hθ.1 (div_nonneg h1rn.le h1r.le); rw [hθ0_eq] at this; field_simp [h1r.ne', h1rn.ne'] at this ⊢; linarith,
        abs_of_nonneg (by linarith [hθ.1]), rfl⟩
    · push Not at hle
      refine ⟨by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2],
        by rw [abs_of_neg (by linarith [hθ.2])]; have hge : θ0 ≤ 2 * π - θ := by linarith [hθ.2]
           have := mul_le_mul_of_nonneg_right hge (div_nonneg h1rn.le h1r.le); rw [hθ0_eq] at this; field_simp [h1r.ne', h1rn.ne'] at this ⊢; linarith,
        by rw [abs_of_neg (by linarith [hθ.2])]; ring,
        by rw [show ((θ - 2 * π : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I - 2 * π * Complex.I by push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]⟩
  have hr32 : r ^ (-(3 : ℝ) / 2) ≤ 1.02 := by
    have hrm : (0.987238 : ℝ) ≤ r := by linarith [r0_7000_bounds.1, r0_mono (by norm_num) hn.le, hr0]
    calc r ^ (-(3 : ℝ) / 2) ≤ (0.987238 : ℝ) ^ (-(3 : ℝ) / 2) := rpow_le_rpow_of_nonpos (by norm_num) hrm (by norm_num)
      _ ≤ 1.02 := by
          have hsq : ((0.987238 : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 = ((0.987238 : ℝ) ^ 3)⁻¹ := by
            rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
          nlinarith [rpow_nonneg (by norm_num : (0 : ℝ) ≤ 0.987238) (-(3 : ℝ) / 2), (by norm_num : ((0.987238 : ℝ) ^ 3)⁻¹ ≤ (1.02 : ℝ) ^ 2)]
  have hSD : ∑ j ∈ Finset.Icc 0 (j0 n), tildeD n j r / tildeD n 0 r < 1.185 :=
    lt_of_le_of_lt (Finset.sum_le_sum fun j hj => tildeD_ub1 (by have := (Finset.mem_Icc.mp hj).2; omega) hrp hr1) (hsum_bd.2.1 n hn)
  have hSE : ∑ j ∈ Finset.Icc 0 (j0 n), tildeE n j r / tildeE n 0 r < 1.342 := by
    have hsp : Finset.Icc 0 (j0 n) = insert 0 (Finset.Icc 1 (j0 n)) := by ext j; simp; omega
    rw [hsp, Finset.sum_insert (by simp), div_self (tildeE_evalR_pos n 0 (by omega) hrp hr1).ne']
    have hr3_ub : r ^ (-3 : ℝ) ≤ 1.04 := by
      have hrm : (0.987238 : ℝ) ≤ r := by linarith [r0_7000_bounds.1, r0_mono (by norm_num) hn.le, hr0]
      calc r ^ (-3 : ℝ) ≤ (0.987238 : ℝ) ^ (-3 : ℝ) := rpow_le_rpow_of_nonpos (by norm_num) hrm (by norm_num)
        _ = ((0.987238 : ℝ) ^ 3)⁻¹ := by rw [rpow_neg (by norm_num)]; norm_cast
        _ ≤ 1.04 := by norm_num
    have hsum1 : ∑ j ∈ Finset.Icc 1 (j0 n), tildeE n j r / tildeE n 0 r ≤
        (1.04 : ℝ) * ∑ j ∈ Finset.Icc 1 (j0 n), (6 * j + 1 : ℝ) / (27 ^ j * (3 * j + 1)) * (Nat.choose (3 * j + 1) j : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_Icc.mp hj
      have h6j : 6 * j + 2 ≤ n := by have := hj'.2; omega
      have he := tildeE_ub1 (j := j) h6j hrp hr1
      rw [if_neg (by omega)] at he
      calc tildeE n j r / tildeE n 0 r
          ≤ r ^ (-3 : ℝ) * ((6 * (j : ℝ) + 1) / (3 * j + 1)) * ((Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) := he
        _ ≤ 1.04 * ((6 * (j : ℝ) + 1) / (3 * j + 1)) * ((Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr3_ub (by positivity)) (div_nonneg (Nat.cast_nonneg _) (by positivity))
        _ = (1.04 : ℝ) * ((6 * j + 1 : ℝ) / (27 ^ j * (3 * j + 1)) * (Nat.choose (3 * j + 1) j : ℝ)) := by
            field_simp [(by positivity : (27 : ℝ) ^ j ≠ 0), (by positivity : (3 * (j : ℝ) + 1) ≠ 0)]
    linarith [hsum1, hsum_bd.2.2 n hn]
  have hSF : ∑ j ∈ Finset.Icc 0 (j0 n), tildeF n j r / tildeF n 0 r < 1.329 := by
    rw [hF0_eq]
    have hrat_c : ∀ j : ℕ, (Nat.choose (3 * (j + 1) + 1) (j + 1) : ℝ) / 27 ^ (j + 1) ≤ (1 / 4 : ℝ) * ((Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) := fun j => by
      have hc_pos : 0 < (Nat.choose (3 * j + 1) j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j ≤ 3 * j + 1)
      have hq : (Nat.choose (3 * (j + 1) + 1) (j + 1) : ℝ) = ((3 * j + 4 : ℝ) * (3 * j + 2) * 3 / (2 * (j + 1) * (2 * j + 3))) * (Nat.choose (3 * j + 1) j : ℝ) := by
        rw [← choose_3j1_step j]; field_simp [hc_pos.ne']
      rw [hq, pow_succ]
      have hbd : (3 * j + 4 : ℝ) * (3 * j + 2) * 3 / (2 * (j + 1) * (2 * j + 3)) / 27 ≤ 1 / 4 := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; nlinarith
      calc _ = ((3 * j + 4 : ℝ) * (3 * j + 2) * 3 / (2 * (j + 1) * (2 * j + 3)) / 27) * ((Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hbd (by positivity)
    have htail_c : ∀ j : ℕ, (Nat.choose (3 * (j + 5) + 1) (j + 5) : ℝ) / 27 ^ (j + 5) ≤ ((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (1 / 4 : ℝ) ^ j := fun j => by
      induction j with
      | zero => simp
      | succ k ih => calc _ ≤ (1 / 4 : ℝ) * ((Nat.choose (3 * (k + 5) + 1) (k + 5) : ℝ) / 27 ^ (k + 5)) := by rw [show k + 1 + 5 = (k + 5) + 1 by omega]; exact hrat_c (k + 5)
          _ ≤ (1 / 4) * (((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (1 / 4 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = _ := by rw [pow_succ]; ring
    have hsub : Finset.Icc 0 (j0 n) ⊆ Finset.range 5 ∪ (Finset.range (j0 n + 1)).image (· + 5) := fun j hj => by
      by_cases h5 : j < 5
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr h5)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j - 5, Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega), by omega⟩)
    calc ∑ j ∈ Finset.Icc 0 (j0 n), tildeF n j r / tildeE n 0 r
        ≤ ∑ j ∈ Finset.Icc 0 (j0 n), ((6 * (j : ℝ) + 1) / (3 * j + 1)) * ((Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) :=
            Finset.sum_le_sum fun j hj => by
              have hj' := Finset.mem_Icc.mp hj; rw [tildeF, if_pos (by omega)]
              have h6j : 6 * j + 2 ≤ n := by have := hj'.2; omega
              have h1 := tildeE_ub1 (j := j) h6j hrp hr1
              have hmul : r ^ (3 * j) * (if j = 0 then (1 : ℝ) else r ^ (-3 : ℝ)) ≤ 1 := by
                by_cases hj0 : j = 0
                · subst hj0; simp
                · rw [if_neg hj0, ← rpow_natCast r (3 * j), ← rpow_add hrp]
                  have hj1r : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (by omega)
                  exact rpow_le_one hrp.le hr1.le (by push_cast; linarith)
              calc r ^ (3 * j) * tildeE n j r / tildeE n 0 r = r ^ (3 * j) * (tildeE n j r / tildeE n 0 r) := by ring
                _ ≤ r ^ (3 * j) * ((if j = 0 then (1 : ℝ) else r ^ (-3 : ℝ)) * ((6 * (j : ℝ) + 1) / (3 * j + 1)) * ((Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j)) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = (r ^ (3 * j) * (if j = 0 then (1 : ℝ) else r ^ (-3 : ℝ))) * (((6 * (j : ℝ) + 1) / (3 * j + 1)) * ((Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j)) := by ring
                _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hmul (by positivity)
                _ = _ := one_mul _
      _ ≤ (∑ j ∈ Finset.range 5, ((6 * (j : ℝ) + 1) / (3 * j + 1)) * ((Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j)) +
          (2 * (Nat.choose 16 5 : ℝ) / 27 ^ 5) * (4 / 3) := by
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) ?_
            rw [Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
              rw [Finset.mem_range] at hj1; rcases Finset.mem_image.mp hj2 with ⟨k, _, rfl⟩; omega)]
            rw [Finset.sum_image fun _ _ _ _ h => by omega]; apply add_le_add le_rfl
            calc _ ≤ ∑ k ∈ Finset.range (j0 n + 1), (2 * (Nat.choose 16 5 : ℝ) / 27 ^ 5) * (1 / 4 : ℝ) ^ k :=
                    Finset.sum_le_sum fun k _ => by
                      have hf : (6 * ((k + 5 : ℕ) : ℝ) + 1) / (3 * ((k + 5 : ℕ) : ℝ) + 1) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
                      calc _ ≤ 2 * (((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (1 / 4 : ℝ) ^ k) := mul_le_mul hf (htail_c k) (div_nonneg (Nat.cast_nonneg _) (by positivity)) (by norm_num)
                        _ = _ := by ring
              _ ≤ _ := by rw [← Finset.mul_sum]; apply mul_le_mul_of_nonneg_left _ (by positivity)
                          rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
                          have : 0 ≤ (1 / 4 : ℝ) ^ (j0 n + 1) := by positivity
                          rw [show ((1 / 4 : ℝ) ^ (j0 n + 1) - 1) / (1 / 4 - 1) = (4 / 3) * (1 - (1 / 4 : ℝ) ^ (j0 n + 1)) by ring]
                          linarith
      _ < 1.329 := by norm_num [Finset.sum_range_succ, Nat.choose]
  refine ⟨lt_of_lt_of_le (hwrap (polyD_P n) (fun j => tildeD n j r) 1.185
      (fun j hj => tildeD_evalR_pos n j (by have := (Finset.mem_Icc.mp hj).2; omega) hrp hr1)
      (fun j hj θ hθ => by have hr' := hθ_red θ hθ; rw [hr'.2.2.2]; simpa [w, hr'.2.2.1] using (leIneqTails1 hn (Finset.mem_Icc.mp hj).2 hr0 hr1 hr'.1 hr'.2.1 (Or.inr trivial)).1) hSD) (by norm_num),
    lt_of_lt_of_le (hwrap (polyE_P n) (fun j => tildeE n j r) 1.342
      (fun j hj => tildeE_evalR_pos n j (by have := (Finset.mem_Icc.mp hj).2; omega) hrp hr1)
      (fun j hj θ hθ => by have hr' := hθ_red θ hθ; rw [hr'.2.2.2]; simpa [w, hr'.2.2.1] using (leIneqTails1 hn (Finset.mem_Icc.mp hj).2 hr0 hr1 hr'.1 hr'.2.1 (Or.inr trivial)).2.1) hSE) (by norm_num),
    lt_of_lt_of_le (hwrap (polyF_P n) (fun j => tildeF n j r) 1.329
      (fun j hj => by rw [tildeF, if_pos (by have := (Finset.mem_Icc.mp hj).2; omega)]; exact mul_pos (pow_pos hrp _) (tildeE_evalR_pos n j (by have := (Finset.mem_Icc.mp hj).2; omega) hrp hr1))
      (fun j hj θ hθ => by have hr' := hθ_red θ hθ; rw [hr'.2.2.2]; simpa [w, hr'.2.2.1] using (leIneqTails1 hn (Finset.mem_Icc.mp hj).2 hr0 hr1 hr'.1 hr'.2.1 (Or.inr trivial)).2.2) hSF) (by norm_num)⟩
end

private lemma qB_eq_qBinom (n k : ℕ) :
    (Nat.rec (motive := fun _ => ℕ → Polynomial ℤ) (fun k => if k=0 then 1 else 0)
      (fun (n : ℕ) (f : ℕ → Polynomial ℤ) (k : ℕ) => match k with | 0 => 1 | k+1 => f (k+1)+(Polynomial.X : Polynomial ℤ)^(n-k)*f k) n k) = qBinom n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [qBinom]
  | succ n ih =>
    cases k with
    | zero => simp [qBinom]
    | succ k => dsimp only; rw [qBinom, ih (k+1), ih k]
private lemma qB_fn_eq :
    (Nat.rec (motive := fun _ => ℕ → Polynomial ℤ) (fun k => if k=0 then 1 else 0)
      (fun (n : ℕ) (f : ℕ → Polynomial ℤ) (k : ℕ) => match k with | 0 => 1 | k+1 => f (k+1)+(Polynomial.X : Polynomial ℤ)^(n-k)*f k)) = qBinom :=
  funext fun n => funext fun k => qB_eq_qBinom n k

end MO29233H4
theorem OMA.solution : OMA.R_mo_29233_R1_H2_R2.H4 := by
  have hgen : ∀ (qB : ℕ → ℕ → Polynomial ℤ), qB = MO29233H4.qBinom →
      let qC : ℕ → Polynomial ℤ := fun j => (∑ i ∈ range (j+1), (X:Polynomial ℤ)^(3*i))-(∑ i ∈ range j, X^(3*i+1))+(∑ i ∈ range j, X^(3*j+3+3*i))-(∑ i ∈ range j, X^(3*j+2+3*i))
      let pP : ℕ → ℕ → Polynomial ℤ := fun n j => X^(3*j*j+3*j)*(∏ k ∈ Icc (3*j+2) (n-3*j-1), (1+X^k+X^(2*k)))*(∏ k ∈ Icc (n-3*j) (n-j-1), (1-X^(3*k)))
      let pD := fun n j => pP n j*(qB (3*j+1) j).comp (X^3)
      let pE := fun n j => pP n j*(((X-1)*qB (3*j+1) j)/ₘ(X^(3*j+1)-1)).comp (X^3)*qC j
      ∀ n : ℕ, 7000<n → ∀ r : ℝ, Real.exp (-√(2/√3/n))<r → r<1 →
        let t0 := (1-r)/(3*(1-r^n))
        let g := ∑ k ∈ Icc 2 (n-1), (k:ℝ)^2*r^k*(1+4*r^k+r^(2*k))/(1+r^k+r^(2*k))^2
        let P0 := ∏ k ∈ Icc 2 (n-1), (1+r^k+r^(2*k))
        let iv := fun p : Polynomial ℤ => ∫ θ in t0..(2*Real.pi-t0), ‖p.eval₂ (Int.castRingHom ℂ) ((r:ℂ)*Complex.exp (θ*Complex.I))‖/P0
        (√(g/(2*Real.pi))*∑ j ∈ Icc 0 (Nat.log 2 n), iv (pD n j) < 0.2375) ∧
        (√(g/(2*Real.pi))*∑ j ∈ Icc 0 (Nat.log 2 n), iv (pE n j) < 0.2700) ∧
        (√(g/(2*Real.pi))*∑ j ∈ Icc 0 (Nat.log 2 n), iv (X^(3*j)*pE n j) < 0.2665) := by
    rintro qB rfl qC pP pD pE n hn r hr0 hr1
    have hj0_ub : 6 * MO29233H4.j0 n + 2 ≤ n := by
      have hpow : 2 ^ MO29233H4.j0 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      have h1 : ∀ k : ℕ, 12 ≤ k → 6 * k + 2 ≤ 2 ^ k := fun k hk => by
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          omega
      have h12 : 12 ≤ MO29233H4.j0 n := by
        have : Nat.log 2 4096 ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
        have : Nat.log 2 4096 = 12 := by decide
        dsimp [MO29233H4.j0]; omega
      exact le_trans (h1 _ h12) hpow
    have hrp : 0 < r := lt_trans (MO29233H4.r0_pos n) hr0
    have h0D : MO29233H4.tildeD n 0 r = ∏ k ∈ Finset.Icc 2 (n - 1), (1 + r ^ k + r ^ (2 * k)) := by
      rw [MO29233H4.tildeD, if_pos (by omega), if_pos (by omega)]
      simp [MO29233H4.qBinom, Finset.Icc_eq_empty (by omega : ¬ n ≤ n - 1)]
    have h0E : MO29233H4.tildeE n 0 r = MO29233H4.tildeD n 0 r := by
      rw [MO29233H4.tildeE, MO29233H4.tildeD, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      simp [MO29233H4.qFC_comp_X3_evalR 0 hrp hr1]
      norm_num [Finset.sum_range_succ, MO29233H4.qPoch_evalR, Finset.prod_Icc_succ_top]
      left; rw [div_self (sub_pos.mpr (pow_lt_one₀ hrp.le hr1 (by norm_num))).ne', mul_one]
    have h0F : MO29233H4.tildeF n 0 r = MO29233H4.tildeD n 0 r := by rw [MO29233H4.tildeF, if_pos (by omega)]; simp [h0E]
    have ht0 : MO29233H4.theta0 n r = (1 - r) / (3 * (1 - r ^ n)) := by simp [MO29233H4.theta0, hr1]
    have hT := MO29233H4.leIneqTail hn hr0 hr1
    have hpD : ∀ j ≤ Nat.log 2 n,
        (Polynomial.X ^ (3 * j * j + 3 * j) * (∏ i ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ i + Polynomial.X ^ (2 * i))) * (∏ i ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * i)))) * (MO29233H4.qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) = MO29233H4.polyD_P n j := fun j hj => by
      dsimp only [MO29233H4.j0] at hj0_ub; rw [MO29233H4.polyD_P, if_pos (by omega), if_pos (by omega)]; ring
    have hpE : ∀ j ≤ Nat.log 2 n,
        (Polynomial.X ^ (3 * j * j + 3 * j) * (∏ i ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ i + Polynomial.X ^ (2 * i))) * (∏ i ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * i)))) * (((Polynomial.X - 1) * MO29233H4.qBinom (3 * j + 1) j) /ₘ (Polynomial.X ^ (3 * j + 1) - 1)).comp (Polynomial.X ^ 3) * MO29233H4.qCyc j = MO29233H4.polyE_P n j := fun j hj => by
      dsimp only [MO29233H4.j0] at hj0_ub; rw [MO29233H4.polyE_P, if_pos (by omega), if_pos (by omega), MO29233H4.qFC]; ring
    have hpF : ∀ j ≤ Nat.log 2 n, Polynomial.X ^ (3 * j) * MO29233H4.polyE_P n j = MO29233H4.polyF_P n j := fun j hj => by
      dsimp only [MO29233H4.j0] at hj0_ub; rw [MO29233H4.polyF_P, if_pos (by omega)]
    dsimp only [MO29233H4.g_P, MO29233H4.j0, MO29233H4.qCyc] at hT hpD hpE hpF
    rw [h0F, h0E, h0D, ht0] at hT
    dsimp only [qC, pP, pD, pE]
    refine ⟨lt_of_eq_of_lt ?_ hT.1, lt_of_eq_of_lt ?_ hT.2.1, lt_of_eq_of_lt ?_ hT.2.2⟩
    · refine congrArg (fun s => _ * s) (Finset.sum_congr rfl fun j hj => ?_); rw [hpD j (Finset.mem_Icc.mp hj).2]
    · refine congrArg (fun s => _ * s) (Finset.sum_congr rfl fun j hj => ?_); rw [hpE j (Finset.mem_Icc.mp hj).2]
    · refine congrArg (fun s => _ * s) (Finset.sum_congr rfl fun j hj => ?_); rw [hpE j (Finset.mem_Icc.mp hj).2, hpF j (Finset.mem_Icc.mp hj).2]
  exact hgen _ MO29233H4.qB_fn_eq
