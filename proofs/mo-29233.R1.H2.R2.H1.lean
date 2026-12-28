import OMAReductions.R_mo_29233_R1_H2_R2
import Mathlib
open scoped BigOperators
open Polynomial Finset
namespace MO29233H1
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
lemma qPoch_coeff_zero' (s m : ℕ) (hs : 0 < s) : (qPoch s m).coeff 0 = 1 := by
  simpa [Polynomial.coeff_zero_eq_eval_zero] using qPoch_eval_zero s m hs
lemma qPoch_natDegree_le (s m : ℕ) :
    (qPoch s m).natDegree ≤ s * (m * (m + 1) / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qPoch_succ]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (1 - (Polynomial.X : Polynomial ℤ) ^ (s * (m + 1))).natDegree ≤ s * (m + 1) := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    have h2 : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
      have : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
    calc (qPoch s m).natDegree + (1 - (Polynomial.X : Polynomial ℤ) ^ (s * (m + 1))).natDegree
        ≤ s * (m * (m + 1) / 2) + s * (m + 1) := Nat.add_le_add ih h1
      _ = s * ((m + 1) * (m + 2) / 2) := by rw [h2]; ring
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
lemma qBinom_symm {n k : ℕ} (h : k ≤ n) : qBinom n k = qBinom n (n - k) := by
  have h1 := qBinom_mul_qPoch n k h
  have h2 := qBinom_mul_qPoch n (n - k) (Nat.sub_le n k)
  rw [Nat.sub_sub_self h] at h2
  have heq : qBinom n k * (qPoch 1 k * qPoch 1 (n - k)) =
      qBinom n (n - k) * (qPoch 1 k * qPoch 1 (n - k)) := by
    calc qBinom n k * (qPoch 1 k * qPoch 1 (n - k))
        = qBinom n k * qPoch 1 k * qPoch 1 (n - k) := by ring
      _ = qPoch 1 n := h1
      _ = qBinom n (n - k) * qPoch 1 (n - k) * qPoch 1 k := h2.symm
      _ = qBinom n (n - k) * (qPoch 1 k * qPoch 1 (n - k)) := by ring
  exact mul_right_cancel₀ (mul_ne_zero (qPoch_ne_zero 1 k one_pos)
    (qPoch_ne_zero 1 (n - k) one_pos)) heq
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
noncomputable abbrev toPS (p : Polynomial ℤ) : PowerSeries ℚ := (p.map (Int.castRingHom ℚ) : PowerSeries ℚ)
lemma toPS_coeff (p : Polynomial ℤ) (k : ℕ) : (PowerSeries.coeff k) (toPS p) = (p.coeff k : ℚ) :=
  by rw [Polynomial.coeff_coe, Polynomial.coeff_map]; rfl
lemma ps_inv_mul_cancel {p : PowerSeries ℚ} (h : PowerSeries.constantCoeff p = 1) :
    p * p⁻¹ = 1 := by
  have hu : IsUnit p := by
    rw [PowerSeries.isUnit_iff_constantCoeff, h]
    exact isUnit_one
  exact PowerSeries.mul_inv_cancel p (by rw [h]; exact one_ne_zero)
lemma ps_mul_inv_cancel {p : PowerSeries ℚ} (h : PowerSeries.constantCoeff p = 1) :
    p⁻¹ * p = 1 := by
  rw [mul_comm]; exact ps_inv_mul_cancel h
lemma ps_inv_mul_eq {a b : PowerSeries ℚ} (ha : PowerSeries.constantCoeff a = 1)
    (hb : PowerSeries.constantCoeff b = 1) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : PowerSeries.constantCoeff (a * b) = 1 := by simp [ha, hb]
  have h1 : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    calc (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by ring
      _ = 1 := by rw [ps_inv_mul_cancel ha, ps_inv_mul_cancel hb, mul_one]
  have h2 := congr_arg ((a * b)⁻¹ * ·) h1
  simpa only [← mul_assoc, ps_mul_inv_cancel hab, one_mul, mul_one] using h2.symm
lemma ps_inv_coeff_nonneg_of_neg {p : PowerSeries ℚ}
    (h0 : PowerSeries.constantCoeff p = 1)
    (hneg : ∀ k, 1 ≤ k → (PowerSeries.coeff k) p ≤ 0) :
    ∀ k, 0 ≤ (PowerSeries.coeff k) p⁻¹ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hmul := congr_arg (PowerSeries.coeff k) (ps_inv_mul_cancel h0)
    rw [PowerSeries.coeff_mul] at hmul
    by_cases hk : k = 0
    · subst hk
      have h00 : HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} := rfl
      rw [h00, Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff, h0, one_mul, map_one] at hmul
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      linarith
    · have h1 : (PowerSeries.coeff k) (1 : PowerSeries ℚ) = 0 := by
        rw [PowerSeries.coeff_one, if_neg hk]
      rw [h1] at hmul
      have hmem0k : (0, k) ∈ HasAntidiagonal.antidiagonal k := by
        simp [HasAntidiagonal.mem_antidiagonal]
      have hsplit : ∑ x ∈ HasAntidiagonal.antidiagonal k,
            (PowerSeries.coeff x.1) p * (PowerSeries.coeff x.2) p⁻¹ =
          (PowerSeries.coeff 0) p * (PowerSeries.coeff k) p⁻¹ +
          ∑ x ∈ (HasAntidiagonal.antidiagonal k).erase (0, k),
            (PowerSeries.coeff x.1) p * (PowerSeries.coeff x.2) p⁻¹ := by
        rw [← Finset.add_sum_erase _ _ hmem0k]
      rw [hsplit, PowerSeries.coeff_zero_eq_constantCoeff, h0, one_mul] at hmul
      have hrest : ∑ x ∈ (HasAntidiagonal.antidiagonal k).erase (0, k),
            (PowerSeries.coeff x.1) p * (PowerSeries.coeff x.2) p⁻¹ ≤ 0 := by
        refine Finset.sum_nonpos fun x hx => ?_
        have hsum : x.1 + x.2 = k := HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        have hne : x ≠ (0, k) := (Finset.mem_erase.mp hx).1
        have hx1 : 1 ≤ x.1 := by
          by_contra h0'; push Not at h0'
          have : x.1 = 0 := by omega
          exact hne (Prod.ext this (by omega))
        exact mul_nonpos_of_nonpos_of_nonneg (hneg x.1 hx1) (ih x.2 (by omega))
      linarith
lemma ps_mul_coeff_nonneg {f g : PowerSeries ℚ}
    (hf : ∀ k, 0 ≤ (PowerSeries.coeff k) f) (hg : ∀ k, 0 ≤ (PowerSeries.coeff k) g) (k : ℕ) :
    0 ≤ (PowerSeries.coeff k) (f * g) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hf x.1) (hg x.2)
lemma qPoch_constantCoeff (s m : ℕ) (hs : 0 < s) :
    PowerSeries.constantCoeff (toPS (qPoch s m)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, toPS_coeff, qPoch_coeff_zero' s m hs, Int.cast_one]
lemma qPoch_toPS_ne_zero (s m : ℕ) (hs : 0 < s) : toPS (qPoch s m) ≠ 0 := by
  intro h
  have := congr_arg PowerSeries.constantCoeff h
  rw [qPoch_constantCoeff s m hs, map_zero] at this
  exact one_ne_zero this
noncomputable def qPochAP (b a m : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range m, (1 - (Polynomial.X : Polynomial ℤ) ^ (b * j + a))
lemma qPochAP_coeff_zero {b a : ℕ} (ha : 0 < a) (m : ℕ) : (qPochAP b a m).coeff 0 = 1 := by
  induction m with
  | zero => simp [qPochAP]
  | succ m ih =>
    rw [qPochAP, Finset.prod_range_succ, ← qPochAP, Polynomial.mul_coeff_zero, ih, one_mul,
      Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_X_pow,
      if_neg (by omega : 0 ≠ b * m + a), sub_zero]
lemma qPochAP_coeff_stab {b a : ℕ} (hb : 0 < b) {m k : ℕ} (hm : k < b * m + a) :
    (qPochAP b a (m + 1)).coeff k = (qPochAP b a m).coeff k := by
  rw [qPochAP, Finset.prod_range_succ, ← qPochAP, mul_sub, mul_one, Polynomial.coeff_sub,
    mul_comm _ (Polynomial.X ^ (b * m + a)), Polynomial.coeff_X_pow_mul',
    if_neg (by omega : ¬ b * m + a ≤ k), sub_zero]
noncomputable def qPochAPInf (b a : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => ((qPochAP b a (k + 1)).coeff k : ℚ)
lemma qPochAPInf_coeff_eq {b a m k : ℕ} (hb : 0 < b) (hm : k < b * m + a) :
    (PowerSeries.coeff k) (qPochAPInf b a) = ((qPochAP b a m).coeff k : ℚ) := by
  rw [qPochAPInf, PowerSeries.coeff_mk]
  have hmono : ∀ t, m ≤ t → (qPochAP b a t).coeff k = (qPochAP b a m).coeff k := by
    intro t ht
    induction ht with
    | refl => rfl
    | @step t ht ih =>
      rw [qPochAP_coeff_stab hb (lt_of_lt_of_le hm (Nat.add_le_add_right (Nat.mul_le_mul_left b ht) a)), ih]
  by_cases hle : m ≤ k + 1
  · exact_mod_cast hmono (k + 1) hle
  · have h2 : k + 1 ≤ m := by omega
    have hst : ∀ t, k + 1 ≤ t → (qPochAP b a t).coeff k = (qPochAP b a (k + 1)).coeff k := by
      intro t ht
      induction ht with
      | refl => rfl
      | @step t ht ih =>
        rw [qPochAP_coeff_stab hb (by
          have h1 : k < b * (k + 1) + a := by nlinarith
          exact lt_of_lt_of_le h1 (Nat.add_le_add_right (Nat.mul_le_mul_left b ht) a)), ih]
    exact_mod_cast (hst m h2).symm
lemma qPochAPInf_constantCoeff {b a : ℕ} (hb : 0 < b) (ha : 0 < a) :
    PowerSeries.constantCoeff (qPochAPInf b a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,
    qPochAPInf_coeff_eq hb (show 0 < b * 0 + a by omega), qPochAP_coeff_zero ha, Int.cast_one]
noncomputable abbrev qPochInf (s : ℕ) : PowerSeries ℚ := qPochAPInf s s
lemma qPochInf_coeff_eq {s m k : ℕ} (hs : 0 < s) (hm : k < s * (m + 1)) :
    (PowerSeries.coeff k) (qPochInf s) = ((qPoch s m).coeff k : ℚ) := by
  have heq : qPochAP s s m = qPoch s m := by
    simp only [qPochAP, qPoch]
    refine Finset.prod_congr rfl fun j _ => by congr 2
  rw [qPochInf, qPochAPInf_coeff_eq hs (show k < s * m + s by nlinarith), heq]
lemma qPochInf_constantCoeff {s : ℕ} (hs : 0 < s) :
    PowerSeries.constantCoeff (qPochInf s) = 1 :=
  qPochAPInf_constantCoeff hs hs
lemma qPochInf_mul_inv_split_mod9 :
    qPochInf 1 =
      qPochAPInf 9 1 * qPochAPInf 9 8 * qPochAPInf 9 2 * qPochAPInf 9 7 *
      qPochAPInf 9 3 * qPochAPInf 9 6 * qPochAPInf 9 4 * qPochAPInf 9 5 *
      qPochInf 9 := by
  ext k
  have h1 : (PowerSeries.coeff k) (qPochInf 1) = (qPoch 1 (9 * (k + 1))).coeff k :=
    qPochInf_coeff_eq one_pos (by omega)
  have hprod : qPoch 1 (9 * (k + 1)) =
      qPochAP 9 1 (k + 1) * qPochAP 9 8 (k + 1) *
      qPochAP 9 2 (k + 1) * qPochAP 9 7 (k + 1) *
      qPochAP 9 3 (k + 1) * qPochAP 9 6 (k + 1) *
      qPochAP 9 4 (k + 1) * qPochAP 9 5 (k + 1) *
      qPochAP 9 9 (k + 1) := by
    induction (k + 1) with
    | zero => simp [qPoch, qPochAP]
    | succ m ih =>
      rw [show 9 * (m + 1) = 9 * m + 9 from by ring]
      simp only [qPoch, qPochAP] at ih ⊢
      have hsplit9 :
          ∏ j ∈ Finset.range (9 * m + 9), (1 - (Polynomial.X : Polynomial ℤ) ^ (1 * (j + 1))) =
          (∏ j ∈ Finset.range (9 * m), (1 - Polynomial.X ^ (1 * (j + 1)))) *
          ((1 - Polynomial.X ^ (9 * m + 1)) * (1 - Polynomial.X ^ (9 * m + 2)) *
           (1 - Polynomial.X ^ (9 * m + 3)) * (1 - Polynomial.X ^ (9 * m + 4)) *
           (1 - Polynomial.X ^ (9 * m + 5)) * (1 - Polynomial.X ^ (9 * m + 6)) *
           (1 - Polynomial.X ^ (9 * m + 7)) * (1 - Polynomial.X ^ (9 * m + 8)) *
           (1 - Polynomial.X ^ (9 * m + 9))) := by
        simp only [Finset.prod_range_succ, one_mul]
        rw [show 9 * m + 1 + 1 = 9 * m + 2 by omega, show 9 * m + 2 + 1 = 9 * m + 3 by omega,
          show 9 * m + 3 + 1 = 9 * m + 4 by omega, show 9 * m + 4 + 1 = 9 * m + 5 by omega,
          show 9 * m + 5 + 1 = 9 * m + 6 by omega, show 9 * m + 6 + 1 = 9 * m + 7 by omega,
          show 9 * m + 7 + 1 = 9 * m + 8 by omega, show 9 * m + 8 + 1 = 9 * m + 9 by omega]
        ring
      have ih' : ∏ j ∈ Finset.range (9 * m), (1 - (Polynomial.X : Polynomial ℤ) ^ (1 * (j + 1))) =
          (∏ j ∈ Finset.range m, (1 - Polynomial.X ^ (9 * j + 1))) *
          (∏ j ∈ Finset.range m, (1 - Polynomial.X ^ (9 * j + 8))) *
          (∏ j ∈ Finset.range m, (1 - Polynomial.X ^ (9 * j + 2))) *
          (∏ j ∈ Finset.range m, (1 - Polynomial.X ^ (9 * j + 7))) *
          (∏ j ∈ Finset.range m, (1 - Polynomial.X ^ (9 * j + 3))) *
          (∏ j ∈ Finset.range m, (1 - Polynomial.X ^ (9 * j + 6))) *
          (∏ j ∈ Finset.range m, (1 - Polynomial.X ^ (9 * j + 4))) *
          (∏ j ∈ Finset.range m, (1 - Polynomial.X ^ (9 * j + 5))) *
          (∏ j ∈ Finset.range m, (1 - Polynomial.X ^ (9 * j + 9))) := ih
      rw [hsplit9, ih']
      simp only [Finset.prod_range_succ]; ring
  rw [h1, hprod]
  have hcongr : ∀ {f g : PowerSeries ℚ}, (∀ t ≤ k, (PowerSeries.coeff t) f = (PowerSeries.coeff t) g) →
      (PowerSeries.coeff k) f = (PowerSeries.coeff k) g := fun h => h k le_rfl
  have hmul_congr : ∀ {f₁ g₁ f₂ g₂ : PowerSeries ℚ},
      (∀ t ≤ k, (PowerSeries.coeff t) f₁ = (PowerSeries.coeff t) g₁) →
      (∀ t ≤ k, (PowerSeries.coeff t) f₂ = (PowerSeries.coeff t) g₂) →
      ∀ t ≤ k, (PowerSeries.coeff t) (f₁ * f₂) = (PowerSeries.coeff t) (g₁ * g₂) := by
    intro f₁ g₁ f₂ g₂ h₁ h₂ t ht
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hs := HasAntidiagonal.mem_antidiagonal.mp hx
    rw [h₁ x.1 (by omega), h₂ x.2 (by omega)]
  have hAP : ∀ a, 0 < a → ∀ t ≤ k,
      (PowerSeries.coeff t) (toPS (qPochAP 9 a (k + 1))) = (PowerSeries.coeff t) (qPochAPInf 9 a) := by
    intro a ha t ht
    rw [toPS_coeff, qPochAPInf_coeff_eq (by norm_num : 0 < 9) (m := k + 1) (by omega)]
  rw [← toPS_coeff]
  have hcast : ∀ p q : Polynomial ℤ, toPS (p * q) = toPS p * toPS q := fun p q => by
    simp [toPS, Polynomial.map_mul, Polynomial.coe_mul]
  simp only [hcast]
  exact hcongr (hmul_congr (hmul_congr (hmul_congr (hmul_congr (hmul_congr (hmul_congr
    (hmul_congr (hmul_congr (hAP 1 (by norm_num)) (hAP 8 (by norm_num)))
      (hAP 2 (by norm_num))) (hAP 7 (by norm_num)))
    (hAP 3 (by norm_num))) (hAP 6 (by norm_num)))
    (hAP 4 (by norm_num))) (hAP 5 (by norm_num))) (hAP 9 (by norm_num)))
noncomputable def borweinPoly (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1)) *
    (1 - Polynomial.X ^ (3 * j + 2))
noncomputable def borweinA (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => ((borweinPoly n).coeff (3 * m) : ℚ)
noncomputable def borweinB (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => -((borweinPoly n).coeff (3 * m + 1) : ℚ)
noncomputable def borweinC (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => -((borweinPoly n).coeff (3 * m + 2) : ℚ)
lemma borweinA_succ (n : ℕ) :
    borweinA (n + 1) = (1 + PowerSeries.X ^ (2 * n + 1)) * borweinA n +
      PowerSeries.X ^ (n + 1) * borweinB n + PowerSeries.X ^ (n + 1) * borweinC n := by
  ext m
  have hpoly : borweinPoly (n + 1) = borweinPoly n *
      (1 - Polynomial.X ^ (3 * n + 1) - Polynomial.X ^ (3 * n + 2) +
        Polynomial.X ^ (6 * n + 3)) := by
    rw [borweinPoly, Finset.prod_range_succ, ← borweinPoly]
    have : 3 * n + 1 + (3 * n + 2) = 6 * n + 3 := by ring
    calc borweinPoly n * ((1 - Polynomial.X ^ (3 * n + 1)) * (1 - Polynomial.X ^ (3 * n + 2)))
        = borweinPoly n * (1 - Polynomial.X ^ (3 * n + 1) - Polynomial.X ^ (3 * n + 2) +
            Polynomial.X ^ (3 * n + 1) * Polynomial.X ^ (3 * n + 2)) := by ring
      _ = borweinPoly n * (1 - Polynomial.X ^ (3 * n + 1) - Polynomial.X ^ (3 * n + 2) +
            Polynomial.X ^ (6 * n + 3)) := by rw [← pow_add, this]
  simp only [borweinA, borweinB, borweinC, add_mul, one_mul, map_add, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow_mul']
  rw [hpoly]
  simp only [mul_add, mul_sub, mul_one, Polynomial.coeff_add, Polynomial.coeff_sub]
  rw [mul_comm (borweinPoly n) (Polynomial.X ^ (3 * n + 1)),
    mul_comm (borweinPoly n) (Polynomial.X ^ (3 * n + 2)),
    mul_comm (borweinPoly n) (Polynomial.X ^ (6 * n + 3)),
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
  split_ifs <;> try omega
  all_goals
    try (rw [show 3 * m - (6 * n + 3) = 3 * (m - (2 * n + 1)) by omega])
    try (rw [show 3 * m - (3 * n + 1) = 3 * (m - (n + 1)) + 2 by omega])
    try (rw [show 3 * m - (3 * n + 2) = 3 * (m - (n + 1)) + 1 by omega])
    push_cast; ring
lemma borweinB_succ (n : ℕ) :
    borweinB (n + 1) = (1 + PowerSeries.X ^ (2 * n + 1)) * borweinB n +
      PowerSeries.X ^ n * borweinA n - PowerSeries.X ^ (n + 1) * borweinC n := by
  ext m
  have hpoly : borweinPoly (n + 1) = borweinPoly n *
      (1 - Polynomial.X ^ (3 * n + 1) - Polynomial.X ^ (3 * n + 2) +
        Polynomial.X ^ (6 * n + 3)) := by
    rw [borweinPoly, Finset.prod_range_succ, ← borweinPoly]
    calc borweinPoly n * ((1 - Polynomial.X ^ (3 * n + 1)) * (1 - Polynomial.X ^ (3 * n + 2)))
        = borweinPoly n * (1 - Polynomial.X ^ (3 * n + 1) - Polynomial.X ^ (3 * n + 2) +
            Polynomial.X ^ (3 * n + 1) * Polynomial.X ^ (3 * n + 2)) := by ring
      _ = borweinPoly n * (1 - Polynomial.X ^ (3 * n + 1) - Polynomial.X ^ (3 * n + 2) +
            Polynomial.X ^ (6 * n + 3)) := by rw [← pow_add, show 3 * n + 1 + (3 * n + 2) = 6 * n + 3 by ring]
  simp only [borweinA, borweinB, borweinC, add_mul, one_mul, map_add, map_sub, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow_mul']
  rw [hpoly]
  simp only [mul_add, mul_sub, mul_one, Polynomial.coeff_add, Polynomial.coeff_sub]
  rw [mul_comm (borweinPoly n) (Polynomial.X ^ (3 * n + 1)),
    mul_comm (borweinPoly n) (Polynomial.X ^ (3 * n + 2)),
    mul_comm (borweinPoly n) (Polynomial.X ^ (6 * n + 3)),
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
  split_ifs <;> try omega
  all_goals
    try (rw [show 3 * m + 1 - (6 * n + 3) = 3 * (m - (2 * n + 1)) + 1 by omega])
    try (rw [show 3 * m + 1 - (3 * n + 1) = 3 * (m - n) by omega])
    try (rw [show 3 * m + 1 - (3 * n + 2) = 3 * (m - (n + 1)) + 2 by omega])
    push_cast; ring
lemma borweinC_succ (n : ℕ) :
    borweinC (n + 1) = (1 + PowerSeries.X ^ (2 * n + 1)) * borweinC n +
      PowerSeries.X ^ n * borweinA n - PowerSeries.X ^ n * borweinB n := by
  ext m
  have hpoly : borweinPoly (n + 1) = borweinPoly n *
      (1 - Polynomial.X ^ (3 * n + 1) - Polynomial.X ^ (3 * n + 2) +
        Polynomial.X ^ (6 * n + 3)) := by
    rw [borweinPoly, Finset.prod_range_succ, ← borweinPoly]
    calc borweinPoly n * ((1 - Polynomial.X ^ (3 * n + 1)) * (1 - Polynomial.X ^ (3 * n + 2)))
        = borweinPoly n * (1 - Polynomial.X ^ (3 * n + 1) - Polynomial.X ^ (3 * n + 2) +
            Polynomial.X ^ (3 * n + 1) * Polynomial.X ^ (3 * n + 2)) := by ring
      _ = borweinPoly n * (1 - Polynomial.X ^ (3 * n + 1) - Polynomial.X ^ (3 * n + 2) +
            Polynomial.X ^ (6 * n + 3)) := by rw [← pow_add, show 3 * n + 1 + (3 * n + 2) = 6 * n + 3 by ring]
  simp only [borweinA, borweinB, borweinC, add_mul, one_mul, map_add, map_sub, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow_mul']
  rw [hpoly]
  simp only [mul_add, mul_sub, mul_one, Polynomial.coeff_add, Polynomial.coeff_sub]
  rw [mul_comm (borweinPoly n) (Polynomial.X ^ (3 * n + 1)),
    mul_comm (borweinPoly n) (Polynomial.X ^ (3 * n + 2)),
    mul_comm (borweinPoly n) (Polynomial.X ^ (6 * n + 3)),
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
  split_ifs <;> try omega
  all_goals
    try (rw [show 3 * m + 2 - (6 * n + 3) = 3 * (m - (2 * n + 1)) + 2 by omega])
    try (rw [show 3 * m + 2 - (3 * n + 1) = 3 * (m - n) + 1 by omega])
    try (rw [show 3 * m + 2 - (3 * n + 2) = 3 * (m - n) by omega])
    push_cast; ring
noncomputable def termA (n j : ℕ) : PowerSeries ℚ :=
  if 3 * j ≤ n ∧ 1 ≤ n then
    PowerSeries.X ^ (3 * j * j) * (1 - PowerSeries.X ^ (2 * n)) *
      toPS (qPoch 3 (n - j - 1)) * toPS (qPoch 1 (3 * j)) *
      (toPS (qPoch 1 (n - 3 * j)))⁻¹ * (toPS (qPoch 3 (2 * j)))⁻¹ * (toPS (qPoch 3 j))⁻¹
  else 0
noncomputable def termB (n j : ℕ) : PowerSeries ℚ :=
  if 3 * j + 1 ≤ n then
    PowerSeries.X ^ (3 * j * j + 3 * j) *
      (1 - PowerSeries.X ^ (3 * j + 2) + PowerSeries.X ^ (n + 1) - PowerSeries.X ^ (n + 3 * j + 2)) *
      toPS (qPoch 3 (n - j - 1)) * toPS (qPoch 1 (3 * j)) *
      (toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ * (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹
  else 0
noncomputable def termC (n j : ℕ) : PowerSeries ℚ :=
  if 3 * j + 1 ≤ n then
    PowerSeries.X ^ (3 * j * j + 3 * j) *
      (1 - PowerSeries.X ^ (3 * j + 1) + PowerSeries.X ^ n - PowerSeries.X ^ (n + 3 * j + 2)) *
      toPS (qPoch 3 (n - j - 1)) * toPS (qPoch 1 (3 * j)) *
      (toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ * (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹
  else 0
private noncomputable def teleA (n j : ℕ) : PowerSeries ℚ :=
  if 3 * j + 3 ≤ n then
    -(PowerSeries.X ^ (3 * j * j + 3 * j + n) *
      toPS (qPoch 3 (n - j - 2)) * toPS (qPoch 1 (3 * j + 2)) *
      (toPS (qPoch 1 (n - 3 * j - 3)))⁻¹ * (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹)
  else 0
private lemma qPoch_ps_succ (s m : ℕ) :
    toPS (qPoch s (m + 1)) = toPS (qPoch s m) * (1 - PowerSeries.X ^ (s * (m + 1))) := by
  simp [toPS, qPoch_succ, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
private lemma termB_rec (n j : ℕ) (hn : 1 ≤ n) :
    termB (n + 1) j = (1 + PowerSeries.X ^ (2 * n + 1)) * termB n j +
      PowerSeries.X ^ n * termA n j - PowerSeries.X ^ (n + 1) * termC n j := by
  by_cases h1 : 3 * j + 1 ≤ n
  · have h2 : 3 * j + 1 ≤ n + 1 := by omega
    have h3 : 3 * j ≤ n := by omega
    simp only [termA, termB, termC, if_pos h1, if_pos h2, if_pos (⟨h3, hn⟩ : 3 * j ≤ n ∧ 1 ≤ n)]
    set P3 := toPS (qPoch 3 (n - j - 1))
    set P1 := toPS (qPoch 1 (3 * j))
    set Q1 := toPS (qPoch 1 (n - 3 * j - 1))
    set Q3 := toPS (qPoch 3 (2 * j))
    set Qj := toPS (qPoch 3 j)
    have hP3 : toPS (qPoch 3 (n + 1 - j - 1)) = P3 * (1 - PowerSeries.X ^ (3 * n - 3 * j)) := by
      have : n + 1 - j - 1 = (n - j - 1) + 1 := by omega
      rw [this, qPoch_ps_succ]; congr 3; omega
    have hQ1 : toPS (qPoch 1 (n + 1 - 3 * j - 1)) = Q1 * (1 - PowerSeries.X ^ (n - 3 * j)) := by
      have : n + 1 - 3 * j - 1 = (n - 3 * j - 1) + 1 := by omega
      rw [this, qPoch_ps_succ]; congr 3; omega
    have hQ1' : toPS (qPoch 1 (n - 3 * j)) = Q1 * (1 - PowerSeries.X ^ (n - 3 * j)) := by
      have : n - 3 * j = (n - 3 * j - 1) + 1 := by omega
      rw [this, qPoch_ps_succ]; congr 3; omega
    have hQ3 : toPS (qPoch 3 (2 * j + 1)) = Q3 * (1 - PowerSeries.X ^ (6 * j + 3)) := by
      rw [qPoch_ps_succ]; congr 3; omega
    have hcQ1 : PowerSeries.constantCoeff Q1 = 1 := qPoch_constantCoeff 1 _ one_pos
    have hcQ3 : PowerSeries.constantCoeff Q3 = 1 := qPoch_constantCoeff 3 _ (by norm_num)
    have hcQj : PowerSeries.constantCoeff Qj = 1 := qPoch_constantCoeff 3 _ (by norm_num)
    have hcA : PowerSeries.constantCoeff (1 - PowerSeries.X ^ (n - 3 * j) : PowerSeries ℚ) = 1 := by
      have hne : n - 3 * j ≠ 0 := by omega
      simp [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, hne]
    have hcB : PowerSeries.constantCoeff (1 - PowerSeries.X ^ (6 * j + 3) : PowerSeries ℚ) = 1 := by
      simp [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, (by omega : 6 * j + 3 ≠ 0)]
    have hD_c : PowerSeries.constantCoeff (Q1 * (1 - PowerSeries.X ^ (n - 3 * j)) * Q3 *
        (1 - PowerSeries.X ^ (6 * j + 3)) * Qj) = 1 := by simp [hcQ1, hcQ3, hcQj, hcA, hcB]
    have hdenom : ∀ f g : PowerSeries ℚ, f = g ↔
        f * (Q1 * (1 - PowerSeries.X ^ (n - 3 * j)) * Q3 * (1 - PowerSeries.X ^ (6 * j + 3)) * Qj) =
        g * (Q1 * (1 - PowerSeries.X ^ (n - 3 * j)) * Q3 * (1 - PowerSeries.X ^ (6 * j + 3)) * Qj) := by
      intro f g; constructor
      · intro h; rw [h]
      · intro h
        set D := Q1 * (1 - PowerSeries.X ^ (n - 3 * j)) * Q3 * (1 - PowerSeries.X ^ (6 * j + 3)) * Qj
        have h1 := congr_arg (fun z => z * D⁻¹) h
        rw [mul_assoc f, mul_assoc g, ps_inv_mul_cancel hD_c, mul_one, mul_one] at h1
        exact h1
    rw [hdenom, hP3, hQ1, hQ1', hQ3]
    have hinv_cancel : ∀ x : PowerSeries ℚ, PowerSeries.constantCoeff x = 1 → x⁻¹ * x = 1 :=
      fun _ hx => ps_mul_inv_cancel hx
    have hinv1 : (Q1 * (1 - PowerSeries.X ^ (n - 3 * j)))⁻¹ * (Q1 * (1 - PowerSeries.X ^ (n - 3 * j))) = 1 :=
      ps_mul_inv_cancel (by simp [hcQ1, hcA])
    have hinv2 : (Q3 * (1 - PowerSeries.X ^ (6 * j + 3)))⁻¹ * (Q3 * (1 - PowerSeries.X ^ (6 * j + 3))) = 1 :=
      ps_mul_inv_cancel (by simp [hcQ3, hcB])
    have hinvQ1 := ps_mul_inv_cancel hcQ1
    have hinvQ3 := ps_mul_inv_cancel hcQ3
    have hinvQj := ps_mul_inv_cancel hcQj
    set x := (PowerSeries.X : PowerSeries ℚ)
    have hL : x ^ (3 * j * j + 3 * j) *
          (1 - x ^ (3 * j + 2) + x ^ (n + 1 + 1) - x ^ (n + 1 + 3 * j + 2)) *
          (P3 * (1 - x ^ (3 * n - 3 * j))) * P1 *
          (Q1 * (1 - x ^ (n - 3 * j)))⁻¹ * (Q3 * (1 - x ^ (6 * j + 3)))⁻¹ * Qj⁻¹ *
          (Q1 * (1 - x ^ (n - 3 * j)) * Q3 * (1 - x ^ (6 * j + 3)) * Qj) =
        P3 * P1 * (x ^ (3 * j * j + 3 * j) *
          (1 - x ^ (3 * j + 2) + x ^ (n + 2) - x ^ (n + 3 * j + 3)) *
          (1 - x ^ (3 * n - 3 * j))) := by
      calc _ = P3 * P1 * (x ^ (3 * j * j + 3 * j) *
              (1 - x ^ (3 * j + 2) + x ^ (n + 2) - x ^ (n + 3 * j + 3)) *
              (1 - x ^ (3 * n - 3 * j))) *
              (((Q1 * (1 - x ^ (n - 3 * j)))⁻¹ * (Q1 * (1 - x ^ (n - 3 * j)))) *
               ((Q3 * (1 - x ^ (6 * j + 3)))⁻¹ * (Q3 * (1 - x ^ (6 * j + 3)))) *
               (Qj⁻¹ * Qj)) := by ring
        _ = _ := by rw [hinv1, hinv2, hinvQj]; ring
    have hR : ((1 + x ^ (2 * n + 1)) * (x ^ (3 * j * j + 3 * j) *
            (1 - x ^ (3 * j + 2) + x ^ (n + 1) - x ^ (n + 3 * j + 2)) * P3 * P1 *
            Q1⁻¹ * (Q3 * (1 - x ^ (6 * j + 3)))⁻¹ * Qj⁻¹) +
          x ^ n * (x ^ (3 * j * j) * (1 - x ^ (2 * n)) * P3 * P1 *
            (Q1 * (1 - x ^ (n - 3 * j)))⁻¹ * Q3⁻¹ * Qj⁻¹) -
          x ^ (n + 1) * (x ^ (3 * j * j + 3 * j) *
            (1 - x ^ (3 * j + 1) + x ^ n - x ^ (n + 3 * j + 2)) * P3 * P1 *
            Q1⁻¹ * (Q3 * (1 - x ^ (6 * j + 3)))⁻¹ * Qj⁻¹)) *
          (Q1 * (1 - x ^ (n - 3 * j)) * Q3 * (1 - x ^ (6 * j + 3)) * Qj) =
        P3 * P1 * (
          (1 + x ^ (2 * n + 1)) * x ^ (3 * j * j + 3 * j) *
            (1 - x ^ (3 * j + 2) + x ^ (n + 1) - x ^ (n + 3 * j + 2)) * (1 - x ^ (n - 3 * j)) +
          x ^ n * x ^ (3 * j * j) * (1 - x ^ (2 * n)) * (1 - x ^ (6 * j + 3)) -
          x ^ (n + 1) * x ^ (3 * j * j + 3 * j) *
            (1 - x ^ (3 * j + 1) + x ^ n - x ^ (n + 3 * j + 2)) * (1 - x ^ (n - 3 * j))) := by
      have h1' : (Q1⁻¹ * (Q3 * (1 - x ^ (6 * j + 3)))⁻¹ * Qj⁻¹) *
            (Q1 * (1 - x ^ (n - 3 * j)) * Q3 * (1 - x ^ (6 * j + 3)) * Qj) =
          1 - x ^ (n - 3 * j) := by
        calc _ = (1 - x ^ (n - 3 * j)) * (Q1⁻¹ * Q1) *
                ((Q3 * (1 - x ^ (6 * j + 3)))⁻¹ * (Q3 * (1 - x ^ (6 * j + 3)))) * (Qj⁻¹ * Qj) := by ring
          _ = 1 - x ^ (n - 3 * j) := by rw [hinvQ1, hinv2, hinvQj]; ring
      have h2' : ((Q1 * (1 - x ^ (n - 3 * j)))⁻¹ * Q3⁻¹ * Qj⁻¹) *
            (Q1 * (1 - x ^ (n - 3 * j)) * Q3 * (1 - x ^ (6 * j + 3)) * Qj) =
          1 - x ^ (6 * j + 3) := by
        calc _ = (1 - x ^ (6 * j + 3)) *
                ((Q1 * (1 - x ^ (n - 3 * j)))⁻¹ * (Q1 * (1 - x ^ (n - 3 * j)))) *
                (Q3⁻¹ * Q3) * (Qj⁻¹ * Qj) := by ring
          _ = 1 - x ^ (6 * j + 3) := by rw [hinv1, hinvQ3, hinvQj]; ring
      linear_combination
        P3 * P1 * ((1 + x ^ (2 * n + 1)) * x ^ (3 * j * j + 3 * j) *
          (1 - x ^ (3 * j + 2) + x ^ (n + 1) - x ^ (n + 3 * j + 2)) -
          x ^ (n + 1) * x ^ (3 * j * j + 3 * j) *
          (1 - x ^ (3 * j + 1) + x ^ n - x ^ (n + 3 * j + 2))) * h1' +
        P3 * P1 * (x ^ n * x ^ (3 * j * j) * (1 - x ^ (2 * n))) * h2'
    rw [hL, hR]; congr 1
    set a := x ^ (3 * j)
    set b := x ^ n
    have ha1 : x ^ (3 * j + 1) = a * x := by rw [pow_succ]
    have ha2 : x ^ (3 * j + 2) = a * x ^ 2 := by rw [pow_add]
    have ha3 : x ^ (6 * j + 3) = a ^ 2 * x ^ 3 := by
      rw [show 6 * j + 3 = 3 * j * 2 + 3 by ring, pow_add, pow_mul]
    have hb1 : x ^ (n + 1) = b * x := by rw [pow_succ]
    have hb2 : x ^ (n + 2) = b * x ^ 2 := by rw [pow_add]
    have hb2n : x ^ (2 * n) = b ^ 2 := by rw [mul_comm, pow_mul]
    have hb2n1 : x ^ (2 * n + 1) = b ^ 2 * x := by rw [pow_succ, hb2n]
    have hna2 : x ^ (n + 3 * j + 2) = b * a * x ^ 2 := by rw [pow_add, pow_add]
    have hna3 : x ^ (n + 3 * j + 3) = b * a * x ^ 3 := by rw [pow_add, pow_add]
    have hsub : x ^ (n - 3 * j) * a = b := by
      rw [← pow_add, show n - 3 * j + 3 * j = n by omega]
    have hsub3 : x ^ (3 * n - 3 * j) * a = b ^ 3 := by
      rw [← pow_add, show 3 * n - 3 * j + 3 * j = 3 * n by omega, mul_comm, pow_mul]
    have hsq : x ^ (3 * j * j + 3 * j) = x ^ (3 * j * j) * a := by rw [pow_add]
    rw [hsq, ha1, ha2, ha3, hb1, hb2, hb2n, hb2n1, hna2, hna3]
    set c := x ^ (n - 3 * j)
    have hb_eq : b = c * a := hsub.symm
    have hsub3_eq : x ^ (3 * n - 3 * j) = c ^ 3 * a ^ 2 := by
      rw [show 3 * n - 3 * j = 3 * (n - 3 * j) + 2 * (3 * j) by omega, pow_add, mul_comm 3, pow_mul, mul_comm 2, pow_mul]
    rw [hb_eq, hsub3_eq]; ring
  ·
    by_cases h2 : 3 * j + 1 = n + 1
    ·
      have hn3 : n = 3 * j := by omega
      subst hn3
      simp only [termA, termB, termC, if_neg (by omega : ¬ 3 * j + 1 ≤ 3 * j),
        if_pos (le_refl _), if_pos (⟨le_refl _, hn⟩ : 3 * j ≤ 3 * j ∧ 1 ≤ 3 * j), mul_zero, zero_add, sub_zero]
      have hQ10 : toPS (qPoch 1 (3 * j + 1 - 3 * j - 1)) = 1 := by simp [qPoch]
      have hQ10' : toPS (qPoch 1 (3 * j - 3 * j)) = 1 := by simp [qPoch]
      have hP3 : toPS (qPoch 3 (3 * j + 1 - j - 1)) = toPS (qPoch 3 (3 * j - j - 1)) *
          (1 - PowerSeries.X ^ (6 * j)) := by
        have : 3 * j + 1 - j - 1 = (3 * j - j - 1) + 1 := by omega
        rw [this, qPoch_ps_succ]; congr 3; omega
      have hQ3 : toPS (qPoch 3 (2 * j + 1)) = toPS (qPoch 3 (2 * j)) *
          (1 - PowerSeries.X ^ (6 * j + 3)) := by
        rw [qPoch_ps_succ]; congr 3; omega
      have hc1 : PowerSeries.constantCoeff (1 - PowerSeries.X ^ (6 * j + 3) : PowerSeries ℚ) = 1 := by
        simp [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
      have hcQ3 : PowerSeries.constantCoeff (toPS (qPoch 3 (2 * j))) = 1 :=
        qPoch_constantCoeff 3 _ (by norm_num)
      have hinv_prod : (toPS (qPoch 3 (2 * j)) * (1 - PowerSeries.X ^ (6 * j + 3)))⁻¹ =
          (toPS (qPoch 3 (2 * j)))⁻¹ * (1 - PowerSeries.X ^ (6 * j + 3))⁻¹ :=
        ps_inv_mul_eq hcQ3 hc1
      rw [hQ10, hQ10', hP3, hQ3, hinv_prod]
      have hpoly_eq : (1 - PowerSeries.X ^ (3 * j + 2) + PowerSeries.X ^ (3 * j + 1 + 1) -
            PowerSeries.X ^ (3 * j + 1 + 3 * j + 2) : PowerSeries ℚ) =
          1 - PowerSeries.X ^ (6 * j + 3) := by
        rw [show 3 * j + 1 + 1 = 3 * j + 2 by omega, show 3 * j + 1 + 3 * j + 2 = 6 * j + 3 by omega]
        ring
      rw [hpoly_eq]
      calc PowerSeries.X ^ (3 * j * j + 3 * j) * (1 - PowerSeries.X ^ (6 * j + 3)) *
            (toPS (qPoch 3 (3 * j - j - 1)) * (1 - PowerSeries.X ^ (6 * j))) *
            toPS (qPoch 1 (3 * j)) * 1⁻¹ *
            ((toPS (qPoch 3 (2 * j)))⁻¹ * (1 - PowerSeries.X ^ (6 * j + 3))⁻¹) *
            (toPS (qPoch 3 j))⁻¹
          = PowerSeries.X ^ (3 * j) * (PowerSeries.X ^ (3 * j * j) * (1 - PowerSeries.X ^ (2 * (3 * j))) *
              toPS (qPoch 3 (3 * j - j - 1)) * toPS (qPoch 1 (3 * j)) * 1⁻¹ *
              (toPS (qPoch 3 (2 * j)))⁻¹ * (toPS (qPoch 3 j))⁻¹) *
              ((1 - PowerSeries.X ^ (6 * j + 3)) * (1 - PowerSeries.X ^ (6 * j + 3))⁻¹) := by
              rw [pow_add, show 2 * (3 * j) = 6 * j by ring]; ring
        _ = _ := by rw [ps_inv_mul_cancel hc1, mul_one]
    · simp only [termA, termB, termC, if_neg h1, if_neg (by omega : ¬ 3 * j + 1 ≤ n + 1),
        if_neg (by omega : ¬ (3 * j ≤ n ∧ 1 ≤ n))]
      ring
lemma termC_rec (n j : ℕ) (hn : 1 ≤ n) :
    termC (n + 1) j = (1 + PowerSeries.X ^ (2 * n + 1)) * termC n j +
      PowerSeries.X ^ n * termA n j - PowerSeries.X ^ n * termB n j := by
  by_cases h1 : 3 * j + 1 ≤ n
  · have h2 : 3 * j + 1 ≤ n + 1 := by omega
    have h3 : 3 * j ≤ n := by omega
    simp only [termA, termB, termC, if_pos h1, if_pos h2, if_pos (⟨h3, hn⟩ : 3 * j ≤ n ∧ 1 ≤ n)]
    set P3 := toPS (qPoch 3 (n - j - 1))
    set P1 := toPS (qPoch 1 (3 * j))
    set Q1 := toPS (qPoch 1 (n - 3 * j - 1))
    set Q3 := toPS (qPoch 3 (2 * j))
    set Qj := toPS (qPoch 3 j)
    have hP3 : toPS (qPoch 3 (n + 1 - j - 1)) = P3 * (1 - PowerSeries.X ^ (3 * n - 3 * j)) := by
      have : n + 1 - j - 1 = (n - j - 1) + 1 := by omega
      rw [this, qPoch_ps_succ]; congr 3; omega
    have hQ1 : toPS (qPoch 1 (n + 1 - 3 * j - 1)) = Q1 * (1 - PowerSeries.X ^ (n - 3 * j)) := by
      have : n + 1 - 3 * j - 1 = (n - 3 * j - 1) + 1 := by omega
      rw [this, qPoch_ps_succ]; congr 3; omega
    have hQ1' : toPS (qPoch 1 (n - 3 * j)) = Q1 * (1 - PowerSeries.X ^ (n - 3 * j)) := by
      have : n - 3 * j = (n - 3 * j - 1) + 1 := by omega
      rw [this, qPoch_ps_succ]; congr 3; omega
    have hQ3 : toPS (qPoch 3 (2 * j + 1)) = Q3 * (1 - PowerSeries.X ^ (6 * j + 3)) := by
      rw [qPoch_ps_succ]; congr 3; omega
    have hcQ1 : PowerSeries.constantCoeff Q1 = 1 := qPoch_constantCoeff 1 _ one_pos
    have hcQ3 : PowerSeries.constantCoeff Q3 = 1 := qPoch_constantCoeff 3 _ (by norm_num)
    have hcQj : PowerSeries.constantCoeff Qj = 1 := qPoch_constantCoeff 3 _ (by norm_num)
    have hcA : PowerSeries.constantCoeff (1 - PowerSeries.X ^ (n - 3 * j) : PowerSeries ℚ) = 1 := by
      have hne : n - 3 * j ≠ 0 := by omega
      simp [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, hne]
    have hcB : PowerSeries.constantCoeff (1 - PowerSeries.X ^ (6 * j + 3) : PowerSeries ℚ) = 1 := by
      simp [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, (by omega : 6 * j + 3 ≠ 0)]
    have hD_c : PowerSeries.constantCoeff (Q1 * (1 - PowerSeries.X ^ (n - 3 * j)) * Q3 *
        (1 - PowerSeries.X ^ (6 * j + 3)) * Qj) = 1 := by simp [hcQ1, hcQ3, hcQj, hcA, hcB]
    have hdenom : ∀ f g : PowerSeries ℚ, f = g ↔
        f * (Q1 * (1 - PowerSeries.X ^ (n - 3 * j)) * Q3 * (1 - PowerSeries.X ^ (6 * j + 3)) * Qj) =
        g * (Q1 * (1 - PowerSeries.X ^ (n - 3 * j)) * Q3 * (1 - PowerSeries.X ^ (6 * j + 3)) * Qj) := by
      intro f g; constructor
      · intro h; rw [h]
      · intro h
        set D := Q1 * (1 - PowerSeries.X ^ (n - 3 * j)) * Q3 * (1 - PowerSeries.X ^ (6 * j + 3)) * Qj
        have h1 := congr_arg (fun z => z * D⁻¹) h
        rw [mul_assoc f, mul_assoc g, ps_inv_mul_cancel hD_c, mul_one, mul_one] at h1
        exact h1
    rw [hdenom, hP3, hQ1, hQ1', hQ3]
    have hinv1 : (Q1 * (1 - PowerSeries.X ^ (n - 3 * j)))⁻¹ * (Q1 * (1 - PowerSeries.X ^ (n - 3 * j))) = 1 :=
      ps_mul_inv_cancel (by simp [hcQ1, hcA])
    have hinv2 : (Q3 * (1 - PowerSeries.X ^ (6 * j + 3)))⁻¹ * (Q3 * (1 - PowerSeries.X ^ (6 * j + 3))) = 1 :=
      ps_mul_inv_cancel (by simp [hcQ3, hcB])
    have hinvQ1 := ps_mul_inv_cancel hcQ1
    have hinvQ3 := ps_mul_inv_cancel hcQ3
    have hinvQj := ps_mul_inv_cancel hcQj
    set x := (PowerSeries.X : PowerSeries ℚ)
    have hL : x ^ (3 * j * j + 3 * j) *
          (1 - x ^ (3 * j + 1) + x ^ (n + 1) - x ^ (n + 1 + 3 * j + 2)) *
          (P3 * (1 - x ^ (3 * n - 3 * j))) * P1 *
          (Q1 * (1 - x ^ (n - 3 * j)))⁻¹ * (Q3 * (1 - x ^ (6 * j + 3)))⁻¹ * Qj⁻¹ *
          (Q1 * (1 - x ^ (n - 3 * j)) * Q3 * (1 - x ^ (6 * j + 3)) * Qj) =
        P3 * P1 * (x ^ (3 * j * j + 3 * j) *
          (1 - x ^ (3 * j + 1) + x ^ (n + 1) - x ^ (n + 3 * j + 3)) *
          (1 - x ^ (3 * n - 3 * j))) := by
      calc _ = P3 * P1 * (x ^ (3 * j * j + 3 * j) *
              (1 - x ^ (3 * j + 1) + x ^ (n + 1) - x ^ (n + 3 * j + 3)) *
              (1 - x ^ (3 * n - 3 * j))) *
              (((Q1 * (1 - x ^ (n - 3 * j)))⁻¹ * (Q1 * (1 - x ^ (n - 3 * j)))) *
               ((Q3 * (1 - x ^ (6 * j + 3)))⁻¹ * (Q3 * (1 - x ^ (6 * j + 3)))) *
               (Qj⁻¹ * Qj)) := by ring
        _ = _ := by rw [hinv1, hinv2, hinvQj]; ring
    have hR : ((1 + x ^ (2 * n + 1)) * (x ^ (3 * j * j + 3 * j) *
            (1 - x ^ (3 * j + 1) + x ^ n - x ^ (n + 3 * j + 2)) * P3 * P1 *
            Q1⁻¹ * (Q3 * (1 - x ^ (6 * j + 3)))⁻¹ * Qj⁻¹) +
          x ^ n * (x ^ (3 * j * j) * (1 - x ^ (2 * n)) * P3 * P1 *
            (Q1 * (1 - x ^ (n - 3 * j)))⁻¹ * Q3⁻¹ * Qj⁻¹) -
          x ^ n * (x ^ (3 * j * j + 3 * j) *
            (1 - x ^ (3 * j + 2) + x ^ (n + 1) - x ^ (n + 3 * j + 2)) * P3 * P1 *
            Q1⁻¹ * (Q3 * (1 - x ^ (6 * j + 3)))⁻¹ * Qj⁻¹)) *
          (Q1 * (1 - x ^ (n - 3 * j)) * Q3 * (1 - x ^ (6 * j + 3)) * Qj) =
        P3 * P1 * (
          (1 + x ^ (2 * n + 1)) * x ^ (3 * j * j + 3 * j) *
            (1 - x ^ (3 * j + 1) + x ^ n - x ^ (n + 3 * j + 2)) * (1 - x ^ (n - 3 * j)) +
          x ^ n * x ^ (3 * j * j) * (1 - x ^ (2 * n)) * (1 - x ^ (6 * j + 3)) -
          x ^ n * x ^ (3 * j * j + 3 * j) *
            (1 - x ^ (3 * j + 2) + x ^ (n + 1) - x ^ (n + 3 * j + 2)) * (1 - x ^ (n - 3 * j))) := by
      have h1' : (Q1⁻¹ * (Q3 * (1 - x ^ (6 * j + 3)))⁻¹ * Qj⁻¹) *
            (Q1 * (1 - x ^ (n - 3 * j)) * Q3 * (1 - x ^ (6 * j + 3)) * Qj) =
          1 - x ^ (n - 3 * j) := by
        calc _ = (1 - x ^ (n - 3 * j)) * (Q1⁻¹ * Q1) *
                ((Q3 * (1 - x ^ (6 * j + 3)))⁻¹ * (Q3 * (1 - x ^ (6 * j + 3)))) * (Qj⁻¹ * Qj) := by ring
          _ = 1 - x ^ (n - 3 * j) := by rw [hinvQ1, hinv2, hinvQj]; ring
      have h2' : ((Q1 * (1 - x ^ (n - 3 * j)))⁻¹ * Q3⁻¹ * Qj⁻¹) *
            (Q1 * (1 - x ^ (n - 3 * j)) * Q3 * (1 - x ^ (6 * j + 3)) * Qj) =
          1 - x ^ (6 * j + 3) := by
        calc _ = (1 - x ^ (6 * j + 3)) *
                ((Q1 * (1 - x ^ (n - 3 * j)))⁻¹ * (Q1 * (1 - x ^ (n - 3 * j)))) *
                (Q3⁻¹ * Q3) * (Qj⁻¹ * Qj) := by ring
          _ = 1 - x ^ (6 * j + 3) := by rw [hinv1, hinvQ3, hinvQj]; ring
      linear_combination
        P3 * P1 * ((1 + x ^ (2 * n + 1)) * x ^ (3 * j * j + 3 * j) *
          (1 - x ^ (3 * j + 1) + x ^ n - x ^ (n + 3 * j + 2)) -
          x ^ n * x ^ (3 * j * j + 3 * j) *
          (1 - x ^ (3 * j + 2) + x ^ (n + 1) - x ^ (n + 3 * j + 2))) * h1' +
        P3 * P1 * (x ^ n * x ^ (3 * j * j) * (1 - x ^ (2 * n))) * h2'
    rw [hL, hR]; congr 1
    set a := x ^ (3 * j)
    set c := x ^ (n - 3 * j)
    have hb_eq : x ^ n = c * a := by rw [← pow_add, show n - 3 * j + 3 * j = n by omega]
    have hsub3_eq : x ^ (3 * n - 3 * j) = c ^ 3 * a ^ 2 := by
      rw [show 3 * n - 3 * j = 3 * (n - 3 * j) + 2 * (3 * j) by omega, pow_add,
        mul_comm 3, pow_mul, mul_comm 2, pow_mul]
    rw [show x ^ (3 * j * j + 3 * j) = x ^ (3 * j * j) * a by rw [pow_add],
      show x ^ (3 * j + 1) = a * x by rw [pow_succ],
      show x ^ (3 * j + 2) = a * x ^ 2 by rw [pow_add],
      show x ^ (6 * j + 3) = a ^ 2 * x ^ 3 by rw [show 6 * j + 3 = 3 * j * 2 + 3 by ring, pow_add, pow_mul],
      show x ^ (n + 1) = x ^ n * x by rw [pow_succ],
      show x ^ (2 * n) = (x ^ n) ^ 2 by rw [mul_comm, pow_mul],
      show x ^ (2 * n + 1) = (x ^ n) ^ 2 * x by rw [pow_succ, mul_comm 2, pow_mul],
      show x ^ (n + 3 * j + 2) = x ^ n * a * x ^ 2 by rw [pow_add, pow_add],
      show x ^ (n + 3 * j + 3) = x ^ n * a * x ^ 3 by rw [pow_add, pow_add],
      hb_eq, hsub3_eq]
    ring
  · by_cases h2 : 3 * j + 1 = n + 1
    · have hn3 : n = 3 * j := by omega
      subst hn3
      simp only [termA, termB, termC, if_neg (by omega : ¬ 3 * j + 1 ≤ 3 * j),
        if_pos (le_refl _), if_pos (⟨le_refl _, hn⟩ : 3 * j ≤ 3 * j ∧ 1 ≤ 3 * j), mul_zero, sub_zero]
      have hQ10 : toPS (qPoch 1 (3 * j + 1 - 3 * j - 1)) = 1 := by simp [qPoch]
      have hQ10' : toPS (qPoch 1 (3 * j - 3 * j)) = 1 := by simp [qPoch]
      have hP3 : toPS (qPoch 3 (3 * j + 1 - j - 1)) = toPS (qPoch 3 (3 * j - j - 1)) *
          (1 - PowerSeries.X ^ (6 * j)) := by
        have : 3 * j + 1 - j - 1 = (3 * j - j - 1) + 1 := by omega
        rw [this, qPoch_ps_succ]; congr 3; omega
      have hQ3 : toPS (qPoch 3 (2 * j + 1)) = toPS (qPoch 3 (2 * j)) *
          (1 - PowerSeries.X ^ (6 * j + 3)) := by
        rw [qPoch_ps_succ]; congr 3; omega
      have hc1 : PowerSeries.constantCoeff (1 - PowerSeries.X ^ (6 * j + 3) : PowerSeries ℚ) = 1 := by
        simp [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
      have hcQ3 : PowerSeries.constantCoeff (toPS (qPoch 3 (2 * j))) = 1 :=
        qPoch_constantCoeff 3 _ (by norm_num)
      have hinv_prod : (toPS (qPoch 3 (2 * j)) * (1 - PowerSeries.X ^ (6 * j + 3)))⁻¹ =
          (toPS (qPoch 3 (2 * j)))⁻¹ * (1 - PowerSeries.X ^ (6 * j + 3))⁻¹ :=
        ps_inv_mul_eq hcQ3 hc1
      rw [hQ10, hQ10', hP3, hQ3, hinv_prod]
      have hpoly_eq : (1 - PowerSeries.X ^ (3 * j + 1) + PowerSeries.X ^ (3 * j + 1) -
            PowerSeries.X ^ (3 * j + 1 + 3 * j + 2) : PowerSeries ℚ) =
          1 - PowerSeries.X ^ (6 * j + 3) := by
        rw [show 3 * j + 1 + 3 * j + 2 = 6 * j + 3 by omega]; ring
      rw [hpoly_eq]
      calc PowerSeries.X ^ (3 * j * j + 3 * j) * (1 - PowerSeries.X ^ (6 * j + 3)) *
            (toPS (qPoch 3 (3 * j - j - 1)) * (1 - PowerSeries.X ^ (6 * j))) *
            toPS (qPoch 1 (3 * j)) * 1⁻¹ *
            ((toPS (qPoch 3 (2 * j)))⁻¹ * (1 - PowerSeries.X ^ (6 * j + 3))⁻¹) *
            (toPS (qPoch 3 j))⁻¹
          = PowerSeries.X ^ (3 * j) * (PowerSeries.X ^ (3 * j * j) * (1 - PowerSeries.X ^ (2 * (3 * j))) *
              toPS (qPoch 3 (3 * j - j - 1)) * toPS (qPoch 1 (3 * j)) * 1⁻¹ *
              (toPS (qPoch 3 (2 * j)))⁻¹ * (toPS (qPoch 3 j))⁻¹) *
              ((1 - PowerSeries.X ^ (6 * j + 3)) * (1 - PowerSeries.X ^ (6 * j + 3))⁻¹) := by
              rw [pow_add, show 2 * (3 * j) = 6 * j by ring]; ring
        _ = _ := by rw [ps_inv_mul_cancel hc1, mul_one]; simp
    · simp only [termA, termB, termC, if_neg h1, if_neg (by omega : ¬ 3 * j + 1 ≤ n + 1),
        if_neg (by omega : ¬ (3 * j ≤ n ∧ 1 ≤ n))]
      ring
set_option maxHeartbeats 400000 in
lemma termA_rec_tele (n j : ℕ) (hn : 1 ≤ n) :
    termA (n + 1) j - (1 + PowerSeries.X ^ (2 * n + 1)) * termA n j -
      PowerSeries.X ^ (n + 1) * termB n j - PowerSeries.X ^ (n + 1) * termC n j =
    teleA (n + 1) j - (if j = 0 then 0 else teleA (n + 1) (j - 1)) := by
  set x := (PowerSeries.X : PowerSeries ℚ)
  have htele_prev : ∀ j', j = j' + 1 → 3 * j ≤ n + 1 →
      teleA (n + 1) j' =
        -(x ^ (3 * j' * j' + 3 * j' + (n + 1)) *
          toPS (qPoch 3 (n - j' - 1)) * toPS (qPoch 1 (3 * j' + 2)) *
          (toPS (qPoch 1 (n - 3 * j' - 2)))⁻¹ *
          (toPS (qPoch 3 (2 * j' + 1)))⁻¹ * (toPS (qPoch 3 j'))⁻¹) := by
    intro j' hj' hle
    have h1 : 3 * j' + 3 ≤ n + 1 := by omega
    rw [teleA, if_pos h1]
    rw [show n + 1 - j' - 2 = n - j' - 1 by omega,
      show n + 1 - 3 * j' - 3 = n - 3 * j' - 2 by omega]
  by_cases hA : 3 * j + 2 ≤ n
  ·
    have h1 : 3 * j + 1 ≤ n := by omega
    have h2 : 3 * j ≤ n := by omega
    have h3 : 3 * j ≤ n + 1 := by omega
    have h4 : 3 * j + 3 ≤ n + 1 := by omega
    simp only [termA, termB, termC, if_pos (⟨h3, by omega⟩ : 3 * j ≤ n + 1 ∧ 1 ≤ n + 1), if_pos (⟨h2, hn⟩ : 3 * j ≤ n ∧ 1 ≤ n),
      if_pos h1]
    have htele_j : teleA (n + 1) j =
        -(x ^ (3 * j * j + 3 * j + (n + 1)) *
          toPS (qPoch 3 (n + 1 - j - 2)) * toPS (qPoch 1 (3 * j + 2)) *
          (toPS (qPoch 1 (n + 1 - 3 * j - 3)))⁻¹ *
          (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹) := by
      rw [teleA, if_pos h4]
    rw [htele_j]
    set P3 := toPS (qPoch 3 (n - j - 1))
    set P1 := toPS (qPoch 1 (3 * j))
    set Q1 := toPS (qPoch 1 (n - 3 * j - 2))
    set Q3 := toPS (qPoch 3 (2 * j))
    set Qj := toPS (qPoch 3 j)
    have hP3 : toPS (qPoch 3 (n + 1 - j - 1)) = P3 * (1 - x ^ (3 * n - 3 * j)) := by
      have : n + 1 - j - 1 = (n - j - 1) + 1 := by omega
      rw [this, qPoch_ps_succ]; congr 3; omega
    have hP1 : toPS (qPoch 1 (3 * j + 2)) = P1 * (1 - x ^ (3 * j + 1)) * (1 - x ^ (3 * j + 2)) := by
      rw [show 3 * j + 2 = (3 * j + 1) + 1 by omega, qPoch_ps_succ, qPoch_ps_succ]
      simp only [one_mul]; ring
    have hQ1a : toPS (qPoch 1 (n + 1 - 3 * j)) =
        Q1 * (1 - x ^ (n - 3 * j - 1)) * (1 - x ^ (n - 3 * j)) * (1 - x ^ (n - 3 * j + 1)) := by
      rw [show n + 1 - 3 * j = (n - 3 * j) + 1 by omega, qPoch_ps_succ,
        show n - 3 * j = (n - 3 * j - 1) + 1 by omega, qPoch_ps_succ,
        show n - 3 * j - 1 = (n - 3 * j - 2) + 1 by omega, qPoch_ps_succ]
      simp only [one_mul]
      rw [show n - 3 * j - 2 + 1 = n - 3 * j - 1 by omega,
        show n - 3 * j - 1 + 1 = n - 3 * j by omega]
    have hQ1b : toPS (qPoch 1 (n - 3 * j)) = Q1 * (1 - x ^ (n - 3 * j - 1)) * (1 - x ^ (n - 3 * j)) := by
      rw [show n - 3 * j = (n - 3 * j - 1) + 1 by omega, qPoch_ps_succ,
        show n - 3 * j - 1 = (n - 3 * j - 2) + 1 by omega, qPoch_ps_succ]
      simp only [one_mul]
      rw [show n - 3 * j - 2 + 1 = n - 3 * j - 1 by omega,
        show n - 3 * j - 1 + 1 = n - 3 * j by omega]
    have hQ1c : toPS (qPoch 1 (n - 3 * j - 1)) = Q1 * (1 - x ^ (n - 3 * j - 1)) := by
      rw [show n - 3 * j - 1 = (n - 3 * j - 2) + 1 by omega, qPoch_ps_succ]
      simp only [one_mul, show n - 3 * j - 2 + 1 = n - 3 * j - 1 by omega]; rfl
    have hQ3' : toPS (qPoch 3 (2 * j + 1)) = Q3 * (1 - x ^ (6 * j + 3)) := by
      rw [qPoch_ps_succ]; congr 3; omega
    have hD1 : PowerSeries.constantCoeff Q1 = 1 := qPoch_constantCoeff 1 _ one_pos
    have hD3 : PowerSeries.constantCoeff Q3 = 1 := qPoch_constantCoeff 3 _ (by norm_num)
    have hDj : PowerSeries.constantCoeff Qj = 1 := qPoch_constantCoeff 3 _ (by norm_num)
    have hfa : PowerSeries.constantCoeff (1 - x ^ (n - 3 * j - 1) : PowerSeries ℚ) = 1 := by
      simp [x, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, show n - 3 * j - 1 ≠ 0 by omega, zero_pow (show n - 3 * j - 1 ≠ 0 by omega)]
    have hfb : PowerSeries.constantCoeff (1 - x ^ (n - 3 * j) : PowerSeries ℚ) = 1 := by
      simp [x, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (show n - 3 * j ≠ 0 by omega)]
    have hfc : PowerSeries.constantCoeff (1 - x ^ (n - 3 * j + 1) : PowerSeries ℚ) = 1 := by
      simp [x, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
    have hfd : PowerSeries.constantCoeff (1 - x ^ (6 * j + 3) : PowerSeries ℚ) = 1 := by
      simp [x, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
    have hmain : (if j = 0 then (0 : PowerSeries ℚ) else teleA (n + 1) (j - 1)) =
        -(x ^ (3 * j * j - 3 * j + n + 1) *
          (1 - x ^ (6 * j)) * (1 - x ^ (6 * j + 3)) * (1 - x ^ (3 * n - 3 * j))) *
          (P3 * P1 * Q1⁻¹ * (1 - x ^ (n - 3 * j - 1))⁻¹ * (1 - x ^ (n - 3 * j))⁻¹ *
            (1 - x ^ (n - 3 * j + 1))⁻¹ * Q3⁻¹ * (1 - x ^ (6 * j + 3))⁻¹ * Qj⁻¹) := by
      cases j with
      | zero => simp
      | succ j' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [htele_prev j' rfl h3]
        have hP3' : toPS (qPoch 3 (n - j' - 1)) = P3 * (1 - x ^ (3 * n - 3 * (j' + 1))) := by
          rw [show n - j' - 1 = (n - (j' + 1) - 1) + 1 by omega, qPoch_ps_succ]
          congr 3; omega
        have hP1' : P1 = toPS (qPoch 1 (3 * j' + 2)) * (1 - x ^ (3 * (j' + 1))) := by
          change toPS (qPoch 1 (3 * (j' + 1))) = _
          rw [show 3 * (j' + 1) = (3 * j' + 2) + 1 by omega, qPoch_ps_succ, one_mul]
        have hQ1' : toPS (qPoch 1 (n - 3 * j' - 2)) =
            Q1 * (1 - x ^ (n - 3 * (j' + 1) - 1)) * (1 - x ^ (n - 3 * (j' + 1))) *
              (1 - x ^ (n - 3 * (j' + 1) + 1)) := by
          rw [show n - 3 * j' - 2 = (n - 3 * (j' + 1)) + 1 by omega, qPoch_ps_succ,
            show n - 3 * (j' + 1) = (n - 3 * (j' + 1) - 1) + 1 by omega, qPoch_ps_succ,
            show n - 3 * (j' + 1) - 1 = (n - 3 * (j' + 1) - 2) + 1 by omega, qPoch_ps_succ]
          simp only [one_mul]
          rw [show n - 3 * (j' + 1) - 2 + 1 = n - 3 * (j' + 1) - 1 by omega,
            show n - 3 * (j' + 1) - 1 + 1 = n - 3 * (j' + 1) by omega]
        have hQ3'' : Q3 = toPS (qPoch 3 (2 * j' + 1)) * (1 - x ^ (6 * (j' + 1))) := by
          change toPS (qPoch 3 (2 * (j' + 1))) = _
          rw [show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega, qPoch_ps_succ]; congr 3; omega
        have hQj' : Qj = toPS (qPoch 3 j') * (1 - x ^ (3 * (j' + 1))) := by
          change toPS (qPoch 3 (j' + 1)) = _
          rw [qPoch_ps_succ]
        have hc3j : PowerSeries.constantCoeff (1 - x ^ (3 * (j' + 1)) : PowerSeries ℚ) = 1 := by
          simp [x, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
        have hc6j : PowerSeries.constantCoeff (1 - x ^ (6 * (j' + 1)) : PowerSeries ℚ) = 1 := by
          simp [x, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
        have hcq3' : PowerSeries.constantCoeff (toPS (qPoch 3 (2 * j' + 1))) = 1 :=
          qPoch_constantCoeff 3 _ (by norm_num)
        have hcqj' : PowerSeries.constantCoeff (toPS (qPoch 3 j')) = 1 :=
          qPoch_constantCoeff 3 _ (by norm_num)
        rw [hP3', hP1', hQ1', hQ3'', hQj']
        rw [ps_inv_mul_eq (by simp [hD1, hfa, hfb]) hfc,
          ps_inv_mul_eq (by simp [hD1, hfa]) hfb,
          ps_inv_mul_eq hD1 hfa,
          ps_inv_mul_eq hcq3' hc6j,
          ps_inv_mul_eq hcqj' hc3j]
        have hexp : 3 * (j' + 1) * (j' + 1) - 3 * (j' + 1) + n + 1 =
            3 * j' * j' + 3 * j' + (n + 1) := by
          have : 3 * (j' + 1) ≤ 3 * (j' + 1) * (j' + 1) := by nlinarith
          zify [this]; ring
        rw [hexp]
        have hc1 := ps_mul_inv_cancel hc3j
        have hc2 := ps_mul_inv_cancel hc6j
        have hc3 := ps_mul_inv_cancel hfd
        calc _ = -(x ^ (3 * j' * j' + 3 * j' + (n + 1)) * (1 - x ^ (3 * n - 3 * (j' + 1))) *
                P3 * toPS (qPoch 1 (3 * j' + 2)) *
                Q1⁻¹ * (1 - x ^ (n - 3 * (j' + 1) - 1))⁻¹ * (1 - x ^ (n - 3 * (j' + 1)))⁻¹ *
                (1 - x ^ (n - 3 * (j' + 1) + 1))⁻¹ *
                (toPS (qPoch 3 (2 * j' + 1)))⁻¹ * (toPS (qPoch 3 j'))⁻¹) *
                (((1 - x ^ (3 * (j' + 1)))⁻¹ * (1 - x ^ (3 * (j' + 1)))) *
                 ((1 - x ^ (6 * (j' + 1)))⁻¹ * (1 - x ^ (6 * (j' + 1)))) *
                 ((1 - x ^ (6 * (j' + 1) + 3))⁻¹ * (1 - x ^ (6 * (j' + 1) + 3)))) := by
                rw [hc1, hc2, hc3]; ring
          _ = _ := by ring
    rw [hmain, hP3, hP1, hQ1a, hQ1b, hQ1c, hQ3']
    rw [ps_inv_mul_eq (by simp [hD1, hfa, hfb]) hfc,
      ps_inv_mul_eq (by simp [hD1, hfa]) hfb,
      ps_inv_mul_eq hD1 hfa,
      ps_inv_mul_eq hD3 hfd]
    set F1 := 1 - x ^ (n - 3 * j - 1)
    set F2 := 1 - x ^ (n - 3 * j)
    set F3 := 1 - x ^ (n - 3 * j + 1)
    set F4 := 1 - x ^ (6 * j + 3)
    set base := P3 * P1 * Q1⁻¹ * F1⁻¹ * F2⁻¹ * F3⁻¹ * Q3⁻¹ * F4⁻¹ * Qj⁻¹
    have hlhs_eq :
        x ^ (3 * j * j) * (1 - x ^ (2 * (n + 1))) * (P3 * (1 - x ^ (3 * n - 3 * j))) * P1 *
          (Q1⁻¹ * F1⁻¹ * F2⁻¹ * F3⁻¹) * Q3⁻¹ * Qj⁻¹ -
        (1 + x ^ (2 * n + 1)) * (x ^ (3 * j * j) * (1 - x ^ (2 * n)) * P3 * P1 *
          (Q1⁻¹ * F1⁻¹ * F2⁻¹) * Q3⁻¹ * Qj⁻¹) -
        x ^ (n + 1) * (x ^ (3 * j * j + 3 * j) *
          (1 - x ^ (3 * j + 2) + x ^ (n + 1) - x ^ (n + 3 * j + 2)) * P3 * P1 *
          (Q1⁻¹ * F1⁻¹) * (Q3⁻¹ * F4⁻¹) * Qj⁻¹) -
        x ^ (n + 1) * (x ^ (3 * j * j + 3 * j) *
          (1 - x ^ (3 * j + 1) + x ^ n - x ^ (n + 3 * j + 2)) * P3 * P1 *
          (Q1⁻¹ * F1⁻¹) * (Q3⁻¹ * F4⁻¹) * Qj⁻¹) =
        (x ^ (3 * j * j) * (1 - x ^ (2 * n + 2)) * (1 - x ^ (3 * n - 3 * j)) * F4 -
         (1 + x ^ (2 * n + 1)) * x ^ (3 * j * j) * (1 - x ^ (2 * n)) * F3 * F4 -
         x ^ (n + 1) * x ^ (3 * j * j + 3 * j) *
           (2 - x ^ (3 * j + 1) - x ^ (3 * j + 2) + x ^ n + x ^ (n + 1) - 2 * x ^ (n + 3 * j + 2)) *
           F2 * F3) * base := by
      have h1' := ps_mul_inv_cancel hfb
      have h2' := ps_mul_inv_cancel hfc
      have h3' := ps_mul_inv_cancel hfd
      have hbase : base = P3 * P1 * Q1⁻¹ * F1⁻¹ * F2⁻¹ * F3⁻¹ * Q3⁻¹ * F4⁻¹ * Qj⁻¹ := rfl
      simp only [show 2 * (n + 1) = 2 * n + 2 by omega]
      have ht2 : P3 * P1 * (Q1⁻¹ * F1⁻¹ * F2⁻¹) * Q3⁻¹ * Qj⁻¹ = F3 * F4 * base := by
        rw [hbase]
        have hf : (F3⁻¹ * F3) * (F4⁻¹ * F4) = 1 := by rw [h2', h3']; ring
        linear_combination -(P3 * P1 * Q1⁻¹ * F1⁻¹ * F2⁻¹ * Q3⁻¹ * Qj⁻¹) * hf
      have ht3 : P3 * P1 * (Q1⁻¹ * F1⁻¹) * (Q3⁻¹ * F4⁻¹) * Qj⁻¹ = F2 * F3 * base := by
        rw [hbase]
        have hf : (F2⁻¹ * F2) * (F3⁻¹ * F3) = 1 := by rw [h1', h2']; ring
        linear_combination -(P3 * P1 * Q1⁻¹ * F1⁻¹ * Q3⁻¹ * F4⁻¹ * Qj⁻¹) * hf
      have ht1 : (P3 * (1 - x ^ (3 * n - 3 * j))) * P1 * (Q1⁻¹ * F1⁻¹ * F2⁻¹ * F3⁻¹) * Q3⁻¹ * Qj⁻¹ =
          (1 - x ^ (3 * n - 3 * j)) * F4 * base := by
        rw [hbase]
        linear_combination -((P3 * (1 - x ^ (3 * n - 3 * j))) * P1 * (Q1⁻¹ * F1⁻¹ * F2⁻¹ * F3⁻¹) * Q3⁻¹ * Qj⁻¹) * h3'
      linear_combination
        x ^ (3 * j * j) * (1 - x ^ (2 * n + 2)) * ht1 -
        (1 + x ^ (2 * n + 1)) * x ^ (3 * j * j) * (1 - x ^ (2 * n)) * ht2 -
        x ^ (n + 1) * x ^ (3 * j * j + 3 * j) *
          (2 - x ^ (3 * j + 1) - x ^ (3 * j + 2) + x ^ n + x ^ (n + 1) - 2 * x ^ (n + 3 * j + 2)) * ht3
    have hP3_tele : toPS (qPoch 3 (n + 1 - j - 2)) = P3 := by
      rw [show n + 1 - j - 2 = n - j - 1 by omega]
    have hQ1_tele : toPS (qPoch 1 (n + 1 - 3 * j - 3)) = Q1 := by
      rw [show n + 1 - 3 * j - 3 = n - 3 * j - 2 by omega]
    rw [hP3_tele, hQ1_tele]
    have hlhs_simp : (-(x ^ (3 * j * j + 3 * j + (n + 1)) * P3 *
          (P1 * (1 - x ^ (3 * j + 1)) * (1 - x ^ (3 * j + 2))) *
          Q1⁻¹ * (Q3⁻¹ * F4⁻¹) * Qj⁻¹)) -
        (-(x ^ (3 * j * j - 3 * j + n + 1) *
          (1 - x ^ (6 * j)) * (1 - x ^ (6 * j + 3)) * (1 - x ^ (3 * n - 3 * j))) * base) =
        (-(x ^ (3 * j * j + 3 * j + n + 1) * (1 - x ^ (3 * j + 1)) * (1 - x ^ (3 * j + 2)) *
            F1 * F2 * F3) +
         x ^ (3 * j * j - 3 * j + n + 1) * (1 - x ^ (6 * j)) * (1 - x ^ (6 * j + 3)) *
           (1 - x ^ (3 * n - 3 * j))) * base := by
      have h1' := ps_mul_inv_cancel hfa
      have h2' := ps_mul_inv_cancel hfb
      have h3' := ps_mul_inv_cancel hfc
      have hbase : base = P3 * P1 * Q1⁻¹ * F1⁻¹ * F2⁻¹ * F3⁻¹ * Q3⁻¹ * F4⁻¹ * Qj⁻¹ := rfl
      have hcancel : P3 * P1 * Q1⁻¹ * (Q3⁻¹ * F4⁻¹) * Qj⁻¹ = F1 * F2 * F3 * base := by
        rw [hbase]
        have hf12 : (F1⁻¹ * F1) * (F2⁻¹ * F2) * (F3⁻¹ * F3) = 1 := by rw [h1', h2', h3']; ring
        linear_combination -(P3 * P1 * Q1⁻¹ * Q3⁻¹ * F4⁻¹ * Qj⁻¹) * hf12
      rw [show 3 * j * j + 3 * j + (n + 1) = 3 * j * j + 3 * j + n + 1 by omega]
      linear_combination -(x ^ (3 * j * j + 3 * j + n + 1) * (1 - x ^ (3 * j + 1)) * (1 - x ^ (3 * j + 2))) * hcancel
    simp only [show 2 * (n + 1) = 2 * n + 2 by omega] at hlhs_eq ⊢
    have hF4_def : 1 - x ^ (6 * j + 3) = F4 := rfl
    rw [hF4_def] at hlhs_simp
    rw [hlhs_eq]
    refine Eq.trans ?_ hlhs_simp.symm
    congr 1
    cases j with
    | zero =>
      simp only [Nat.mul_zero, zero_mul, Nat.sub_zero, add_zero, pow_zero, one_mul, sub_self,
        mul_zero, zero_sub]
      dsimp only [F1, F2, F3, F4]
      simp only [Nat.mul_zero, Nat.sub_zero, zero_add]
      set b := x ^ n
      have hb_m1 : x ^ (n - 1) * x = b := by rw [← pow_succ, show n - 1 + 1 = n by omega]
      rw [show x ^ (n + 1) = b * x by rw [pow_succ],
        show x ^ (n + 2) = b * x ^ 2 by rw [pow_add],
        show x ^ (2 * n) = b ^ 2 by rw [mul_comm, pow_mul],
        show x ^ (2 * n + 1) = b ^ 2 * x by rw [pow_succ, mul_comm 2, pow_mul],
        show x ^ (2 * n + 2) = b ^ 2 * x ^ 2 by rw [pow_add, mul_comm 2, pow_mul],
        show x ^ (3 * n) = b ^ 3 by rw [mul_comm, pow_mul]]
      set d := x ^ (n - 1)
      have : b = d * x := hb_m1.symm
      rw [this]; ring
    | succ j' =>
      set jj := j' + 1
      dsimp only [F1, F2, F3, F4]
      set a := x ^ (3 * j')
      set c := x ^ (n - 3 * jj - 1)
      have hx3j : x ^ (3 * jj) = a * x ^ 3 := by
        show x ^ (3 * (j' + 1)) = x ^ (3 * j') * x ^ 3
        rw [show 3 * (j' + 1) = 3 * j' + 3 by ring, pow_add]
      have hsq : x ^ (3 * jj * jj) = x ^ (3 * jj * jj - 3 * jj) * x ^ (3 * jj) := by
        rw [← pow_add]; congr 1
        have : 3 * jj ≤ 3 * jj * jj := by dsimp [jj]; nlinarith
        omega
      have hsq1 : x ^ (3 * jj * jj + 3 * jj) = x ^ (3 * jj * jj - 3 * jj) * (x ^ (3 * jj)) ^ 2 := by
        rw [sq, ← mul_assoc, ← hsq, ← pow_add]
      have hsq2 : x ^ (3 * jj * jj + 3 * jj + n + 1) = x ^ (3 * jj * jj - 3 * jj) * (x ^ (3 * jj)) ^ 2 * x ^ n * x := by
        rw [pow_succ, pow_add, hsq1]
      have hsq3 : x ^ (3 * jj * jj - 3 * jj + n + 1) = x ^ (3 * jj * jj - 3 * jj) * x ^ n * x := by
        rw [pow_succ, pow_add]
      have hbn : x ^ n = c * x ^ (3 * jj) * x := by
        rw [mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega
      have h3n : x ^ (3 * n - 3 * jj) = c ^ 3 * (x ^ (3 * jj)) ^ 2 * x ^ 3 := by
        rw [show 3 * n - 3 * jj = 3 * (n - 3 * jj - 1) + 2 * (3 * jj) + 3 by omega,
          pow_add, pow_add, mul_comm 3, pow_mul, mul_comm 2, pow_mul]
      rw [show x ^ (n - 3 * jj) = c * x by rw [← pow_succ]; congr 1; omega,
        show x ^ (n - 3 * jj + 1) = c * x ^ 2 by rw [← pow_add]; congr 1; omega,
        show x ^ (6 * jj) = (x ^ (3 * jj)) ^ 2 by rw [show 6 * jj = 3 * jj * 2 by ring, pow_mul],
        show x ^ (6 * jj + 3) = (x ^ (3 * jj)) ^ 2 * x ^ 3 by rw [pow_add, show 6 * jj = 3 * jj * 2 by ring, pow_mul],
        show x ^ (3 * jj + 1) = x ^ (3 * jj) * x by rw [pow_succ],
        show x ^ (3 * jj + 2) = x ^ (3 * jj) * x ^ 2 by rw [pow_add],
        show x ^ (n + 1) = x ^ n * x by rw [pow_succ],
        show x ^ (2 * n) = (x ^ n) ^ 2 by rw [mul_comm, pow_mul],
        show x ^ (2 * n + 1) = (x ^ n) ^ 2 * x by rw [pow_succ, mul_comm 2, pow_mul],
        show x ^ (2 * n + 2) = (x ^ n) ^ 2 * x ^ 2 by rw [pow_add, mul_comm 2, pow_mul],
        show x ^ (n + 3 * jj + 2) = x ^ n * x ^ (3 * jj) * x ^ 2 by rw [pow_add, pow_add],
        hsq2, hsq3, hsq1, hsq, h3n, hbn]
      ring
  ·
    by_cases hB1 : n = 3 * j + 1
    · subst hB1
      simp only [termA, termB, termC,
        if_pos (⟨by omega, by omega⟩ : 3 * j ≤ 3 * j + 1 + 1 ∧ 1 ≤ 3 * j + 1 + 1),
        if_pos (⟨by omega, hn⟩ : 3 * j ≤ 3 * j + 1 ∧ 1 ≤ 3 * j + 1),
        if_pos (le_refl _)]
      rw [teleA, if_neg (by omega : ¬ 3 * j + 3 ≤ 3 * j + 1 + 1)]
      have hne0 : j = 0 ∨ ∃ j', j = j' + 1 := by cases j with | zero => left; rfl | succ j' => right; exact ⟨j', rfl⟩
      rcases hne0 with rfl | ⟨j', rfl⟩
      ·
        simp only [Nat.mul_zero, zero_mul, add_zero, zero_add, pow_zero, one_mul, Nat.sub_zero,
          ↓reduceIte, sub_zero, qPoch_zero, map_one, inv_one, mul_one]
        have h1 : toPS (qPoch 1 1) = 1 - x := by rw [show 1 = 0 + 1 from rfl, qPoch_ps_succ]; simp [x]
        have h2 : toPS (qPoch 1 2) = (1 - x) * (1 - x ^ 2) := by
          rw [show 2 = 1 + 1 from rfl, qPoch_ps_succ, h1]
        have h3 : toPS (qPoch 3 1) = 1 - x ^ 3 := by rw [show 1 = 0 + 1 from rfl, qPoch_ps_succ]; simp [x]
        have hc1 : PowerSeries.constantCoeff (1 - x : PowerSeries ℚ) = 1 := by simp [x, map_sub, map_one, PowerSeries.constantCoeff_X]
        have hc2 : PowerSeries.constantCoeff (1 - x ^ 2 : PowerSeries ℚ) = 1 := by simp [x, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
        have hc3 : PowerSeries.constantCoeff (1 - x ^ 3 : PowerSeries ℚ) = 1 := by simp [x, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
        have hinv1 := ps_mul_inv_cancel hc1
        have hinv2 := ps_mul_inv_cancel hc2
        have hinv3 := ps_mul_inv_cancel hc3
        rw [h1, h2, h3, ps_inv_mul_eq hc1 hc2]
        have hc123 : PowerSeries.constantCoeff ((1 - x) * (1 - x ^ 2) * (1 - x ^ 3)) = 1 := by
          simp [hc1, hc2, hc3]
        have hzero : ((1 - x ^ 4) * (1 - x ^ 3) * ((1 - x)⁻¹ * (1 - x ^ 2)⁻¹) -
            (1 + x ^ 3) * (1 - x ^ 2) * (1 - x)⁻¹ -
            x ^ 2 * (1 - x ^ 3) * (1 - x ^ 3)⁻¹ -
            x ^ 2 * (1 - x ^ 3) * (1 - x ^ 3)⁻¹) * ((1 - x) * (1 - x ^ 2) * (1 - x ^ 3)) = 0 := by
          calc _ = (1 - x ^ 4) * (1 - x ^ 3) * (1 - x ^ 3) * ((1 - x)⁻¹ * (1 - x)) *
                    ((1 - x ^ 2)⁻¹ * (1 - x ^ 2)) -
                  (1 + x ^ 3) * (1 - x ^ 2) * (1 - x ^ 2) * (1 - x ^ 3) * ((1 - x)⁻¹ * (1 - x)) -
                  x ^ 2 * (1 - x ^ 3) * (1 - x) * (1 - x ^ 2) * ((1 - x ^ 3)⁻¹ * (1 - x ^ 3)) -
                  x ^ 2 * (1 - x ^ 3) * (1 - x) * (1 - x ^ 2) * ((1 - x ^ 3)⁻¹ * (1 - x ^ 3)) := by ring
            _ = 0 := by rw [hinv1, hinv2, hinv3]; ring
        have hres := congr_arg (fun z => z * ((1 - x) * (1 - x ^ 2) * (1 - x ^ 3))⁻¹) hzero
        rw [mul_assoc, ps_inv_mul_cancel hc123, mul_one, zero_mul] at hres
        rw [show (2 * 2 : ℕ) = 4 by norm_num,
          show (2 * 1 + 1 : ℕ) = 3 by norm_num, show (1 + 1 : ℕ) = 2 by norm_num]
        simp only [qPoch_zero, show toPS 1 = 1 from by simp [toPS], inv_one, mul_one, Nat.sub_self,
          pow_one, show (1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 2 - PowerSeries.X ^ 3 : PowerSeries ℚ) = 1 - x ^ 3 by ring,
          show (1 - PowerSeries.X + PowerSeries.X - PowerSeries.X ^ 3 : PowerSeries ℚ) = 1 - x ^ 3 by ring]
        convert hres using 1
        ring
      · set jj := j' + 1
        rw [if_neg (Nat.succ_ne_zero j'), Nat.add_sub_cancel]
        rw [htele_prev j' rfl (by omega)]
        set P3 := toPS (qPoch 3 (2 * jj))
        set P1 := toPS (qPoch 1 (3 * jj))
        set Q3 := toPS (qPoch 3 (2 * jj))
        set Qj := toPS (qPoch 3 jj)
        have hP3' : toPS (qPoch 3 (3 * jj + 1 + 1 - jj - 1)) = P3 * (1 - x ^ (6 * jj + 3)) := by
          rw [show 3 * jj + 1 + 1 - jj - 1 = 2 * jj + 1 by omega, qPoch_ps_succ]; congr 3; omega
        have hP3'' : toPS (qPoch 3 (3 * jj + 1 - jj - 1)) = P3 := by congr 3; omega
        have hP3t : toPS (qPoch 3 (3 * jj + 1 - j' - 1)) = P3 * (1 - x ^ (6 * jj + 3)) := by
          rw [show 3 * jj + 1 - j' - 1 = 2 * jj + 1 by omega, qPoch_ps_succ]; congr 3; omega
        have hP1t : P1 = toPS (qPoch 1 (3 * j' + 2)) * (1 - x ^ (3 * jj)) := by
          change toPS (qPoch 1 (3 * jj)) = _
          rw [show 3 * jj = (3 * j' + 2) + 1 by omega, qPoch_ps_succ, one_mul]
        have hQ1a : toPS (qPoch 1 (3 * jj + 1 + 1 - 3 * jj)) = (1 - x) * (1 - x ^ 2) := by
          rw [show 3 * jj + 1 + 1 - 3 * jj = 2 by omega,
            show 2 = 1 + 1 from rfl, qPoch_ps_succ, show 1 = 0 + 1 from rfl, qPoch_ps_succ]
          simp [x, qPoch]
        have hQ1b : toPS (qPoch 1 (3 * jj + 1 - 3 * jj)) = 1 - x := by
          rw [show 3 * jj + 1 - 3 * jj = 1 by omega, show 1 = 0 + 1 from rfl, qPoch_ps_succ]
          simp [x, qPoch]
        have hQ1c : toPS (qPoch 1 (3 * jj + 1 - 3 * jj - 1)) = 1 := by simp [qPoch]
        have hQ1t : toPS (qPoch 1 (3 * jj + 1 - 3 * j' - 2)) = (1 - x) * (1 - x ^ 2) := by
          rw [show 3 * jj + 1 - 3 * j' - 2 = 2 by omega,
            show 2 = 1 + 1 from rfl, qPoch_ps_succ, show 1 = 0 + 1 from rfl, qPoch_ps_succ]
          simp [x, qPoch]
        have hQ3' : toPS (qPoch 3 (2 * jj + 1)) = Q3 * (1 - x ^ (6 * jj + 3)) := by
          rw [qPoch_ps_succ]; congr 3; omega
        have hQ3t : Q3 = toPS (qPoch 3 (2 * j' + 1)) * (1 - x ^ (6 * jj)) := by
          change toPS (qPoch 3 (2 * jj)) = _
          rw [show 2 * jj = (2 * j' + 1) + 1 by omega, qPoch_ps_succ]; congr 3; omega
        have hQjt : Qj = toPS (qPoch 3 j') * (1 - x ^ (3 * jj)) := by
          change toPS (qPoch 3 jj) = _
          rw [qPoch_ps_succ]
        have hc1 : PowerSeries.constantCoeff (1 - x : PowerSeries ℚ) = 1 := by simp [x, map_sub, map_one, PowerSeries.constantCoeff_X]
        have hc2 : PowerSeries.constantCoeff (1 - x ^ 2 : PowerSeries ℚ) = 1 := by simp [x, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
        have hc3 : PowerSeries.constantCoeff (1 - x ^ (6 * jj + 3) : PowerSeries ℚ) = 1 := by simp [x, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
        have hc3j : PowerSeries.constantCoeff (1 - x ^ (3 * jj) : PowerSeries ℚ) = 1 := by simp [x, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
        have hc6j : PowerSeries.constantCoeff (1 - x ^ (6 * jj) : PowerSeries ℚ) = 1 := by simp [x, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
        have hcQ3 : PowerSeries.constantCoeff Q3 = 1 := qPoch_constantCoeff 3 _ (by norm_num)
        have hcQj : PowerSeries.constantCoeff Qj = 1 := qPoch_constantCoeff 3 _ (by norm_num)
        have hcQ3t : PowerSeries.constantCoeff (toPS (qPoch 3 (2 * j' + 1))) = 1 := qPoch_constantCoeff 3 _ (by norm_num)
        have hcQjt : PowerSeries.constantCoeff (toPS (qPoch 3 j')) = 1 := qPoch_constantCoeff 3 _ (by norm_num)
        have hcQ3t6 : PowerSeries.constantCoeff (toPS (qPoch 3 (2 * j' + 1)) * (1 - x ^ (6 * jj))) = 1 := by
          rw [map_mul, hcQ3t, hc6j, mul_one]
        rw [hP3', hP3'', hP3t, hP1t, hQ1a, hQ1b, hQ1c, hQ1t, hQ3', hQ3t, hQjt]
        rw [ps_inv_mul_eq hc1 hc2, ps_inv_mul_eq hcQ3t6 hc3, ps_inv_mul_eq hcQ3t hc6j,
          ps_inv_mul_eq hcQjt hc3j]
        simp only [inv_one, mul_one, zero_sub, neg_neg]
        have hsq : x ^ (3 * jj * jj) = x ^ (3 * j' * j' + 3 * j') * x ^ (3 * jj) := by
          rw [← pow_add]; congr 1; dsimp [jj]; ring
        set B0 := P3 * toPS (qPoch 1 (3 * j' + 2)) * (toPS (qPoch 3 (2 * j' + 1)))⁻¹ *
          (toPS (qPoch 3 j'))⁻¹
        set a := x ^ (3 * jj)
        have hinv1' := ps_mul_inv_cancel hc1
        have hinv2' := ps_mul_inv_cancel hc2
        have hinv3' := ps_mul_inv_cancel hc3
        have hinv3j' := ps_mul_inv_cancel hc3j
        have hinv6j' := ps_mul_inv_cancel hc6j
        have hsq' : x ^ (3 * jj * jj) = x ^ (3 * j' * j' + 3 * j') * a := by
          rw [← pow_add]; congr 1; dsimp [jj]; ring
        have h6 : x ^ (6 * jj) = a ^ 2 := by rw [show 6 * jj = 3 * jj * 2 by ring, pow_mul]
        have h62 : x ^ (2 * (3 * jj + 1)) = a ^ 2 * x ^ 2 := by
          rw [show 2 * (3 * jj + 1) = 3 * jj * 2 + 2 by ring, pow_add, pow_mul]
        have h63 : x ^ (6 * jj + 3) = a ^ 2 * x ^ 3 := by
          rw [show 6 * jj + 3 = 3 * jj * 2 + 3 by ring, pow_add, pow_mul]
        have h63' : x ^ (2 * (3 * jj + 1) + 1) = a ^ 2 * x ^ 3 := by
          rw [show 2 * (3 * jj + 1) + 1 = 6 * jj + 3 by ring, h63]
        have h64 : x ^ (2 * (3 * jj + 1 + 1)) = a ^ 2 * x ^ 4 := by
          rw [show 2 * (3 * jj + 1 + 1) = 3 * jj * 2 + 4 by ring, pow_add, pow_mul]
        have hinv_a := ps_inv_mul_cancel hc3j
        have hinv_a2x3 : (1 - a ^ 2 * x ^ 3) * (1 - a ^ 2 * x ^ 3)⁻¹ = 1 :=
          ps_inv_mul_cancel (by simpa [h63] using hc3)
        have hB0 : B0 = P3 * toPS (qPoch 1 (3 * j' + 2)) * (toPS (qPoch 3 (2 * j' + 1)))⁻¹ * (toPS (qPoch 3 j'))⁻¹ := rfl
        have hL1 : x ^ (3 * jj * jj) * (1 - x ^ (2 * (3 * jj + 1 + 1))) *
              (P3 * (1 - x ^ (6 * jj + 3))) * (toPS (qPoch 1 (3 * j' + 2)) * (1 - a)) *
              ((1 - x)⁻¹ * (1 - x ^ 2)⁻¹) *
              ((toPS (qPoch 3 (2 * j' + 1)))⁻¹ * (1 - x ^ (6 * jj))⁻¹) *
              ((toPS (qPoch 3 j'))⁻¹ * (1 - a)⁻¹) =
            (x ^ (3 * j' * j' + 3 * j') * a * (1 - a ^ 2 * x ^ 4) * (1 - a ^ 2 * x ^ 3) *
              (1 - x)⁻¹ * (1 - x ^ 2)⁻¹ * (1 - a ^ 2)⁻¹) * B0 := by
          rw [hsq', h64, h63, h6, hB0]
          linear_combination
            x ^ (3 * j' * j' + 3 * j') * a * (1 - a ^ 2 * x ^ 4) * (1 - a ^ 2 * x ^ 3) *
              (1 - x)⁻¹ * (1 - x ^ 2)⁻¹ * (1 - a ^ 2)⁻¹ *
              (P3 * toPS (qPoch 1 (3 * j' + 2)) * (toPS (qPoch 3 (2 * j' + 1)))⁻¹ * (toPS (qPoch 3 j'))⁻¹) * hinv_a
        have hL2 : (1 + x ^ (2 * (3 * jj + 1) + 1)) * (x ^ (3 * jj * jj) *
              (1 - x ^ (2 * (3 * jj + 1))) * P3 * (toPS (qPoch 1 (3 * j' + 2)) * (1 - a)) *
              (1 - x)⁻¹ * ((toPS (qPoch 3 (2 * j' + 1)))⁻¹ * (1 - x ^ (6 * jj))⁻¹) *
              ((toPS (qPoch 3 j'))⁻¹ * (1 - a)⁻¹)) =
            (x ^ (3 * j' * j' + 3 * j') * a * (1 + a ^ 2 * x ^ 3) * (1 - a ^ 2 * x ^ 2) *
              (1 - x)⁻¹ * (1 - a ^ 2)⁻¹) * B0 := by
          rw [hsq', h63', h62, h6, hB0]
          linear_combination
            x ^ (3 * j' * j' + 3 * j') * a * (1 + a ^ 2 * x ^ 3) * (1 - a ^ 2 * x ^ 2) *
              (1 - x)⁻¹ * (1 - a ^ 2)⁻¹ *
              (P3 * toPS (qPoch 1 (3 * j' + 2)) * (toPS (qPoch 3 (2 * j' + 1)))⁻¹ * (toPS (qPoch 3 j'))⁻¹) * hinv_a
        have hL3 : x ^ (3 * jj + 1 + 1) * (x ^ (3 * jj * jj + 3 * jj) *
              (1 - x ^ (3 * jj + 2) + x ^ (3 * jj + 1 + 1) - x ^ (3 * jj + 1 + 3 * jj + 2)) *
              P3 * (toPS (qPoch 1 (3 * j' + 2)) * (1 - a)) *
              ((toPS (qPoch 3 (2 * j' + 1)))⁻¹ * (1 - x ^ (6 * jj))⁻¹ * (1 - x ^ (6 * jj + 3))⁻¹) *
              ((toPS (qPoch 3 j'))⁻¹ * (1 - a)⁻¹)) =
            (x ^ (3 * j' * j' + 3 * j') * a * (a ^ 2 * x ^ 2) * (1 - a ^ 2)⁻¹) * B0 := by
          rw [show 3 * jj + 1 + 1 = 3 * jj + 2 by omega,
            show 3 * jj + 1 + 3 * jj + 2 = 6 * jj + 3 by ring,
            show 3 * jj * jj + 3 * jj = 3 * j' * j' + 3 * j' + 6 * jj by dsimp [jj]; ring,
            pow_add x (3 * j' * j' + 3 * j') (6 * jj),
            pow_add x (3 * jj) 2, h63, h6, hB0]
          have hpoly : (1 - a * x ^ 2 + a * x ^ 2 - a ^ 2 * x ^ 3 : PowerSeries ℚ) = 1 - a ^ 2 * x ^ 3 := by ring
          have hcanc : ((1 - a) * (1 - a)⁻¹) * ((1 - a ^ 2 * x ^ 3) * (1 - a ^ 2 * x ^ 3)⁻¹) = 1 := by
            rw [hinv_a, hinv_a2x3]; ring
          rw [hpoly]
          linear_combination
            x ^ (3 * j' * j' + 3 * j') * a * (a ^ 2 * x ^ 2) * (1 - a ^ 2)⁻¹ *
              (P3 * toPS (qPoch 1 (3 * j' + 2)) * (toPS (qPoch 3 (2 * j' + 1)))⁻¹ * (toPS (qPoch 3 j'))⁻¹) * hcanc
        have hL4 : x ^ (3 * jj + 1 + 1) * (x ^ (3 * jj * jj + 3 * jj) *
              (1 - x ^ (3 * jj + 1) + x ^ (3 * jj + 1) - x ^ (3 * jj + 1 + 3 * jj + 2)) *
              P3 * (toPS (qPoch 1 (3 * j' + 2)) * (1 - a)) *
              ((toPS (qPoch 3 (2 * j' + 1)))⁻¹ * (1 - x ^ (6 * jj))⁻¹ * (1 - x ^ (6 * jj + 3))⁻¹) *
              ((toPS (qPoch 3 j'))⁻¹ * (1 - a)⁻¹)) =
            (x ^ (3 * j' * j' + 3 * j') * a * (a ^ 2 * x ^ 2) * (1 - a ^ 2)⁻¹) * B0 := by
          rw [show 3 * jj + 1 + 1 = 3 * jj + 2 by omega,
            show 3 * jj + 1 + 3 * jj + 2 = 6 * jj + 3 by ring,
            show 3 * jj * jj + 3 * jj = 3 * j' * j' + 3 * j' + 6 * jj by dsimp [jj]; ring,
            pow_add x (3 * j' * j' + 3 * j') (6 * jj),
            pow_add x (3 * jj) 2, h63, h6, hB0]
          have hpoly : (1 - x ^ (3 * jj + 1) + x ^ (3 * jj + 1) - a ^ 2 * x ^ 3 : PowerSeries ℚ) = 1 - a ^ 2 * x ^ 3 := by ring
          have hcanc : ((1 - a) * (1 - a)⁻¹) * ((1 - a ^ 2 * x ^ 3) * (1 - a ^ 2 * x ^ 3)⁻¹) = 1 := by
            rw [hinv_a, hinv_a2x3]; ring
          rw [hpoly]
          linear_combination
            x ^ (3 * j' * j' + 3 * j') * a * (a ^ 2 * x ^ 2) * (1 - a ^ 2)⁻¹ *
              (P3 * toPS (qPoch 1 (3 * j' + 2)) * (toPS (qPoch 3 (2 * j' + 1)))⁻¹ * (toPS (qPoch 3 j'))⁻¹) * hcanc
        have hR' : x ^ (3 * j' * j' + 3 * j' + (3 * jj + 1 + 1)) * (P3 * (1 - x ^ (6 * jj + 3))) *
              toPS (qPoch 1 (3 * j' + 2)) * ((1 - x)⁻¹ * (1 - x ^ 2)⁻¹) *
              (toPS (qPoch 3 (2 * j' + 1)))⁻¹ * (toPS (qPoch 3 j'))⁻¹ =
            (x ^ (3 * j' * j' + 3 * j') * a * x ^ 2 * (1 - a ^ 2 * x ^ 3) *
              (1 - x)⁻¹ * (1 - x ^ 2)⁻¹) * B0 := by
          rw [show 3 * j' * j' + 3 * j' + (3 * jj + 1 + 1) = (3 * j' * j' + 3 * j') + 3 * jj + 2 by omega,
            pow_add, pow_add, h63, hB0]
          ring
        have hP3inv : P3⁻¹ = (toPS (qPoch 3 (2 * j' + 1)))⁻¹ * (1 - x ^ (6 * jj))⁻¹ := by
          rw [show P3 = toPS (qPoch 3 (2 * j' + 1)) * (1 - x ^ (6 * jj)) from hQ3t, ps_inv_mul_eq hcQ3t hc6j]
        rw [hP3inv, hL1, hL2, hL3, hL4]
        refine Eq.trans ?_ hR'.symm
        have hfactor : x ^ (3 * j' * j' + 3 * j') * a *
            ((1 - a ^ 2 * x ^ 4) * (1 - a ^ 2 * x ^ 3) * (1 - x)⁻¹ * (1 - x ^ 2)⁻¹ * (1 - a ^ 2)⁻¹ -
             (1 + a ^ 2 * x ^ 3) * (1 - a ^ 2 * x ^ 2) * (1 - x)⁻¹ * (1 - a ^ 2)⁻¹ -
             a ^ 2 * x ^ 2 * (1 - a ^ 2)⁻¹ - a ^ 2 * x ^ 2 * (1 - a ^ 2)⁻¹) =
            x ^ (3 * j' * j' + 3 * j') * a * (x ^ 2 * (1 - a ^ 2 * x ^ 3) * (1 - x)⁻¹ * (1 - x ^ 2)⁻¹) := by
          congr 1
          have hca2 : PowerSeries.constantCoeff (1 - a ^ 2 : PowerSeries ℚ) = 1 := by
            simpa [a, ← pow_mul, show 3 * jj * 2 = 6 * jj by ring] using hc6j
          have hc12a : PowerSeries.constantCoeff ((1 - x) * (1 - x ^ 2) * (1 - a ^ 2)) = 1 := by
            simp [hc1, hc2, hca2]
          have hmul_eq : ((1 - a ^ 2 * x ^ 4) * (1 - a ^ 2 * x ^ 3) * (1 - x)⁻¹ * (1 - x ^ 2)⁻¹ * (1 - a ^ 2)⁻¹ -
              (1 + a ^ 2 * x ^ 3) * (1 - a ^ 2 * x ^ 2) * (1 - x)⁻¹ * (1 - a ^ 2)⁻¹ -
              a ^ 2 * x ^ 2 * (1 - a ^ 2)⁻¹ - a ^ 2 * x ^ 2 * (1 - a ^ 2)⁻¹) *
              ((1 - x) * (1 - x ^ 2) * (1 - a ^ 2)) =
              (x ^ 2 * (1 - a ^ 2 * x ^ 3) * (1 - x)⁻¹ * (1 - x ^ 2)⁻¹) *
              ((1 - x) * (1 - x ^ 2) * (1 - a ^ 2)) := by
            have h1 := ps_mul_inv_cancel hc1
            have h2 := ps_mul_inv_cancel hc2
            have h3 := ps_mul_inv_cancel hca2
            calc _ = (1 - a ^ 2 * x ^ 4) * (1 - a ^ 2 * x ^ 3) * ((1 - x)⁻¹ * (1 - x)) *
                      ((1 - x ^ 2)⁻¹ * (1 - x ^ 2)) * ((1 - a ^ 2)⁻¹ * (1 - a ^ 2)) -
                    (1 + a ^ 2 * x ^ 3) * (1 - a ^ 2 * x ^ 2) * (1 - x ^ 2) *
                      ((1 - x)⁻¹ * (1 - x)) * ((1 - a ^ 2)⁻¹ * (1 - a ^ 2)) -
                    2 * a ^ 2 * x ^ 2 * (1 - x) * (1 - x ^ 2) * ((1 - a ^ 2)⁻¹ * (1 - a ^ 2)) := by ring
              _ = x ^ 2 * (1 - a ^ 2 * x ^ 3) * (1 - a ^ 2) := by rw [h1, h2, h3]; ring
              _ = x ^ 2 * (1 - a ^ 2 * x ^ 3) * (1 - a ^ 2) *
                    (((1 - x)⁻¹ * (1 - x)) * ((1 - x ^ 2)⁻¹ * (1 - x ^ 2))) := by rw [h1, h2]; ring
              _ = _ := by ring
          have hres := congr_arg (fun z => z * ((1 - x) * (1 - x ^ 2) * (1 - a ^ 2))⁻¹) hmul_eq
          have hc12a' : ((1 - x) * (1 - x ^ 2) * (1 - a ^ 2)) * ((1 - x) * (1 - x ^ 2) * (1 - a ^ 2))⁻¹ = 1 :=
            ps_inv_mul_cancel hc12a
          linear_combination hres -
            ((1 - a ^ 2 * x ^ 4) * (1 - a ^ 2 * x ^ 3) * (1 - x)⁻¹ * (1 - x ^ 2)⁻¹ * (1 - a ^ 2)⁻¹ -
              (1 + a ^ 2 * x ^ 3) * (1 - a ^ 2 * x ^ 2) * (1 - x)⁻¹ * (1 - a ^ 2)⁻¹ -
              a ^ 2 * x ^ 2 * (1 - a ^ 2)⁻¹ - a ^ 2 * x ^ 2 * (1 - a ^ 2)⁻¹ -
              x ^ 2 * (1 - a ^ 2 * x ^ 3) * (1 - x)⁻¹ * (1 - x ^ 2)⁻¹) * hc12a'
        linear_combination B0 * hfactor
    · by_cases hB2 : n = 3 * j
      · subst hB2
        have hjpos : 0 < j := by omega
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
        set jj := j' + 1
        simp only [termA, termB, termC,
          if_pos (⟨by omega, by omega⟩ : 3 * (j' + 1) ≤ 3 * (j' + 1) + 1 ∧ 1 ≤ 3 * (j' + 1) + 1),
          if_pos (⟨le_refl _, hn⟩ : 3 * (j' + 1) ≤ 3 * (j' + 1) ∧ 1 ≤ 3 * (j' + 1)),
          if_neg (by omega : ¬ 3 * j'.succ + 1 ≤ 3 * j'.succ),
          mul_zero, sub_zero, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Nat.add_sub_cancel]
        rw [teleA, if_neg (by omega : ¬ 3 * jj + 3 ≤ 3 * jj + 1)]
        have ht := htele_prev j' rfl (by omega)
        rw [ht]
        simp only [zero_sub, neg_neg]
        set P3 := toPS (qPoch 3 (2 * j' + 1))
        set P1 := toPS (qPoch 1 (3 * j' + 2))
        set Q3 := toPS (qPoch 3 (2 * j' + 1))
        set Qj := toPS (qPoch 3 j')
        set a := x ^ (3 * jj)
        have hP3' : toPS (qPoch 3 (3 * jj + 1 - jj - 1)) = P3 * (1 - a ^ 2) := by
          rw [show 3 * jj + 1 - jj - 1 = 2 * j' + 1 + 1 by omega, qPoch_ps_succ]
          congr 2; rw [show 3 * (2 * j' + 1 + 1) = 3 * jj * 2 by omega, pow_mul]
        have hP3'' : toPS (qPoch 3 (3 * jj - jj - 1)) = P3 := by congr 3; omega
        have hP3t : toPS (qPoch 3 (3 * jj - j' - 1)) = P3 * (1 - a ^ 2) := by
          rw [show 3 * jj - j' - 1 = 2 * j' + 1 + 1 by omega, qPoch_ps_succ]
          congr 2; rw [show 3 * (2 * j' + 1 + 1) = 3 * jj * 2 by omega, pow_mul]
        have hP1' : toPS (qPoch 1 (3 * jj)) = P1 * (1 - a) := by
          rw [show 3 * jj = (3 * j' + 2) + 1 by omega, qPoch_ps_succ, one_mul]; rfl
        have hQ1a : toPS (qPoch 1 (3 * jj + 1 - 3 * jj)) = 1 - x := by
          rw [show 3 * jj + 1 - 3 * jj = 1 by omega, show 1 = 0 + 1 from rfl, qPoch_ps_succ]; simp [x, qPoch]
        have hQ1b : toPS (qPoch 1 (3 * jj - 3 * jj)) = 1 := by simp [qPoch]
        have hQ1t : toPS (qPoch 1 (3 * jj - 3 * j' - 2)) = 1 - x := by
          rw [show 3 * jj - 3 * j' - 2 = 1 by omega, show 1 = 0 + 1 from rfl, qPoch_ps_succ]; simp [x, qPoch]
        have hQ3' : toPS (qPoch 3 (2 * jj)) = Q3 * (1 - a ^ 2) := by
          rw [show 2 * jj = 2 * j' + 1 + 1 by omega, qPoch_ps_succ]
          congr 2; rw [show 3 * (2 * j' + 1 + 1) = 3 * jj * 2 by omega, pow_mul]
        have hQj' : toPS (qPoch 3 jj) = Qj * (1 - a) := by
          rw [qPoch_ps_succ]
        have hc1 : PowerSeries.constantCoeff (1 - x : PowerSeries ℚ) = 1 := by simp [x, map_sub, map_one, PowerSeries.constantCoeff_X]
        have hca : PowerSeries.constantCoeff (1 - a : PowerSeries ℚ) = 1 := by simp [a, x, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
        have hca2 : PowerSeries.constantCoeff (1 - a ^ 2 : PowerSeries ℚ) = 1 := by
          simp [a, x, ← pow_mul, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
        have hcQ3 : PowerSeries.constantCoeff Q3 = 1 := qPoch_constantCoeff 3 _ (by norm_num)
        have hcQj : PowerSeries.constantCoeff Qj = 1 := qPoch_constantCoeff 3 _ (by norm_num)
        rw [hP3', hP3'', hP3t, hP1', hQ1a, hQ1b, hQ1t, hQ3', hQj',
          ps_inv_mul_eq hcQ3 hca2, ps_inv_mul_eq hcQj hca]
        simp only [inv_one, mul_one]
        have hsq : x ^ (3 * jj * jj) = x ^ (3 * j' * j' + 3 * j') * a := by
          rw [← pow_add]; congr 1; dsimp [jj]; ring
        have h62 : x ^ (2 * (3 * jj + 1)) = a ^ 2 * x ^ 2 := by
          rw [show 2 * (3 * jj + 1) = 3 * jj * 2 + 2 by ring, pow_add, pow_mul]
        have h61 : x ^ (2 * (3 * jj) + 1) = a ^ 2 * x := by
          rw [show 2 * (3 * jj) + 1 = 3 * jj * 2 + 1 by ring, pow_add, pow_mul, pow_one]
        have h60 : x ^ (2 * (3 * jj)) = a ^ 2 := by
          rw [show 2 * (3 * jj) = 3 * jj * 2 by ring, pow_mul]
        rw [hsq, h62, h61, h60,
          show 3 * j' * j' + 3 * j' + (3 * jj + 1) = (3 * j' * j' + 3 * j') + 3 * jj + 1 by omega,
          pow_add x (3 * j' * j' + 3 * j' + 3 * jj) 1,
          pow_add x (3 * j' * j' + 3 * j') (3 * jj), pow_one]
        have hia := ps_inv_mul_cancel hca
        have hia2 := ps_inv_mul_cancel hca2
        have hix := ps_inv_mul_cancel hc1
        have hcanc : ((1 - a) * (1 - a)⁻¹) * ((1 - a ^ 2) * (1 - a ^ 2)⁻¹) = 1 := by
          rw [hia, hia2]; ring
        linear_combination
          (P3 * P1 * Q3⁻¹ * Qj⁻¹ * x ^ (3 * j' * j' + 3 * j') * a) *
          (((1 - x)⁻¹ * (1 - a ^ 2 * x ^ 2) - (1 + a ^ 2 * x)) * hcanc + (1 + a ^ 2 * x) * hix)
      · by_cases hB3 : n + 1 = 3 * j
        · have hjpos : 0 < j := by omega
          obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
          set jj := j' + 1
          have hn_eq : n = 3 * jj - 1 := by omega
          rw [hn_eq]
          simp only [termA, termB, termC,
            if_pos (⟨by omega, by omega⟩ : 3 * j'.succ ≤ 3 * jj - 1 + 1 ∧ 1 ≤ 3 * jj - 1 + 1),
            if_neg (by omega : ¬ (3 * j'.succ ≤ 3 * jj - 1 ∧ 1 ≤ 3 * jj - 1)),
            if_neg (by omega : ¬ 3 * j'.succ + 1 ≤ 3 * jj - 1),
            mul_zero, sub_zero, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
          rw [teleA, if_neg (by omega : ¬ 3 * jj + 3 ≤ 3 * jj - 1 + 1)]
          have ht := htele_prev j' rfl (by omega)
          rw [hn_eq] at ht
          rw [ht]
          simp only [zero_sub, neg_neg, mul_zero, sub_zero]
          set P3 := toPS (qPoch 3 (2 * j' + 1))
          set P1 := toPS (qPoch 1 (3 * j' + 2))
          set Q3 := toPS (qPoch 3 (2 * j' + 1))
          set Qj := toPS (qPoch 3 j')
          set a := x ^ (3 * jj)
          have hP3' : toPS (qPoch 3 (3 * jj - 1 + 1 - jj - 1)) = P3 := by congr 3; omega
          have hP3t : toPS (qPoch 3 (3 * jj - 1 - j' - 1)) = P3 := by congr 3; omega
          have hP1' : toPS (qPoch 1 (3 * jj)) = P1 * (1 - a) := by
            rw [show 3 * jj = (3 * j' + 2) + 1 by omega, qPoch_ps_succ, one_mul]; rfl
          have hQ1a : toPS (qPoch 1 (3 * jj - 1 + 1 - 3 * jj)) = 1 := by
            rw [show 3 * jj - 1 + 1 - 3 * jj = 0 by omega, qPoch_zero]; simp [toPS]
          have hQ1t : toPS (qPoch 1 (3 * jj - 1 - 3 * j' - 2)) = 1 := by
            rw [show 3 * jj - 1 - 3 * j' - 2 = 0 by omega, qPoch_zero]; simp [toPS]
          have hQ3' : toPS (qPoch 3 (2 * jj)) = Q3 * (1 - a ^ 2) := by
            rw [show 2 * jj = 2 * j' + 1 + 1 by omega, qPoch_ps_succ]
            congr 2; rw [show 3 * (2 * j' + 1 + 1) = 3 * jj * 2 by omega, pow_mul]
          have hQj' : toPS (qPoch 3 jj) = Qj * (1 - a) := by rw [qPoch_ps_succ]
          have hca : PowerSeries.constantCoeff (1 - a : PowerSeries ℚ) = 1 := by
            simp [a, x, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
          have hca2 : PowerSeries.constantCoeff (1 - a ^ 2 : PowerSeries ℚ) = 1 := by
            simp [a, x, ← pow_mul, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
          have hcQ3 : PowerSeries.constantCoeff Q3 = 1 := qPoch_constantCoeff 3 _ (by norm_num)
          have hcQj : PowerSeries.constantCoeff Qj = 1 := qPoch_constantCoeff 3 _ (by norm_num)
          rw [hP3', hP3t, hP1', hQ1a, hQ1t, hQ3', hQj',
            ps_inv_mul_eq hcQ3 hca2, ps_inv_mul_eq hcQj hca]
          simp only [inv_one, mul_one]
          have hjj_eq : 3 * jj - 1 + 1 = 3 * jj := by omega
          rw [hjj_eq] at hP3' hQ1a ht ⊢
          have hsq : x ^ (3 * jj * jj) = x ^ (3 * j' * j' + 3 * j' + 3 * jj) := by
            congr 1; dsimp [jj]; ring
          have h60 : x ^ (2 * (3 * jj)) = a ^ 2 := by
            rw [show 2 * (3 * jj) = 3 * jj * 2 by ring, pow_mul]
          rw [hsq, h60]
          have hcanc : ((1 - a) * (1 - a)⁻¹) * ((1 - a ^ 2) * (1 - a ^ 2)⁻¹) = 1 := by
            rw [ps_inv_mul_cancel hca, ps_inv_mul_cancel hca2]; ring
          linear_combination
            x ^ (3 * j' * j' + 3 * j' + 3 * jj) * P3 * P1 * Q3⁻¹ * Qj⁻¹ * hcanc
        · rw [termA, termA, termB, termC, teleA,
            if_neg (by omega : ¬ (3 * j ≤ n + 1 ∧ 1 ≤ n + 1)),
            if_neg (by omega : ¬ (3 * j ≤ n ∧ 1 ≤ n)),
            if_neg (by omega : ¬ 3 * j + 1 ≤ n),
            if_neg (by omega : ¬ 3 * j + 1 ≤ n),
            if_neg (by omega : ¬ 3 * j + 3 ≤ n + 1)]
          have hj_ne : j ≠ 0 := by omega
          rw [if_neg hj_ne, teleA, if_neg (by omega : ¬ 3 * (j - 1) + 3 ≤ n + 1)]; ring
theorem andrews_expansion (n : ℕ) (hn : 1 ≤ n) :
    borweinA n = (∑ j ∈ Finset.range (n / 3 + 1), termA n j) ∧
    borweinB n = (∑ j ∈ Finset.range (n / 3 + 1), termB n j) ∧
    borweinC n = (∑ j ∈ Finset.range (n / 3 + 1), termC n j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      have hpoly1 : borweinPoly 1 = 1 - Polynomial.X - Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
        simp [borweinPoly]; ring
      have hA1 : borweinA 1 = 1 + PowerSeries.X := by
        ext m; rw [borweinA, PowerSeries.coeff_mk, hpoly1]
        match m with
        | 0 => norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
        | 1 => norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
        | m + 2 =>
          simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            Polynomial.coeff_one, Polynomial.coeff_X,
            PowerSeries.coeff_one, PowerSeries.coeff_X,
            show 1 ≠ 3 * (m + 2) by omega,
            show 3 * (m + 2) ≠ 2 by omega,
            show 3 * (m + 2) ≠ 3 by omega, show m + 2 ≠ 1 by omega]
      have hB1 : borweinB 1 = 1 := by
        ext m; rw [borweinB, PowerSeries.coeff_mk, hpoly1, PowerSeries.coeff_one]
        match m with
        | 0 => norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
        | m + 1 =>
          simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            Polynomial.coeff_one, Polynomial.coeff_X,
            show 3 * (m + 1) + 1 ≠ 2 by omega, show 3 * (m + 1) + 1 ≠ 3 by omega]
      have hC1 : borweinC 1 = 1 := by
        ext m; rw [borweinC, PowerSeries.coeff_mk, hpoly1, PowerSeries.coeff_one]
        match m with
        | 0 => norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
        | m + 1 =>
          simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            Polynomial.coeff_one, Polynomial.coeff_X,
            show 3 * (m + 1) + 2 ≠ 3 by omega]
      have h1 : toPS (qPoch 1 1) = 1 - PowerSeries.X := by
        rw [show 1 = 0 + 1 from rfl, qPoch_ps_succ]; simp
      have h3 : toPS (qPoch 3 1) = 1 - PowerSeries.X ^ 3 := by
        rw [show 1 = 0 + 1 from rfl, qPoch_ps_succ]; simp
      have hc1 : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℚ) = 1 := by
        simp [map_sub, map_one, PowerSeries.constantCoeff_X]
      have hc3 : PowerSeries.constantCoeff (1 - PowerSeries.X ^ 3 : PowerSeries ℚ) = 1 := by
        simp [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
      have htoPS1 : toPS 1 = 1 := by simp [toPS]
      refine ⟨?_, ?_, ?_⟩
      · rw [hA1, Finset.sum_range_one, termA, if_pos (by omega)]
        simp only [Nat.mul_zero, zero_mul, pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_cancel, qPoch_zero, htoPS1, inv_one, mul_one,
          show 2 * 1 = 2 by norm_num]
        rw [h1]
        have heq : ((1 : PowerSeries ℚ) + PowerSeries.X) * (1 - PowerSeries.X) = 1 - PowerSeries.X ^ 2 := by ring
        have hinv1 := ps_inv_mul_cancel hc1
        linear_combination -((1 : PowerSeries ℚ) + PowerSeries.X) * hinv1 - heq * (1 - PowerSeries.X)⁻¹
      · rw [hB1, Finset.sum_range_one, termB, if_pos (by omega)]
        simp only [Nat.mul_zero, zero_mul, pow_zero, one_mul, Nat.sub_zero, qPoch_zero, htoPS1, inv_one, mul_one,
          zero_add, show 1 - 0 - 1 = 0 by norm_num, show 1 - 0 = 1 by norm_num,
          show 1 + 2 = 3 by norm_num, show 1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 2 - PowerSeries.X ^ 3 = (1 - PowerSeries.X ^ 3 : PowerSeries ℚ) by ring]
        rw [h3, ps_inv_mul_cancel hc3]
      · rw [hC1, Finset.sum_range_one, termC, if_pos (by omega)]
        simp only [Nat.mul_zero, zero_mul, pow_zero, one_mul, Nat.sub_zero, qPoch_zero, htoPS1, inv_one, mul_one,
          zero_add, show 1 - 0 - 1 = 0 by norm_num, show 1 - 0 = 1 by norm_num,
          show 1 + 2 = 3 by norm_num, pow_one,
          show 1 - PowerSeries.X + PowerSeries.X - PowerSeries.X ^ 3 = (1 - PowerSeries.X ^ 3 : PowerSeries ℚ) by ring]
        rw [h3, ps_inv_mul_cancel hc3]
    · have hn1 : 1 ≤ n := by omega
      rcases ih hn1 with ⟨ihA, ihB, ihC⟩
      have hext : ∀ (f : ℕ → PowerSeries ℚ) (N M : ℕ), N ≤ M →
          (∀ j, N ≤ j → f j = 0) →
          ∑ j ∈ Finset.range N, f j = ∑ j ∈ Finset.range M, f j := by
        intro f N M hNM hf
        exact Finset.sum_subset (Finset.range_mono hNM) fun j _ hj =>
          hf j (by simp only [Finset.mem_range, not_lt] at hj; exact hj)
      set K := (n + 1) / 3 + 1
      have hK_ge : n / 3 + 1 ≤ K := by omega
      have hA_ext : ∑ j ∈ Finset.range (n / 3 + 1), termA n j = ∑ j ∈ Finset.range K, termA n j :=
        hext _ _ _ hK_ge fun j hj => by simp [termA, show ¬ (3 * j ≤ n ∧ 1 ≤ n) by omega]
      have hB_ext : ∑ j ∈ Finset.range (n / 3 + 1), termB n j = ∑ j ∈ Finset.range K, termB n j :=
        hext _ _ _ hK_ge fun j hj => by simp [termB, show ¬ 3 * j + 1 ≤ n by omega]
      have hC_ext : ∑ j ∈ Finset.range (n / 3 + 1), termC n j = ∑ j ∈ Finset.range K, termC n j :=
        hext _ _ _ hK_ge fun j hj => by simp [termC, show ¬ 3 * j + 1 ≤ n by omega]
      refine ⟨?_, ?_, ?_⟩
      · rw [borweinA_succ, ihA, ihB, ihC, hA_ext, hB_ext, hC_ext]
        simp_rw [Finset.mul_sum]
        rw [← sub_eq_zero]
        have hsum_eq :
            (∑ j ∈ Finset.range K, termA (n + 1) j) -
            ((∑ j ∈ Finset.range K, (1 + PowerSeries.X ^ (2 * n + 1)) * termA n j) +
             (∑ j ∈ Finset.range K, PowerSeries.X ^ (n + 1) * termB n j) +
             (∑ j ∈ Finset.range K, PowerSeries.X ^ (n + 1) * termC n j)) =
            ∑ j ∈ Finset.range K, (teleA (n + 1) j - (if j = 0 then 0 else teleA (n + 1) (j - 1))) := by
          simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have ht := termA_rec_tele n j hn1
          simpa [sub_sub, add_assoc] using ht
        have htele0 : ∑ j ∈ Finset.range K,
            (teleA (n + 1) j - (if j = 0 then 0 else teleA (n + 1) (j - 1))) = 0 := by
          let g (j : ℕ) : PowerSeries ℚ := if j = 0 then 0 else teleA (n + 1) (j - 1)
          have hrew : ∀ j, teleA (n + 1) j - (if j = 0 then 0 else teleA (n + 1) (j - 1)) =
              g (j + 1) - g j := fun j => by simp [g]
          simp_rw [hrew, Finset.sum_range_sub g K]
          have hgK : g K = 0 := by
            simp only [g, if_neg (by omega : K ≠ 0), teleA]
            rw [if_neg (by omega : ¬ 3 * (K - 1) + 3 ≤ n + 1)]
          simp [g, hgK]
        rw [← neg_eq_zero, neg_sub]
        exact hsum_eq.trans htele0
      · rw [borweinB_succ, ihA, ihB, ihC, hA_ext, hB_ext, hC_ext]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => (termB_rec n j hn1).symm
      · rw [borweinC_succ, ihA, ihB, ihC, hA_ext, hB_ext, hC_ext]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => (termC_rec n j hn1).symm
theorem qBinom_prod_eq (m : ℕ) :
    (∏ j ∈ Finset.range m, (1 - Polynomial.C (Polynomial.X ^ j : Polynomial ℤ) * Polynomial.X)) =
    ∑ k ∈ Finset.range (m + 1),
      Polynomial.C ((-1 : Polynomial ℤ) ^ k * Polynomial.X ^ (k * (k - 1) / 2) * qBinom m k) *
        Polynomial.X ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, mul_sub, mul_one, Finset.sum_mul]
    rw [Finset.sum_range_succ' _ (m + 1)]
    have hshift :
        (∑ k ∈ Finset.range (m + 1),
          Polynomial.C ((-1 : Polynomial ℤ) ^ k * Polynomial.X ^ (k * (k - 1) / 2) * qBinom m k) *
            Polynomial.X ^ k * (Polynomial.C (Polynomial.X ^ m) * Polynomial.X)) =
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.C ((-1 : Polynomial ℤ) ^ k * Polynomial.X ^ (k * (k - 1) / 2 + m) * qBinom m k) *
            Polynomial.X ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : Polynomial.C ((-1 : Polynomial ℤ) ^ k * Polynomial.X ^ (k * (k - 1) / 2) * qBinom m k) *
            Polynomial.X ^ k * (Polynomial.C (Polynomial.X ^ m) * Polynomial.X) =
          (Polynomial.C ((-1 : Polynomial ℤ) ^ k * Polynomial.X ^ (k * (k - 1) / 2) * qBinom m k) *
            Polynomial.C (Polynomial.X ^ m)) * (Polynomial.X ^ k * Polynomial.X) := by ring
      rw [h1, ← Polynomial.C_mul, ← pow_succ]
      congr 2; rw [pow_add]; ring
    rw [hshift]
    simp only [Nat.zero_mul, Nat.zero_div, pow_zero, qBinom_zero_right, mul_one, map_one,
      Nat.add_sub_cancel]
    rw [show (∑ k ∈ Finset.range (m + 1),
          Polynomial.C ((-1 : Polynomial ℤ) ^ k * Polynomial.X ^ (k * (k - 1) / 2) * qBinom m k) *
            Polynomial.X ^ k) =
        1 + ∑ k ∈ Finset.range m,
          Polynomial.C ((-1 : Polynomial ℤ) ^ (k + 1) * Polynomial.X ^ ((k + 1) * k / 2) *
            qBinom m (k + 1)) * Polynomial.X ^ (k + 1) by
      rw [Finset.sum_range_succ' _ m]; simp; ring]
    rw [show (∑ k ∈ Finset.range (m + 1),
          Polynomial.C ((-1 : Polynomial ℤ) ^ k * Polynomial.X ^ (k * (k - 1) / 2 + m) * qBinom m k) *
            Polynomial.X ^ (k + 1)) =
        (∑ k ∈ Finset.range m,
          Polynomial.C ((-1 : Polynomial ℤ) ^ k * Polynomial.X ^ (k * (k - 1) / 2 + m) * qBinom m k) *
            Polynomial.X ^ (k + 1)) +
        Polynomial.C ((-1 : Polynomial ℤ) ^ m * Polynomial.X ^ (m * (m - 1) / 2 + m) * qBinom m m) *
          Polynomial.X ^ (m + 1) by rw [Finset.sum_range_succ]]
    conv_rhs => rw [show (∑ k ∈ Finset.range (m + 1),
          Polynomial.C ((-1 : Polynomial ℤ) ^ (k + 1) * Polynomial.X ^ ((k + 1) * k / 2) *
            qBinom (m + 1) (k + 1)) * Polynomial.X ^ (k + 1)) =
        (∑ k ∈ Finset.range m,
          Polynomial.C ((-1 : Polynomial ℤ) ^ (k + 1) * Polynomial.X ^ ((k + 1) * k / 2) *
            qBinom (m + 1) (k + 1)) * Polynomial.X ^ (k + 1)) +
        Polynomial.C ((-1 : Polynomial ℤ) ^ (m + 1) * Polynomial.X ^ ((m + 1) * m / 2) *
          qBinom (m + 1) (m + 1)) * Polynomial.X ^ (m + 1) from Finset.sum_range_succ _ m]
    have hmid :
        (∑ k ∈ Finset.range m,
          Polynomial.C ((-1 : Polynomial ℤ) ^ (k + 1) * Polynomial.X ^ ((k + 1) * k / 2) *
            qBinom m (k + 1)) * Polynomial.X ^ (k + 1)) -
        (∑ k ∈ Finset.range m,
          Polynomial.C ((-1 : Polynomial ℤ) ^ k * Polynomial.X ^ (k * (k - 1) / 2 + m) * qBinom m k) *
            Polynomial.X ^ (k + 1)) =
        ∑ k ∈ Finset.range m,
          Polynomial.C ((-1 : Polynomial ℤ) ^ (k + 1) * Polynomial.X ^ ((k + 1) * k / 2) *
            qBinom (m + 1) (k + 1)) * Polynomial.X ^ (k + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k < m := Finset.mem_range.mp hk
      rw [← sub_mul, ← map_sub]
      congr 2
      rw [qBinom]
      have hexp : k * (k - 1) / 2 + m = (k + 1) * k / 2 + (m - k) := by
        have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
          cases k with
          | zero => simp
          | succ k' =>
            have : (k' + 2) * (k' + 1) = (k' + 1) * k' + 2 * (k' + 1) := by ring
            simp only [Nat.add_sub_cancel, this]
            rw [Nat.add_mul_div_left _ _ (by norm_num)]
        omega
      rw [hexp, pow_add]; ring
    have htop :
        -Polynomial.C ((-1 : Polynomial ℤ) ^ m * Polynomial.X ^ (m * (m - 1) / 2 + m) * qBinom m m) *
          Polynomial.X ^ (m + 1) =
        Polynomial.C ((-1 : Polynomial ℤ) ^ (m + 1) * Polynomial.X ^ ((m + 1) * m / 2) *
          qBinom (m + 1) (m + 1)) * Polynomial.X ^ (m + 1) := by
      have hexp : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
        cases m with
        | zero => simp
        | succ m' =>
          have : (m' + 2) * (m' + 1) = (m' + 1) * m' + 2 * (m' + 1) := by ring
          simp only [Nat.add_sub_cancel, this]
          rw [Nat.add_mul_div_left _ _ (by norm_num)]
      rw [qBinom_self, qBinom_self, hexp, pow_succ (-1 : Polynomial ℤ) m, ← map_neg]
      congr 2; ring
    linear_combination hmid + htop
private def jtpExp (b a : ℕ) (k : ℤ) : ℕ :=
  (b * (k * (k - 1) / 2) + a * k).toNat
private lemma jtpExp_coe {b a : ℕ} (ha : 0 < a) (hb : a < b) (k : ℤ) :
    (jtpExp b a k : ℤ) = b * (k * (k - 1) / 2) + a * k := by
  dsimp only [jtpExp]
  have hnn : 0 ≤ b * (k * (k - 1) / 2) + a * k := by
    by_cases hk : 0 ≤ k
    · have h1 : 0 ≤ k * (k - 1) / 2 := by
        have : 0 ≤ k * (k - 1) := by
          rcases eq_or_lt_of_le hk with rfl | hpos
          · simp
          · exact mul_nonneg hk (by omega)
        omega
      nlinarith
    · have hk' : 1 ≤ -k := by omega
      set t := -k
      have hkt : k = -t := by omega
      rw [hkt]
      have htri : (-t) * (-t - 1) / 2 = t * (t + 1) / 2 := by
        congr 1; ring
      rw [htri]
      have h2t : 2 * (t * (t + 1) / 2) = t * (t + 1) := by
        have hev : Even (t * (t + 1)) := by
          rcases Int.even_or_odd t with ⟨c, hc⟩ | ⟨c, hc⟩
          · exact ⟨c * (2 * c + 1), by rw [hc]; ring⟩
          · exact ⟨(2 * c + 1) * (c + 1), by rw [hc]; ring⟩
        rcases hev with ⟨c, hc⟩
        omega
      have hba : (a : ℤ) + 1 ≤ b := by omega
      have ha1 : (1 : ℤ) ≤ a := by omega
      have h2lhs : 0 ≤ 2 * ((b : ℤ) * (t * (t + 1) / 2) + (a : ℤ) * -t) := by
        rw [show 2 * ((b : ℤ) * (t * (t + 1) / 2) + (a : ℤ) * -t) =
            (b : ℤ) * (2 * (t * (t + 1) / 2)) - 2 * (a : ℤ) * t by ring, h2t]
        have hfac : 0 ≤ (b : ℤ) * (t + 1) - 2 * (a : ℤ) := by nlinarith only [hk', hba, ha1]
        nlinarith only [hk', hfac]
      omega
  exact Int.toNat_of_nonneg hnn
theorem finite_jtp_specialized (a b m : ℕ) (ha : 0 < a) (hb : a < b) :
    qPochAP b a m * qPochAP b (b - a) m =
    ∑ k ∈ Finset.Icc (-(m : ℤ)) m,
      (-1 : Polynomial ℤ) ^ k.natAbs * Polynomial.X ^ (jtpExp b a k) *
        (qBinom (2 * m) (k + m).toNat).comp (Polynomial.X ^ b) := by
  let φ : Polynomial (Polynomial ℤ) →+* FractionRing (Polynomial ℤ) :=
    Polynomial.eval₂RingHom
      ((algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))).comp
        (Polynomial.compRingHom (Polynomial.X ^ b)))
      (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (Polynomial.X ^ a) *
        (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (Polynomial.X ^ (b * m)))⁻¹)
  have hbm_ne : (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))) (Polynomial.X ^ (b * m)) ≠ 0 := by
    intro h
    exact pow_ne_zero (b * m) Polynomial.X_ne_zero
      ((IsFractionRing.injective (Polynomial ℤ) (FractionRing (Polynomial ℤ))) (h.trans (map_zero _).symm))
  have hX_ne : ∀ r : ℕ, (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))) (Polynomial.X ^ r) ≠ 0 := by
    intro r h
    exact pow_ne_zero r Polynomial.X_ne_zero
      ((IsFractionRing.injective (Polynomial ℤ) (FractionRing (Polynomial ℤ))) (h.trans (map_zero _).symm))
  have heq := congr_arg φ (qBinom_prod_eq (2 * m))
  rw [map_prod, map_sum] at heq
  set al := algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
  have hL : al (qPochAP b a m * qPochAP b (b - a) m) =
      (∏ j ∈ Finset.range (2 * m), φ (1 - Polynomial.C (Polynomial.X ^ j) * Polynomial.X)) *
      ((-1 : FractionRing (Polynomial ℤ)) ^ m * al (Polynomial.X ^ (b * (m * (m + 1) / 2))) *
        (al (Polynomial.X ^ (a * m)))⁻¹) := by
    rw [show 2 * m = m + m by omega, Finset.prod_range_add]
    have hhi : ∏ j ∈ Finset.range m, φ (1 - Polynomial.C (Polynomial.X ^ (m + j)) * Polynomial.X) =
        al (qPochAP b a m) := by
      rw [qPochAP, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [φ, Polynomial.coe_eval₂RingHom, map_sub, map_one, map_mul,
        Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply,
        Polynomial.coe_compRingHom, Polynomial.X_pow_comp, ← pow_mul, ← mul_assoc]
      have hsub : al (Polynomial.X ^ (b * (m + j))) * al (Polynomial.X ^ a) * (al (Polynomial.X ^ (b * m)))⁻¹ =
          al (Polynomial.X ^ (b * j + a)) := by
        rw [show b * (m + j) = b * m + b * j by ring, pow_add, map_mul]
        have := mul_inv_cancel₀ hbm_ne
        calc al (Polynomial.X ^ (b * m)) * al (Polynomial.X ^ (b * j)) * al (Polynomial.X ^ a) *
              (al (Polynomial.X ^ (b * m)))⁻¹
            = (al (Polynomial.X ^ (b * m)) * (al (Polynomial.X ^ (b * m)))⁻¹) *
              (al (Polynomial.X ^ (b * j)) * al (Polynomial.X ^ a)) := by ring
          _ = al (Polynomial.X ^ (b * j + a)) := by rw [this, one_mul, ← map_mul, ← pow_add]
      rw [hsub]
    have hlo : (∏ j ∈ Finset.range m, φ (1 - Polynomial.C (Polynomial.X ^ j) * Polynomial.X)) *
          ((-1 : FractionRing (Polynomial ℤ)) ^ m * al (Polynomial.X ^ (b * (m * (m + 1) / 2))) *
            (al (Polynomial.X ^ (a * m)))⁻¹) =
        al (qPochAP b (b - a) m) := by
      have hpow_sum : ∑ j ∈ Finset.range m, (m - j) = m * (m + 1) / 2 := by
        clear hhi heq hbm_ne
        have haux : ∀ k : ℕ, ∑ j ∈ Finset.range k, (k - j) = k * (k + 1) / 2 := by
          intro k; induction k with
          | zero => simp
          | succ m' ih =>
            rw [Finset.sum_range_succ' _ m']
            have : ∑ k ∈ Finset.range m', (m' + 1 - (k + 1)) = ∑ k ∈ Finset.range m', (m' - k) :=
              Finset.sum_congr rfl fun k _ => by omega
            rw [this, ih, Nat.sub_zero]
            have : (m' + 1) * (m' + 2) = m' * (m' + 1) + (m' + 1) * 2 := by ring
            rw [this, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
        exact haux m
      have hfac : ∀ j ∈ Finset.range m,
          φ (1 - Polynomial.C (Polynomial.X ^ j) * Polynomial.X) *
          ((-1 : FractionRing (Polynomial ℤ)) * al (Polynomial.X ^ (b * (m - j))) *
            (al (Polynomial.X ^ a))⁻¹) =
          al (1 - Polynomial.X ^ (b * (m - j - 1) + (b - a))) := by
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        simp only [φ, Polynomial.coe_eval₂RingHom, map_sub, map_one, map_mul,
          Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul,
          Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply,
          Polynomial.coe_compRingHom, Polynomial.X_pow_comp, ← pow_mul]
        have h1 : al (Polynomial.X ^ (b * m)) = al (Polynomial.X ^ (b * j)) * al (Polynomial.X ^ (b * (m - j))) := by
          rw [← map_mul, ← pow_add]; congr 2; rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
        have h2 : al (Polynomial.X ^ (b * (m - j))) =
            al (Polynomial.X ^ a) * al (Polynomial.X ^ (b * (m - j - 1) + (b - a))) := by
          rw [← map_mul, ← pow_add]; congr 2
          have : b * (m - j) = b * (m - j - 1) + b := by
            have := Nat.sub_add_cancel (by omega : 1 ≤ m - j)
            conv_lhs => rw [← this, Nat.mul_add, mul_one]
          omega
        rw [h1, h2]
        have hal_eq : (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))) = al := rfl
        have hne : al (Polynomial.X ^ (b * (m - j - 1)) * Polynomial.X ^ (b - a)) ≠ 0 := by
          rw [← pow_add]; exact hX_ne _
        rw [hal_eq]
        have ca : al (Polynomial.X ^ a) * (al (Polynomial.X ^ a))⁻¹ = 1 := mul_inv_cancel₀ (hX_ne a)
        have cj : al (Polynomial.X ^ (b * j)) * (al (Polynomial.X ^ (b * j)))⁻¹ = 1 := mul_inv_cancel₀ (hX_ne (b * j))
        have ck : al (Polynomial.X ^ (b * (m - j - 1)) * Polynomial.X ^ (b - a)) *
            (al (Polynomial.X ^ (b * (m - j - 1)) * Polynomial.X ^ (b - a)))⁻¹ = 1 := mul_inv_cancel₀ hne
        calc _ = (al (Polynomial.X ^ a) * (al (Polynomial.X ^ a))⁻¹) *
                (al (Polynomial.X ^ a) * (al (Polynomial.X ^ a))⁻¹) *
                (al (Polynomial.X ^ (b * j)) * (al (Polynomial.X ^ (b * j)))⁻¹) *
                (al (Polynomial.X ^ (b * (m - j - 1)) * Polynomial.X ^ (b - a)) *
                  (al (Polynomial.X ^ (b * (m - j - 1)) * Polynomial.X ^ (b - a)))⁻¹) -
                (al (Polynomial.X ^ a) * (al (Polynomial.X ^ a))⁻¹) *
                al (Polynomial.X ^ (b * (m - j - 1)) * Polynomial.X ^ (b - a)) := by
              rw [← pow_add]; ring
          _ = 1 - al (Polynomial.X ^ (b * (m - j - 1) + (b - a))) := by
              rw [ca, cj, ck, ← pow_add]; ring
      have hprod_factor :
          ((-1 : FractionRing (Polynomial ℤ)) ^ m * al (Polynomial.X ^ (b * (m * (m + 1) / 2))) *
            (al (Polynomial.X ^ a))⁻¹ ^ m) =
          ∏ j ∈ Finset.range m,
            ((-1 : FractionRing (Polynomial ℤ)) * al (Polynomial.X ^ (b * (m - j))) *
              (al (Polynomial.X ^ a))⁻¹) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
          Finset.card_range, ← map_prod, Finset.prod_pow_eq_pow_sum]
        congr 1; congr 1; rw [← Finset.mul_sum, hpow_sum]
      have hinv_pow : (al (Polynomial.X ^ (a * m)))⁻¹ = (al (Polynomial.X ^ a))⁻¹ ^ m := by
        rw [pow_mul, map_pow, inv_pow]
      rw [hinv_pow, hprod_factor, ← Finset.prod_mul_distrib,
        Finset.prod_congr rfl hfac, ← map_prod]
      congr 1; rw [qPochAP]
      refine Finset.prod_bij (fun j _ => m - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      · intro j₁ hj₁ j₂ hj₂ h
        have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega
      · intro t ht; exact ⟨m - 1 - t, Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega),
          by have := Finset.mem_range.mp ht; omega⟩
      · intro j hj; have := Finset.mem_range.mp hj; rw [show m - 1 - j = m - j - 1 by omega]
    calc al (qPochAP b a m * qPochAP b (b - a) m)
        = al (qPochAP b a m) * al (qPochAP b (b - a) m) := map_mul _ _ _
      _ = _ := by rw [← hhi, ← hlo]; ring
  have hR : (∑ r ∈ Finset.range (2 * m + 1),
        φ (Polynomial.C ((-1 : Polynomial ℤ) ^ r * Polynomial.X ^ (r * (r - 1) / 2) * qBinom (2 * m) r) *
          Polynomial.X ^ r)) *
        ((-1 : FractionRing (Polynomial ℤ)) ^ m * al (Polynomial.X ^ (b * (m * (m + 1) / 2))) *
          (al (Polynomial.X ^ (a * m)))⁻¹) =
      al (∑ k ∈ Finset.Icc (-(m : ℤ)) m,
        (-1 : Polynomial ℤ) ^ k.natAbs * Polynomial.X ^ (jtpExp b a k) *
          (qBinom (2 * m) (k + m).toNat).comp (Polynomial.X ^ b)) := by
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_bij (fun r _ => (r : ℤ) - m) ?_ ?_ ?_ ?_
    · intro r hr; have := Finset.mem_range.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro r₁ _ r₂ _ h; omega
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      exact ⟨(k + m).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr
      have hrm : r ≤ 2 * m := by have := Finset.mem_range.mp hr; omega
      set k : ℤ := (r : ℤ) - m
      have hkm : (k + m).toNat = r := by omega
      rw [hkm]
      simp only [φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_X, RingHom.comp_apply, Polynomial.coe_compRingHom,
        Polynomial.X_pow_comp, map_mul, map_neg, map_one, inv_pow, mul_pow]
      have hsgn : (-1 : FractionRing (Polynomial ℤ)) ^ r * (-1) ^ m = (-1) ^ k.natAbs := by
        rw [← pow_add]
        have hev : Even (r + m + k.natAbs) := by
          by_cases h : m ≤ r
          · have : k.natAbs = r - m := by omega
            exact ⟨r, by omega⟩
          · have : k.natAbs = m - r := by omega
            exact ⟨m, by omega⟩
        have h1 : (-1 : FractionRing (Polynomial ℤ)) ^ (r + m + k.natAbs) = 1 := by
          rcases hev with ⟨c, hc⟩; rw [hc, ← two_mul, pow_mul]; norm_num
        have h2 : (-1 : FractionRing (Polynomial ℤ)) ^ k.natAbs * (-1) ^ k.natAbs = 1 := by
          rw [← mul_pow]; norm_num
        calc (-1 : FractionRing (Polynomial ℤ)) ^ (r + m)
            = (-1) ^ (r + m) * ((-1) ^ k.natAbs * (-1) ^ k.natAbs) := by rw [h2, mul_one]
          _ = (-1) ^ (r + m + k.natAbs) * (-1) ^ k.natAbs := by rw [pow_add]; ring
          _ = (-1) ^ k.natAbs := by rw [h1, one_mul]
      have hexp :
          al (Polynomial.X ^ b) ^ (r * (r - 1) / 2) *
          (al (Polynomial.X ^ a)) ^ r *
          ((al (Polynomial.X ^ (b * m)))⁻¹) ^ r *
          al (Polynomial.X ^ (b * (m * (m + 1) / 2))) *
          (al (Polynomial.X ^ (a * m)))⁻¹ =
          al (Polynomial.X ^ jtpExp b a k) := by
        have htot :
            ((b * (r * (r - 1) / 2) + a * r + b * (m * (m + 1) / 2) : ℕ) : ℤ) =
            ((b * m * r + a * m + jtpExp b a k : ℕ) : ℤ) := by
          push_cast
          rw [jtpExp_coe ha hb k]
          have h1 : 2 * ((r * (r - 1) / 2 : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
            cases r with
            | zero => simp
            | succ r' =>
              have h2 : Even ((r' + 1) * r') := by
                rcases Nat.even_or_odd r' with ⟨c, rfl⟩ | ⟨c, rfl⟩
                · exact ⟨(2 * c + 1) * c, by ring⟩
                · exact ⟨(c + 1) * (2 * c + 1), by ring⟩
              rcases h2 with ⟨c, hc⟩
              have : (r' + 1) * r' / 2 = c := by omega
              simp only [Nat.add_sub_cancel, this]; push_cast; linarith
          have h2 : 2 * ((m * (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
            have hev : Even (m * (m + 1)) := by
              rcases Nat.even_or_odd m with ⟨c, rfl⟩ | ⟨c, rfl⟩
              · exact ⟨c * (2 * c + 1), by ring⟩
              · exact ⟨(2 * c + 1) * (c + 1), by ring⟩
            rcases hev with ⟨c, hc⟩
            have : m * (m + 1) / 2 = c := by omega
            rw [this]; push_cast; linarith
          have h3 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
            have hev : Even (k * (k - 1)) := by
              rcases Int.even_or_odd k with ⟨c, hc⟩ | ⟨c, hc⟩
              · exact ⟨c * (2 * c - 1), by rw [hc]; ring⟩
              · exact ⟨(2 * c + 1) * c, by rw [hc]; ring⟩
            rcases hev with ⟨c, hc⟩; omega
          have hkdef : k = (r : ℤ) - m := rfl
          have h2tot : 2 * ((b : ℤ) * (r * (r - 1) / 2 : ℕ) + a * r + b * (m * (m + 1) / 2 : ℕ)) =
              2 * ((b : ℤ) * m * r + a * m + ((b : ℤ) * (k * (k - 1) / 2) + a * k)) := by
            calc _ = (b : ℤ) * (2 * (r * (r - 1) / 2 : ℕ)) + 2 * a * r + (b : ℤ) * (2 * (m * (m + 1) / 2 : ℕ)) := by ring
              _ = (b : ℤ) * ((r : ℤ) * ((r : ℤ) - 1)) + 2 * a * r + (b : ℤ) * ((m : ℤ) * ((m : ℤ) + 1)) := by rw [h1, h2]
              _ = (b : ℤ) * (((r : ℤ) - m) * ((r : ℤ) - m - 1)) + 2 * a * ((r : ℤ) - m) + 2 * b * m * r + 2 * a * m := by ring
              _ = (b : ℤ) * (k * (k - 1)) + 2 * a * k + 2 * b * m * r + 2 * a * m := by rw [← hkdef]
              _ = (b : ℤ) * (2 * (k * (k - 1) / 2)) + 2 * a * k + 2 * b * m * r + 2 * a * m := by rw [h3]
              _ = _ := by ring
          exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2tot
        have hnat : b * (r * (r - 1) / 2) + a * r + b * (m * (m + 1) / 2) =
            b * m * r + a * m + jtpExp b a k := Int.ofNat.inj htot
        have hrew : al (Polynomial.X ^ b) ^ (r * (r - 1) / 2) * (al (Polynomial.X ^ a)) ^ r *
              ((al (Polynomial.X ^ (b * m)))⁻¹) ^ r * al (Polynomial.X ^ (b * (m * (m + 1) / 2))) *
              (al (Polynomial.X ^ (a * m)))⁻¹ =
            al (Polynomial.X ^ (b * (r * (r - 1) / 2) + a * r + b * (m * (m + 1) / 2))) *
              (al (Polynomial.X ^ (b * m * r + a * m)))⁻¹ := by
          rw [← map_pow, ← pow_mul, ← map_pow, ← pow_mul, inv_pow, ← map_pow, ← pow_mul,
            pow_add, pow_add, map_mul, map_mul, pow_add, map_mul, mul_inv]; ring
        rw [hrew, hnat, pow_add, map_mul]
        calc al (Polynomial.X ^ (b * m * r + a * m)) * al (Polynomial.X ^ jtpExp b a k) *
              (al (Polynomial.X ^ (b * m * r + a * m)))⁻¹
            = (al (Polynomial.X ^ (b * m * r + a * m)) *
              (al (Polynomial.X ^ (b * m * r + a * m)))⁻¹) * al (Polynomial.X ^ jtpExp b a k) := by ring
          _ = al (Polynomial.X ^ jtpExp b a k) := by rw [mul_inv_cancel₀ (hX_ne _), one_mul]
      have hC_neg : al (((-1 : Polynomial ℤ) ^ r).comp (Polynomial.X ^ b)) = (-1 : FractionRing (Polynomial ℤ)) ^ r := by
        simp [map_pow, map_neg, map_one]
      rw [hC_neg]
      have hrew_al : (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))) = al := rfl
      rw [hrew_al, map_pow]
      calc _ = (-1 : FractionRing (Polynomial ℤ)) ^ r * (-1) ^ m *
              (al (Polynomial.X ^ b) ^ (r * (r - 1) / 2) * (al (Polynomial.X ^ a)) ^ r *
                (al (Polynomial.X ^ (b * m)))⁻¹ ^ r * al (Polynomial.X ^ (b * (m * (m + 1) / 2))) *
                (al (Polynomial.X ^ (a * m)))⁻¹) *
              al ((qBinom (2 * m) r).comp (Polynomial.X ^ b)) := by ring
        _ = (-1) ^ k.natAbs * al (Polynomial.X ^ jtpExp b a k) *
              al ((qBinom (2 * m) r).comp (Polynomial.X ^ b)) := by rw [hsgn, hexp]
        _ = al ((-1 : Polynomial ℤ) ^ k.natAbs * Polynomial.X ^ jtpExp b a k *
              (qBinom (2 * m) r).comp (Polynomial.X ^ b)) := by
              simp only [map_mul, map_pow, map_neg, map_one]
        _ = _ := by simp only [map_mul]
  have hal_eq : al (qPochAP b a m * qPochAP b (b - a) m) =
      al (∑ k ∈ Finset.Icc (-(m : ℤ)) m,
        (-1 : Polynomial ℤ) ^ k.natAbs * Polynomial.X ^ (jtpExp b a k) *
          (qBinom (2 * m) (k + m).toNat).comp (Polynomial.X ^ b)) := by
    rw [hL, heq, hR]
  exact IsFractionRing.injective (Polynomial ℤ) (FractionRing (Polynomial ℤ)) hal_eq
private lemma comp_X_pow_coeff {b : ℕ} (hb : 0 < b) (p : Polynomial ℤ) (t : ℕ) :
    (p.comp (Polynomial.X ^ b)).coeff t = if b ∣ t then p.coeff (t / b) else 0 := by
  rw [Polynomial.comp_eq_aeval]
  conv_lhs => rw [← Polynomial.sum_monomial_eq p]
  simp only [Polynomial.sum_def, map_sum, Polynomial.aeval_monomial,
    Polynomial.algebraMap_eq, ← pow_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hdvd : b ∣ t
  · rcases hdvd with ⟨q, rfl⟩
    rw [if_pos ⟨q, rfl⟩, Nat.mul_div_cancel_left q hb]
    by_cases hq : q ∈ p.support
    · rw [Finset.sum_eq_single q]
      · rw [if_pos rfl]
      · intro i _ hi; rw [if_neg (by intro h; exact hi (Nat.eq_of_mul_eq_mul_left hb h.symm))]
      · intro h; exact absurd hq h
    · rw [Polynomial.notMem_support_iff.mp hq]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg (by intro h; exact hq (by rwa [Nat.eq_of_mul_eq_mul_left hb h]))]
  · rw [if_neg hdvd]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg (fun h => hdvd ⟨i, h⟩)]
theorem jtp_mod_b {a b : ℕ} (ha : 0 < a) (hb : a < b) :
    qPochAPInf b a * qPochAPInf b (b - a) * qPochInf b =
    PowerSeries.mk fun d =>
      ∑ k ∈ Finset.Icc (-(d : ℤ) - 1) (d + 1),
        if jtpExp b a k = d then (-1 : ℚ) ^ k.natAbs else 0 := by
  ext d
  set m := 2 * d + 2
  have hb_pos : 0 < b := by omega
  have hba_pos : 0 < b - a := by omega
  have hb1 : 1 ≤ b := by omega
  have hqPoch_stab : ∀ r ≤ d, (PowerSeries.coeff r) (qPochInf b) = ((qPoch b m).coeff r : ℚ) :=
    fun r hr => qPochInf_coeff_eq hb_pos (by dsimp only [m]; nlinarith only [hb1, hr])
  have hA_stab : ∀ r ≤ d, (PowerSeries.coeff r) (qPochAPInf b a) = ((qPochAP b a m).coeff r : ℚ) :=
    fun r hr => qPochAPInf_coeff_eq hb_pos (by dsimp only [m]; nlinarith only [hb1, hr, ha])
  have hB_stab : ∀ r ≤ d, (PowerSeries.coeff r) (qPochAPInf b (b - a)) = ((qPochAP b (b - a) m).coeff r : ℚ) :=
    fun r hr => qPochAPInf_coeff_eq hb_pos (by dsimp only [m]; nlinarith only [hb1, hr, hba_pos])
  have htoPS_mul : ∀ p q : Polynomial ℤ, toPS (p * q) = toPS p * toPS q := fun p q => by
    simp [toPS, Polynomial.map_mul, Polynomial.coe_mul]
  have hmul_lhs : (PowerSeries.coeff d) (qPochAPInf b a * qPochAPInf b (b - a) * qPochInf b) =
      ((qPochAP b a m * qPochAP b (b - a) m * qPoch b m).coeff d : ℚ) := by
    rw [← toPS_coeff, htoPS_mul, htoPS_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hs1 := HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hqPoch_stab x.2 (by omega), toPS_coeff]
    congr 1
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hs2 := HasAntidiagonal.mem_antidiagonal.mp hy
    rw [hA_stab y.1 (by omega), hB_stab y.2 (by omega), toPS_coeff, toPS_coeff]
  have hmul_congr : ∀ {f₁ g₁ f₂ g₂ : PowerSeries ℚ},
      (∀ t ≤ d, (PowerSeries.coeff t) f₁ = (PowerSeries.coeff t) g₁) →
      (∀ t ≤ d, (PowerSeries.coeff t) f₂ = (PowerSeries.coeff t) g₂) →
      ∀ t ≤ d, (PowerSeries.coeff t) (f₁ * f₂) = (PowerSeries.coeff t) (g₁ * g₂) := by
    intro f₁ g₁ f₂ g₂ h₁ h₂ t ht
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hs := HasAntidiagonal.mem_antidiagonal.mp hx
    rw [h₁ x.1 (by omega), h₂ x.2 (by omega)]
  have hqPoch1_congr : ∀ s, d + 1 ≤ s → ∀ t ≤ d,
      (PowerSeries.coeff t) (toPS (qPoch 1 s)) = (PowerSeries.coeff t) (qPochInf 1) := by
    intro s hs t ht
    rw [toPS_coeff, qPochInf_coeff_eq one_pos (m := s) (by omega)]
  have hqBin_one : ∀ r, d + 1 ≤ r → r + (d + 1) ≤ 2 * m → ∀ t ≤ d,
      (PowerSeries.coeff t) (toPS (qBinom (2 * m) r * qPoch 1 m)) =
        (PowerSeries.coeff t) (1 : PowerSeries ℚ) := by
    intro r hr1 hr2 t ht
    have hrm : r ≤ 2 * m := by omega
    have hprod := congr_arg toPS (qBinom_mul_qPoch (2 * m) r hrm)
    simp only [htoPS_mul] at hprod
    have heq_mul : toPS (qBinom (2 * m) r * qPoch 1 m) * (toPS (qPoch 1 r) * toPS (qPoch 1 (2 * m - r))) =
        toPS (qPoch 1 (2 * m)) * toPS (qPoch 1 m) := by
      rw [htoPS_mul]
      calc (toPS (qBinom (2 * m) r) * toPS (qPoch 1 m)) * (toPS (qPoch 1 r) * toPS (qPoch 1 (2 * m - r)))
          = (toPS (qBinom (2 * m) r) * toPS (qPoch 1 r) * toPS (qPoch 1 (2 * m - r))) * toPS (qPoch 1 m) := by ring
        _ = toPS (qPoch 1 (2 * m)) * toPS (qPoch 1 m) := by rw [hprod]
    have hcong_LHS : ∀ u ≤ d,
        (PowerSeries.coeff u) (toPS (qBinom (2 * m) r * qPoch 1 m) * (qPochInf 1 * qPochInf 1)) =
        (PowerSeries.coeff u) (qPochInf 1 * qPochInf 1) := by
      intro u hu
      have h1 := hmul_congr
        (f₁ := toPS (qBinom (2 * m) r * qPoch 1 m)) (g₁ := toPS (qBinom (2 * m) r * qPoch 1 m))
        (fun _ _ => rfl)
        (hmul_congr (hqPoch1_congr r hr1) (hqPoch1_congr (2 * m - r) (by omega))) u hu
      have h2 := hmul_congr (hqPoch1_congr (2 * m) (by omega)) (hqPoch1_congr m (by omega)) u hu
      rw [← h1, heq_mul, h2]
    have hcQ := qPochInf_constantCoeff one_pos
    have hinv := ps_inv_mul_cancel hcQ
    have hinv2 : (qPochInf 1 * qPochInf 1) * ((qPochInf 1)⁻¹ * (qPochInf 1)⁻¹) = 1 := by
      calc _ = (qPochInf 1 * (qPochInf 1)⁻¹) * (qPochInf 1 * (qPochInf 1)⁻¹) := by ring
        _ = 1 := by rw [hinv, mul_one]
    have hres := hmul_congr hcong_LHS (fun _ _ => rfl) t ht (g₂ := (qPochInf 1)⁻¹ * (qPochInf 1)⁻¹) (f₂ := (qPochInf 1)⁻¹ * (qPochInf 1)⁻¹)
    simpa only [mul_assoc, hinv2, mul_one, one_mul] using hres
  have hcomp_coeff : ∀ (p : Polynomial ℤ) (t : ℕ),
      (p.comp (Polynomial.X ^ b)).coeff t = if b ∣ t then p.coeff (t / b) else 0 :=
    comp_X_pow_coeff hb_pos
  have hk_bound : ∀ k : ℤ, jtpExp b a k ≤ d → -(d : ℤ) - 1 ≤ k ∧ k ≤ d + 1 := by
    intro k hk
    have hval : b * (k * (k - 1) / 2) + a * k ≤ d := by
      have := jtpExp_coe ha hb k; omega
    have h2 : ∀ z : ℤ, 2 * (z * (z - 1) / 2) = z * (z - 1) := by
      intro z
      have hev : Even (z * (z - 1)) := by
        rcases Int.even_or_odd z with ⟨c, rfl⟩ | ⟨c, rfl⟩
        · exact ⟨c * (2 * c - 1), by ring⟩
        · exact ⟨(2 * c + 1) * c, by ring⟩
      rcases hev with ⟨c, hc⟩; omega
    have hmul2 : (b : ℤ) * (k * (k - 1)) + 2 * a * k ≤ 2 * d := by
      have := h2 k; nlinarith
    have hba' : (a : ℤ) + 1 ≤ b := by omega
    have ha1' : (1 : ℤ) ≤ a := by omega
    constructor
    · by_contra hlt; push Not at hlt
      set t : ℤ := -k
      have ht : d + 2 ≤ t := by omega
      have hkt : k = -t := by omega
      rw [hkt] at hmul2
      have hlb : 2 * t ≤ b * (t * (t + 1)) - 2 * a * t := by
        have h1 : 2 ≤ (b : ℤ) * (t + 1) - 2 * a := by nlinarith only [ht, hba', ha1']
        nlinarith only [ht, h1]
      nlinarith only [hmul2, hlb, ht]
    · by_contra hgt; push Not at hgt
      have hlb : 2 * k ≤ b * (k * (k - 1)) + 2 * a * k := by
        have h1 : 2 ≤ (b : ℤ) * (k - 1) + 2 * a := by nlinarith only [hgt, hba', ha1']
        nlinarith only [hgt, h1]
      nlinarith only [hmul2, hlb, hgt]
  rw [hmul_lhs, finite_jtp_specialized a b m ha hb, Finset.sum_mul, Polynomial.finsetSum_coeff,
    PowerSeries.coeff_mk]
  push_cast
  have hterm : ∀ k ∈ Finset.Icc (-(m : ℤ)) m,
      (((-1 : Polynomial ℤ) ^ k.natAbs * Polynomial.X ^ jtpExp b a k *
          (qBinom (2 * m) (k + m).toNat).comp (Polynomial.X ^ b) * qPoch b m).coeff d : ℚ) =
      if jtpExp b a k = d then (-1 : ℚ) ^ k.natAbs else 0 := by
    intro k hk
    have hk_m := Finset.mem_Icc.mp hk
    rw [show (-1 : Polynomial ℤ) ^ k.natAbs * Polynomial.X ^ jtpExp b a k *
          (qBinom (2 * m) (k + m).toNat).comp (Polynomial.X ^ b) * qPoch b m =
        (-1 : Polynomial ℤ) ^ k.natAbs * (Polynomial.X ^ jtpExp b a k *
          ((qBinom (2 * m) (k + m).toNat * qPoch 1 m).comp (Polynomial.X ^ b))) by
      rw [Polynomial.mul_comp, qPoch_comp_X_pow]; ring]
    have hsgn : ∀ p : Polynomial ℤ,
        (((-1 : Polynomial ℤ) ^ k.natAbs * p).coeff d : ℚ) = (-1 : ℚ) ^ k.natAbs * (p.coeff d : ℚ) := by
      intro p
      rw [show (-1 : Polynomial ℤ) ^ k.natAbs = Polynomial.C ((-1 : ℤ) ^ k.natAbs) by simp,
        Polynomial.coeff_C_mul]
      push_cast; rfl
    rw [hsgn, Polynomial.coeff_X_pow_mul']
    by_cases hle : jtpExp b a k ≤ d
    · rw [if_pos hle, hcomp_coeff]
      have hkb := hk_bound k hle
      have hr1 : d + 1 ≤ (k + m).toNat := by omega
      have hr2 : (k + m).toNat + (d + 1) ≤ 2 * m := by omega
      have h1 := hqBin_one (k + m).toNat hr1 hr2
      by_cases hdvd : b ∣ d - jtpExp b a k
      · rw [if_pos hdvd]
        have hq_le : (d - jtpExp b a k) / b ≤ d :=
          le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
        have hcoef := h1 ((d - jtpExp b a k) / b) hq_le
        rw [toPS_coeff, PowerSeries.coeff_one] at hcoef
        rw [hcoef]
        by_cases heq : jtpExp b a k = d
        · rw [if_pos (by simp [heq]), if_pos heq, mul_one]
        · have hpos : 0 < d - jtpExp b a k := by omega
          have hqpos : (d - jtpExp b a k) / b ≠ 0 := by
            rcases hdvd with ⟨q, hq⟩
            rw [hq, Nat.mul_div_cancel_left q hb_pos]
            intro h0; subst h0; simp at hq; omega
          rw [if_neg hqpos, if_neg heq, mul_zero]
      · rw [if_neg hdvd, Int.cast_zero, mul_zero, if_neg (fun heq => hdvd (by simp [heq]))]
    · rw [if_neg hle, Int.cast_zero, mul_zero, if_neg (by omega)]
  rw [Finset.sum_congr rfl hterm]
  symm
  refine Finset.sum_subset (by intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ?_
  intro k _ hnot
  refine if_neg fun heq => hnot ?_
  exact Finset.mem_Icc.mpr (hk_bound k heq.le)
noncomputable def psComp3 (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if 3 ∣ k then (PowerSeries.coeff (k / 3)) f else 0
lemma psComp3_coeff (f : PowerSeries ℚ) (k : ℕ) :
    (PowerSeries.coeff k) (psComp3 f) = if 3 ∣ k then (PowerSeries.coeff (k / 3)) f else 0 :=
  PowerSeries.coeff_mk k _
lemma psComp3_mul (f g : PowerSeries ℚ) : psComp3 f * psComp3 g = psComp3 (f * g) := by
  ext k
  rw [PowerSeries.coeff_mul, psComp3_coeff]
  by_cases h3 : 3 ∣ k
  · rcases h3 with ⟨q, rfl⟩
    rw [if_pos ⟨q, rfl⟩, Nat.mul_div_cancel_left q (by norm_num), PowerSeries.coeff_mul]
    have hfilt : ∑ x ∈ HasAntidiagonal.antidiagonal (3 * q),
          (PowerSeries.coeff x.1) (psComp3 f) * (PowerSeries.coeff x.2) (psComp3 g) =
        ∑ x ∈ (HasAntidiagonal.antidiagonal (3 * q)).filter (fun x : ℕ × ℕ => 3 ∣ x.1 ∧ 3 ∣ x.2),
          (PowerSeries.coeff x.1) (psComp3 f) * (PowerSeries.coeff x.2) (psComp3 g) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      simp only [Finset.mem_filter, not_and] at hnot
      rw [psComp3_coeff, psComp3_coeff]
      by_cases h1 : 3 ∣ x.1
      · rw [if_neg (hnot hx h1), mul_zero]
      · rw [if_neg h1, zero_mul]
    rw [hfilt]
    refine Finset.sum_bij (fun x _ => (x.1 / 3, x.2 / 3)) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx1, ⟨a, ha⟩, ⟨b, hb⟩⟩
      have hs := HasAntidiagonal.mem_antidiagonal.mp hx1
      rw [ha, hb, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
      exact HasAntidiagonal.mem_antidiagonal.mpr (by omega)
    · intro x₁ hx₁ x₂ hx₂ h
      rcases Finset.mem_filter.mp hx₁ with ⟨_, ⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩
      rcases Finset.mem_filter.mp hx₂ with ⟨_, ⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
      have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
      dsimp only at h1 h2
      rw [ha₁, ha₂, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)] at h1
      rw [hb₁, hb₂, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)] at h2
      exact Prod.ext (by omega) (by omega)
    · intro y hy
      have hs := HasAntidiagonal.mem_antidiagonal.mp hy
      exact ⟨(3 * y.1, 3 * y.2), Finset.mem_filter.mpr
        ⟨HasAntidiagonal.mem_antidiagonal.mpr (by omega), ⟨y.1, rfl⟩, ⟨y.2, rfl⟩⟩,
        Prod.ext (Nat.mul_div_cancel_left _ (by norm_num)) (Nat.mul_div_cancel_left _ (by norm_num))⟩
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, h1, h2⟩
      rw [psComp3_coeff, psComp3_coeff, if_pos h1, if_pos h2]
  · rw [if_neg h3]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hs := HasAntidiagonal.mem_antidiagonal.mp hx
    rw [psComp3_coeff, psComp3_coeff]
    by_cases h1 : 3 ∣ x.1
    · rw [if_pos h1, if_neg (by rintro ⟨u, hu⟩; rcases h1 with ⟨v, hv⟩; exact h3 ⟨v + u, by rw [← hs, hv, hu]; ring⟩), mul_zero]
    · rw [if_neg h1, zero_mul]
lemma psComp3_one : psComp3 1 = 1 := by
  ext k; rw [psComp3_coeff, PowerSeries.coeff_one, PowerSeries.coeff_one]
  by_cases h0 : k = 0
  · subst h0; simp
  · rw [if_neg h0]
    split_ifs with h1 h2
    · exfalso; rcases h1 with ⟨q, rfl⟩; simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 3)] at h2; subst h2; simp at h0
    · rfl
    · rfl
lemma psComp3_inv {f : PowerSeries ℚ} (h : PowerSeries.constantCoeff f = 1) :
    psComp3 f⁻¹ = (psComp3 f)⁻¹ := by
  have hc : PowerSeries.constantCoeff (psComp3 f) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, psComp3_coeff, if_pos (dvd_zero 3),
      Nat.zero_div, PowerSeries.coeff_zero_eq_constantCoeff, h]
  have h1 : psComp3 f * psComp3 f⁻¹ = 1 := by
    rw [psComp3_mul, ps_inv_mul_cancel h, psComp3_one]
  have h2 := congr_arg ((psComp3 f)⁻¹ * ·) h1
  simpa only [← mul_assoc, ps_mul_inv_cancel hc, one_mul, mul_one] using h2
lemma ps_coeff_mul_comp3 (f g : PowerSeries ℚ) (r : ℕ) (hr : r < 3) (m : ℕ) :
    (PowerSeries.coeff (3 * m + r)) (f * psComp3 g) =
    (PowerSeries.coeff m) ((PowerSeries.mk fun k => (PowerSeries.coeff (3 * k + r)) f) * g) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have hfilt : ∑ x ∈ HasAntidiagonal.antidiagonal (3 * m + r),
        (PowerSeries.coeff x.1) f * (PowerSeries.coeff x.2) (psComp3 g) =
      ∑ x ∈ (HasAntidiagonal.antidiagonal (3 * m + r)).filter (fun x : ℕ × ℕ => 3 ∣ x.2),
        (PowerSeries.coeff x.1) f * (PowerSeries.coeff x.2) (psComp3 g) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
    simp only [Finset.mem_filter, not_and] at hnot
    rw [psComp3_coeff, if_neg (hnot hx), mul_zero]
  rw [hfilt]
  refine Finset.sum_bij (fun x _ => ((x.1 - r) / 3, x.2 / 3)) ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hx1, ⟨b, hb⟩⟩
    have hs := HasAntidiagonal.mem_antidiagonal.mp hx1
    exact HasAntidiagonal.mem_antidiagonal.mpr (by omega)
  · intro x₁ hx₁ x₂ hx₂ h
    rcases Finset.mem_filter.mp hx₁ with ⟨hx1, ⟨b₁, hb₁⟩⟩
    rcases Finset.mem_filter.mp hx₂ with ⟨hx2, ⟨b₂, hb₂⟩⟩
    have hs1 := HasAntidiagonal.mem_antidiagonal.mp hx1
    have hs2 := HasAntidiagonal.mem_antidiagonal.mp hx2
    have h2 := congr_arg Prod.snd h; dsimp only at h2
    rw [hb₁, hb₂, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)] at h2
    exact Prod.ext (by omega) (by omega)
  · intro y hy
    have hs := HasAntidiagonal.mem_antidiagonal.mp hy
    refine ⟨(3 * y.1 + r, 3 * y.2), Finset.mem_filter.mpr
      ⟨HasAntidiagonal.mem_antidiagonal.mpr (by omega), ⟨y.2, rfl⟩⟩, Prod.ext ?_ ?_⟩ <;> omega
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hx1, ⟨b, hb⟩⟩
    have hs := HasAntidiagonal.mem_antidiagonal.mp hx1
    rw [PowerSeries.coeff_mk, psComp3_coeff, if_pos ⟨b, hb⟩,
      show 3 * ((x.1 - r) / 3) + r = x.1 by omega]
lemma psComp3_qPochInf1 : psComp3 (qPochInf 1) = qPochInf 3 := by
  ext k
  rw [psComp3_coeff]
  by_cases h3 : 3 ∣ k
  · rcases h3 with ⟨q, rfl⟩
    rw [if_pos ⟨q, rfl⟩, Nat.mul_div_cancel_left q (by norm_num),
      qPochInf_coeff_eq one_pos (m := q) (by omega),
      qPochInf_coeff_eq (by norm_num : 0 < 3) (m := q) (by omega),
      ← qPoch_comp_X_pow 3 q, comp_X_pow_coeff (by norm_num : 0 < 3),
      if_pos ⟨q, rfl⟩, Nat.mul_div_cancel_left q (by norm_num)]
  · rw [if_neg h3, qPochInf_coeff_eq (by norm_num : 0 < 3) (m := k) (by omega),
      ← qPoch_comp_X_pow 3 k, comp_X_pow_coeff (by norm_num : 0 < 3),
      if_neg h3, Int.cast_zero]
lemma qPochInf_split_mod3 :
    qPochInf 1 = qPochAPInf 3 1 * qPochAPInf 3 2 * qPochInf 3 := by
  ext k
  have hprod : qPoch 1 (3 * (k + 1)) =
      qPochAP 3 1 (k + 1) * qPochAP 3 2 (k + 1) * qPochAP 3 3 (k + 1) := by
    induction (k + 1) with
    | zero => simp [qPoch, qPochAP]
    | succ m ih =>
      rw [show 3 * (m + 1) = 3 * m + 3 by ring]
      simp only [qPoch, qPochAP] at ih ⊢
      have hsplit3 :
          ∏ j ∈ Finset.range (3 * m + 3), (1 - (Polynomial.X : Polynomial ℤ) ^ (1 * (j + 1))) =
          (∏ j ∈ Finset.range (3 * m), (1 - Polynomial.X ^ (1 * (j + 1)))) *
          ((1 - Polynomial.X ^ (3 * m + 1)) * (1 - Polynomial.X ^ (3 * m + 2)) *
           (1 - Polynomial.X ^ (3 * m + 3))) := by
        simp only [Finset.prod_range_succ, one_mul]
        rw [show 3 * m + 1 + 1 = 3 * m + 2 by omega, show 3 * m + 2 + 1 = 3 * m + 3 by omega]; ring
      rw [hsplit3, ih]; simp only [Finset.prod_range_succ]; ring
  have h1 : (PowerSeries.coeff k) (qPochInf 1) = ((qPoch 1 (3 * (k + 1))).coeff k : ℚ) :=
    qPochInf_coeff_eq one_pos (by omega)
  have hmul_congr : ∀ {f₁ g₁ f₂ g₂ : PowerSeries ℚ},
      (∀ t ≤ k, (PowerSeries.coeff t) f₁ = (PowerSeries.coeff t) g₁) →
      (∀ t ≤ k, (PowerSeries.coeff t) f₂ = (PowerSeries.coeff t) g₂) →
      ∀ t ≤ k, (PowerSeries.coeff t) (f₁ * f₂) = (PowerSeries.coeff t) (g₁ * g₂) := by
    intro f₁ g₁ f₂ g₂ hf hg t ht
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hs := HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hf x.1 (by omega), hg x.2 (by omega)]
  have hAP : ∀ a, 0 < a → ∀ t ≤ k,
      (PowerSeries.coeff t) (toPS (qPochAP 3 a (k + 1))) = (PowerSeries.coeff t) (qPochAPInf 3 a) :=
    fun a ha t ht => by rw [toPS_coeff, qPochAPInf_coeff_eq (by norm_num : 0 < 3) (m := k + 1) (by omega)]
  have hcast : ∀ p q : Polynomial ℤ, toPS (p * q) = toPS p * toPS q := fun p q => by
    simp [toPS, Polynomial.map_mul, Polynomial.coe_mul]
  rw [h1, hprod, ← toPS_coeff, hcast, hcast]
  exact hmul_congr (hmul_congr (hAP 1 (by norm_num)) (hAP 2 (by norm_num))) (hAP 3 (by norm_num)) k le_rfl
private lemma neg_one_pow_natAbs_3t_pm1 (t : ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (-1 : ℚ) ^ (3 * t + s).natAbs = -((-1 : ℚ) ^ t.natAbs) := by
  have hmod : ((3 * t + s).natAbs : ℤ) % 2 ≠ (t.natAbs : ℤ) % 2 := by
    rcases hs with rfl | rfl <;> omega
  have h1 : ∀ n : ℕ, (-1 : ℚ) ^ n = if n % 2 = 0 then 1 else -1 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]; split_ifs with h1 h2 <;> norm_num <;> omega
  rw [h1, h1]; split_ifs <;> norm_num <;> omega
theorem bailey_mod9 :
    (PowerSeries.mk fun m => -((PowerSeries.coeff (3 * m + 1)) (qPochAPInf 3 1 * qPochAPInf 3 2))) =
      qPochAPInf 9 2 * qPochAPInf 9 7 * qPochInf 9 * (qPochInf 1)⁻¹ ∧
    (PowerSeries.mk fun m => -((PowerSeries.coeff (3 * m + 2)) (qPochAPInf 3 1 * qPochAPInf 3 2))) =
      qPochAPInf 9 1 * qPochAPInf 9 8 * qPochInf 9 * (qPochInf 1)⁻¹ := by
  have hsplit3 : qPochAPInf 3 1 * qPochAPInf 3 2 = qPochInf 1 * (qPochInf 3)⁻¹ := by
    have hc3 := qPochInf_constantCoeff (by norm_num : 0 < 3)
    rw [qPochInf_split_mod3, mul_assoc, ps_inv_mul_cancel hc3, mul_one]
  have hpent : qPochInf 1 =
      PowerSeries.mk fun d =>
        ∑ k ∈ Finset.Icc (-(d : ℤ) - 1) (d + 1),
          if jtpExp 3 1 k = d then (-1 : ℚ) ^ k.natAbs else 0 := by
    rw [qPochInf_split_mod3]
    exact jtp_mod_b one_pos (by norm_num : 1 < 3)
  have hsplit_sum : ∀ (a : ℕ) (r : ℕ) (sgn : ℤ), (r = 1 ∧ sgn = 1 ∧ a = 7) ∨ (r = 2 ∧ sgn = -1 ∧ a = 1) →
      (PowerSeries.mk fun m => -((PowerSeries.coeff (3 * m + r)) (qPochInf 1))) =
      qPochAPInf 9 a * qPochAPInf 9 (9 - a) * qPochInf 9 := by
    intro a r sgn hcase
    rw [jtp_mod_b (a := a) (b := 9) (by rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num)
      (by rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num)]
    ext m
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, hpent, PowerSeries.coeff_mk]
    have h2 : ∀ z : ℤ, 2 * (z * (z - 1) / 2) = z * (z - 1) := by
      intro z
      have hev : Even (z * (z - 1)) := by
        rcases Int.even_or_odd z with ⟨c, rfl⟩ | ⟨c, rfl⟩
        · exact ⟨c * (2 * c - 1), by ring⟩
        · exact ⟨(2 * c + 1) * c, by ring⟩
      rcases hev with ⟨c, hc⟩; omega
    have hiff : ∀ t : ℤ,
        jtpExp 3 1 (3 * t + sgn) = 3 * m + r ↔ jtpExp 9 a t = m := by
      intro t
      have e1 := jtpExp_coe one_pos (by norm_num : 1 < 3) (3 * t + sgn)
      have e2 := jtpExp_coe (a := a) (b := 9)
        (by rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num)
        (by rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num) t
      have h1 := h2 (3 * t + sgn)
      have h3 := h2 t
      have hrel : (jtpExp 3 1 (3 * t + sgn) : ℤ) = 3 * (jtpExp 9 a t : ℤ) + r := by
        rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · have h2eq : 2 * (jtpExp 3 1 (3 * t + 1) : ℤ) = 2 * (3 * (jtpExp 9 7 t : ℤ) + 1) := by
            norm_num at e1 e2
            calc _ = 3 * (2 * ((3 * t + 1) * (3 * t) / 2)) + 2 * (3 * t + 1) := by rw [e1]; ring
              _ = 3 * ((3 * t + 1) * (3 * t)) + 2 * (3 * t + 1) := by
                  have h1' : 2 * ((3 * t + 1) * (3 * t) / 2) = (3 * t + 1) * (3 * t) := by
                    simpa using h1
                  rw [h1']
              _ = 3 * (9 * (t * (t - 1)) + 14 * t) + 2 := by ring
              _ = 3 * (9 * (2 * (t * (t - 1) / 2)) + 14 * t) + 2 := by rw [h3]
              _ = _ := by rw [e2]; ring
          omega
        · have h2eq : 2 * (jtpExp 3 1 (3 * t + -1) : ℤ) = 2 * (3 * (jtpExp 9 1 t : ℤ) + 2) := by
            norm_num at e1 e2
            calc _ = 3 * (2 * ((3 * t + -1) * (3 * t + -1 - 1) / 2)) + 2 * (3 * t + -1) := by rw [e1]; ring
              _ = 3 * ((3 * t + -1) * (3 * t + -1 - 1)) + 2 * (3 * t + -1) := by rw [h1]
              _ = 3 * (9 * (t * (t - 1)) + 2 * t) + 4 := by ring
              _ = 3 * (9 * (2 * (t * (t - 1) / 2)) + 2 * t) + 4 := by rw [h3]
              _ = _ := by rw [e2]; ring
          omega
      omega
    have hmod3 : ∀ k : ℤ, jtpExp 3 1 k = 3 * m + r → ∃ t : ℤ, k = 3 * t + sgn := by
      intro k hk
      have e1 := jtpExp_coe one_pos (by norm_num : 1 < 3) k
      norm_num at e1
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨(k - 1) / 3, by omega⟩
      · exact ⟨(k + 1) / 3, by omega⟩
    have hfilt : -(∑ k ∈ Finset.Icc (-((3 * m + r : ℕ) : ℤ) - 1) ((3 * m + r : ℕ) + 1),
          if jtpExp 3 1 k = 3 * m + r then (-1 : ℚ) ^ k.natAbs else 0) =
        ∑ k ∈ (Finset.Icc (-((3 * m + r : ℕ) : ℤ) - 1) ((3 * m + r : ℕ) + 1)).filter
          (fun k => jtpExp 3 1 k = 3 * m + r), -((-1 : ℚ) ^ k.natAbs) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [hfilt, ← Finset.sum_filter (p := fun t => jtpExp 9 a t = m)]
    refine Finset.sum_bij (fun k _ => (k - sgn) / 3) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨_, heq⟩
      rcases hmod3 k heq with ⟨t, rfl⟩
      have hdiv : (3 * t + sgn - sgn) / 3 = t := by omega
      rw [hdiv]
      have ht_eq : jtpExp 9 a t = m := (hiff t).mp heq
      have e2 := jtpExp_coe (a := a) (b := 9)
        (by rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num)
        (by rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num) t
      have h3 := h2 t
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ht_eq⟩
      · rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · norm_num at e2
          by_contra hlt; push Not at hlt; set u : ℤ := -t
          have hu : (m : ℤ) + 2 ≤ u := by omega
          have h2m : (9 : ℤ) * u * (u + 1) - 14 * u = 2 * m := by
            have htu : t = -u := by omega
            have ht' : (jtpExp 9 7 t : ℤ) = m := by exact_mod_cast ht_eq
            have he2 : 2 * (jtpExp 9 7 t : ℤ) = 9 * (t * (t - 1)) + 14 * t := by
              rw [e2]; linarith [h3]
            rw [htu] at he2; linarith [he2, ht']
          nlinarith only [hu, h2m]
        · norm_num at e2
          by_contra hlt; push Not at hlt; set u : ℤ := -t
          have hu : (m : ℤ) + 2 ≤ u := by omega
          have h2m : (9 : ℤ) * u * (u + 1) - 2 * u = 2 * m := by
            have htu : t = -u := by omega
            have ht' : (jtpExp 9 1 t : ℤ) = m := by exact_mod_cast ht_eq
            have he2 : 2 * (jtpExp 9 1 t : ℤ) = 9 * (t * (t - 1)) + 2 * t := by
              rw [e2]; linarith [h3]
            rw [htu] at he2; linarith [he2, ht']
          nlinarith only [hu, h2m]
      · rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · norm_num at e2
          by_contra hgt; push Not at hgt
          have ht' : (jtpExp 9 7 t : ℤ) = m := by exact_mod_cast ht_eq
          have h2m : (9 : ℤ) * t * (t - 1) + 14 * t = 2 * m := by nlinarith only [e2, h3, ht']
          nlinarith only [hgt, h2m]
        · norm_num at e2
          by_contra hgt; push Not at hgt
          have ht' : (jtpExp 9 1 t : ℤ) = m := by exact_mod_cast ht_eq
          have h2m : (9 : ℤ) * t * (t - 1) + 2 * t = 2 * m := by nlinarith only [e2, h3, ht']
          nlinarith only [hgt, h2m]
    · intro k₁ hk₁ k₂ hk₂ heq
      rcases hmod3 k₁ (Finset.mem_filter.mp hk₁).2 with ⟨t₁, rfl⟩
      rcases hmod3 k₂ (Finset.mem_filter.mp hk₂).2 with ⟨t₂, rfl⟩
      omega
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨_, ht_eq⟩
      have h3eq : jtpExp 3 1 (3 * t + sgn) = 3 * m + r := (hiff t).mpr ht_eq
      have e1 := jtpExp_coe one_pos (by norm_num : 1 < 3) (3 * t + sgn)
      have h1 := h2 (3 * t + sgn)
      refine ⟨3 * t + sgn, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, h3eq⟩, by omega⟩
      · rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · norm_num at e1; have h3eq' : (jtpExp 3 1 (3 * t + 1) : ℤ) = 3 * m + 1 := by exact_mod_cast h3eq
          by_contra hlt; push Not at hlt; set u : ℤ := -(3 * t + 1)
          have hu : 3 * (m : ℤ) + 3 ≤ u := by omega
          have h2m : (3 : ℤ) * u * (u + 1) - 2 * u = 2 * (3 * m + 1) := by
            have htu : 3 * t + 1 = -u := by omega
            have he1 : 2 * (jtpExp 3 1 (3 * t + 1) : ℤ) = 3 * ((3 * t + 1) * (3 * t + 1 - 1)) + 2 * (3 * t + 1) := by
              rw [e1, show (3 * t + 1) * (3 * t + 1 - 1) = (3 * t + 1) * (3 * t) by ring]
              rw [show 3 * t + 1 - 1 = 3 * t by ring] at h1
              calc 2 * (3 * ((3 * t + 1) * (3 * t) / 2) + (3 * t + 1))
                  = 3 * (2 * ((3 * t + 1) * (3 * t) / 2)) + 2 * (3 * t + 1) := by ring
                _ = 3 * ((3 * t + 1) * (3 * t)) + 2 * (3 * t + 1) := by rw [h1]
            rw [htu] at he1 h3eq'; linarith [he1, h3eq']
          nlinarith only [hu, h2m]
        · norm_num at e1; have h3eq' : (jtpExp 3 1 (3 * t + -1) : ℤ) = 3 * m + 2 := by exact_mod_cast h3eq
          by_contra hlt; push Not at hlt; set u : ℤ := -(3 * t + -1)
          have hu : 3 * (m : ℤ) + 4 ≤ u := by omega
          have h2m : (3 : ℤ) * u * (u + 1) - 2 * u = 2 * (3 * m + 2) := by
            have htu : 3 * t + -1 = -u := by omega
            have he1 : 2 * (jtpExp 3 1 (3 * t + -1) : ℤ) = 3 * ((3 * t + -1) * (3 * t + -1 - 1)) + 2 * (3 * t + -1) := by
              rw [e1]
              have h1' : 2 * ((3 * t + -1) * (3 * t - 2) / 2) = (3 * t + -1) * (3 * t - 2) := by
                simpa [show 3 * t + -1 - 1 = 3 * t - 2 by ring] using h1
              have : (3 * t + -1) * (3 * t + -1 - 1) = (3 * t + -1) * (3 * t - 2) := by ring
              rw [this]; linarith [h1']
            rw [htu] at he1 h3eq'; linarith [he1, h3eq']
          nlinarith only [hu, h2m]
      · rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · norm_num at e1; have h3eq' : (jtpExp 3 1 (3 * t + 1) : ℤ) = 3 * m + 1 := by exact_mod_cast h3eq
          by_contra hgt; push Not at hgt
          have h2m : (3 : ℤ) * (3 * t + 1) * (3 * t) + 2 * (3 * t + 1) = 2 * (3 * m + 1) := by
            have h1' : 2 * ((3 * t + 1) * (3 * t) / 2) = (3 * t + 1) * (3 * t) := by simpa using h1
            nlinarith only [e1, h1', h3eq']
          have hm0 : (0 : ℤ) ≤ m := by omega
          have hpos : (3 : ℤ) * m + 2 ≤ 3 * t + 1 := by omega
          nlinarith only [hpos, h2m, hm0]
        · norm_num at e1; have h3eq' : (jtpExp 3 1 (3 * t + -1) : ℤ) = 3 * m + 2 := by exact_mod_cast h3eq
          by_contra hgt; push Not at hgt
          have h2m : (3 : ℤ) * (3 * t + -1) * (3 * t - 2) + 2 * (3 * t + -1) = 2 * (3 * m + 2) := by
            have h1' : 2 * ((3 * t + -1) * (3 * t - 2) / 2) = (3 * t + -1) * (3 * t - 2) := by
              have : 3 * t + -1 - 1 = 3 * t - 2 := by ring
              rwa [this] at h1
            have e1' : (jtpExp 3 1 (3 * t + -1) : ℤ) = 3 * ((3 * t + -1) * (3 * t - 2) / 2) + (3 * t + -1) := by
              have : 3 * t + -1 - 1 = 3 * t - 2 := by ring
              rwa [this] at e1
            nlinarith only [e1', h1', h3eq']
          have hm0 : (0 : ℤ) ≤ m := by omega
          have hpos : (3 : ℤ) * m + 3 ≤ 3 * t + -1 := by omega
          nlinarith only [hpos, h2m, hm0]
    · intro k hk
      rcases hmod3 k (Finset.mem_filter.mp hk).2 with ⟨t, rfl⟩
      have hdiv : (3 * t + sgn - sgn) / 3 = t := by omega
      rw [hdiv, neg_one_pow_natAbs_3t_pm1 t sgn (by rcases hcase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp)]
      ring
  have hdo : ∀ (a : ℕ) (r : ℕ) (sgn : ℤ), (r = 1 ∧ sgn = 1 ∧ a = 7) ∨ (r = 2 ∧ sgn = -1 ∧ a = 1) →
      (PowerSeries.mk fun m => -((PowerSeries.coeff (3 * m + r)) (qPochAPInf 3 1 * qPochAPInf 3 2))) =
      qPochAPInf 9 a * qPochAPInf 9 (9 - a) * qPochInf 9 * (qPochInf 1)⁻¹ := by
    intro a r sgn hcase
    have hr : r < 3 := by rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega
    have h1 : (PowerSeries.mk fun m => -((PowerSeries.coeff (3 * m + r)) (qPochAPInf 3 1 * qPochAPInf 3 2))) =
        (PowerSeries.mk fun m => -((PowerSeries.coeff (3 * m + r)) (qPochInf 1))) * (qPochInf 1)⁻¹ := by
      ext m
      rw [PowerSeries.coeff_mk, hsplit3, ← psComp3_qPochInf1,
        ← psComp3_inv (qPochInf_constantCoeff one_pos), ps_coeff_mul_comp3 _ _ r hr m]
      have hneg : (PowerSeries.mk fun k => -((PowerSeries.coeff (3 * k + r)) (qPochInf 1))) =
          -(PowerSeries.mk fun k => (PowerSeries.coeff (3 * k + r)) (qPochInf 1)) := by
        ext k; simp
      rw [hneg, neg_mul, map_neg]
    rw [h1, hsplit_sum a r sgn hcase]
  refine ⟨?_, hdo 1 2 (-1) (Or.inr ⟨rfl, rfl, rfl⟩)⟩
  simpa only [mul_comm (qPochAPInf 9 7) (qPochAPInf 9 2)] using hdo 7 1 1 (Or.inl ⟨rfl, rfl, rfl⟩)
def ShiftPair (a b n : ℕ) : Type :=
  {p : Multiset ℕ × Multiset ℕ // (p.1.map (fun t => a + 9 * t)).sum + (p.2.map (fun t => b + 9 * t)).sum = n}
private lemma sum_map_le_of_eq {s : Multiset ℕ} {a n : ℕ} (ha : 0 < a)
    (hs : (s.map (fun t => a + 9 * t)).sum ≤ n) : ∀ t ∈ s, t ≤ n := by
  intro t ht
  have h1 : a + 9 * t ≤ (s.map (fun t => a + 9 * t)).sum :=
    Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (f := fun t => a + 9 * t) ht)
  omega
private lemma card_le_of_sum_map {s : Multiset ℕ} {a n : ℕ} (ha : 0 < a)
    (hs : (s.map (fun t => a + 9 * t)).sum ≤ n) : s.card ≤ n := by
  have h1 : ∀ t : Multiset ℕ, t.card ≤ (t.map (fun x => a + 9 * x)).sum := fun t => by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons x xs ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]; omega
  exact le_trans (h1 s) hs
lemma coeff_inv_one_sub_X_pow {r : ℕ} (hr : 0 < r) (m : ℕ) :
    (PowerSeries.coeff m) (1 - PowerSeries.X ^ r : PowerSeries ℚ)⁻¹ = if r ∣ m then 1 else 0 := by
  have hc : PowerSeries.constantCoeff (1 - PowerSeries.X ^ r : PowerSeries ℚ) = 1 := by
    simp [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow hr.ne']
  have h1 := congr_arg (PowerSeries.coeff m) (ps_inv_mul_cancel hc)
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h1
    by_cases h0 : m = 0
    · subst h0; simp only [dvd_zero, ↓reduceIte]
      have h00 : HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} := rfl
      rw [h00, Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff, hc, one_mul] at h1
      simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h1
    · rw [if_neg h0] at h1
      have hmem0 : (0, m) ∈ HasAntidiagonal.antidiagonal m := by simp [HasAntidiagonal.mem_antidiagonal]
      rw [← Finset.add_sum_erase _ _ hmem0, PowerSeries.coeff_zero_eq_constantCoeff, hc, one_mul] at h1
      by_cases hle : r ≤ m
      · have hmemr : (r, m - r) ∈ (HasAntidiagonal.antidiagonal m).erase (0, m) :=
          Finset.mem_erase.mpr ⟨fun h => hr.ne' (congr_arg Prod.fst h),
            HasAntidiagonal.mem_antidiagonal.mpr (by omega)⟩
        rw [← Finset.add_sum_erase _ _ hmemr] at h1
        have hrest : ∑ x ∈ ((HasAntidiagonal.antidiagonal m).erase (0, m)).erase (r, m - r),
            (PowerSeries.coeff x.1) (1 - PowerSeries.X ^ r : PowerSeries ℚ) *
            (PowerSeries.coeff x.2) (1 - PowerSeries.X ^ r : PowerSeries ℚ)⁻¹ = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hne1 : x ≠ (r, m - r) := (Finset.mem_erase.mp hx).1
          have hne0 : x ≠ (0, m) := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hsum := HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
          rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
            if_neg (by intro h; exact hne0 (Prod.ext h (by omega))),
            if_neg (by intro h; exact hne1 (Prod.ext h (by omega))), sub_zero, zero_mul]
        have hcr : (PowerSeries.coeff r) (1 - PowerSeries.X ^ r : PowerSeries ℚ) = -1 := by
          rw [map_sub, PowerSeries.coeff_one, if_neg hr.ne', PowerSeries.coeff_X_pow, if_pos rfl]; norm_num
        rw [hrest, add_zero, hcr, neg_one_mul, ih (m - r) (by omega)
          (congr_arg (PowerSeries.coeff (m - r)) (ps_inv_mul_cancel hc))] at h1
        have hdvd_iff : r ∣ m ↔ r ∣ m - r := by
          constructor
          · rintro ⟨q, hq⟩
            exact ⟨q - 1, by cases q with | zero => simp at hq; omega | succ q' => simp [Nat.mul_succ] at hq ⊢; omega⟩
          · rintro ⟨q, hq⟩; exact ⟨q + 1, by rw [Nat.mul_succ]; omega⟩
        by_cases hd : r ∣ m
        · rw [if_pos hd, if_pos (hdvd_iff.mp hd)] at *; dsimp only at h1; linarith
        · rw [if_neg hd, if_neg (mt hdvd_iff.mpr hd)] at *; dsimp only at h1; linarith
      · have hrest : ∑ x ∈ (HasAntidiagonal.antidiagonal m).erase (0, m),
            (PowerSeries.coeff x.1) (1 - PowerSeries.X ^ r : PowerSeries ℚ) *
            (PowerSeries.coeff x.2) (1 - PowerSeries.X ^ r : PowerSeries ℚ)⁻¹ = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hne0 : x ≠ (0, m) := (Finset.mem_erase.mp hx).1
          have hsum := HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
          rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
            if_neg (by intro h; exact hne0 (Prod.ext h (by omega))),
            if_neg (by omega), sub_zero, zero_mul]
        rw [hrest, add_zero] at h1
        rw [if_neg (by rintro ⟨q, hq⟩; cases q with | zero => simp at hq; omega | succ q' => nlinarith)]
        exact h1
lemma ps_inv_coeff_congr {f g : PowerSeries ℚ} (d : ℕ)
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1)
    (h : ∀ t ≤ d, (PowerSeries.coeff t) f = (PowerSeries.coeff t) g) :
    ∀ t ≤ d, (PowerSeries.coeff t) f⁻¹ = (PowerSeries.coeff t) g⁻¹ := by
  intro t ht
  have hmul : ∀ u ≤ d, (PowerSeries.coeff u) (f⁻¹ * g) = (PowerSeries.coeff u) (1 : PowerSeries ℚ) := by
    intro u hu
    rw [PowerSeries.coeff_mul]
    have hfg : ∑ x ∈ HasAntidiagonal.antidiagonal u, (PowerSeries.coeff x.1) f⁻¹ * (PowerSeries.coeff x.2) g =
        ∑ x ∈ HasAntidiagonal.antidiagonal u, (PowerSeries.coeff x.1) f⁻¹ * (PowerSeries.coeff x.2) f :=
      Finset.sum_congr rfl fun x hx => by
        have hs := HasAntidiagonal.mem_antidiagonal.mp hx
        rw [h x.2 (by omega)]
    rw [hfg, ← PowerSeries.coeff_mul, ps_mul_inv_cancel hf]
  have hres : (PowerSeries.coeff t) ((f⁻¹ * g) * g⁻¹) = (PowerSeries.coeff t) (1 * g⁻¹) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hs := HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hmul x.1 (by omega)]
  simpa only [mul_assoc, ps_inv_mul_cancel hg, mul_one, one_mul] using hres
lemma qPochAPInf_inv_coeff_nonneg {b a : ℕ} (hb : 0 < b) (ha : 0 < a) (k : ℕ) :
    0 ≤ (PowerSeries.coeff k) (qPochAPInf b a)⁻¹ := by
  have hc_fin : ∀ m, PowerSeries.constantCoeff (toPS (qPochAP b a m)) = 1 := fun m => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, toPS_coeff, qPochAP_coeff_zero ha, Int.cast_one]
  have hcongr : (PowerSeries.coeff k) (qPochAPInf b a)⁻¹ =
      (PowerSeries.coeff k) (toPS (qPochAP b a (k + 1)))⁻¹ :=
    ps_inv_coeff_congr k (qPochAPInf_constantCoeff hb ha) (hc_fin (k + 1))
      (fun t ht => by rw [toPS_coeff, qPochAPInf_coeff_eq hb (m := k + 1) (by nlinarith)]) k le_rfl
  rw [hcongr]
  have hnn : ∀ m t, 0 ≤ (PowerSeries.coeff t) (toPS (qPochAP b a m))⁻¹ := by
    intro m; induction m with
    | zero => intro t; simp [qPochAP, toPS, PowerSeries.coeff_one]; split_ifs <;> norm_num
    | succ m ih =>
      intro t
      have hsucc : toPS (qPochAP b a (m + 1)) =
          toPS (qPochAP b a m) * (1 - PowerSeries.X ^ (b * m + a)) := by
        simp [qPochAP, Finset.prod_range_succ, toPS, Polynomial.map_mul, Polynomial.coe_mul,
          Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.coe_sub,
          Polynomial.coe_one, Polynomial.coe_pow]
      have hcm : PowerSeries.constantCoeff (1 - PowerSeries.X ^ (b * m + a) : PowerSeries ℚ) = 1 := by
        simp [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : b * m + a ≠ 0)]
      rw [hsucc, ps_inv_mul_eq (hc_fin m) hcm]
      refine ps_mul_coeff_nonneg ih (fun u => ?_) t
      rw [coeff_inv_one_sub_X_pow (by omega)]; split_ifs <;> norm_num
  exact hnn (k + 1) k
lemma coeff_inv_qPochAPInf_pair_eq_card {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∃ (hfin : Fintype (ShiftPair a b n)),
      (PowerSeries.coeff n) ((qPochAPInf 9 a)⁻¹ * (qPochAPInf 9 b)⁻¹) = (@Fintype.card (ShiftPair a b n) hfin : ℚ) := by
  let toFun : ShiftPair a b n → (Fin (n + 1) → Fin (n + 1)) × (Fin (n + 1) → Fin (n + 1)) :=
    fun ⟨⟨s₁, s₂⟩, hs⟩ =>
      (fun i => ⟨s₁.count i.1, Nat.lt_succ_of_le (le_trans (Multiset.count_le_card i.1 s₁)
          (card_le_of_sum_map ha (by dsimp only at hs; omega)))⟩,
       fun i => ⟨s₂.count i.1, Nat.lt_succ_of_le (le_trans (Multiset.count_le_card i.1 s₂)
          (card_le_of_sum_map hb (by dsimp only at hs; omega)))⟩)
  have hinj : Function.Injective toFun := by
    rintro ⟨⟨s₁, s₂⟩, hs⟩ ⟨⟨t₁, t₂⟩, ht⟩ heq
    dsimp only at hs ht
    have h1 : ∀ i, s₁.count i = t₁.count i := fun i => by
      by_cases hi : i ≤ n
      · exact congr_arg Fin.val (congr_fun (congr_arg Prod.fst heq) ⟨i, Nat.lt_succ_of_le hi⟩)
      · rw [Multiset.count_eq_zero.mpr (fun hm => hi (sum_map_le_of_eq ha (by omega) i hm)),
          Multiset.count_eq_zero.mpr (fun hm => hi (sum_map_le_of_eq ha (by omega) i hm))]
    have h2 : ∀ i, s₂.count i = t₂.count i := fun i => by
      by_cases hi : i ≤ n
      · exact congr_arg Fin.val (congr_fun (congr_arg Prod.snd heq) ⟨i, Nat.lt_succ_of_le hi⟩)
      · rw [Multiset.count_eq_zero.mpr (fun hm => hi (sum_map_le_of_eq hb (by omega) i hm)),
          Multiset.count_eq_zero.mpr (fun hm => hi (sum_map_le_of_eq hb (by omega) i hm))]
    exact Subtype.ext (Prod.ext (Multiset.ext.mpr h1) (Multiset.ext.mpr h2))
  letI : Fintype (ShiftPair a b n) := Fintype.ofInjective toFun hinj
  refine ⟨inferInstance, ?_⟩
  have hprod_le : ∀ (L : List ℕ), (∀ r ∈ L, 0 < r) → ∀ m, m ≤ n →
      (PowerSeries.coeff m) ((L.map (fun r => (1 - PowerSeries.X ^ r : PowerSeries ℚ)⁻¹)).prod) =
      (((Finset.univ : Finset (Fin L.length → Fin (n + 1))).filter
        (fun f => ∑ i : Fin L.length, (f i).1 * L.get i = m)).card : ℚ) := by
    intro L hL
    induction L with
    | nil =>
      intro m _
      simp only [List.map_nil, List.prod_nil, List.length_nil, PowerSeries.coeff_one, Fin.sum_univ_zero]
      by_cases h0 : m = 0
      · subst h0; simp
      · rw [if_neg h0]; simp [Ne.symm h0]
    | cons r rs ih =>
      intro m hmn
      have hr : 0 < r := hL r (by simp)
      have hrs : ∀ x ∈ rs, 0 < x := fun x hx => hL x (by simp [hx])
      simp only [List.map_cons, List.prod_cons, PowerSeries.coeff_mul]
      have hterm : ∀ x ∈ HasAntidiagonal.antidiagonal m,
          (PowerSeries.coeff x.1) (1 - PowerSeries.X ^ r : PowerSeries ℚ)⁻¹ *
          (PowerSeries.coeff x.2) ((rs.map (fun s => (1 - PowerSeries.X ^ s : PowerSeries ℚ)⁻¹)).prod) =
          if r ∣ x.1 then
            (((Finset.univ : Finset (Fin rs.length → Fin (n + 1))).filter
              (fun g => ∑ i : Fin rs.length, (g i).1 * rs.get i = x.2)).card : ℚ)
          else 0 := by
        intro x hx
        have hs := HasAntidiagonal.mem_antidiagonal.mp hx
        rw [coeff_inv_one_sub_X_pow hr, ih hrs x.2 (by omega)]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter (p := fun x : ℕ × ℕ => r ∣ x.1)]
      norm_cast
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun p hp => Fin.cons ⟨p.1.1 / r, by
          have hs := HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).1
          have := Nat.div_le_self p.1.1 r; omega⟩ p.2) ?_ ?_ ?_
      · rintro ⟨⟨x1, x2⟩, g⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hx, hg⟩
        rcases Finset.mem_filter.mp hx with ⟨hsum, hdvd⟩
        have hs := HasAntidiagonal.mem_antidiagonal.mp hsum
        have hg' := (Finset.mem_filter.mp hg).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change ∑ i : Fin (rs.length + 1), (Fin.cons (α := fun _ => Fin (n + 1)) ⟨x1 / r, _⟩ g i).1 * (r :: rs).get i = m
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, List.get_eq_getElem, List.getElem_cons_succ]
        change x1 / r * r + ∑ i : Fin rs.length, (g i).1 * rs[i.1] = m
        have hmul : x1 / r * r = x1 := Nat.div_mul_cancel hdvd
        have hg'' : ∑ i : Fin rs.length, (g i).1 * rs[i.1] = x2 := by simpa [List.get_eq_getElem] using hg'
        rw [hmul, hg'']; exact hs
      · rintro ⟨⟨x1, x2⟩, g⟩ hp₁ ⟨⟨y1, y2⟩, g'⟩ hp₂ heq
        rcases Finset.mem_sigma.mp hp₁ with ⟨hx₁, _⟩
        rcases Finset.mem_sigma.mp hp₂ with ⟨hx₂, _⟩
        have hd₁ : r ∣ x1 := (Finset.mem_filter.mp hx₁).2
        have hd₂ : r ∣ y1 := (Finset.mem_filter.mp hx₂).2
        have hs₁ : x1 + x2 = m := HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx₁).1
        have hs₂ : y1 + y2 = m := HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx₂).1
        have h0 : x1 / r = y1 / r := congr_arg Fin.val (congr_fun heq 0)
        have hx1_eq : x1 = y1 := by rw [← Nat.div_mul_cancel hd₁, ← Nat.div_mul_cancel hd₂, h0]
        have hx2_eq : x2 = y2 := by omega
        have hg_eq : g = g' := funext fun j => by simpa using congr_fun heq j.succ
        subst hx1_eq; subst hx2_eq; subst hg_eq; rfl
      · intro f hf
        have hsf : ∑ i : Fin (rs.length + 1), (f i).1 * (r :: rs).get i = m := (Finset.mem_filter.mp hf).2
        rw [Fin.sum_univ_succ] at hsf
        simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at hsf
        set x1 := (f 0).1 * r
        set x2 := ∑ i : Fin rs.length, (f i.succ).1 * rs.get i
        refine ⟨⟨(x1, x2), fun i => f i.succ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
          ⟨HasAntidiagonal.mem_antidiagonal.mpr (by dsimp only [x1, x2]; simpa [List.get_eq_getElem] using hsf), ⟨(f 0).1, by simp [x1, mul_comm]⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, ?_⟩
        funext i
        cases i using Fin.cases with
        | zero => ext; simp [x1, Nat.mul_div_cancel _ hr]
        | succ j => simp
  set La := (List.range (n + 1)).map (fun t => a + 9 * t)
  set Lb := (List.range (n + 1)).map (fun t => b + 9 * t)
  have hfin_eq : ∀ c, 0 < c → ∀ t ≤ n,
      (PowerSeries.coeff t) (qPochAPInf 9 c)⁻¹ =
      (PowerSeries.coeff t) ((((List.range (n + 1)).map (fun i => c + 9 * i)).map
        (fun r => (1 - PowerSeries.X ^ r : PowerSeries ℚ)⁻¹)).prod) := by
    intro c hc t ht
    have hprod_toPS : ∀ m,
        (((List.range m).map (fun i => c + 9 * i)).map
          (fun r => (1 - PowerSeries.X ^ r : PowerSeries ℚ)⁻¹)).prod =
        (toPS (qPochAP 9 c m))⁻¹ := by
      intro m; induction m with
      | zero => simp [qPochAP, toPS]
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_append, List.prod_append, ih]
        simp only [List.map_singleton, List.prod_singleton]
        have hsucc : toPS (qPochAP 9 c (m + 1)) =
            toPS (qPochAP 9 c m) * (1 - PowerSeries.X ^ (9 * m + c)) := by
          simp [qPochAP, Finset.prod_range_succ, toPS, Polynomial.map_mul, Polynomial.coe_mul,
            Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.coe_sub,
            Polynomial.coe_one, Polynomial.coe_pow]
        have hcm : PowerSeries.constantCoeff (toPS (qPochAP 9 c m)) = 1 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, toPS_coeff, qPochAP_coeff_zero hc, Int.cast_one]
        have hfac : PowerSeries.constantCoeff (1 - PowerSeries.X ^ (9 * m + c) : PowerSeries ℚ) = 1 := by
          simp [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : 9 * m + c ≠ 0)]
        rw [hsucc, ps_inv_mul_eq hcm hfac, show c + 9 * m = 9 * m + c by omega]
    rw [hprod_toPS (n + 1)]
    exact ps_inv_coeff_congr n (qPochAPInf_constantCoeff (by norm_num) hc)
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, toPS_coeff, qPochAP_coeff_zero hc, Int.cast_one])
      (fun u hu => by rw [toPS_coeff, qPochAPInf_coeff_eq (by norm_num : 0 < 9) (m := n + 1) (by nlinarith)]) t ht
  have hlhs : (PowerSeries.coeff n) ((qPochAPInf 9 a)⁻¹ * (qPochAPInf 9 b)⁻¹) =
      (PowerSeries.coeff n) (((La ++ Lb).map (fun r => (1 - PowerSeries.X ^ r : PowerSeries ℚ)⁻¹)).prod) := by
    rw [List.map_append, List.prod_append, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hs := HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hfin_eq a ha x.1 (by omega), hfin_eq b hb x.2 (by omega)]
  rw [hlhs, hprod_le (La ++ Lb) (by intro r hr; simp [La, Lb] at hr; rcases hr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega) n le_rfl]
  norm_cast
  have hlen : (La ++ Lb).length = (n + 1) + (n + 1) := by simp [La, Lb]
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  have hsum_mult : ∀ (c : ℕ) (g : Fin (n + 1) → Fin (n + 1)),
      ((Finset.univ.val.bind fun i : Fin (n + 1) => Multiset.replicate (g i).1 i.1).map (fun t => c + 9 * t)).sum =
      ∑ i : Fin (n + 1), (g i).1 * (c + 9 * i.1) := by
    intro c g
    rw [Multiset.map_bind, Multiset.sum_bind]
    simp only [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, Finset.sum_eq_multiset_sum]
  have hrec : ∀ (s : Multiset ℕ), (∀ t ∈ s, t ≤ n) →
      (Finset.univ.val.bind fun i : Fin (n + 1) => Multiset.replicate (s.count i.1) i.1) = s := by
    intro s hs_le
    refine Multiset.ext.mpr fun t => ?_
    rw [Multiset.count_bind]
    by_cases ht : t ≤ n
    · have hsum_c : (Finset.univ.val.map fun i : Fin (n + 1) => (Multiset.replicate (s.count i.1) i.1).count t).sum =
          ∑ i : Fin (n + 1), if i.1 = t then s.count i.1 else 0 := by
        rw [← Finset.sum_eq_multiset_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        simp [Multiset.count_replicate, eq_comm]
      rw [hsum_c, Finset.sum_eq_single ⟨t, by omega⟩ (fun i _ hi => if_neg (fun h => hi (Fin.ext h))) (by simp)]
      simp
    · rw [Multiset.count_eq_zero.mpr (fun hm => ht (hs_le t hm))]
      have hsum_c : (Finset.univ.val.map fun i : Fin (n + 1) => (Multiset.replicate (s.count i.1) i.1).count t).sum =
          ∑ i : Fin (n + 1), 0 := by
        rw [← Finset.sum_eq_multiset_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Multiset.count_replicate, if_neg (by omega)]
      rw [hsum_c, Finset.sum_const_zero]
  let e1 : Fin (n + 1) ↪ Fin (La ++ Lb).length :=
    ⟨fun i => ⟨i.1, by simp [La, Lb]; omega⟩, fun i j h => by ext; simpa using congr_arg Fin.val h⟩
  let e2 : Fin (n + 1) ↪ Fin (La ++ Lb).length :=
    ⟨fun i => ⟨n + 1 + i.1, by simp [La, Lb]; omega⟩, fun i j h => by ext; have := congr_arg Fin.val h; dsimp only at this; omega⟩
  have hdisj : Disjoint (Finset.univ.map e1) (Finset.univ.map e2) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [Finset.mem_map, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨i, hi⟩; rcases h2 with ⟨j, hj⟩
      have h1' : (e1 i).1 = i.1 := rfl
      have h2' : (e2 j).1 = n + 1 + j.1 := rfl
      have hval : i.1 = n + 1 + j.1 := by rw [← h1', ← h2']; exact congr_arg Fin.val (hi.trans hj.symm)
      omega
  have hunion : Finset.univ.map e1 ∪ Finset.univ.map e2 = Finset.univ := by
    ext ⟨k, hk⟩
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, e1, e2, Function.Embedding.coeFn_mk, iff_true]
    by_cases hlt : k < n + 1
    · left; exact ⟨⟨k, hlt⟩, rfl⟩
    · right; simp [La, Lb] at hk; exact ⟨⟨k - (n + 1), by omega⟩, Fin.ext (by change n + 1 + (k - (n + 1)) = k; omega)⟩
  exact
    { toFun := fun ⟨f, hf⟩ =>
        let g1 : Fin (n + 1) → Fin (n + 1) := fun i => f ⟨i.1, by omega⟩
        let g2 : Fin (n + 1) → Fin (n + 1) := fun i => f ⟨n + 1 + i.1, by omega⟩
        ⟨(Finset.univ.val.bind fun i : Fin (n + 1) => Multiset.replicate (g1 i).1 i.1,
          Finset.univ.val.bind fun i : Fin (n + 1) => Multiset.replicate (g2 i).1 i.1), by
          rw [hsum_mult a g1, hsum_mult b g2]
          have hsf : ∑ i : Fin (La ++ Lb).length, (f i).1 * (La ++ Lb).get i = n := (Finset.mem_filter.mp hf).2
          calc (∑ i : Fin (n + 1), (g1 i).1 * (a + 9 * i.1)) + (∑ i : Fin (n + 1), (g2 i).1 * (b + 9 * i.1))
              = (∑ i ∈ Finset.univ.map e1, (f i).1 * (La ++ Lb).get i) +
                (∑ i ∈ Finset.univ.map e2, (f i).1 * (La ++ Lb).get i) := by
                congr 1
                · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun i _ => ?_
                  have hLa : (La ++ Lb)[i.1]'(by simp [La, Lb]; omega) = a + 9 * i.1 := by
                    rw [List.getElem_append_left (by simp [La]; exact Nat.lt_succ_iff.mp i.2)]; simp [La, List.getElem_map, List.getElem_range]
                  change (f ⟨i.1, _⟩).1 * (a + 9 * i.1) = (f ⟨i.1, _⟩).1 * (La ++ Lb)[i.1]'(by simp [La, Lb]; omega)
                  rw [hLa]
                · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun i _ => ?_
                  have hLb : (La ++ Lb)[n + 1 + i.1]'(by simp [La, Lb]; omega) = b + 9 * i.1 := by
                    rw [List.getElem_append_right (by simp [La])]; simp [La, Lb, List.getElem_map, List.getElem_range]
                  change (f ⟨n + 1 + i.1, _⟩).1 * (b + 9 * i.1) = (f ⟨n + 1 + i.1, _⟩).1 * (La ++ Lb)[n + 1 + i.1]'(by simp [La, Lb]; omega)
                  rw [hLb]
            _ = ∑ i ∈ Finset.univ.map e1 ∪ Finset.univ.map e2, (f i).1 * (La ++ Lb).get i :=
                (Finset.sum_union hdisj).symm
            _ = n := by rw [hunion]; exact hsf⟩
      invFun := fun ⟨⟨s₁, s₂⟩, hs⟩ =>
        ⟨fun idx =>
          if hlt : idx.1 < n + 1 then
            ⟨s₁.count idx.1, Nat.lt_succ_of_le (le_trans (Multiset.count_le_card idx.1 s₁)
              (card_le_of_sum_map ha (by dsimp only at hs; omega)))⟩
          else
            ⟨s₂.count (idx.1 - (n + 1)), Nat.lt_succ_of_le (le_trans (Multiset.count_le_card _ s₂)
              (card_le_of_sum_map hb (by dsimp only at hs; omega)))⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only at hs
            have h1 := hsum_mult a (fun i : Fin (n + 1) => ⟨s₁.count i.1, Nat.lt_succ_of_le (le_trans (Multiset.count_le_card i.1 s₁) (card_le_of_sum_map ha (by omega)))⟩)
            have h2 := hsum_mult b (fun i : Fin (n + 1) => ⟨s₂.count i.1, Nat.lt_succ_of_le (le_trans (Multiset.count_le_card i.1 s₂) (card_le_of_sum_map hb (by omega)))⟩)
            rw [hrec s₁ (sum_map_le_of_eq ha (by omega))] at h1
            rw [hrec s₂ (sum_map_le_of_eq hb (by omega))] at h2
            rw [← hunion, Finset.sum_union hdisj]
            rw [Finset.sum_map, Finset.sum_map]
            have hsum1 : ∑ i : Fin (n + 1), (if (e1 i).1 < n + 1 then s₁.count (e1 i).1 else s₂.count ((e1 i).1 - (n + 1))) * (La ++ Lb).get (e1 i) =
                (s₁.map (fun t => a + 9 * t)).sum := by
              rw [h1]; refine Finset.sum_congr rfl fun i _ => ?_
              have hLa : (La ++ Lb)[i.1]'(by simp [La, Lb]; omega) = a + 9 * i.1 := by
                rw [List.getElem_append_left (by simp [La]; exact Nat.lt_succ_iff.mp i.2)]; simp [La, List.getElem_map, List.getElem_range]
              change (if i.1 < n + 1 then s₁.count i.1 else s₂.count (i.1 - (n + 1))) * (La ++ Lb)[i.1]'(by simp [La, Lb]; omega) =
                s₁.count i.1 * (a + 9 * i.1)
              rw [if_pos i.2, hLa]
            have hsum2 : ∑ i : Fin (n + 1), (if (e2 i).1 < n + 1 then s₁.count (e2 i).1 else s₂.count ((e2 i).1 - (n + 1))) * (La ++ Lb).get (e2 i) =
                (s₂.map (fun t => b + 9 * t)).sum := by
              rw [h2]; refine Finset.sum_congr rfl fun i _ => ?_
              have hLb : (La ++ Lb)[n + 1 + i.1]'(by simp [La, Lb]; omega) = b + 9 * i.1 := by
                rw [List.getElem_append_right (by simp [La])]; simp [La, Lb, List.getElem_map, List.getElem_range]
              change (if n + 1 + i.1 < n + 1 then s₁.count (n + 1 + i.1) else s₂.count (n + 1 + i.1 - (n + 1))) *
                (La ++ Lb)[n + 1 + i.1]'(by simp [La, Lb]; omega) = s₂.count i.1 * (b + 9 * i.1)
              rw [if_neg (by omega), show n + 1 + i.1 - (n + 1) = i.1 by omega, hLb]
            dsimp only
            rw [show (∑ i : Fin (n + 1), (if h : (e1 i).1 < n + 1 then (⟨s₁.count (e1 i).1, _⟩ : Fin (n + 1)) else ⟨s₂.count ((e1 i).1 - (n + 1)), _⟩).1 * (La ++ Lb).get (e1 i)) =
                ∑ i : Fin (n + 1), (if (e1 i).1 < n + 1 then s₁.count (e1 i).1 else s₂.count ((e1 i).1 - (n + 1))) * (La ++ Lb).get (e1 i) from
                Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl,
              show (∑ i : Fin (n + 1), (if h : (e2 i).1 < n + 1 then (⟨s₁.count (e2 i).1, _⟩ : Fin (n + 1)) else ⟨s₂.count ((e2 i).1 - (n + 1)), _⟩).1 * (La ++ Lb).get (e2 i)) =
                ∑ i : Fin (n + 1), (if (e2 i).1 < n + 1 then s₁.count (e2 i).1 else s₂.count ((e2 i).1 - (n + 1))) * (La ++ Lb).get (e2 i) from
                Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl,
              hsum1, hsum2, hs]⟩⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext; funext idx
        by_cases hlt : idx.1 < n + 1
        · ext; simp only [hlt, ↓reduceDIte, Multiset.count_bind]
          have hsum_c : (Finset.univ.val.map fun i : Fin (n + 1) => (Multiset.replicate (f ⟨i.1, by omega⟩).1 i.1).count idx.1).sum =
              ∑ i : Fin (n + 1), if i.1 = idx.1 then (f ⟨i.1, by omega⟩).1 else 0 := by
            rw [← Finset.sum_eq_multiset_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            simp [Multiset.count_replicate, eq_comm]
          rw [hsum_c, Finset.sum_eq_single ⟨idx.1, hlt⟩ (fun i _ hi => if_neg (fun h => hi (Fin.ext h))) (by simp)]
          simp
        · ext; simp only [hlt, ↓reduceDIte, Multiset.count_bind]
          have hsum_c : (Finset.univ.val.map fun i : Fin (n + 1) => (Multiset.replicate (f ⟨n + 1 + i.1, by omega⟩).1 i.1).count (idx.1 - (n + 1))).sum =
              ∑ i : Fin (n + 1), if i.1 = idx.1 - (n + 1) then (f ⟨n + 1 + i.1, by omega⟩).1 else 0 := by
            rw [← Finset.sum_eq_multiset_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            simp [Multiset.count_replicate, eq_comm]
          rw [hsum_c, Finset.sum_eq_single ⟨idx.1 - (n + 1), by omega⟩ (fun i _ hi => if_neg (fun h => hi (Fin.ext h))) (by simp)]
          simp [show n + 1 + (idx.1 - (n + 1)) = idx.1 by omega]
      right_inv := fun ⟨⟨s₁, s₂⟩, hs⟩ => by
        dsimp only at hs
        apply Subtype.ext; apply Prod.ext
        · have heq : (fun i : Fin (n + 1) => Multiset.replicate
              (if h : i.1 < n + 1 then (⟨s₁.count i.1, Nat.lt_succ_of_le (le_trans (Multiset.count_le_card i.1 s₁)
                (card_le_of_sum_map ha (by omega)))⟩ : Fin (n + 1))
               else ⟨s₂.count (i.1 - (n + 1)), Nat.lt_succ_of_le (le_trans (Multiset.count_le_card _ s₂)
                (card_le_of_sum_map hb (by omega)))⟩).1 i.1) =
              (fun i : Fin (n + 1) => Multiset.replicate (s₁.count i.1) i.1) :=
            funext fun i => by simp [i.2]
          dsimp only; rw [heq]; exact hrec s₁ (sum_map_le_of_eq ha (by omega))
        · have heq : (fun i : Fin (n + 1) => Multiset.replicate
              (if h : n + 1 + i.1 < n + 1 then (⟨s₁.count (n + 1 + i.1), Nat.lt_succ_of_le (le_trans (Multiset.count_le_card _ s₁)
                (card_le_of_sum_map ha (by omega)))⟩ : Fin (n + 1))
               else ⟨s₂.count (n + 1 + i.1 - (n + 1)), Nat.lt_succ_of_le (le_trans (Multiset.count_le_card _ s₂)
                (card_le_of_sum_map hb (by omega)))⟩).1 i.1) =
              (fun i : Fin (n + 1) => Multiset.replicate (s₂.count i.1) i.1) :=
            funext fun i => by simp [show ¬ (n + 1 + i.1 < n + 1) by omega]
          dsimp only; rw [heq]; exact hrec s₂ (sum_map_le_of_eq hb (by omega)) }
theorem bg92_coeff_nonneg (n : ℕ) :
    0 ≤ (PowerSeries.coeff n)
      ((qPochAPInf 9 1 * qPochAPInf 9 8)⁻¹ - (qPochAPInf 9 2 * qPochAPInf 9 7)⁻¹) := by
  have hc1 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 1)
  have hc8 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 8)
  have hc2 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 2)
  have hc7 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 7)
  rw [map_sub, ps_inv_mul_eq hc1 hc8, ps_inv_mul_eq hc2 hc7, sub_nonneg]
  obtain ⟨hfin1, hcard1⟩ := coeff_inv_qPochAPInf_pair_eq_card (a := 1) (b := 8) (by norm_num) (by norm_num) n
  obtain ⟨hfin2, hcard2⟩ := coeff_inv_qPochAPInf_pair_eq_card (a := 2) (b := 7) (by norm_num) (by norm_num) n
  rw [hcard1, hcard2]
  norm_cast
  let bgMap : ShiftPair 2 7 n → ShiftPair 1 8 n := fun ⟨⟨v2, v7⟩, h⟩ =>
    let a := v2.card
    let b := v7.card
    if hab : b ≤ a then
      ⟨(Multiset.replicate (a - b) 0 + v2, v7), by
        simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
          mul_zero, add_zero, smul_eq_mul, mul_one]
        have hsum2 : (v2.map (fun t => 2 + 9 * t)).sum = (v2.map (fun t => 1 + 9 * t)).sum + a := by
          clear h hab; induction v2 using Multiset.induction_on with
          | empty => simp [a]
          | cons x xs ih => simp [a] at ih ⊢; omega
        have hsum7 : (v7.map (fun t => 7 + 9 * t)).sum + b = (v7.map (fun t => 8 + 9 * t)).sum := by
          clear h hab; induction v7 using Multiset.induction_on with
          | empty => simp [b]
          | cons x xs ih => simp [b] at ih ⊢; omega
        dsimp only at h; omega⟩
    else if hodd : (b - a) % 2 = 1 then
      ⟨(Multiset.replicate (6 * (b - a)) 0 + v7, v2), by
        simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
          mul_zero, add_zero, smul_eq_mul, mul_one]
        have hsum2 : (v2.map (fun t => 2 + 9 * t)).sum + 6 * a = (v2.map (fun t => 8 + 9 * t)).sum := by
          clear h hab hodd; induction v2 using Multiset.induction_on with
          | empty => simp [a]
          | cons x xs ih => simp [a] at ih ⊢; omega
        have hsum7 : (v7.map (fun t => 7 + 9 * t)).sum = (v7.map (fun t => 1 + 9 * t)).sum + 6 * b := by
          clear h hab hodd; induction v7 using Multiset.induction_on with
          | empty => simp [b]
          | cons x xs ih => simp [b] at ih ⊢; omega
        dsimp only at h; omega⟩
    else
      ⟨(Multiset.replicate (6 * (b - a) - 8) 0 + v7, 0 ::ₘ v2), by
        simp only [Multiset.map_add, Multiset.map_replicate, Multiset.map_cons, Multiset.sum_add,
          Multiset.sum_replicate, Multiset.sum_cons, mul_zero, add_zero, smul_eq_mul, mul_one]
        have hsum2 : (v2.map (fun t => 2 + 9 * t)).sum + 6 * a = (v2.map (fun t => 8 + 9 * t)).sum := by
          clear h hab hodd; induction v2 using Multiset.induction_on with
          | empty => simp [a]
          | cons x xs ih => simp [a] at ih ⊢; omega
        have hsum7 : (v7.map (fun t => 7 + 9 * t)).sum = (v7.map (fun t => 1 + 9 * t)).sum + 6 * b := by
          clear h hab hodd; induction v7 using Multiset.induction_on with
          | empty => simp [b]
          | cons x xs ih => simp [b] at ih ⊢; omega
        dsimp only at h; omega⟩
  have hbg_inj : Function.Injective bgMap := by
    have hdiff : ∀ p : ShiftPair 2 7 n,
        let w := (bgMap p).1
        ((w.1.card : ℤ) - (w.2.card : ℤ)) =
          if p.1.2.card ≤ p.1.1.card then 2 * ((p.1.1.card : ℤ) - p.1.2.card)
          else if (p.1.2.card - p.1.1.card) % 2 = 1 then 7 * ((p.1.2.card : ℤ) - p.1.1.card)
          else 7 * ((p.1.2.card : ℤ) - p.1.1.card) - 9 := by
      rintro ⟨⟨v2, v7⟩, h⟩
      dsimp only [bgMap]
      by_cases h1 : v7.card ≤ v2.card
      · simp only [h1, ↓reduceDIte, ↓reduceIte, Multiset.card_add, Multiset.card_replicate]; omega
      · by_cases h2 : (v7.card - v2.card) % 2 = 1
        · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, Multiset.card_add, Multiset.card_replicate]; omega
        · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, Multiset.card_add, Multiset.card_replicate, Multiset.card_cons]; omega
    rintro ⟨⟨v2, v7⟩, h⟩ ⟨⟨u2, u7⟩, h'⟩ heq
    have hd1 := hdiff ⟨⟨v2, v7⟩, h⟩
    have hd2 := hdiff ⟨⟨u2, u7⟩, h'⟩
    have hdeq : ((bgMap ⟨⟨v2, v7⟩, h⟩).1.1.card : ℤ) - ((bgMap ⟨⟨v2, v7⟩, h⟩).1.2.card : ℤ) =
        ((bgMap ⟨⟨u2, u7⟩, h'⟩).1.1.card : ℤ) - ((bgMap ⟨⟨u2, u7⟩, h'⟩).1.2.card : ℤ) := by
      rw [heq]
    have hveq := congr_arg Subtype.val heq
    dsimp only [bgMap] at hveq hd1 hd2 hdeq
    by_cases hv1 : v7.card ≤ v2.card <;> by_cases hu1 : u7.card ≤ u2.card
    · simp only [hv1, hu1, ↓reduceDIte, ↓reduceIte] at hveq hd1 hd2 hdeq
      have hk : v2.card - v7.card = u2.card - u7.card := by omega
      have h7 : v7 = u7 := congr_arg Prod.snd hveq
      have h2 := congr_arg Prod.fst hveq
      rw [hk] at h2
      exact Subtype.ext (Prod.ext (add_left_cancel h2) h7)
    · simp only [hv1, hu1, ↓reduceDIte, ↓reduceIte] at hd1 hd2 hdeq
      by_cases hu2 : (u7.card - u2.card) % 2 = 1 <;>
        simp only [hu2, ↓reduceDIte, ↓reduceIte] at hd2 hdeq <;> omega
    · simp only [hv1, hu1, ↓reduceDIte, ↓reduceIte] at hd1 hd2 hdeq
      by_cases hv2 : (v7.card - v2.card) % 2 = 1 <;>
        simp only [hv2, ↓reduceDIte, ↓reduceIte] at hd1 hdeq <;> omega
    · simp only [hv1, hu1, ↓reduceDIte, ↓reduceIte] at hveq hd1 hd2 hdeq
      by_cases hv2 : (v7.card - v2.card) % 2 = 1 <;> by_cases hu2 : (u7.card - u2.card) % 2 = 1
      · simp only [hv2, hu2, ↓reduceDIte, ↓reduceIte] at hveq hd1 hd2 hdeq
        have hk : v7.card - v2.card = u7.card - u2.card := by omega
        have h2 : v2 = u2 := congr_arg Prod.snd hveq
        have h7 : Multiset.replicate (6 * (v7.card - v2.card)) 0 + v7 =
            Multiset.replicate (6 * (u7.card - u2.card)) 0 + u7 := congr_arg Prod.fst hveq
        have hrepl : Multiset.replicate (6 * (v7.card - v2.card)) 0 =
            Multiset.replicate (6 * (u7.card - u2.card)) 0 := congr_arg (fun t => Multiset.replicate (6 * t) 0) hk
        rw [hrepl] at h7
        exact Subtype.ext (Prod.ext h2 (add_left_cancel h7))
      · simp only [hv2, hu2, ↓reduceDIte, ↓reduceIte] at hd1 hd2 hdeq; omega
      · simp only [hv2, hu2, ↓reduceDIte, ↓reduceIte] at hd1 hd2 hdeq; omega
      · simp only [hv2, hu2, ↓reduceDIte, ↓reduceIte] at hveq hd1 hd2 hdeq
        have hk : v7.card - v2.card = u7.card - u2.card := by omega
        have h2 : v2 = u2 := by
          have := congr_arg (fun s : Multiset ℕ => s.erase 0) (congr_arg Prod.snd hveq)
          simpa [Multiset.erase_cons_head] using this
        have h7 : Multiset.replicate (6 * (v7.card - v2.card) - 8) 0 + v7 =
            Multiset.replicate (6 * (u7.card - u2.card) - 8) 0 + u7 := congr_arg Prod.fst hveq
        have hrepl : Multiset.replicate (6 * (v7.card - v2.card) - 8) 0 =
            Multiset.replicate (6 * (u7.card - u2.card) - 8) 0 := congr_arg (fun t => Multiset.replicate (6 * t - 8) 0) hk
        rw [hrepl] at h7
        exact Subtype.ext (Prod.ext h2 (add_left_cancel h7))
  exact @Fintype.card_le_of_injective _ _ hfin2 hfin1 bgMap hbg_inj
lemma borwein_B_sub_C_inf_nonneg (m : ℕ) :
    0 ≤ (PowerSeries.coeff m)
      ((qPochAPInf 9 2 * qPochAPInf 9 7 - qPochAPInf 9 1 * qPochAPInf 9 8) *
        qPochInf 9 * (qPochInf 1)⁻¹) := by
  have hfac : (qPochAPInf 9 2 * qPochAPInf 9 7 - qPochAPInf 9 1 * qPochAPInf 9 8) *
        qPochInf 9 * (qPochInf 1)⁻¹ =
      (qPochAPInf 9 3 * qPochAPInf 9 6 * qPochAPInf 9 4 * qPochAPInf 9 5)⁻¹ *
      ((qPochAPInf 9 1 * qPochAPInf 9 8)⁻¹ - (qPochAPInf 9 2 * qPochAPInf 9 7)⁻¹) := by
    have hc18 : PowerSeries.constantCoeff (qPochAPInf 9 1 * qPochAPInf 9 8) = 1 := by
      simp [qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 1),
        qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 8)]
    have hc27 : PowerSeries.constantCoeff (qPochAPInf 9 2 * qPochAPInf 9 7) = 1 := by
      simp [qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 2),
        qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 7)]
    have hc3645 : PowerSeries.constantCoeff (qPochAPInf 9 3 * qPochAPInf 9 6 * qPochAPInf 9 4 * qPochAPInf 9 5) = 1 := by
      simp [qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 3),
        qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 6),
        qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 4),
        qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 5)]
    have hc9 := qPochInf_constantCoeff (by norm_num : 0 < 9)
    rw [qPochInf_mul_inv_split_mod9]
    have hsplit : qPochAPInf 9 1 * qPochAPInf 9 8 * qPochAPInf 9 2 * qPochAPInf 9 7 *
        qPochAPInf 9 3 * qPochAPInf 9 6 * qPochAPInf 9 4 * qPochAPInf 9 5 * qPochInf 9 =
        (qPochAPInf 9 1 * qPochAPInf 9 8) * (qPochAPInf 9 2 * qPochAPInf 9 7) *
        (qPochAPInf 9 3 * qPochAPInf 9 6 * qPochAPInf 9 4 * qPochAPInf 9 5) * qPochInf 9 := by ring
    rw [hsplit, ps_inv_mul_eq (by simp [hc18, hc27, hc3645]) hc9,
      ps_inv_mul_eq (by simp [hc18, hc27]) hc3645, ps_inv_mul_eq hc18 hc27]
    have h18 := ps_inv_mul_cancel hc18
    have h27 := ps_inv_mul_cancel hc27
    have h9 := ps_inv_mul_cancel hc9
    set P18 := qPochAPInf 9 1 * qPochAPInf 9 8
    set P27 := qPochAPInf 9 2 * qPochAPInf 9 7
    set P36 := qPochAPInf 9 3 * qPochAPInf 9 6 * qPochAPInf 9 4 * qPochAPInf 9 5
    calc (P27 - P18) * qPochInf 9 * (P18⁻¹ * P27⁻¹ * P36⁻¹ * (qPochInf 9)⁻¹)
        = P36⁻¹ * (qPochInf 9 * (qPochInf 9)⁻¹) *
            ((P27 * P27⁻¹) * P18⁻¹ - (P18 * P18⁻¹) * P27⁻¹) := by ring
      _ = P36⁻¹ * (P18⁻¹ - P27⁻¹) := by rw [h9, h27, h18]; ring
  rw [hfac]
  refine ps_mul_coeff_nonneg ?_ bg92_coeff_nonneg m
  have hc3 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 3)
  have hc6 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 6)
  have hc4 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 4)
  have hc5 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 5)
  rw [ps_inv_mul_eq (by simp [hc3, hc6, hc4]) hc5, ps_inv_mul_eq (by simp [hc3, hc6]) hc4,
    ps_inv_mul_eq hc3 hc6]
  exact ps_mul_coeff_nonneg (ps_mul_coeff_nonneg (ps_mul_coeff_nonneg
    (qPochAPInf_inv_coeff_nonneg (by norm_num) (by norm_num))
    (qPochAPInf_inv_coeff_nonneg (by norm_num) (by norm_num)))
    (qPochAPInf_inv_coeff_nonneg (by norm_num) (by norm_num)))
    (qPochAPInf_inv_coeff_nonneg (by norm_num) (by norm_num))
noncomputable def termD (n j : ℕ) : PowerSeries ℚ :=
  if 3 * j + 1 < n then
    PowerSeries.X ^ (3 * j * j + 3 * j) *
      toPS (qPoch 3 (n - j - 1)) * toPS (qPoch 1 (3 * j + 1)) *
      (toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ *
      (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹
  else 0
noncomputable def termE (n j : ℕ) : PowerSeries ℚ :=
  if 3 * j + 1 < n then
    PowerSeries.X ^ (3 * j * j + 3 * j) * (1 - PowerSeries.X) *
      toPS (qPoch 3 (n - j - 1)) * toPS (qPoch 1 (3 * j)) *
      (toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ *
      (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹
  else if n = 3 * j + 1 then
    PowerSeries.X ^ (3 * j * j + 3 * j) * toPS (qPoch 1 (3 * j)) * (toPS (qPoch 3 j))⁻¹
  else 0
noncomputable def termF (n j : ℕ) : PowerSeries ℚ :=
  if 3 * j + 1 < n then
    PowerSeries.X ^ (3 * j) * termE n j
  else if n = 3 * j + 1 ∧ 2 ≤ 3 * j * j then
    PowerSeries.X ^ (3 * j * j - 2) * toPS (qPoch 1 (3 * j)) * (toPS (qPoch 3 j))⁻¹
  else 0
noncomputable def polyD (n : ℕ) : PowerSeries ℚ := ∑ j ∈ Finset.range (n / 3 + 1), termD n j
noncomputable def polyE (n : ℕ) : PowerSeries ℚ := ∑ j ∈ Finset.range (n / 3 + 1), termE n j
noncomputable def polyF (n : ℕ) : PowerSeries ℚ := ∑ j ∈ Finset.range (n / 3 + 1), termF n j
private lemma qPoch_ps_succ' (s m : ℕ) :
    toPS (qPoch s (m + 1)) = toPS (qPoch s m) * (1 - PowerSeries.X ^ (s * (m + 1))) := by
  simp [toPS, qPoch_succ, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
    Polynomial.coe_X]
theorem borweinB_eq_decomp (n : ℕ) (hn : 1 ≤ n) :
    borweinB n = PowerSeries.X * (1 + PowerSeries.X ^ n) * polyD n + polyE n := by
  rw [(andrews_expansion n hn).2.1, polyD, polyE, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : 3 * j + 1 < n
  · simp only [termB, termD, termE, if_pos h1, if_pos h1.le]
    have hP1 : toPS (qPoch 1 (3 * j + 1)) = toPS (qPoch 1 (3 * j)) * (1 - PowerSeries.X ^ (3 * j + 1)) := by
      rw [qPoch_ps_succ', one_mul]
    rw [hP1]; ring
  · by_cases h2 : n = 3 * j + 1
    · subst h2
      simp only [termB, termD, termE, if_neg h1, if_pos (le_refl _), mul_zero, zero_add]
      have hP3 : toPS (qPoch 3 (3 * j + 1 - j - 1)) = toPS (qPoch 3 (2 * j)) := by rw [show 3 * j + 1 - j - 1 = 2 * j by omega]
      have hQ1 : toPS (qPoch 1 (3 * j + 1 - 3 * j - 1)) = 1 := by simp [qPoch]
      have hQ3 : toPS (qPoch 3 (2 * j + 1)) = toPS (qPoch 3 (2 * j)) * (1 - PowerSeries.X ^ (6 * j + 3)) := by
        rw [qPoch_ps_succ']; congr 3; omega
      have hcQ3 := qPoch_constantCoeff 3 (2 * j) (by norm_num)
      have hc63 : PowerSeries.constantCoeff (1 - PowerSeries.X ^ (6 * j + 3) : PowerSeries ℚ) = 1 := by
        simp [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
      rw [hP3, hQ1, hQ3, ps_inv_mul_eq hcQ3 hc63, inv_one, mul_one,
        show 1 - PowerSeries.X ^ (3 * j + 2) + PowerSeries.X ^ (3 * j + 1 + 1) -
          PowerSeries.X ^ (3 * j + 1 + 3 * j + 2) = (1 - PowerSeries.X ^ (6 * j + 3) : PowerSeries ℚ) by
          rw [show 3 * j + 1 + 1 = 3 * j + 2 by omega, show 3 * j + 1 + 3 * j + 2 = 6 * j + 3 by omega]; ring]
      have hcanc : (toPS (qPoch 3 (2 * j)) * (toPS (qPoch 3 (2 * j)))⁻¹) *
          ((1 - PowerSeries.X ^ (6 * j + 3)) * (1 - PowerSeries.X ^ (6 * j + 3))⁻¹) = 1 := by
        rw [ps_inv_mul_cancel hcQ3, ps_inv_mul_cancel hc63]; ring
      rw [if_pos trivial]
      linear_combination PowerSeries.X ^ (3 * j * j + 3 * j) * toPS (qPoch 1 (3 * j)) * (toPS (qPoch 3 j))⁻¹ * hcanc
    · simp only [termB, termD, termE, if_neg h1, if_neg h2, if_neg (by omega : ¬ 3 * j + 1 ≤ n), mul_zero, add_zero]
theorem eqHeadCoeffs (n : ℕ) (hn : 5 ≤ n) (m : ℕ) (hm : m < n) :
    0 ≤ (PowerSeries.coeff m) (polyD n) ∧
    0 ≤ (PowerSeries.coeff m) (polyE n) ∧
    0 ≤ (PowerSeries.coeff m) (polyF n) := by
  have hn1 : 1 ≤ n := by omega
  have hB_inf : ∀ k < n, (PowerSeries.coeff k) (borweinB n) =
      -((PowerSeries.coeff (3 * k + 1)) (qPochAPInf 3 1 * qPochAPInf 3 2)) := by
    intro k hk
    rw [borweinB, PowerSeries.coeff_mk]
    congr 1
    have h1 : (borweinPoly n).coeff (3 * k + 1) = (qPochAP 3 1 n * qPochAP 3 2 n).coeff (3 * k + 1) := by
      congr 1; simp only [borweinPoly, qPochAP, Finset.prod_mul_distrib]
    rw [h1, ← toPS_coeff, show toPS (qPochAP 3 1 n * qPochAP 3 2 n) = toPS (qPochAP 3 1 n) * toPS (qPochAP 3 2 n) by
      simp [toPS, Polynomial.map_mul, Polynomial.coe_mul], PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hs := HasAntidiagonal.mem_antidiagonal.mp hx
    rw [toPS_coeff, toPS_coeff,
      qPochAPInf_coeff_eq (by norm_num : 0 < 3) (m := n) (by omega),
      qPochAPInf_coeff_eq (by norm_num : 0 < 3) (m := n) (by omega)]
  have hC_inf : ∀ k < n, (PowerSeries.coeff k) (borweinC n) =
      -((PowerSeries.coeff (3 * k + 2)) (qPochAPInf 3 1 * qPochAPInf 3 2)) := by
    intro k hk
    rw [borweinC, PowerSeries.coeff_mk]
    congr 1
    have h1 : (borweinPoly n).coeff (3 * k + 2) = (qPochAP 3 1 n * qPochAP 3 2 n).coeff (3 * k + 2) := by
      congr 1; simp only [borweinPoly, qPochAP, Finset.prod_mul_distrib]
    rw [h1, ← toPS_coeff, show toPS (qPochAP 3 1 n * qPochAP 3 2 n) = toPS (qPochAP 3 1 n) * toPS (qPochAP 3 2 n) by
      simp [toPS, Polynomial.map_mul, Polynomial.coe_mul], PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hs := HasAntidiagonal.mem_antidiagonal.mp hx
    rw [toPS_coeff, toPS_coeff,
      qPochAPInf_coeff_eq (by norm_num : 0 < 3) (m := n) (by omega),
      qPochAPInf_coeff_eq (by norm_num : 0 < 3) (m := n) (by omega)]
  have hqPochAP_inv_nn : ∀ a, 0 < a → ∀ k, 0 ≤ (PowerSeries.coeff k) (qPochAPInf 9 a)⁻¹ :=
    fun _ ha k => qPochAPInf_inv_coeff_nonneg (by norm_num) ha k
  have hB_inv_form : qPochAPInf 9 2 * qPochAPInf 9 7 * qPochInf 9 * (qPochInf 1)⁻¹ =
      (qPochAPInf 9 1 * qPochAPInf 9 8 * qPochAPInf 9 3 * qPochAPInf 9 6 *
        qPochAPInf 9 4 * qPochAPInf 9 5)⁻¹ := by
    have hc1 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 1)
    have hc8 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 8)
    have hc2 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 2)
    have hc7 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 7)
    have hc3 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 3)
    have hc6 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 6)
    have hc4 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 4)
    have hc5 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 5)
    have hc9 := qPochInf_constantCoeff (by norm_num : 0 < 9)
    rw [qPochInf_mul_inv_split_mod9]
    have hre : qPochAPInf 9 1 * qPochAPInf 9 8 * qPochAPInf 9 2 * qPochAPInf 9 7 *
        qPochAPInf 9 3 * qPochAPInf 9 6 * qPochAPInf 9 4 * qPochAPInf 9 5 * qPochInf 9 =
        (qPochAPInf 9 2 * qPochAPInf 9 7 * qPochInf 9) *
        (qPochAPInf 9 1 * qPochAPInf 9 8 * qPochAPInf 9 3 * qPochAPInf 9 6 *
          qPochAPInf 9 4 * qPochAPInf 9 5) := by ring
    rw [hre, ps_inv_mul_eq (by simp [hc2, hc7, hc9]) (by simp [hc1, hc8, hc3, hc6, hc4, hc5]),
      ← mul_assoc, ps_inv_mul_cancel (by simp [hc2, hc7, hc9]), one_mul]
  have hC_inv_form : qPochAPInf 9 1 * qPochAPInf 9 8 * qPochInf 9 * (qPochInf 1)⁻¹ =
      (qPochAPInf 9 2 * qPochAPInf 9 7 * qPochAPInf 9 3 * qPochAPInf 9 6 *
        qPochAPInf 9 4 * qPochAPInf 9 5)⁻¹ := by
    have hc1 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 1)
    have hc8 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 8)
    have hc2 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 2)
    have hc7 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 7)
    have hc3 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 3)
    have hc6 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 6)
    have hc4 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 4)
    have hc5 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 5)
    have hc9 := qPochInf_constantCoeff (by norm_num : 0 < 9)
    rw [qPochInf_mul_inv_split_mod9]
    have hre : qPochAPInf 9 1 * qPochAPInf 9 8 * qPochAPInf 9 2 * qPochAPInf 9 7 *
        qPochAPInf 9 3 * qPochAPInf 9 6 * qPochAPInf 9 4 * qPochAPInf 9 5 * qPochInf 9 =
        (qPochAPInf 9 1 * qPochAPInf 9 8 * qPochInf 9) *
        (qPochAPInf 9 2 * qPochAPInf 9 7 * qPochAPInf 9 3 * qPochAPInf 9 6 *
          qPochAPInf 9 4 * qPochAPInf 9 5) := by ring
    rw [hre, ps_inv_mul_eq (by simp [hc1, hc8, hc9]) (by simp [hc2, hc7, hc3, hc6, hc4, hc5]),
      ← mul_assoc, ps_inv_mul_cancel (by simp [hc1, hc8, hc9]), one_mul]
  have h1sub_B_nn : ∀ k, 0 ≤ (PowerSeries.coeff k)
      ((1 - PowerSeries.X) * (qPochAPInf 9 2 * qPochAPInf 9 7 * qPochInf 9 * (qPochInf 1)⁻¹)) := by
    intro k
    have hpeel : qPochAPInf 9 1 = (1 - PowerSeries.X) * qPochAPInf 9 10 := by
      ext t
      have h1 : (PowerSeries.coeff t) (qPochAPInf 9 1) = ((qPochAP 9 1 (t + 2)).coeff t : ℚ) :=
        qPochAPInf_coeff_eq (by norm_num : 0 < 9) (by omega)
      have h2 : (PowerSeries.coeff t) (qPochAPInf 9 10) = ((qPochAP 9 10 (t + 1)).coeff t : ℚ) :=
        qPochAPInf_coeff_eq (by norm_num : 0 < 9) (by omega)
      have hprod : qPochAP 9 1 (t + 2) = (1 - Polynomial.X) * qPochAP 9 10 (t + 1) := by
        rw [qPochAP, Finset.prod_range_succ', qPochAP]
        simp only [Nat.mul_zero, zero_add, pow_one]
        rw [mul_comm]; congr 1
      rw [h1, hprod, ← toPS_coeff, show toPS ((1 - Polynomial.X) * qPochAP 9 10 (t + 1)) =
        (1 - PowerSeries.X) * toPS (qPochAP 9 10 (t + 1)) by
        simp [toPS, Polynomial.map_mul, Polynomial.coe_mul, Polynomial.map_sub, Polynomial.coe_sub],
        sub_mul, one_mul, map_sub, sub_mul, one_mul, map_sub, toPS_coeff, h2]
      cases t with
      | zero => simp
      | succ t' =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, toPS_coeff,
          qPochAPInf_coeff_eq (by norm_num : 0 < 9) (m := t' + 2) (by omega)]
    have hc1x : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℚ) = 1 := by
      simp [map_sub, map_one, PowerSeries.constantCoeff_X]
    have hc10 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 10)
    have hc8 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 8)
    have hc3 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 3)
    have hc6 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 6)
    have hc4 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 4)
    have hc5 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 5)
    rw [hB_inv_form, hpeel]
    have hre : (1 - PowerSeries.X) * qPochAPInf 9 10 * qPochAPInf 9 8 * qPochAPInf 9 3 *
        qPochAPInf 9 6 * qPochAPInf 9 4 * qPochAPInf 9 5 =
        (1 - PowerSeries.X) * (qPochAPInf 9 10 * qPochAPInf 9 8 * qPochAPInf 9 3 *
          qPochAPInf 9 6 * qPochAPInf 9 4 * qPochAPInf 9 5) := by ring
    rw [hre, ps_inv_mul_eq hc1x (by simp [hc10, hc8, hc3, hc6, hc4, hc5]),
      ← mul_assoc, ps_inv_mul_cancel hc1x, one_mul,
      ps_inv_mul_eq (by simp [hc10, hc8, hc3, hc6, hc4]) hc5,
      ps_inv_mul_eq (by simp [hc10, hc8, hc3, hc6]) hc4,
      ps_inv_mul_eq (by simp [hc10, hc8, hc3]) hc6,
      ps_inv_mul_eq (by simp [hc10, hc8]) hc3,
      ps_inv_mul_eq hc10 hc8]
    exact ps_mul_coeff_nonneg (ps_mul_coeff_nonneg (ps_mul_coeff_nonneg (ps_mul_coeff_nonneg
      (ps_mul_coeff_nonneg (hqPochAP_inv_nn 10 (by norm_num)) (hqPochAP_inv_nn 8 (by norm_num)))
      (hqPochAP_inv_nn 3 (by norm_num))) (hqPochAP_inv_nn 6 (by norm_num)))
      (hqPochAP_inv_nn 4 (by norm_num))) (hqPochAP_inv_nn 5 (by norm_num)) k
  have ⟨hBinf_eq, hCinf_eq⟩ := bailey_mod9
  have hBC_nn : ∀ k, 0 ≤ (PowerSeries.coeff k)
      (qPochAPInf 9 2 * qPochAPInf 9 7 * qPochInf 9 * (qPochInf 1)⁻¹ -
       qPochAPInf 9 1 * qPochAPInf 9 8 * qPochInf 9 * (qPochInf 1)⁻¹) := fun k => by
    rw [show qPochAPInf 9 2 * qPochAPInf 9 7 * qPochInf 9 * (qPochInf 1)⁻¹ -
        qPochAPInf 9 1 * qPochAPInf 9 8 * qPochInf 9 * (qPochInf 1)⁻¹ =
      (qPochAPInf 9 2 * qPochAPInf 9 7 - qPochAPInf 9 1 * qPochAPInf 9 8) *
        qPochInf 9 * (qPochInf 1)⁻¹ by ring]
    exact borwein_B_sub_C_inf_nonneg k
  have hD_eq : (PowerSeries.coeff m) (polyD n) = (PowerSeries.coeff m) (borweinC n) := by
    rw [(andrews_expansion n hn1).2.2, polyD, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : 3 * j + 1 < n
    · simp only [termD, termC, if_pos h1, if_pos h1.le]
      set base := PowerSeries.X ^ (3 * j * j + 3 * j) * toPS (qPoch 3 (n - j - 1)) *
        toPS (qPoch 1 (3 * j)) * (toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ *
        (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹
      have hdiff : termD n j - termC n j = -(PowerSeries.X ^ n * (1 - PowerSeries.X ^ (3 * j + 2)) * base) := by
        simp only [termD, termC, if_pos h1, if_pos h1.le]
        have hP1 : toPS (qPoch 1 (3 * j + 1)) = toPS (qPoch 1 (3 * j)) * (1 - PowerSeries.X ^ (3 * j + 1)) := by
          rw [qPoch_ps_succ', one_mul]
        rw [hP1]; ring
      have hc0 : (PowerSeries.coeff m) (termD n j - termC n j) = 0 := by
        rw [hdiff, map_neg, neg_eq_zero, mul_assoc, PowerSeries.coeff_X_pow_mul']
        rw [if_neg (by omega)]
      simp only [termD, termC, if_pos h1, if_pos h1.le] at hc0
      rw [map_sub, sub_eq_zero] at hc0; exact hc0
    · by_cases h2 : n = 3 * j + 1
      · subst h2
        simp only [termD, termC, if_neg h1, if_pos (le_refl _), map_zero]
        have hj_pos : 1 ≤ j := by omega
        have hgt : 3 * j + 1 < 3 * j * j + 3 * j := by nlinarith only [hj_pos]
        rw [show PowerSeries.X ^ (3 * j * j + 3 * j) *
            (1 - PowerSeries.X ^ (3 * j + 1) + PowerSeries.X ^ (3 * j + 1) -
              PowerSeries.X ^ (3 * j + 1 + 3 * j + 2)) *
            toPS (qPoch 3 (3 * j + 1 - j - 1)) * toPS (qPoch 1 (3 * j)) *
            (toPS (qPoch 1 (3 * j + 1 - 3 * j - 1)))⁻¹ *
            (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹ =
          PowerSeries.X ^ (3 * j * j + 3 * j) *
            ((1 - PowerSeries.X ^ (3 * j + 1 + 3 * j + 2)) *
              toPS (qPoch 3 (3 * j + 1 - j - 1)) * toPS (qPoch 1 (3 * j)) *
              (toPS (qPoch 1 (3 * j + 1 - 3 * j - 1)))⁻¹ *
              (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹) by ring,
          PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
      · simp only [termD, termC, if_neg h1, if_neg (by omega : ¬ 3 * j + 1 ≤ n)]
  have hE_eq : (PowerSeries.coeff m) (polyE n) =
      (PowerSeries.coeff m) (borweinB n - PowerSeries.X * borweinC n) := by
    rw [(andrews_expansion n hn1).2.1, (andrews_expansion n hn1).2.2, polyE, Finset.mul_sum,
      ← Finset.sum_sub_distrib, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : 3 * j + 1 < n
    · have hdiff : termE n j - (termB n j - PowerSeries.X * termC n j) =
          PowerSeries.X ^ n * (PowerSeries.X ^ (3 * j + 2) * (1 - PowerSeries.X) *
            (PowerSeries.X ^ (3 * j * j + 3 * j) * toPS (qPoch 3 (n - j - 1)) *
              toPS (qPoch 1 (3 * j)) * (toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ *
              (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹)) := by
        simp only [termE, termB, termC, if_pos h1, if_pos h1.le]; ring
      have hc0 := congr_arg (PowerSeries.coeff m) hdiff
      rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega), map_sub, sub_eq_zero] at hc0
      exact hc0
    · by_cases h2 : n = 3 * j + 1
      · subst h2
        have hj_pos : 1 ≤ j := by omega
        have hgt : 3 * j + 1 < 3 * j * j + 3 * j := by nlinarith
        simp only [termE, termB, termC, if_neg h1, if_pos rfl, if_pos (le_refl _), map_sub]
        have hz : ∀ p : PowerSeries ℚ, (PowerSeries.coeff m) (PowerSeries.X ^ (3 * j * j + 3 * j) * p) = 0 :=
          fun p => by rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
        rw [if_pos trivial, mul_assoc (PowerSeries.X ^ (3 * j * j + 3 * j)), hz]
        have hB0 : (PowerSeries.coeff m)
            (PowerSeries.X ^ (3 * j * j + 3 * j) *
              (1 - PowerSeries.X ^ (3 * j + 2) + PowerSeries.X ^ (3 * j + 1 + 1) -
                PowerSeries.X ^ (3 * j + 1 + 3 * j + 2)) *
              toPS (qPoch 3 (3 * j + 1 - j - 1)) * toPS (qPoch 1 (3 * j)) *
              (toPS (qPoch 1 (3 * j + 1 - 3 * j - 1)))⁻¹ *
              (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹) = 0 := by
          simp only [mul_assoc]; rw [PowerSeries.coeff_X_pow_mul', if_neg (by nlinarith only [hj_pos, hm])]
        have hC0 : (PowerSeries.coeff m)
            (PowerSeries.X *
              (PowerSeries.X ^ (3 * j * j + 3 * j) *
                (1 - PowerSeries.X ^ (3 * j + 1) + PowerSeries.X ^ (3 * j + 1) -
                  PowerSeries.X ^ (3 * j + 1 + 3 * j + 2)) *
                toPS (qPoch 3 (3 * j + 1 - j - 1)) * toPS (qPoch 1 (3 * j)) *
                (toPS (qPoch 1 (3 * j + 1 - 3 * j - 1)))⁻¹ *
                (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹)) = 0 := by
          rw [mul_left_comm]; simp only [mul_assoc]; rw [PowerSeries.coeff_X_pow_mul', if_neg (by nlinarith only [hj_pos, hm])]
        rw [hB0, hC0, sub_zero]
      · simp only [termE, termB, termC, if_neg h1, if_neg h2, if_neg (by omega : ¬ 3 * j + 1 ≤ n), mul_zero, sub_zero]
  have hF_nn : 0 ≤ (PowerSeries.coeff (m + 1)) (PowerSeries.X * polyF n) := by
    by_cases hm1 : m + 1 < n
    · suffices hF_eq : (PowerSeries.coeff (m + 1)) (PowerSeries.X * polyF n) =
          (PowerSeries.coeff (m + 1)) (borweinB n - borweinC n) by
        rw [hF_eq, map_sub, hB_inf (m + 1) hm1, hC_inf (m + 1) hm1]
        have hB' := congr_arg (PowerSeries.coeff (m + 1)) hBinf_eq
        have hC' := congr_arg (PowerSeries.coeff (m + 1)) hCinf_eq
        rw [PowerSeries.coeff_mk] at hB' hC'
        rw [hB', hC', ← map_sub]
        exact hBC_nn (m + 1)
      rw [(andrews_expansion n hn1).2.1, (andrews_expansion n hn1).2.2, polyF, Finset.mul_sum,
        ← Finset.sum_sub_distrib, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : 3 * j + 1 < n
      · have hdiff : PowerSeries.X * termF n j - (termB n j - termC n j) =
            PowerSeries.X ^ n * ((1 - PowerSeries.X) *
              (PowerSeries.X ^ (3 * j * j + 3 * j) * toPS (qPoch 3 (n - j - 1)) *
                toPS (qPoch 1 (3 * j)) * (toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ *
                (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹)) := by
          simp only [termF, termE, termB, termC, if_pos h1, if_pos h1.le]; ring
        have hc0 := congr_arg (PowerSeries.coeff (m + 1)) hdiff
        rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega), map_sub, sub_eq_zero] at hc0
        exact hc0
      · by_cases h2 : n = 3 * j + 1
        · subst h2
          have hj2 : 2 ≤ j := by omega
          have hgt : 3 * j + 1 ≤ 3 * j * j - 2 + 1 := by
            have h1 : 3 * j + 2 ≤ 3 * j * j := by nlinarith only [hj2]
            omega
          simp only [termF, termB, termC, if_neg h1, if_pos (⟨rfl, by nlinarith only [hj2]⟩ : 3 * j + 1 = 3 * j + 1 ∧ 2 ≤ 3 * j * j), if_pos (le_refl _), map_sub, true_and, if_pos (by nlinarith only [hj2] : 2 ≤ 3 * j * j)]
          have hz : ∀ e, 3 * j + 1 < e → ∀ p : PowerSeries ℚ, (PowerSeries.coeff (m + 1)) (PowerSeries.X ^ e * p) = 0 :=
            fun e he p => by rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
          have hz_le : ∀ e, 3 * j + 1 ≤ e → ∀ p : PowerSeries ℚ, (PowerSeries.coeff (m + 1)) (PowerSeries.X ^ e * p) = 0 :=
            fun e he p => by rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
          rw [show PowerSeries.X * (PowerSeries.X ^ (3 * j * j - 2) * toPS (qPoch 1 (3 * j)) * (toPS (qPoch 3 j))⁻¹) =
              PowerSeries.X ^ (3 * j * j - 2 + 1) * (toPS (qPoch 1 (3 * j)) * (toPS (qPoch 3 j))⁻¹) by rw [pow_succ]; ring,
            hz_le _ hgt,
            show PowerSeries.X ^ (3 * j * j + 3 * j) *
              (1 - PowerSeries.X ^ (3 * j + 2) + PowerSeries.X ^ (3 * j + 1 + 1) -
                PowerSeries.X ^ (3 * j + 1 + 3 * j + 2)) *
              toPS (qPoch 3 (3 * j + 1 - j - 1)) * toPS (qPoch 1 (3 * j)) *
              (toPS (qPoch 1 (3 * j + 1 - 3 * j - 1)))⁻¹ *
              (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹ =
            PowerSeries.X ^ (3 * j * j + 3 * j) *
              ((1 - PowerSeries.X ^ (3 * j + 2) + PowerSeries.X ^ (3 * j + 1 + 1) -
                PowerSeries.X ^ (3 * j + 1 + 3 * j + 2)) *
                toPS (qPoch 3 (3 * j + 1 - j - 1)) * toPS (qPoch 1 (3 * j)) *
                (toPS (qPoch 1 (3 * j + 1 - 3 * j - 1)))⁻¹ *
                (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹) by ring,
            hz _ (by nlinarith only [hj2]),
            show PowerSeries.X ^ (3 * j * j + 3 * j) *
              (1 - PowerSeries.X ^ (3 * j + 1) + PowerSeries.X ^ (3 * j + 1) -
                PowerSeries.X ^ (3 * j + 1 + 3 * j + 2)) *
              toPS (qPoch 3 (3 * j + 1 - j - 1)) * toPS (qPoch 1 (3 * j)) *
              (toPS (qPoch 1 (3 * j + 1 - 3 * j - 1)))⁻¹ *
              (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹ =
            PowerSeries.X ^ (3 * j * j + 3 * j) *
              ((1 - PowerSeries.X ^ (3 * j + 1) + PowerSeries.X ^ (3 * j + 1) -
                PowerSeries.X ^ (3 * j + 1 + 3 * j + 2)) *
                toPS (qPoch 3 (3 * j + 1 - j - 1)) * toPS (qPoch 1 (3 * j)) *
                (toPS (qPoch 1 (3 * j + 1 - 3 * j - 1)))⁻¹ *
                (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹) by ring,
            hz _ (by nlinarith only [hj2]), sub_zero]
        · simp only [termF, termB, termC, if_neg h1, if_neg (fun h : _ ∧ _ => h2 h.1),
            if_neg (by omega : ¬ 3 * j + 1 ≤ n), mul_zero, sub_zero]
    ·
      have hmn : m + 1 = n := by omega
      have hBC_step : (PowerSeries.coeff (m + 1)) (borweinB n - borweinC n) + 1 =
          -((PowerSeries.coeff (3 * (m + 1) + 1)) (qPochAPInf 3 1 * qPochAPInf 3 2)) -
          -((PowerSeries.coeff (3 * (m + 1) + 2)) (qPochAPInf 3 1 * qPochAPInf 3 2)) := by
        rw [hmn, map_sub, borweinB, borweinC, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        have hpoly_next : ∀ k, borweinPoly (k + 1) = borweinPoly k *
            (1 - Polynomial.X ^ (3 * k + 1) - Polynomial.X ^ (3 * k + 2) + Polynomial.X ^ (6 * k + 3)) := fun k => by
          rw [borweinPoly, Finset.prod_range_succ, ← borweinPoly]
          rw [show (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * k + 1)) * (1 - Polynomial.X ^ (3 * k + 2)) =
            1 - Polynomial.X ^ (3 * k + 1) - Polynomial.X ^ (3 * k + 2) +
              Polynomial.X ^ (3 * k + 1 + (3 * k + 2)) by rw [pow_add]; ring,
            show 3 * k + 1 + (3 * k + 2) = 6 * k + 3 by omega]
        have h0 : (borweinPoly n).coeff 0 = 1 := by
          have h0_all : ∀ k, (borweinPoly k).coeff 0 = 1 := by
            intro k; induction k with
            | zero => simp [borweinPoly]
            | succ k ih =>
              rw [borweinPoly, Finset.prod_range_succ, ← borweinPoly,
                mul_comm (1 - Polynomial.X ^ (3 * k + 1)), Polynomial.mul_coeff_zero,
                Polynomial.mul_coeff_zero, ih]
              simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
          exact h0_all n
        have hc_eq : ∀ r ≤ 3 * n + 2,
            (borweinPoly (n + 1)).coeff r = (PowerSeries.coeff r) (qPochAPInf 3 1 * qPochAPInf 3 2) := by
          intro r hr
          have h1 : borweinPoly (n + 1) = qPochAP 3 1 (n + 1) * qPochAP 3 2 (n + 1) := by
            simp only [borweinPoly, qPochAP, Finset.prod_mul_distrib]
          rw [h1, ← toPS_coeff, show toPS (qPochAP 3 1 (n + 1) * qPochAP 3 2 (n + 1)) =
            toPS (qPochAP 3 1 (n + 1)) * toPS (qPochAP 3 2 (n + 1)) by
            simp [toPS, Polynomial.map_mul, Polynomial.coe_mul], PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hs := HasAntidiagonal.mem_antidiagonal.mp hx
          rw [toPS_coeff, toPS_coeff,
            qPochAPInf_coeff_eq (by norm_num : 0 < 3) (m := n + 1) (by omega),
            qPochAPInf_coeff_eq (by norm_num : 0 < 3) (m := n + 1) (by omega)]
        have hB1 : ((borweinPoly (n + 1)).coeff (3 * n + 1) : ℚ) = ((borweinPoly n).coeff (3 * n + 1) : ℚ) - 1 := by
          rw [hpoly_next n]
          have : (borweinPoly n * (1 - Polynomial.X ^ (3 * n + 1) - Polynomial.X ^ (3 * n + 2) +
              Polynomial.X ^ (6 * n + 3))).coeff (3 * n + 1) =
            (borweinPoly n).coeff (3 * n + 1) - (borweinPoly n).coeff 0 := by
            simp only [mul_add, mul_sub, mul_one, Polynomial.coeff_add, Polynomial.coeff_sub,
              Polynomial.coeff_mul_X_pow', if_pos (le_refl _), Nat.sub_self,
              if_neg (by omega : ¬ 3 * n + 2 ≤ 3 * n + 1),
              if_neg (by omega : ¬ 6 * n + 3 ≤ 3 * n + 1), sub_zero, add_zero]
          rw [this, h0]; push_cast; ring
        have hC1' : ((borweinPoly (n + 1)).coeff (3 * n + 2) : ℚ) = ((borweinPoly n).coeff (3 * n + 2) : ℚ) := by
          have h1 : (borweinPoly n).coeff 1 = -1 := by
            have hstep : ∀ k, 1 ≤ k → (borweinPoly k).coeff 1 = -1 := by
              intro k hk; induction k with
              | zero => omega
              | succ k ih =>
                by_cases hk0 : k = 0
                · subst hk0
                  simp only [borweinPoly, Finset.prod_range_one, Nat.mul_zero, zero_add, pow_one]
                  rw [show (1 - (Polynomial.X : Polynomial ℤ)) * (1 - Polynomial.X ^ 2) =
                    1 - Polynomial.X - Polynomial.X ^ 2 + Polynomial.X ^ 3 by ring]
                  simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
                · rw [borweinPoly, Finset.prod_range_succ, ← borweinPoly,
                    show (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * k + 1)) * (1 - Polynomial.X ^ (3 * k + 2)) =
                      1 - Polynomial.X ^ (3 * k + 1) - Polynomial.X ^ (3 * k + 2) +
                        Polynomial.X ^ (3 * k + 1 + (3 * k + 2)) by rw [pow_add]; ring]
                  simp only [mul_add, mul_sub, mul_one, Polynomial.coeff_add, Polynomial.coeff_sub,
                    Polynomial.coeff_mul_X_pow', if_neg (by omega : ¬ 3 * k + 1 ≤ 1),
                    if_neg (by omega : ¬ 3 * k + 2 ≤ 1), if_neg (by omega : ¬ 3 * k + 1 + (3 * k + 2) ≤ 1),
                    sub_zero, add_zero]
                  exact ih (by omega)
            exact hstep n hn1
          rw [hpoly_next n]
          simp only [mul_add, mul_sub, mul_one, Polynomial.coeff_add, Polynomial.coeff_sub,
            Polynomial.coeff_mul_X_pow', if_pos (by omega : 3 * n + 1 ≤ 3 * n + 2),
            if_pos (le_refl _), show 3 * n + 2 - (3 * n + 1) = 1 by omega, Nat.sub_self,
            if_neg (by omega : ¬ 6 * n + 3 ≤ 3 * n + 2), add_zero, h1, h0]
          push_cast; ring
        rw [← hc_eq (3 * n + 1) (by omega), ← hc_eq (3 * n + 2) (by omega), hB1, hC1']; ring
      have hXF_diff : (PowerSeries.coeff (m + 1)) (PowerSeries.X * polyF n) =
          (PowerSeries.coeff (m + 1)) (borweinB n - borweinC n) + 1 := by
        rw [hmn, (andrews_expansion n hn1).2.1, (andrews_expansion n hn1).2.2, polyF, Finset.mul_sum,
          map_sum, map_sub, map_sum, map_sum, ← Finset.sum_sub_distrib, ← sub_eq_iff_eq_add',
          ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single 0]
        · simp only [termF, termE, termB, termC, Nat.mul_zero, zero_add, zero_mul, pow_zero, one_mul,
            if_pos (by omega : 1 < n), if_pos (by omega : 1 ≤ n), qPoch_zero,
            show toPS 1 = 1 from by simp [toPS], inv_one, mul_one, Nat.sub_zero]
          have hdiff0 : PowerSeries.X * (1 - PowerSeries.X) * toPS (qPoch 3 (n - 1)) *
                (toPS (qPoch 1 (n - 1)))⁻¹ * (toPS (qPoch 3 1))⁻¹ -
              ((1 - PowerSeries.X ^ 2 + PowerSeries.X ^ (n + 1) - PowerSeries.X ^ (n + 2)) *
                toPS (qPoch 3 (n - 1)) * (toPS (qPoch 1 (n - 1)))⁻¹ * (toPS (qPoch 3 1))⁻¹ -
               (1 - PowerSeries.X + PowerSeries.X ^ n - PowerSeries.X ^ (n + 2)) *
                toPS (qPoch 3 (n - 1)) * (toPS (qPoch 1 (n - 1)))⁻¹ * (toPS (qPoch 3 1))⁻¹) =
              PowerSeries.X ^ n * ((1 - PowerSeries.X) * toPS (qPoch 3 (n - 1)) *
                (toPS (qPoch 1 (n - 1)))⁻¹ * (toPS (qPoch 3 1))⁻¹) := by
            rw [pow_succ]; ring
          simp only [show n - 0 - 1 = n - 1 by omega, show n - 0 = n by omega,
            show 0 + 1 = 1 by norm_num, show 0 + 2 = 2 by norm_num, show 2 * 0 + 1 = 1 by norm_num,
            show n + 0 + 2 = n + 2 by omega, pow_one, pow_zero, one_mul, mul_one]
          have h1' : (PowerSeries.coeff n) (PowerSeries.X ^ n * ((1 - PowerSeries.X) * toPS (qPoch 3 (n - 1)) *
                (toPS (qPoch 1 (n - 1)))⁻¹ * (toPS (qPoch 3 1))⁻¹)) = 1 := by
            rw [PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
              PowerSeries.coeff_zero_eq_constantCoeff,
              map_mul, map_mul, map_mul, map_sub, map_one, PowerSeries.constantCoeff_X,
              PowerSeries.constantCoeff_inv, PowerSeries.constantCoeff_inv,
              qPoch_constantCoeff 3 (n - 1) (by norm_num), qPoch_constantCoeff 1 (n - 1) one_pos,
              qPoch_constantCoeff 3 1 (by norm_num)]
            norm_num
          rw [← mul_assoc PowerSeries.X, ← mul_assoc PowerSeries.X, ← mul_assoc PowerSeries.X,
            ← map_sub, ← map_sub, hdiff0, h1']
        · intro j _ hj0
          have hj_pos : 1 ≤ j := by omega
          by_cases h1 : 3 * j + 1 < n
          · have hdiff : PowerSeries.X * termF n j - (termB n j - termC n j) =
                PowerSeries.X ^ (n + (3 * j * j + 3 * j)) * ((1 - PowerSeries.X) *
                  toPS (qPoch 3 (n - j - 1)) * toPS (qPoch 1 (3 * j)) *
                  (toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ * (toPS (qPoch 3 (2 * j + 1)))⁻¹ *
                  (toPS (qPoch 3 j))⁻¹) := by
              simp only [termF, termE, termB, termC, if_pos h1, if_pos h1.le, pow_add]; ring
            have hc0 := congr_arg (PowerSeries.coeff n) hdiff
            rw [PowerSeries.coeff_X_pow_mul', if_neg (by nlinarith)] at hc0
            exact hc0
          · by_cases h2 : n = 3 * j + 1
            · subst h2
              have hj2 : 2 ≤ j := by omega
              simp only [termF, termB, termC, if_neg h1, if_pos (⟨rfl, by nlinarith only [hj2]⟩ : 3 * j + 1 = 3 * j + 1 ∧ 2 ≤ 3 * j * j), if_pos (le_refl _), map_sub, true_and, if_pos (by nlinarith only [hj2] : 2 ≤ 3 * j * j)]
              have hz : ∀ e, 3 * j + 1 < e → ∀ p : PowerSeries ℚ, (PowerSeries.coeff (3 * j + 1)) (PowerSeries.X ^ e * p) = 0 :=
                fun e he p => by rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
              rw [show PowerSeries.X * (PowerSeries.X ^ (3 * j * j - 2) * toPS (qPoch 1 (3 * j)) * (toPS (qPoch 3 j))⁻¹) =
                  PowerSeries.X ^ (3 * j * j - 2 + 1) * (toPS (qPoch 1 (3 * j)) * (toPS (qPoch 3 j))⁻¹) by rw [pow_succ]; ring,
                hz _ (by
                  have h1' : 3 * j + 3 ≤ 3 * j * j := by nlinarith only [hj2]
                  omega),
                show PowerSeries.X ^ (3 * j * j + 3 * j) *
                  (1 - PowerSeries.X ^ (3 * j + 2) + PowerSeries.X ^ (3 * j + 1 + 1) -
                    PowerSeries.X ^ (3 * j + 1 + 3 * j + 2)) *
                  toPS (qPoch 3 (3 * j + 1 - j - 1)) * toPS (qPoch 1 (3 * j)) *
                  (toPS (qPoch 1 (3 * j + 1 - 3 * j - 1)))⁻¹ *
                  (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹ =
                PowerSeries.X ^ (3 * j * j + 3 * j) *
                  ((1 - PowerSeries.X ^ (3 * j + 2) + PowerSeries.X ^ (3 * j + 1 + 1) -
                    PowerSeries.X ^ (3 * j + 1 + 3 * j + 2)) *
                    toPS (qPoch 3 (3 * j + 1 - j - 1)) * toPS (qPoch 1 (3 * j)) *
                    (toPS (qPoch 1 (3 * j + 1 - 3 * j - 1)))⁻¹ *
                    (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹) by ring,
                hz _ (by
                  have h1' : 3 * j + 3 ≤ 3 * j * j := by nlinarith only [hj2]
                  omega),
                show PowerSeries.X ^ (3 * j * j + 3 * j) *
                  (1 - PowerSeries.X ^ (3 * j + 1) + PowerSeries.X ^ (3 * j + 1) -
                    PowerSeries.X ^ (3 * j + 1 + 3 * j + 2)) *
                  toPS (qPoch 3 (3 * j + 1 - j - 1)) * toPS (qPoch 1 (3 * j)) *
                  (toPS (qPoch 1 (3 * j + 1 - 3 * j - 1)))⁻¹ *
                  (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹ =
                PowerSeries.X ^ (3 * j * j + 3 * j) *
                  ((1 - PowerSeries.X ^ (3 * j + 1) + PowerSeries.X ^ (3 * j + 1) -
                    PowerSeries.X ^ (3 * j + 1 + 3 * j + 2)) *
                    toPS (qPoch 3 (3 * j + 1 - j - 1)) * toPS (qPoch 1 (3 * j)) *
                    (toPS (qPoch 1 (3 * j + 1 - 3 * j - 1)))⁻¹ *
                    (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹) by ring,
                hz _ (by
                  have h1' : 3 * j + 3 ≤ 3 * j * j := by nlinarith only [hj2]
                  omega), sub_zero, sub_self]
            · simp only [termF, termB, termC, if_neg h1, if_neg (fun h : _ ∧ _ => h2 h.1),
                if_neg (by omega : ¬ 3 * j + 1 ≤ n), mul_zero, sub_zero, map_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [hXF_diff, hBC_step]
      have hB' := congr_arg (PowerSeries.coeff (m + 1)) hBinf_eq
      have hC' := congr_arg (PowerSeries.coeff (m + 1)) hCinf_eq
      rw [PowerSeries.coeff_mk] at hB' hC'
      rw [hB', hC', ← map_sub]
      exact hBC_nn (m + 1)
  refine ⟨?_, ?_, ?_⟩
  · rw [hD_eq, hC_inf m hm]
    have := congr_arg (PowerSeries.coeff m) hCinf_eq
    rw [PowerSeries.coeff_mk] at this
    rw [this, hC_inv_form]
    have hc2 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 2)
    have hc7 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 7)
    have hc3 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 3)
    have hc6 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 6)
    have hc4 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 4)
    have hc5 := qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 5)
    rw [ps_inv_mul_eq (by simp [hc2, hc7, hc3, hc6, hc4]) hc5,
      ps_inv_mul_eq (by simp [hc2, hc7, hc3, hc6]) hc4,
      ps_inv_mul_eq (by simp [hc2, hc7, hc3]) hc6,
      ps_inv_mul_eq (by simp [hc2, hc7]) hc3,
      ps_inv_mul_eq hc2 hc7]
    exact ps_mul_coeff_nonneg (ps_mul_coeff_nonneg (ps_mul_coeff_nonneg (ps_mul_coeff_nonneg
      (ps_mul_coeff_nonneg (hqPochAP_inv_nn 2 (by norm_num)) (hqPochAP_inv_nn 7 (by norm_num)))
      (hqPochAP_inv_nn 3 (by norm_num))) (hqPochAP_inv_nn 6 (by norm_num)))
      (hqPochAP_inv_nn 4 (by norm_num))) (hqPochAP_inv_nn 5 (by norm_num)) m
  · rw [hE_eq, map_sub, hB_inf m hm]
    have := congr_arg (PowerSeries.coeff m) hBinf_eq
    rw [PowerSeries.coeff_mk] at this; rw [this]
    cases m with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul PowerSeries.constantCoeff PowerSeries.X (borweinC n),
        PowerSeries.constantCoeff_X, zero_mul, sub_zero,
        hB_inv_form, PowerSeries.constantCoeff_inv,
        map_mul, map_mul, map_mul, map_mul, map_mul,
        qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 1),
        qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 8),
        qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 3),
        qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 6),
        qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 4),
        qPochAPInf_constantCoeff (by norm_num : 0 < 9) (by norm_num : 0 < 5)]
      norm_num
    | succ m' =>
      rw [PowerSeries.coeff_succ_X_mul, hC_inf m' (by omega)]
      have hC' := congr_arg (PowerSeries.coeff m') hCinf_eq
      rw [PowerSeries.coeff_mk] at hC'; rw [hC']
      have hdecomp : (PowerSeries.coeff (m' + 1)) (qPochAPInf 9 2 * qPochAPInf 9 7 * qPochInf 9 * (qPochInf 1)⁻¹) -
          (PowerSeries.coeff m') (qPochAPInf 9 1 * qPochAPInf 9 8 * qPochInf 9 * (qPochInf 1)⁻¹) =
          (PowerSeries.coeff (m' + 1)) ((1 - PowerSeries.X) * (qPochAPInf 9 2 * qPochAPInf 9 7 * qPochInf 9 * (qPochInf 1)⁻¹)) +
          (PowerSeries.coeff m') (qPochAPInf 9 2 * qPochAPInf 9 7 * qPochInf 9 * (qPochInf 1)⁻¹ -
            qPochAPInf 9 1 * qPochAPInf 9 8 * qPochInf 9 * (qPochInf 1)⁻¹) := by
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, map_sub]; ring
      rw [hdecomp]
      exact add_nonneg (h1sub_B_nn (m' + 1)) (hBC_nn m')
  · rw [← PowerSeries.coeff_succ_X_mul]
    exact hF_nn
end MO29233H1
theorem OMA.solution : OMA.R_mo_29233_R1_H2_R2.H1 := by
  intro n hn
  have tP_eq : ∀ p : Polynomial ℤ, PowerSeries.map (Int.castRingHom ℚ) (p : PowerSeries ℤ) = MO29233H1.toPS p := fun p => by ext i; rw [PowerSeries.coeff_map, Polynomial.coeff_coe, MO29233H1.toPS_coeff]; rfl
  dsimp only [OMA.R_mo_29233_R1_H2_R2.H1]
  refine ⟨?_, fun m hm => ?_⟩
  · simpa only [tP_eq, MO29233H1.borweinB, MO29233H1.borweinPoly, MO29233H1.polyD, MO29233H1.polyE, MO29233H1.termD, MO29233H1.termE, MO29233H1.qPoch] using MO29233H1.borweinB_eq_decomp n (by omega)
  · simpa only [tP_eq, MO29233H1.polyD, MO29233H1.polyE, MO29233H1.polyF, MO29233H1.termD, MO29233H1.termE, MO29233H1.termF, MO29233H1.qPoch] using MO29233H1.eqHeadCoeffs n hn m hm
