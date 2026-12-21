import OMAReductions.R_mo_29233_R1
import Mathlib
open scoped BigOperators Real
open Polynomial Finset
open Real (sqrt pi)
open Complex (I)
namespace OMA.R_mo_29233_R1_H2_R1
def H1 : Prop :=
  let qP : ℕ → ℕ → Polynomial ℤ := fun s m => ∏ j ∈ Finset.range m, (1 - (Polynomial.X : Polynomial ℤ) ^ (s * (j + 1)))
  let tP : Polynomial ℤ → PowerSeries ℚ := fun p => PowerSeries.map (Int.castRingHom ℚ) (p : PowerSeries ℤ)
  let tD : ℕ → ℕ → PowerSeries ℚ := fun n j => if 3 * j + 1 < n then PowerSeries.X ^ (3 * j * j + 3 * j) * tP (qP 3 (n - j - 1)) * tP (qP 1 (3 * j + 1)) * (tP (qP 1 (n - 3 * j - 1)))⁻¹ * (tP (qP 3 (2 * j + 1)))⁻¹ * (tP (qP 3 j))⁻¹ else 0
  let tE : ℕ → ℕ → PowerSeries ℚ := fun n j => if 3 * j + 1 < n then PowerSeries.X ^ (3 * j * j + 3 * j) * (1 - PowerSeries.X) * tP (qP 3 (n - j - 1)) * tP (qP 1 (3 * j)) * (tP (qP 1 (n - 3 * j - 1)))⁻¹ * (tP (qP 3 (2 * j + 1)))⁻¹ * (tP (qP 3 j))⁻¹ else if n = 3 * j + 1 then PowerSeries.X ^ (3 * j * j + 3 * j) * tP (qP 1 (3 * j)) * (tP (qP 3 j))⁻¹ else 0
  let tF : ℕ → ℕ → PowerSeries ℚ := fun n j => if 3 * j + 1 < n then PowerSeries.X ^ (3 * j) * tE n j else if n = 3 * j + 1 ∧ 2 ≤ 3 * j * j then PowerSeries.X ^ (3 * j * j - 2) * tP (qP 1 (3 * j)) * (tP (qP 3 j))⁻¹ else 0
  let pD : ℕ → PowerSeries ℚ := fun n => ∑ j ∈ Finset.range (n / 3 + 1), tD n j
  let pE : ℕ → PowerSeries ℚ := fun n => ∑ j ∈ Finset.range (n / 3 + 1), tE n j
  let pF : ℕ → PowerSeries ℚ := fun n => ∑ j ∈ Finset.range (n / 3 + 1), tF n j
  ∀ n : ℕ, 5 ≤ n →
    (PowerSeries.mk (fun m => -(((∏ j ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1)) * (1 - Polynomial.X ^ (3 * j + 2))).coeff (3 * m + 1) : ℤ) : ℚ)) = PowerSeries.X * (1 + PowerSeries.X ^ n) * pD n + pE n) ∧
    (∀ m : ℕ, m < n → 0 ≤ PowerSeries.coeff m (pD n) ∧ 0 ≤ PowerSeries.coeff m (pE n) ∧ 0 ≤ PowerSeries.coeff m (pF n))
def H2 : Prop :=
  let qB : ℕ → ℕ → Polynomial ℤ := Nat.rec (fun k => if k=0 then 1 else 0) (fun n f k => match k with | 0 => 1 | k+1 => f (k+1)+X^(n-k)*f k)
  let qC : ℕ → Polynomial ℤ := fun j => (∑ i ∈ range (j+1), (X:Polynomial ℤ)^(3*i))-(∑ i ∈ range j, X^(3*i+1))+(∑ i ∈ range j, X^(3*j+3+3*i))-(∑ i ∈ range j, X^(3*j+2+3*i))
  let pP : ℕ → ℕ → Polynomial ℤ := fun n j => X^(3*j*j+3*j)*(∏ k ∈ Icc (3*j+2) (n-3*j-1), (1+X^k+X^(2*k)))*(∏ k ∈ Icc (n-3*j) (n-j-1), (1-X^(3*k)))
  let pD := fun n j => pP n j*(qB (3*j+1) j).comp (X^3)
  let pE := fun n j => pP n j*(((X-1)*qB (3*j+1) j)/ₘ(X^(3*j+1)-1)).comp (X^3)*qC j
  ∀ n : ℕ, 7000<n → ∀ r : ℝ, Real.exp (-√(2/√3/n))<r → r<1 →
    let t0 := (1-r)/(3*(1-r^n))
    let f := ∑ k ∈ Icc 2 (n-1), (k:ℝ)*(2*r^(2*k)+r^k)/(1+r^k+r^(2*k))
    let g := ∑ k ∈ Icc 2 (n-1), (k:ℝ)^2*r^k*(1+4*r^k+r^(2*k))/(1+r^k+r^(2*k))^2
    let P0 := (pD n 0).eval₂ (Int.castRingHom ℝ) r
    let iv := fun p : Polynomial ℤ => √(g/(2*Real.pi))*∫ θ in (-t0)..t0, ‖p.eval₂ (Int.castRingHom ℂ) ((r:ℂ)*Complex.exp (θ*I))‖/P0
    ‖(√(g/(2*Real.pi)):ℂ)*(∫ θ in (-t0)..t0, ((pD n 0).eval₂ (Int.castRingHom ℂ) ((r:ℂ)*Complex.exp (θ*I))/(P0:ℂ))*Complex.exp (-(f:ℂ)*θ*I))-1‖ < 0.5621 ∧
    iv (pD n 0) < 1.0492 ∧ (∑ j ∈ Icc 1 (Nat.log 2 n), iv (pD n j)) < 0.1953 ∧
    (∑ j ∈ Icc 1 (Nat.log 2 n), iv (pE n j)) < 0.0454 ∧
    (∑ j ∈ Icc 1 (Nat.log 2 n), iv (X^(3*j)*pE n j)) < 0.0443
def H3 : Prop :=
  let qB : ℕ → ℕ → Polynomial ℤ := Nat.rec (fun k => if k=0 then 1 else 0) (fun n f k => match k with | 0 => 1 | k+1 => f (k+1)+X^(n-k)*f k)
  let pr : ℕ → ℕ → ℝ → ℝ := fun a b r => ∏ k ∈ Icc a b, (1+r^(3*k))
  let p3 : ℕ → ℕ → ℝ → ℝ := fun a b r => ∏ k ∈ (Icc a b).filter (¬3∣·), (1+r^k)
  let tD : ℕ → ℕ → ℝ → ℝ := fun n j r => if 3*j+1<n then if 6*j+2≤n then r^(3*j*j+3*j)*(∏ k ∈ Icc (3*j+2) (n-3*j-1), (1+r^k+r^(2*k)))*((qB (3*j+1) j).comp (X^3)).eval₂ (Int.castRingHom ℝ) r*pr (n-3*j) (n-j-1) r else r^(3*j*j+3*j)*((qB ((n-1)/3+j+1) (2*j+1)).comp (X^3)).eval₂ (Int.castRingHom ℝ) r*pr ((n-1)/3+j+2) (n-j-1) r*p3 (n-3*j) (3*j+1) r else 0
  let tE : ℕ → ℕ → ℝ → ℝ := fun n j r => if 3*j+1<n then if 6*j+2≤n then r^(3*j*j+3*j)*(∏ k ∈ Icc (3*j+2) (n-3*j-1), (1+r^k+r^(2*k)))*((((X-1)*qB (3*j+1) j)/ₘ(X^(3*j+1)-1)).comp (X^3)).eval₂ (Int.castRingHom ℝ) r*(∑ k ∈ range (6*j+1), r^k)*pr (n-3*j) (n-j-1) r else r^(3*j*j+3*j)*((qB ((n-1)/3+j+1) (2*j+1)).comp (X^3)).eval₂ (Int.castRingHom ℝ) r*(1+r)*pr ((n-1)/3+j+2) (n-j-1) r*p3 (n-3*j) (3*j) r else if n=3*j+1 then r^(3*j*j+3*j)*p3 1 (3*j) r else 0
  let tF : ℕ → ℕ → ℝ → ℝ := fun n j r => if 3*j+1<n then r^(3*j)*tE n j r else if n=3*j+1 ∧ 2≤3*j*j then r^(3*j*j-2)*p3 1 (3*j) r else 0
  ∀ n : ℕ, 7000<n → ∀ r : ℝ, Real.exp (-√(2/√3/n))<r → r<1 →
    let g := ∑ k ∈ Icc 2 (n-1), (k:ℝ)^2*r^k*(1+4*r^k+r^(2*k))/(1+r^k+r^(2*k))^2
    let P0 := ∏ k ∈ Icc 2 (n-1), (1+r^k+r^(2*k))
    (√(2*Real.pi*g)*∑ j ∈ Icc (Nat.log 2 n+1) (n/3), tD n j r/P0 < 0.004) ∧
    (√(2*Real.pi*g)*∑ j ∈ Icc (Nat.log 2 n+1) (n/3), tE n j r/P0 < 0.013) ∧
    (√(2*Real.pi*g)*∑ j ∈ Icc (Nat.log 2 n+1) (n/3), tF n j r/P0 < 0.013)
def H4 : Prop :=
  let qB : ℕ → ℕ → Polynomial ℤ := Nat.rec (fun k => if k=0 then 1 else 0) (fun n f k => match k with | 0 => 1 | k+1 => f (k+1)+X^(n-k)*f k)
  let qC : ℕ → Polynomial ℤ := fun j => (∑ i ∈ range (j+1), (X:Polynomial ℤ)^(3*i))-(∑ i ∈ range j, X^(3*i+1))+(∑ i ∈ range j, X^(3*j+3+3*i))-(∑ i ∈ range j, X^(3*j+2+3*i))
  let pP : ℕ → ℕ → Polynomial ℤ := fun n j => X^(3*j*j+3*j)*(∏ k ∈ Icc (3*j+2) (n-3*j-1), (1+X^k+X^(2*k)))*(∏ k ∈ Icc (n-3*j) (n-j-1), (1-X^(3*k)))
  let pD := fun n j => pP n j*(qB (3*j+1) j).comp (X^3)
  let pE := fun n j => pP n j*(((X-1)*qB (3*j+1) j)/ₘ(X^(3*j+1)-1)).comp (X^3)*qC j
  ∀ n : ℕ, 7000<n → ∀ r : ℝ, Real.exp (-√(2/√3/n))<r → r<1 →
    let t0 := (1-r)/(3*(1-r^n))
    let g := ∑ k ∈ Icc 2 (n-1), (k:ℝ)^2*r^k*(1+4*r^k+r^(2*k))/(1+r^k+r^(2*k))^2
    let P0 := ∏ k ∈ Icc 2 (n-1), (1+r^k+r^(2*k))
    let iv := fun p : Polynomial ℤ => ∫ θ in t0..(2*Real.pi-t0), ‖p.eval₂ (Int.castRingHom ℂ) ((r:ℂ)*Complex.exp (θ*I))‖/P0
    (√(g/(2*Real.pi))*∑ j ∈ Icc 0 (Nat.log 2 n), iv (pD n j) < 0.2375) ∧
    (√(g/(2*Real.pi))*∑ j ∈ Icc 0 (Nat.log 2 n), iv (pE n j) < 0.2700) ∧
    (√(g/(2*Real.pi))*∑ j ∈ Icc 0 (Nat.log 2 n), iv (X^(3*j)*pE n j) < 0.2665)
namespace Helpers
section
open scoped BigOperators
open Polynomial Finset
private noncomputable def qPoch (s m : ℕ) : Polynomial ℤ :=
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
private noncomputable def qBinom : ℕ → ℕ → Polynomial ℤ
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
private def BoxVec (a b d : ℕ) : Type :=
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
private noncomputable instance boxVecFintype (a b d : ℕ) : Fintype (BoxVec a b d) :=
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
private noncomputable def qFC (j : ℕ) : Polynomial ℤ :=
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
end

section
open scoped BigOperators
open Polynomial Finset
private noncomputable abbrev toPS (p : Polynomial ℤ) : PowerSeries ℚ := (p.map (Int.castRingHom ℚ) : PowerSeries ℚ)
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
lemma qPoch_constantCoeff (s m : ℕ) (hs : 0 < s) :
    PowerSeries.constantCoeff (toPS (qPoch s m)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, toPS_coeff, qPoch_coeff_zero' s m hs, Int.cast_one]
private noncomputable def borweinPoly (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1)) *
    (1 - Polynomial.X ^ (3 * j + 2))
private noncomputable def borweinB (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => -((borweinPoly n).coeff (3 * m + 1) : ℚ)
end

section
open scoped BigOperators
open Polynomial Finset
private noncomputable def termD (n j : ℕ) : PowerSeries ℚ :=
  if 3 * j + 1 < n then
    PowerSeries.X ^ (3 * j * j + 3 * j) *
      toPS (qPoch 3 (n - j - 1)) * toPS (qPoch 1 (3 * j + 1)) *
      (toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ *
      (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹
  else 0
private noncomputable def termE (n j : ℕ) : PowerSeries ℚ :=
  if 3 * j + 1 < n then
    PowerSeries.X ^ (3 * j * j + 3 * j) * (1 - PowerSeries.X) *
      toPS (qPoch 3 (n - j - 1)) * toPS (qPoch 1 (3 * j)) *
      (toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ *
      (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹
  else if n = 3 * j + 1 then
    PowerSeries.X ^ (3 * j * j + 3 * j) * toPS (qPoch 1 (3 * j)) * (toPS (qPoch 3 j))⁻¹
  else 0
private noncomputable def termF (n j : ℕ) : PowerSeries ℚ :=
  if 3 * j + 1 < n then
    PowerSeries.X ^ (3 * j) * termE n j
  else if n = 3 * j + 1 ∧ 2 ≤ 3 * j * j then
    PowerSeries.X ^ (3 * j * j - 2) * toPS (qPoch 1 (3 * j)) * (toPS (qPoch 3 j))⁻¹
  else 0
private noncomputable def polyD (n : ℕ) : PowerSeries ℚ := ∑ j ∈ Finset.range (n / 3 + 1), termD n j
private noncomputable def polyE (n : ℕ) : PowerSeries ℚ := ∑ j ∈ Finset.range (n / 3 + 1), termE n j
private noncomputable def polyF (n : ℕ) : PowerSeries ℚ := ∑ j ∈ Finset.range (n / 3 + 1), termF n j
end

section
open scoped BigOperators Real
open Polynomial Finset
lemma borweinPoly_coeff_palindromic (n k : ℕ) (hk : k ≤ 3 * n ^ 2) :
    (borweinPoly n).coeff k = (borweinPoly n).coeff (3 * n ^ 2 - k) := by
  have hrev : ∀ m, (borweinPoly m).reverse = borweinPoly m ∧ (borweinPoly m).natDegree = 3 * m ^ 2 := by
    intro m; induction m with
    | zero => simp [borweinPoly, Polynomial.reverse]
    | succ m ih =>
      have hfac_deg : ((1 - (Polynomial.X : Polynomial ℤ) ^ (3 * m + 1)) *
          (1 - Polynomial.X ^ (3 * m + 2))).natDegree = 6 * m + 3 := by
        rw [Polynomial.natDegree_mul (by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow] at this)
          (by intro h; have := congr_arg (fun p => p.coeff 0) h; simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow] at this)]
        have hd : ∀ r, 0 < r → (1 - (Polynomial.X : Polynomial ℤ) ^ r).natDegree = r := fun r hr => by
          rw [show (1 - Polynomial.X ^ r : Polynomial ℤ) = -(Polynomial.X ^ r) + 1 by ring,
            Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp [hr]), Polynomial.natDegree_neg,
            Polynomial.natDegree_X_pow]
        rw [hd _ (by omega), hd _ (by omega)]; omega
      have hfac_rev : ((1 - (Polynomial.X : Polynomial ℤ) ^ (3 * m + 1)) *
          (1 - Polynomial.X ^ (3 * m + 2))).reverse =
          (1 - Polynomial.X ^ (3 * m + 1)) * (1 - Polynomial.X ^ (3 * m + 2)) := by
        ext t
        rw [Polynomial.coeff_reverse, hfac_deg]
        rw [show (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * m + 1)) * (1 - Polynomial.X ^ (3 * m + 2)) =
          1 - Polynomial.X ^ (3 * m + 1) - Polynomial.X ^ (3 * m + 2) + Polynomial.X ^ (6 * m + 3) by
          rw [show 6 * m + 3 = (3 * m + 1) + (3 * m + 2) by omega, pow_add]; ring]
        by_cases ht : t ≤ 6 * m + 3
        · rw [Polynomial.revAt_le ht]
          simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow]
          by_cases h0 : t = 0
          · subst h0; simp; rw [if_neg (by omega), if_neg (by omega)]; ring
          · by_cases h1 : t = 3 * m + 1
            · subst h1; simp [show 6 * m + 3 - (3 * m + 1) = 3 * m + 2 by omega]
              rw [if_neg (by omega), if_neg (by omega)]
            · by_cases h2 : t = 3 * m + 2
              · subst h2; simp [show 6 * m + 3 - (3 * m + 2) = 3 * m + 1 by omega]
                rw [if_neg (by omega), if_neg (by omega)]
              · by_cases h3 : t = 6 * m + 3
                · subst h3; simp; rw [if_neg (by omega), if_neg (by omega)]; ring
                · simp [h0, h1, h2, h3, show 6 * m + 3 - t ≠ 0 by omega,
                    show 6 * m + 3 - t ≠ 3 * m + 1 by omega, show 6 * m + 3 - t ≠ 3 * m + 2 by omega,
                    show 6 * m + 3 - t ≠ 6 * m + 3 by omega]
        · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
      have hstep : borweinPoly (m + 1) = borweinPoly m *
          ((1 - Polynomial.X ^ (3 * m + 1)) * (1 - Polynomial.X ^ (3 * m + 2))) := by
        rw [borweinPoly, Finset.prod_range_succ, ← borweinPoly]
      have hne1 : borweinPoly m ≠ 0 := by
        intro h; have := congr_arg (fun p => p.coeff 0) h
        have h0 : ∀ r, (borweinPoly r).coeff 0 = 1 := fun r => by
          induction r with
          | zero => simp [borweinPoly, Polynomial.reverse]
          | succ r ihr =>
            rw [borweinPoly, Finset.prod_range_succ, ← borweinPoly, Polynomial.mul_coeff_zero,
              Polynomial.mul_coeff_zero, ihr]
            simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
        rw [h0] at this; norm_num at this
      have hne2 : (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * m + 1)) *
          (1 - Polynomial.X ^ (3 * m + 2)) ≠ 0 := by
        intro h; have := congr_arg (fun p => p.coeff 0) h
        simp [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_pow] at this
      refine ⟨by rw [hstep, Polynomial.reverse_mul_of_domain, ih.1, hfac_rev],
        by rw [hstep, Polynomial.natDegree_mul hne1 hne2, ih.2, hfac_deg]; ring⟩
  rcases hrev n with ⟨hr, hd⟩
  have h := congr_arg (fun p : Polynomial ℤ => p.coeff k) hr
  rw [Polynomial.coeff_reverse, hd, Polynomial.revAt_le hk] at h
  exact h.symm
lemma borweinPoly_nonneg_of_B {n : ℕ} (hB : ∀ m, 0 ≤ (PowerSeries.coeff m) (borweinB n)) :
    ∀ k ≤ 3 * n ^ 2, ¬ 3 ∣ k → (borweinPoly n).coeff k ≤ 0 := by
  intro k hk h3
  have hm : k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hm with h1 | h2
  · have hk_eq : k = 3 * (k / 3) + 1 := by omega
    rw [hk_eq]
    have := hB (k / 3)
    rw [borweinB, PowerSeries.coeff_mk] at this
    have h0 : (0 : ℤ) ≤ -(borweinPoly n).coeff (3 * (k / 3) + 1) := by exact_mod_cast this
    linarith
  · have hk_pal := borweinPoly_coeff_palindromic n k hk
    have hlt : k < 3 * n ^ 2 := by
      by_contra hge; push Not at hge
      have : k = 3 * n ^ 2 := by omega
      subst this; exact h3 ⟨n ^ 2, rfl⟩
    have h1' : (3 * n ^ 2 - k) = 3 * ((3 * n ^ 2 - k) / 3) + 1 := by omega
    rw [hk_pal, h1']
    have := hB ((3 * n ^ 2 - k) / 3)
    rw [borweinB, PowerSeries.coeff_mk] at this
    have h0 : (0 : ℤ) ≤ -(borweinPoly n).coeff (3 * ((3 * n ^ 2 - k) / 3) + 1) := by exact_mod_cast this
    linarith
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
private noncomputable def qCyc (j : ℕ) : Polynomial ℤ :=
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
private noncomputable def polyD_P (n j : ℕ) : Polynomial ℤ :=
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
private noncomputable def polyE_P (n j : ℕ) : Polynomial ℤ :=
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
private noncomputable def polyF_P (n j : ℕ) : Polynomial ℤ :=
  if 3 * j + 1 < n then
    Polynomial.X ^ (3 * j) * polyE_P n j
  else if n = 3 * j + 1 ∧ 2 ≤ 3 * j * j then
    Polynomial.X ^ (3 * j * j - 2) *
      ∏ k ∈ (Finset.Icc 1 (3 * j)).filter (fun k => ¬ 3 ∣ k), (1 - Polynomial.X ^ k)
  else 0
private noncomputable def polyD_sum (n : ℕ) : Polynomial ℤ := ∑ j ∈ Finset.range (n / 3 + 1), polyD_P n j
private noncomputable def polyE_sum (n : ℕ) : Polynomial ℤ := ∑ j ∈ Finset.range (n / 3 + 1), polyE_P n j
private noncomputable def polyF_sum (n : ℕ) : Polynomial ℤ := ∑ j ∈ Finset.range (n / 3 + 1), polyF_P n j
private lemma qPoch_Icc_eq (s a b : ℕ) (h : a ≤ b) :
    qPoch s b = qPoch s a * ∏ k ∈ Finset.Icc (a + 1) b, (1 - (Polynomial.X : Polynomial ℤ) ^ (s * k)) := by
  induction h with
  | refl => simp
  | @step m h ih =>
    rw [qPoch_succ, Finset.prod_Icc_succ_top (Nat.succ_le_succ h), ih]; ring
private lemma toPS_mul' (p q : Polynomial ℤ) : toPS (p * q) = toPS p * toPS q := by
  simp [toPS, Polynomial.map_mul, Polynomial.coe_mul]
private lemma toPS_X_pow (k : ℕ) : toPS ((Polynomial.X : Polynomial ℤ) ^ k) = PowerSeries.X ^ k := by
  simp [toPS, Polynomial.map_pow, Polynomial.coe_pow]
theorem toPS_polyD_P (n j : ℕ) : toPS (polyD_P n j) = termD n j := by
  by_cases h1 : 3 * j + 1 < n
  · rw [polyD_P, termD, if_pos h1, if_pos h1]
    have hcQ1 := qPoch_constantCoeff 1 (n - 3 * j - 1) one_pos
    have hcQ3 := qPoch_constantCoeff 3 (2 * j + 1) (by norm_num)
    have hcQj := qPoch_constantCoeff 3 j (by norm_num)
    have hmul_eq : ∀ p : Polynomial ℤ,
        p * qPoch 1 (n - 3 * j - 1) * qPoch 3 (2 * j + 1) * qPoch 3 j =
        Polynomial.X ^ (3 * j * j + 3 * j) * qPoch 3 (n - j - 1) * qPoch 1 (3 * j + 1) →
        toPS p = PowerSeries.X ^ (3 * j * j + 3 * j) * toPS (qPoch 3 (n - j - 1)) *
          toPS (qPoch 1 (3 * j + 1)) * (toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ *
          (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹ := by
      intro p hp
      have hps := congr_arg toPS hp
      simp only [toPS_mul', toPS_X_pow] at hps
      have hres := congr_arg (fun z => z * ((toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ *
          (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹)) hps
      have hcanc : (toPS (qPoch 1 (n - 3 * j - 1)) * (toPS (qPoch 1 (n - 3 * j - 1)))⁻¹) *
          (toPS (qPoch 3 (2 * j + 1)) * (toPS (qPoch 3 (2 * j + 1)))⁻¹) *
          (toPS (qPoch 3 j) * (toPS (qPoch 3 j))⁻¹) = 1 := by
        rw [ps_inv_mul_cancel hcQ1, ps_inv_mul_cancel hcQ3, ps_inv_mul_cancel hcQj]; ring
      linear_combination hres - toPS p * hcanc
    apply hmul_eq
    by_cases h2 : 6 * j + 2 ≤ n
    · rw [if_pos h2]
      have hC := qPoch3_mul_qPoch1_eq (3 * j + 1) (n - 3 * j - 1) (by omega)
      have hB := congr_arg (fun p => p.comp ((Polynomial.X : Polynomial ℤ) ^ 3))
        (qBinom_mul_qPoch (3 * j + 1) j (by omega))
      simp only [Polynomial.mul_comp, qPoch_comp_X_pow, show 3 * j + 1 - j = 2 * j + 1 by omega] at hB
      have hP3 := (qPoch_Icc_eq 3 (n - 3 * j - 1) (n - j - 1) (by omega)).symm
      rw [show n - 3 * j - 1 + 1 = n - 3 * j by omega] at hP3
      have hne_c : qPoch 3 (3 * j + 1) ≠ 0 := by
        intro hz; have := congr_arg (fun p => p.coeff 0) hz; simp [qPoch_coeff_zero'] at this
      apply mul_left_cancel₀ hne_c
      calc qPoch 3 (3 * j + 1) *
            (Polynomial.X ^ (3 * j * j + 3 * j) *
              (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ k + Polynomial.X ^ (2 * k))) *
              (qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) *
              (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) *
              qPoch 1 (n - 3 * j - 1) * qPoch 3 (2 * j + 1) * qPoch 3 j)
          = Polynomial.X ^ (3 * j * j + 3 * j) *
            (qPoch 3 (3 * j + 1) * qPoch 1 (n - 3 * j - 1) *
              ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ k + Polynomial.X ^ (2 * k))) *
            ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) * qPoch 3 j * qPoch 3 (2 * j + 1)) *
            (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) := by ring
        _ = Polynomial.X ^ (3 * j * j + 3 * j) *
            (qPoch 3 (n - 3 * j - 1) * qPoch 1 (3 * j + 1)) * qPoch 3 (3 * j + 1) *
            (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) := by rw [← hC, hB]
        _ = qPoch 3 (3 * j + 1) *
            (Polynomial.X ^ (3 * j * j + 3 * j) *
              (qPoch 3 (n - 3 * j - 1) * ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) *
              qPoch 1 (3 * j + 1)) := by ring
        _ = qPoch 3 (3 * j + 1) * (Polynomial.X ^ (3 * j * j + 3 * j) * qPoch 3 (n - j - 1) * qPoch 1 (3 * j + 1)) := by
            rw [hP3]
    · rw [if_neg h2]
      dsimp only
      set K := (n - 1) / 3
      have hB := congr_arg (fun p => p.comp ((Polynomial.X : Polynomial ℤ) ^ 3))
        (qBinom_mul_qPoch (K + j + 1) (2 * j + 1) (by omega))
      simp only [Polynomial.mul_comp, qPoch_comp_X_pow, show K + j + 1 - (2 * j + 1) = K - j by omega] at hB
      have hD := qPoch1_mul_qPoch3_div_eq (3 * j + 1) (n - 3 * j - 1) (by omega)
      have hdiv1 : (3 * j + 1) / 3 = j := by omega
      have hdiv2 : (n - 3 * j - 1) / 3 = K - j := by omega
      rw [hdiv1, hdiv2, show n - 3 * j - 1 + 1 = n - 3 * j by omega] at hD
      have hP3 := (qPoch_Icc_eq 3 (K + j + 1) (n - j - 1) (by omega)).symm
      rw [show K + j + 1 + 1 = K + j + 2 by omega] at hP3
      have hne_c : qPoch 3 (K - j) ≠ 0 := by
        intro hz; have := congr_arg (fun p => p.coeff 0) hz; simp [qPoch_coeff_zero'] at this
      apply mul_left_cancel₀ hne_c
      calc qPoch 3 (K - j) *
            (Polynomial.X ^ (3 * j * j + 3 * j) *
              (qBinom (K + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3) *
              (∏ k ∈ Finset.Icc (K + j + 2) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) *
              (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 - Polynomial.X ^ k)) *
              qPoch 1 (n - 3 * j - 1) * qPoch 3 (2 * j + 1) * qPoch 3 j)
          = Polynomial.X ^ (3 * j * j + 3 * j) *
            ((qBinom (K + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3) * qPoch 3 (2 * j + 1) * qPoch 3 (K - j)) *
            (∏ k ∈ Finset.Icc (K + j + 2) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) *
            (qPoch 3 j * qPoch 1 (n - 3 * j - 1) *
              ∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 - Polynomial.X ^ k)) := by ring
        _ = Polynomial.X ^ (3 * j * j + 3 * j) *
            (qPoch 3 (K + j + 1) * ∏ k ∈ Finset.Icc (K + j + 2) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) *
            (qPoch 1 (3 * j + 1) * qPoch 3 (K - j)) := by rw [hB, ← hD]; ring
        _ = qPoch 3 (K - j) *
            (Polynomial.X ^ (3 * j * j + 3 * j) * qPoch 3 (n - j - 1) * qPoch 1 (3 * j + 1)) := by rw [hP3]; ring
  · rw [polyD_P, termD, if_neg h1, if_neg h1]; simp [toPS]
theorem toPS_polyE_P (n j : ℕ) : toPS (polyE_P n j) = termE n j := by
  by_cases h1 : 3 * j + 1 < n
  · rw [polyE_P, termE, if_pos h1, if_pos h1]
    have hcQ1 := qPoch_constantCoeff 1 (n - 3 * j - 1) one_pos
    have hcQ3 := qPoch_constantCoeff 3 (2 * j + 1) (by norm_num)
    have hcQj := qPoch_constantCoeff 3 j (by norm_num)
    have hmul_eq : ∀ p : Polynomial ℤ,
        p * qPoch 1 (n - 3 * j - 1) * qPoch 3 (2 * j + 1) * qPoch 3 j =
        Polynomial.X ^ (3 * j * j + 3 * j) * (1 - Polynomial.X) * qPoch 3 (n - j - 1) * qPoch 1 (3 * j) →
        toPS p = PowerSeries.X ^ (3 * j * j + 3 * j) * (1 - PowerSeries.X) * toPS (qPoch 3 (n - j - 1)) *
          toPS (qPoch 1 (3 * j)) * (toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ *
          (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹ := by
      intro p hp
      have hps := congr_arg toPS hp
      simp only [toPS_mul', toPS_X_pow, show toPS (1 - Polynomial.X) = 1 - PowerSeries.X by
        simp [toPS, Polynomial.map_sub, Polynomial.coe_sub]] at hps
      have hres := congr_arg (fun z => z * ((toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ *
          (toPS (qPoch 3 (2 * j + 1)))⁻¹ * (toPS (qPoch 3 j))⁻¹)) hps
      have hcanc : (toPS (qPoch 1 (n - 3 * j - 1)) * (toPS (qPoch 1 (n - 3 * j - 1)))⁻¹) *
          (toPS (qPoch 3 (2 * j + 1)) * (toPS (qPoch 3 (2 * j + 1)))⁻¹) *
          (toPS (qPoch 3 j) * (toPS (qPoch 3 j))⁻¹) = 1 := by
        rw [ps_inv_mul_cancel hcQ1, ps_inv_mul_cancel hcQ3, ps_inv_mul_cancel hcQj]; ring
      linear_combination hres - toPS p * hcanc
    apply hmul_eq
    by_cases h2 : 6 * j + 2 ≤ n
    · rw [if_pos h2]
      have hC := qPoch3_mul_qPoch1_eq (3 * j + 1) (n - 3 * j - 1) (by omega)
      have hFC := congr_arg (fun p => p.comp ((Polynomial.X : Polynomial ℤ) ^ 3)) (qFC_mul_eq j)
      simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp,
        Polynomial.X_pow_comp, ← pow_mul] at hFC
      rw [mul_comm (1 - Polynomial.X ^ (3 * (3 * j + 1)))] at hFC
      have hB := congr_arg (fun p => p.comp ((Polynomial.X : Polynomial ℤ) ^ 3))
        (qBinom_mul_qPoch (3 * j + 1) j (by omega))
      simp only [Polynomial.mul_comp, qPoch_comp_X_pow, show 3 * j + 1 - j = 2 * j + 1 by omega] at hB
      have hP3 := (qPoch_Icc_eq 3 (n - 3 * j - 1) (n - j - 1) (by omega)).symm
      rw [show n - 3 * j - 1 + 1 = n - 3 * j by omega] at hP3
      have hne_c : (qPoch 3 (3 * j + 1) * (1 - (Polynomial.X : Polynomial ℤ) ^ (9 * j + 3))) ≠ 0 := by
        intro hz; have := congr_arg (fun p => p.coeff 0) hz
        simp [Polynomial.mul_coeff_zero, qPoch_coeff_zero', Polynomial.coeff_sub, Polynomial.coeff_X_pow] at this
      apply mul_left_cancel₀ hne_c
      have h1_3 : (1 - (Polynomial.X : Polynomial ℤ) ^ 3) =
          (1 - Polynomial.X) * (1 + Polynomial.X + Polynomial.X ^ 2) := by ring
      have h1_9 : (1 - (Polynomial.X : Polynomial ℤ) ^ (9 * j + 3)) =
          (1 - Polynomial.X ^ (3 * j + 1)) * (1 + Polynomial.X ^ (3 * j + 1) + Polynomial.X ^ (6 * j + 2)) := by
        rw [show 9 * j + 3 = (3 * j + 1) * 3 by ring, show 6 * j + 2 = (3 * j + 1) * 2 by ring,
          pow_mul, pow_mul]; ring
      have hqP1 : qPoch 1 (3 * j + 1) = qPoch 1 (3 * j) * (1 - Polynomial.X ^ (3 * j + 1)) := by
        rw [qPoch_succ, one_mul]
      calc (qPoch 3 (3 * j + 1) * (1 - Polynomial.X ^ (9 * j + 3))) *
            (Polynomial.X ^ (3 * j * j + 3 * j) *
              (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ k + Polynomial.X ^ (2 * k))) *
              (qFC j).comp (Polynomial.X ^ 3) * qCyc j *
              (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) *
              qPoch 1 (n - 3 * j - 1) * qPoch 3 (2 * j + 1) * qPoch 3 j)
          = Polynomial.X ^ (3 * j * j + 3 * j) *
            (qPoch 3 (3 * j + 1) * qPoch 1 (n - 3 * j - 1) *
              ∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ k + Polynomial.X ^ (2 * k))) *
            ((qFC j).comp (Polynomial.X ^ 3) * (1 - Polynomial.X ^ (3 * (3 * j + 1)))) *
            qCyc j * qPoch 3 (2 * j + 1) * qPoch 3 j *
            (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) := by
            rw [show 3 * (3 * j + 1) = 9 * j + 3 by ring]; ring
        _ = Polynomial.X ^ (3 * j * j + 3 * j) *
            (qPoch 3 (n - 3 * j - 1) * qPoch 1 (3 * j + 1)) *
            ((1 - Polynomial.X ^ 3) * ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) * qPoch 3 j * qPoch 3 (2 * j + 1))) *
            qCyc j * (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) := by
            rw [← hC, show (qFC j).comp (Polynomial.X ^ 3) * (1 - Polynomial.X ^ (3 * (3 * j + 1))) =
              (1 - Polynomial.X ^ 3) * (qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) by
              simpa [mul_comm, mul_left_comm, pow_mul] using hFC]; ring
        _ = Polynomial.X ^ (3 * j * j + 3 * j) *
            (qPoch 3 (n - 3 * j - 1) * ∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) *
            qPoch 3 (3 * j + 1) * (qPoch 1 (3 * j) * (1 - Polynomial.X ^ (3 * j + 1))) *
            ((1 - Polynomial.X) * ((1 + Polynomial.X + Polynomial.X ^ 2) * qCyc j)) := by
            rw [hB, hqP1, h1_3]; ring
        _ = (qPoch 3 (3 * j + 1) * (1 - Polynomial.X ^ (9 * j + 3))) *
            (Polynomial.X ^ (3 * j * j + 3 * j) * (1 - Polynomial.X) * qPoch 3 (n - j - 1) * qPoch 1 (3 * j)) := by
            rw [hP3, qCyc_mul j, h1_9]; ring
    · rw [if_neg h2]
      dsimp only
      set K := (n - 1) / 3
      have hB := congr_arg (fun p => p.comp ((Polynomial.X : Polynomial ℤ) ^ 3))
        (qBinom_mul_qPoch (K + j + 1) (2 * j + 1) (by omega))
      simp only [Polynomial.mul_comp, qPoch_comp_X_pow, show K + j + 1 - (2 * j + 1) = K - j by omega] at hB
      have hD := qPoch1_mul_qPoch3_div_eq (3 * j) (n - 3 * j - 1) (by omega)
      have hdiv1 : (3 * j) / 3 = j := by omega
      have hdiv2 : (n - 3 * j - 1) / 3 = K - j := by omega
      rw [hdiv1, hdiv2, show n - 3 * j - 1 + 1 = n - 3 * j by omega] at hD
      have hP3 := (qPoch_Icc_eq 3 (K + j + 1) (n - j - 1) (by omega)).symm
      rw [show K + j + 1 + 1 = K + j + 2 by omega] at hP3
      have hne_c : qPoch 3 (K - j) ≠ 0 := by
        intro hz; have := congr_arg (fun p => p.coeff 0) hz; simp [qPoch_coeff_zero'] at this
      apply mul_left_cancel₀ hne_c
      calc qPoch 3 (K - j) *
            (Polynomial.X ^ (3 * j * j + 3 * j) *
              (qBinom (K + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3) * (1 - Polynomial.X) *
              (∏ k ∈ Finset.Icc (K + j + 2) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) *
              (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬ 3 ∣ k), (1 - Polynomial.X ^ k)) *
              qPoch 1 (n - 3 * j - 1) * qPoch 3 (2 * j + 1) * qPoch 3 j)
          = Polynomial.X ^ (3 * j * j + 3 * j) * (1 - Polynomial.X) *
            ((qBinom (K + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3) * qPoch 3 (2 * j + 1) * qPoch 3 (K - j)) *
            (∏ k ∈ Finset.Icc (K + j + 2) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) *
            (qPoch 3 j * qPoch 1 (n - 3 * j - 1) *
              ∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬ 3 ∣ k), (1 - Polynomial.X ^ k)) := by ring
        _ = Polynomial.X ^ (3 * j * j + 3 * j) * (1 - Polynomial.X) *
            (qPoch 3 (K + j + 1) * ∏ k ∈ Finset.Icc (K + j + 2) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) *
            (qPoch 1 (3 * j) * qPoch 3 (K - j)) := by rw [hB, ← hD]; ring
        _ = qPoch 3 (K - j) *
            (Polynomial.X ^ (3 * j * j + 3 * j) * (1 - Polynomial.X) * qPoch 3 (n - j - 1) * qPoch 1 (3 * j)) := by
            rw [hP3]; ring
  · by_cases h2 : n = 3 * j + 1
    · rw [polyE_P, termE, if_neg h1, if_pos h2, if_neg h1, if_pos h2]
      have hD := qPoch1_mul_qPoch3_div_eq (3 * j) 0 (Nat.zero_le _)
      simp only [Nat.zero_div, qPoch_zero, mul_one, show 3 * j / 3 = j by omega, zero_add] at hD
      have hcQj := qPoch_constantCoeff 3 j (by norm_num)
      have hps := congr_arg toPS hD
      simp only [toPS_mul'] at hps
      have hres := congr_arg (fun z => PowerSeries.X ^ (3 * j * j + 3 * j) * (z * (toPS (qPoch 3 j))⁻¹)) hps
      set P := ∏ k ∈ (Finset.Icc 1 (3 * j)).filter (fun k => ¬ 3 ∣ k), (1 - (Polynomial.X : Polynomial ℤ) ^ k)
      have hcanc : toPS (qPoch 3 j) * toPS P * (toPS (qPoch 3 j))⁻¹ = toPS P := by
        calc toPS (qPoch 3 j) * toPS P * (toPS (qPoch 3 j))⁻¹
            = (toPS (qPoch 3 j) * (toPS (qPoch 3 j))⁻¹) * toPS P := by ring
          _ = toPS P := by rw [ps_inv_mul_cancel hcQj, one_mul]
      rw [hcanc] at hres
      rw [toPS_mul', toPS_X_pow, mul_assoc (PowerSeries.X ^ _)]
      exact hres.symm
    · rw [polyE_P, termE, if_neg h1, if_neg h2, if_neg h1, if_neg h2]; simp [toPS]
theorem toPS_polyF_P (n j : ℕ) : toPS (polyF_P n j) = termF n j := by
  by_cases h1 : 3 * j + 1 < n
  · rw [polyF_P, termF, if_pos h1, if_pos h1, toPS_mul', toPS_X_pow, toPS_polyE_P]
  · by_cases h2 : n = 3 * j + 1 ∧ 2 ≤ 3 * j * j
    · rw [polyF_P, termF, if_neg h1, if_pos h2, if_neg h1, if_pos h2]
      have hD := qPoch1_mul_qPoch3_div_eq (3 * j) 0 (Nat.zero_le _)
      simp only [Nat.zero_div, qPoch_zero, mul_one, show 3 * j / 3 = j by omega, zero_add] at hD
      have hcQj := qPoch_constantCoeff 3 j (by norm_num)
      have hps := congr_arg toPS hD
      simp only [toPS_mul'] at hps
      have hres := congr_arg (fun z => PowerSeries.X ^ (3 * j * j - 2) * (z * (toPS (qPoch 3 j))⁻¹)) hps
      set P := ∏ k ∈ (Finset.Icc 1 (3 * j)).filter (fun k => ¬ 3 ∣ k), (1 - (Polynomial.X : Polynomial ℤ) ^ k)
      have hcanc : toPS (qPoch 3 j) * toPS P * (toPS (qPoch 3 j))⁻¹ = toPS P := by
        calc toPS (qPoch 3 j) * toPS P * (toPS (qPoch 3 j))⁻¹
            = (toPS (qPoch 3 j) * (toPS (qPoch 3 j))⁻¹) * toPS P := by ring
          _ = toPS P := by rw [ps_inv_mul_cancel hcQj, one_mul]
      rw [hcanc] at hres
      rw [toPS_mul', toPS_X_pow, mul_assoc (PowerSeries.X ^ _)]
      exact hres.symm
    · rw [polyF_P, termF, if_neg h1, if_neg h2, if_neg h1, if_neg h2]; simp [toPS]
lemma toPS_polyD_sum (n : ℕ) : toPS (polyD_sum n) = polyD n := by
  ext k; simp only [polyD_sum, polyD, toPS_coeff, Polynomial.finsetSum_coeff, map_sum, Int.cast_sum, ← toPS_polyD_P]
lemma toPS_polyE_sum (n : ℕ) : toPS (polyE_sum n) = polyE n := by
  ext k; simp only [polyE_sum, polyE, toPS_coeff, Polynomial.finsetSum_coeff, map_sum, Int.cast_sum, ← toPS_polyE_P]
lemma toPS_polyF_sum (n : ℕ) : toPS (polyF_sum n) = polyF n := by
  ext k; simp only [polyF_sum, polyF, toPS_coeff, Polynomial.finsetSum_coeff, map_sum, Int.cast_sum, ← toPS_polyF_P]
lemma polyD_P_zero (n : ℕ) (hn : 2 ≤ n) :
    polyD_P n 0 = ∏ k ∈ Finset.Icc 2 (n - 1), (1 + (Polynomial.X : Polynomial ℤ) ^ k + Polynomial.X ^ (2 * k)) := by
  rw [polyD_P, if_pos (by omega), if_pos (by omega)]
  simp [Finset.Icc_eq_empty (by omega : ¬ n ≤ n - 1)]
lemma polyE_P_zero (n : ℕ) (hn : 2 ≤ n) :
    polyE_P n 0 = ∏ k ∈ Finset.Icc 2 (n - 1), (1 + (Polynomial.X : Polynomial ℤ) ^ k + Polynomial.X ^ (2 * k)) := by
  rw [polyE_P, if_pos (by omega), if_pos (by omega)]
  have hfc0 : qFC 0 = 1 := by
    have h := qFC_mul_eq 0
    simp only [Nat.mul_zero, zero_add, pow_one, qBinom_zero_right, mul_one] at h
    exact mul_left_cancel₀ (a := 1 - (Polynomial.X : Polynomial ℤ))
      (by intro hz; have := congr_arg (fun p => p.coeff 0) hz; simp at this) (by simpa [mul_one] using h)
  simp [hfc0, qCyc, Finset.Icc_eq_empty (by omega : ¬ n ≤ n - 1)]
lemma polyF_P_zero (n : ℕ) (hn : 2 ≤ n) :
    polyF_P n 0 = ∏ k ∈ Finset.Icc 2 (n - 1), (1 + (Polynomial.X : Polynomial ℤ) ^ k + Polynomial.X ^ (2 * k)) := by
  rw [polyF_P, if_pos (by omega), polyE_P_zero n hn]; simp
private lemma poly_eval_rev_eq (p : Polynomial ℤ) (d : ℕ) (hd : p.natDegree ≤ d) :
    ∀ x : ℚ, x ≠ 0 → x ^ d * p.eval₂ (Int.castRingHom ℚ) x⁻¹ =
      (∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff (d - k)) * Polynomial.X ^ k).eval₂ (Int.castRingHom ℚ) x := by
  intro x hx
  rw [Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℚ) (Nat.lt_succ_of_le hd),
    Finset.mul_sum, Polynomial.eval₂_finsetSum]
  refine Finset.sum_bij (fun k _ => d - k) ?_ ?_ ?_ ?_
  · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
  · intro k₁ hk₁ k₂ hk₂ h; have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega
  · intro r hr; exact ⟨d - r, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega),
      by have := Finset.mem_range.mp hr; omega⟩
  · intro k hk
    have hkd : k ≤ d := by have := Finset.mem_range.mp hk; omega
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, eq_intCast,
      Nat.sub_sub_self hkd]
    have : x ^ d * (x ^ k)⁻¹ = x ^ (d - k) := by
      have hx' : x ^ d = x ^ (d - k) * x ^ k := by rw [← pow_add, Nat.sub_add_cancel hkd]
      rw [hx', mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx), mul_one]
    rw [inv_pow]
    calc x ^ d * ((p.coeff k : ℚ) * (x ^ k)⁻¹)
        = (p.coeff k : ℚ) * (x ^ d * (x ^ k)⁻¹) := by ring
      _ = (Int.castRingHom ℚ) (p.coeff k) * x ^ (d - k) := by rw [this]; simp
      _ = (Polynomial.C (p.coeff k)).eval₂ (Int.castRingHom ℚ) x * x ^ (d - k) := by rw [Polynomial.eval₂_C]
private lemma qPoch_eval_inv (s m : ℕ) (x : ℚ) (hx : x ≠ 0) :
    x ^ (s * (m * (m + 1) / 2)) * (qPoch s m).eval₂ (Int.castRingHom ℚ) x⁻¹ =
    (-1 : ℚ) ^ m * (qPoch s m).eval₂ (Int.castRingHom ℚ) x := by
  induction m with
  | zero => simp [qPoch]
  | succ m ih =>
    have htri : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
      have : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
    rw [htri, Nat.mul_add, pow_add, qPoch_succ, Polynomial.eval₂_mul, Polynomial.eval₂_mul]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X_pow]
    have hfac : x ^ (s * (m + 1)) * (1 - (x⁻¹) ^ (s * (m + 1))) = -(1 - x ^ (s * (m + 1))) := by
      rw [inv_pow]; field_simp [pow_ne_zero (s * (m + 1)) hx]; ring
    calc x ^ (s * (m * (m + 1) / 2)) * x ^ (s * (m + 1)) *
          ((qPoch s m).eval₂ (Int.castRingHom ℚ) x⁻¹ * (1 - (x⁻¹) ^ (s * (m + 1))))
        = (x ^ (s * (m * (m + 1) / 2)) * (qPoch s m).eval₂ (Int.castRingHom ℚ) x⁻¹) *
          (x ^ (s * (m + 1)) * (1 - (x⁻¹) ^ (s * (m + 1)))) := by ring
      _ = ((-1 : ℚ) ^ m * (qPoch s m).eval₂ (Int.castRingHom ℚ) x) * (-(1 - x ^ (s * (m + 1)))) := by
          rw [ih, hfac]
      _ = (-1 : ℚ) ^ (m + 1) * ((qPoch s m).eval₂ (Int.castRingHom ℚ) x * (1 - x ^ (s * (m + 1)))) := by
          rw [pow_succ]; ring
private lemma qPoch_eval_ne_zero_of_one_lt (s m : ℕ) (hs : 0 < s) (x : ℚ) (hx : 1 < x) :
    (qPoch s m).eval₂ (Int.castRingHom ℚ) x ≠ 0 := by
  induction m with
  | zero => simp [qPoch]
  | succ m ih =>
    rw [qPoch_succ, Polynomial.eval₂_mul]
    refine mul_ne_zero ih ?_
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X_pow]
    have : 1 < x ^ (s * (m + 1)) := one_lt_pow₀ hx (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero m))
    linarith
private lemma coeff_eq_rev_of_eval_gt_one (p q : Polynomial ℤ) (d : ℕ)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (heval : ∀ x : ℚ, 1 < x → x ^ d * p.eval₂ (Int.castRingHom ℚ) x⁻¹ = q.eval₂ (Int.castRingHom ℚ) x) :
    ∀ m ≤ d, p.coeff m = q.coeff (d - m) := by
  let revP : Polynomial ℤ := ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff (d - k)) * Polynomial.X ^ k
  have hmap_eq : revP.map (Int.castRingHom ℚ) = q.map (Int.castRingHom ℚ) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Set.Infinite.mono (s := Set.Ioi (1 : ℚ)) ?_ (Set.Ioi_infinite (1 : ℚ))
    intro x hx
    simp only [Set.mem_setOf_eq, Polynomial.eval_map]
    rw [← poly_eval_rev_eq p d hp x (ne_of_gt (lt_trans zero_lt_one hx))]
    exact heval x hx
  intro m hm
  have hc := congr_arg (fun r : Polynomial ℚ => r.coeff (d - m)) hmap_eq
  simp only [Polynomial.coeff_map, eq_intCast] at hc
  have hrev_c : revP.coeff (d - m) = p.coeff m := by
    simp only [revP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (d - m)]
    · rw [if_pos rfl, Nat.sub_sub_self hm]
    · intro k _ hk; rw [if_neg hk.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hrev_c] at hc
  exact_mod_cast hc
private lemma polyD_P_eval_eq (n j : ℕ) (h1 : 3 * j + 1 < n) (x : ℚ) (hx : 1 < x) :
    (polyD_P n j).eval₂ (Int.castRingHom ℚ) x =
      x ^ (3 * j * j + 3 * j) *
      (qPoch 3 (n - j - 1)).eval₂ (Int.castRingHom ℚ) x *
      (qPoch 1 (3 * j + 1)).eval₂ (Int.castRingHom ℚ) x /
      ((qPoch 1 (n - 3 * j - 1)).eval₂ (Int.castRingHom ℚ) x *
       (qPoch 3 (2 * j + 1)).eval₂ (Int.castRingHom ℚ) x *
       (qPoch 3 j).eval₂ (Int.castRingHom ℚ) x) := by
  have hne : (qPoch 1 (n - 3 * j - 1)).eval₂ (Int.castRingHom ℚ) x *
      (qPoch 3 (2 * j + 1)).eval₂ (Int.castRingHom ℚ) x *
      (qPoch 3 j).eval₂ (Int.castRingHom ℚ) x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (qPoch_eval_ne_zero_of_one_lt 1 _ one_pos x hx)
      (qPoch_eval_ne_zero_of_one_lt 3 _ (by norm_num) x hx))
      (qPoch_eval_ne_zero_of_one_lt 3 _ (by norm_num) x hx)
  rw [eq_div_iff hne]
  have hmul : polyD_P n j * qPoch 1 (n - 3 * j - 1) * qPoch 3 (2 * j + 1) * qPoch 3 j =
      Polynomial.X ^ (3 * j * j + 3 * j) * qPoch 3 (n - j - 1) * qPoch 1 (3 * j + 1) := by
    have hps := toPS_polyD_P n j
    rw [termD, if_pos h1] at hps
    have hcQ1 := qPoch_constantCoeff 1 (n - 3 * j - 1) one_pos
    have hcQ3 := qPoch_constantCoeff 3 (2 * j + 1) (by norm_num)
    have hcQj := qPoch_constantCoeff 3 j (by norm_num)
    have hmul_ps := congr_arg (fun z => z * (toPS (qPoch 1 (n - 3 * j - 1)) *
        toPS (qPoch 3 (2 * j + 1)) * toPS (qPoch 3 j))) hps
    have hcanc : ((toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ * toPS (qPoch 1 (n - 3 * j - 1))) *
        ((toPS (qPoch 3 (2 * j + 1)))⁻¹ * toPS (qPoch 3 (2 * j + 1))) *
        ((toPS (qPoch 3 j))⁻¹ * toPS (qPoch 3 j)) = 1 := by
      rw [ps_mul_inv_cancel hcQ1, ps_mul_inv_cancel hcQ3, ps_mul_inv_cancel hcQj]; ring
    have heq_ps : toPS (polyD_P n j * qPoch 1 (n - 3 * j - 1) * qPoch 3 (2 * j + 1) * qPoch 3 j) =
        toPS (Polynomial.X ^ (3 * j * j + 3 * j) * qPoch 3 (n - j - 1) * qPoch 1 (3 * j + 1)) := by
      simp only [toPS_mul', toPS_X_pow]
      linear_combination hmul_ps +
        PowerSeries.X ^ (3 * j * j + 3 * j) * toPS (qPoch 3 (n - j - 1)) * toPS (qPoch 1 (3 * j + 1)) * hcanc
    ext k
    have hc := congr_arg (PowerSeries.coeff k) heq_ps
    rw [toPS_coeff, toPS_coeff] at hc
    exact_mod_cast hc
  have := congr_arg (Polynomial.eval₂ (Int.castRingHom ℚ) x) hmul
  simpa [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, mul_assoc] using this
private lemma polyE_P_eval_eq (n j : ℕ) (h1 : 3 * j + 1 < n) (x : ℚ) (hx : 1 < x) :
    (polyE_P n j).eval₂ (Int.castRingHom ℚ) x =
      x ^ (3 * j * j + 3 * j) * (1 - x) *
      (qPoch 3 (n - j - 1)).eval₂ (Int.castRingHom ℚ) x *
      (qPoch 1 (3 * j)).eval₂ (Int.castRingHom ℚ) x /
      ((qPoch 1 (n - 3 * j - 1)).eval₂ (Int.castRingHom ℚ) x *
       (qPoch 3 (2 * j + 1)).eval₂ (Int.castRingHom ℚ) x *
       (qPoch 3 j).eval₂ (Int.castRingHom ℚ) x) := by
  have hne : (qPoch 1 (n - 3 * j - 1)).eval₂ (Int.castRingHom ℚ) x *
      (qPoch 3 (2 * j + 1)).eval₂ (Int.castRingHom ℚ) x *
      (qPoch 3 j).eval₂ (Int.castRingHom ℚ) x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (qPoch_eval_ne_zero_of_one_lt 1 _ one_pos x hx)
      (qPoch_eval_ne_zero_of_one_lt 3 _ (by norm_num) x hx))
      (qPoch_eval_ne_zero_of_one_lt 3 _ (by norm_num) x hx)
  rw [eq_div_iff hne]
  have hmul : polyE_P n j * qPoch 1 (n - 3 * j - 1) * qPoch 3 (2 * j + 1) * qPoch 3 j =
      Polynomial.X ^ (3 * j * j + 3 * j) * (1 - Polynomial.X) * qPoch 3 (n - j - 1) * qPoch 1 (3 * j) := by
    have hps := toPS_polyE_P n j
    rw [termE, if_pos h1] at hps
    have hcQ1 := qPoch_constantCoeff 1 (n - 3 * j - 1) one_pos
    have hcQ3 := qPoch_constantCoeff 3 (2 * j + 1) (by norm_num)
    have hcQj := qPoch_constantCoeff 3 j (by norm_num)
    have hmul_ps := congr_arg (fun z => z * (toPS (qPoch 1 (n - 3 * j - 1)) *
        toPS (qPoch 3 (2 * j + 1)) * toPS (qPoch 3 j))) hps
    have hcanc : ((toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ * toPS (qPoch 1 (n - 3 * j - 1))) *
        ((toPS (qPoch 3 (2 * j + 1)))⁻¹ * toPS (qPoch 3 (2 * j + 1))) *
        ((toPS (qPoch 3 j))⁻¹ * toPS (qPoch 3 j)) = 1 := by
      rw [ps_mul_inv_cancel hcQ1, ps_mul_inv_cancel hcQ3, ps_mul_inv_cancel hcQj]; ring
    have heq_ps : toPS (polyE_P n j * qPoch 1 (n - 3 * j - 1) * qPoch 3 (2 * j + 1) * qPoch 3 j) =
        toPS (Polynomial.X ^ (3 * j * j + 3 * j) * (1 - Polynomial.X) * qPoch 3 (n - j - 1) * qPoch 1 (3 * j)) := by
      simp only [toPS_mul', toPS_X_pow, show toPS (1 - Polynomial.X) = 1 - PowerSeries.X by
        simp [toPS, Polynomial.map_sub, Polynomial.coe_sub]]
      linear_combination hmul_ps +
        PowerSeries.X ^ (3 * j * j + 3 * j) * (1 - PowerSeries.X) * toPS (qPoch 3 (n - j - 1)) *
          toPS (qPoch 1 (3 * j)) * hcanc
    ext k
    have hc := congr_arg (PowerSeries.coeff k) heq_ps
    rw [toPS_coeff, toPS_coeff] at hc
    exact_mod_cast hc
  have := congr_arg (Polynomial.eval₂ (Int.castRingHom ℚ) x) hmul
  simpa [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, mul_assoc] using this
private lemma tri_eq (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
  have hev : Even (m * (m + 1)) := by
    rcases Nat.even_or_odd m with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨c * (2 * c + 1), by ring⟩
    · exact ⟨(2 * c + 1) * (c + 1), by ring⟩
  rcases hev with ⟨c, hc⟩; omega
lemma polyD_P_natDegree_le (n j : ℕ) (hn : 2 ≤ n) : (polyD_P n j).natDegree ≤ n ^ 2 - n - 2 := by
  by_cases h1 : 3 * j + 1 < n
  · have hmul : polyD_P n j * qPoch 1 (n - 3 * j - 1) * qPoch 3 (2 * j + 1) * qPoch 3 j =
        Polynomial.X ^ (3 * j * j + 3 * j) * qPoch 3 (n - j - 1) * qPoch 1 (3 * j + 1) := by
      have hps := toPS_polyD_P n j
      rw [termD, if_pos h1] at hps
      have hcQ1 := qPoch_constantCoeff 1 (n - 3 * j - 1) one_pos
      have hcQ3 := qPoch_constantCoeff 3 (2 * j + 1) (by norm_num)
      have hcQj := qPoch_constantCoeff 3 j (by norm_num)
      have hmul_ps := congr_arg (fun z => z * (toPS (qPoch 1 (n - 3 * j - 1)) *
          toPS (qPoch 3 (2 * j + 1)) * toPS (qPoch 3 j))) hps
      have hcanc : ((toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ * toPS (qPoch 1 (n - 3 * j - 1))) *
          ((toPS (qPoch 3 (2 * j + 1)))⁻¹ * toPS (qPoch 3 (2 * j + 1))) *
          ((toPS (qPoch 3 j))⁻¹ * toPS (qPoch 3 j)) = 1 := by
        rw [ps_mul_inv_cancel hcQ1, ps_mul_inv_cancel hcQ3, ps_mul_inv_cancel hcQj]; ring
      have heq_ps : toPS (polyD_P n j * qPoch 1 (n - 3 * j - 1) * qPoch 3 (2 * j + 1) * qPoch 3 j) =
          toPS (Polynomial.X ^ (3 * j * j + 3 * j) * qPoch 3 (n - j - 1) * qPoch 1 (3 * j + 1)) := by
        simp only [toPS_mul', toPS_X_pow]
        linear_combination hmul_ps +
          PowerSeries.X ^ (3 * j * j + 3 * j) * toPS (qPoch 3 (n - j - 1)) * toPS (qPoch 1 (3 * j + 1)) * hcanc
      ext k; have hc := congr_arg (PowerSeries.coeff k) heq_ps
      rw [toPS_coeff, toPS_coeff] at hc; exact_mod_cast hc
    have hqdeg : ∀ s m, 0 < s → (qPoch s m).natDegree = s * (m * (m + 1) / 2) ∧ qPoch s m ≠ 0 := by
      intro s m hs; induction m with
      | zero => simp [qPoch]
      | succ m ih =>
        have htri : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
          have : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
          rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
        have hfac_ne : (1 - (Polynomial.X : Polynomial ℤ) ^ (s * (m + 1))) ≠ 0 := by
          intro h; have := congr_arg (fun p => p.coeff 0) h
          rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_X_pow,
            if_neg (Ne.symm (Nat.mul_ne_zero (by omega : s ≠ 0) (Nat.succ_ne_zero m)))] at this
          norm_num at this
        have hfac_deg : (1 - (Polynomial.X : Polynomial ℤ) ^ (s * (m + 1))).natDegree = s * (m + 1) := by
          rw [show (1 - Polynomial.X ^ (s * (m + 1)) : Polynomial ℤ) = -(Polynomial.X ^ (s * (m + 1))) + 1 by ring,
            Polynomial.natDegree_add_eq_left_of_natDegree_lt
              (by rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow, Polynomial.natDegree_one]; exact Nat.mul_pos hs (Nat.succ_pos m)),
            Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
        exact ⟨by rw [qPoch_succ, Polynomial.natDegree_mul ih.2 hfac_ne, ih.1, hfac_deg, htri, Nat.mul_add]; simp [Nat.mul_add],
          by rw [qPoch_succ]; exact mul_ne_zero ih.2 hfac_ne⟩
    by_cases hD0 : polyD_P n j = 0
    · simp [hD0]
    · have hd := congr_arg Polynomial.natDegree hmul
      rw [Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero hD0 (hqdeg 1 _ one_pos).2) (hqdeg 3 _ (by norm_num)).2) (hqdeg 3 _ (by norm_num)).2,
        Polynomial.natDegree_mul (mul_ne_zero hD0 (hqdeg 1 _ one_pos).2) (hqdeg 3 _ (by norm_num)).2,
        Polynomial.natDegree_mul hD0 (hqdeg 1 _ one_pos).2,
        Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (hqdeg 3 _ (by norm_num)).2) (hqdeg 1 _ one_pos).2,
        Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) (hqdeg 3 _ (by norm_num)).2,
        Polynomial.natDegree_X_pow, (hqdeg 1 _ one_pos).1, (hqdeg 3 _ (by norm_num)).1, (hqdeg 3 _ (by norm_num)).1,
        (hqdeg 3 _ (by norm_num)).1, (hqdeg 1 _ one_pos).1] at hd
      have ht1 := tri_eq (n - 3 * j - 1)
      have ht2 := tri_eq (2 * j + 1)
      have ht3 := tri_eq j
      have ht4 := tri_eq (n - j - 1)
      have ht5 := tri_eq (3 * j + 1)
      have hz : ((polyD_P n j).natDegree : ℤ) ≤ (n ^ 2 - n - 2 : ℕ) := by
        have h2 : 2 ≤ n ^ 2 - n := by
          have : n + 2 ≤ n ^ 2 := by nlinarith only [hn]
          omega
        have hle1 : n ≤ n ^ 2 := by nlinarith only [hn]
        have h1' : 1 ≤ n - 3 * j := by omega
        have h2' : 1 ≤ n - j := by omega
        zify [h1, h1', h2', (by omega : 3 * j ≤ n), (by omega : 3 * j + 1 ≤ n), (by omega : j ≤ n),
          (by omega : j + 1 ≤ n), hle1, h2] at hd ht1 ht2 ht3 ht4 ht5 ⊢
        nlinarith
      exact_mod_cast hz
  · rw [polyD_P, if_neg h1]; simp
lemma polyEF_P_natDegree_le (n j : ℕ) (hn : 2 ≤ n) :
    (polyE_P n j).natDegree ≤ n ^ 2 - n - 2 ∧ (polyF_P n j).natDegree ≤ n ^ 2 - n - 2 := by
  have hqdeg : ∀ s m, 0 < s → (qPoch s m).natDegree = s * (m * (m + 1) / 2) ∧ qPoch s m ≠ 0 := by
    intro s m hs; induction m with
    | zero => simp [qPoch]
    | succ m ih =>
      have htri : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
        have : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
        rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
      have hfac_ne : (1 - (Polynomial.X : Polynomial ℤ) ^ (s * (m + 1))) ≠ 0 := by
        intro h; have := congr_arg (fun p => p.coeff 0) h
        rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_X_pow,
          if_neg (Ne.symm (Nat.mul_ne_zero (by omega : s ≠ 0) (Nat.succ_ne_zero m)))] at this
        norm_num at this
      have hfac_deg : (1 - (Polynomial.X : Polynomial ℤ) ^ (s * (m + 1))).natDegree = s * (m + 1) := by
        rw [show (1 - Polynomial.X ^ (s * (m + 1)) : Polynomial ℤ) = -(Polynomial.X ^ (s * (m + 1))) + 1 by ring,
          Polynomial.natDegree_add_eq_left_of_natDegree_lt
            (by rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow, Polynomial.natDegree_one]; exact Nat.mul_pos hs (Nat.succ_pos m)),
          Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
      exact ⟨by rw [qPoch_succ, Polynomial.natDegree_mul ih.2 hfac_ne, ih.1, hfac_deg, htri, Nat.mul_add]; simp [Nat.mul_add],
        by rw [qPoch_succ]; exact mul_ne_zero ih.2 hfac_ne⟩
  by_cases h1 : 3 * j + 1 < n
  · have hE_deg : (polyE_P n j).natDegree ≤ n ^ 2 - n - 2 - 3 * j := by
      have hmul : polyE_P n j * qPoch 1 (n - 3 * j - 1) * qPoch 3 (2 * j + 1) * qPoch 3 j =
          Polynomial.X ^ (3 * j * j + 3 * j) * (1 - Polynomial.X) * qPoch 3 (n - j - 1) * qPoch 1 (3 * j) := by
        have hps := toPS_polyE_P n j; rw [termE, if_pos h1] at hps
        have hcQ1 := qPoch_constantCoeff 1 (n - 3 * j - 1) one_pos
        have hcQ3 := qPoch_constantCoeff 3 (2 * j + 1) (by norm_num)
        have hcQj := qPoch_constantCoeff 3 j (by norm_num)
        have hmul_ps := congr_arg (fun z => z * (toPS (qPoch 1 (n - 3 * j - 1)) *
            toPS (qPoch 3 (2 * j + 1)) * toPS (qPoch 3 j))) hps
        have hcanc : ((toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ * toPS (qPoch 1 (n - 3 * j - 1))) *
            ((toPS (qPoch 3 (2 * j + 1)))⁻¹ * toPS (qPoch 3 (2 * j + 1))) *
            ((toPS (qPoch 3 j))⁻¹ * toPS (qPoch 3 j)) = 1 := by
          rw [ps_mul_inv_cancel hcQ1, ps_mul_inv_cancel hcQ3, ps_mul_inv_cancel hcQj]; ring
        have heq_ps : toPS (polyE_P n j * qPoch 1 (n - 3 * j - 1) * qPoch 3 (2 * j + 1) * qPoch 3 j) =
            toPS (Polynomial.X ^ (3 * j * j + 3 * j) * (1 - Polynomial.X) * qPoch 3 (n - j - 1) * qPoch 1 (3 * j)) := by
          simp only [toPS_mul', toPS_X_pow, show toPS (1 - Polynomial.X) = 1 - PowerSeries.X by
            simp [toPS, Polynomial.map_sub, Polynomial.coe_sub]]
          linear_combination hmul_ps +
            PowerSeries.X ^ (3 * j * j + 3 * j) * (1 - PowerSeries.X) * toPS (qPoch 3 (n - j - 1)) *
              toPS (qPoch 1 (3 * j)) * hcanc
        ext k; have hc := congr_arg (PowerSeries.coeff k) heq_ps
        rw [toPS_coeff, toPS_coeff] at hc; exact_mod_cast hc
      by_cases hE0 : polyE_P n j = 0
      · simp [hE0]
      · have hd := congr_arg Polynomial.natDegree hmul
        have h1x_ne : (1 - (Polynomial.X : Polynomial ℤ)) ≠ 0 := by
          intro h; have := congr_arg (fun p => p.coeff 0) h; simp at this
        have h1x_deg : (1 - (Polynomial.X : Polynomial ℤ)).natDegree = 1 := by
          rw [show (1 - Polynomial.X : Polynomial ℤ) = -Polynomial.X + 1 by ring,
            Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_neg, Polynomial.natDegree_X]
        rw [Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero hE0 (hqdeg 1 _ one_pos).2) (hqdeg 3 _ (by norm_num)).2) (hqdeg 3 _ (by norm_num)).2,
          Polynomial.natDegree_mul (mul_ne_zero hE0 (hqdeg 1 _ one_pos).2) (hqdeg 3 _ (by norm_num)).2,
          Polynomial.natDegree_mul hE0 (hqdeg 1 _ one_pos).2,
          Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) h1x_ne) (hqdeg 3 _ (by norm_num)).2) (hqdeg 1 _ one_pos).2,
          Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) h1x_ne) (hqdeg 3 _ (by norm_num)).2,
          Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) h1x_ne,
          Polynomial.natDegree_X_pow, h1x_deg,
          (hqdeg 1 _ one_pos).1, (hqdeg 3 _ (by norm_num)).1, (hqdeg 3 _ (by norm_num)).1,
          (hqdeg 3 _ (by norm_num)).1, (hqdeg 1 _ one_pos).1] at hd
        have ht1 := tri_eq (n - 3 * j - 1)
        have ht2 := tri_eq (2 * j + 1)
        have ht3 := tri_eq j
        have ht4 := tri_eq (n - j - 1)
        have ht5 := tri_eq (3 * j)
        have hz : ((polyE_P n j).natDegree : ℤ) ≤ (n ^ 2 - n - 2 - 3 * j : ℕ) := by
          have hle1 : n ≤ n ^ 2 := by nlinarith only [hn]
          have hle2 : 2 ≤ n ^ 2 - n := by
            have : n + 2 ≤ n ^ 2 := by nlinarith only [hn]
            omega
          have hle3 : 3 * j ≤ n ^ 2 - n - 2 := by
            have : n + 2 + 3 * j ≤ n ^ 2 := by nlinarith only [hn, h1]
            omega
          have h1' : 1 ≤ n - 3 * j := by omega
          have h2' : 1 ≤ n - j := by omega
          zify [hle1, hle2, hle3, h1', h2', (by omega : 3 * j ≤ n), (by omega : 3 * j + 1 ≤ n),
            (by omega : j ≤ n), (by omega : j + 1 ≤ n)] at hd ht1 ht2 ht3 ht4 ht5 ⊢
          nlinarith
        exact_mod_cast hz
    refine ⟨le_trans hE_deg (Nat.sub_le _ _), ?_⟩
    rw [polyF_P, if_pos h1]
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_X_pow]
    have : n + 2 + 3 * j ≤ n ^ 2 := by nlinarith only [hn, h1]
    have : n ≤ n ^ 2 := by nlinarith only [hn]
    omega
  · by_cases h2 : n = 3 * j + 1
    · have hj_pos : 1 ≤ j := by omega
      have hD := qPoch1_mul_qPoch3_div_eq (3 * j) 0 (Nat.zero_le _)
      simp only [Nat.zero_div, qPoch_zero, mul_one, show 3 * j / 3 = j by omega, zero_add] at hD
      set P := ∏ k ∈ (Finset.Icc 1 (3 * j)).filter (fun k => ¬ 3 ∣ k), (1 - (Polynomial.X : Polynomial ℤ) ^ k)
      have hP_ne : P ≠ 0 := by
        intro h; have := congr_arg (fun p => p.eval₂ (Int.castRingHom ℚ) 2) h
        have h2' := congr_arg (Polynomial.eval₂ (Int.castRingHom ℚ) 2) hD
        rw [Polynomial.eval₂_mul, show (∏ k ∈ (Finset.Icc 1 (3 * j)).filter (fun k => ¬ 3 ∣ k), (1 - (Polynomial.X : Polynomial ℤ) ^ k)).eval₂ (Int.castRingHom ℚ) 2 = 0 from by simpa [P] using this, mul_zero] at h2'
        exact qPoch_eval_ne_zero_of_one_lt 1 (3 * j) one_pos 2 (by norm_num) h2'
      have hd := congr_arg Polynomial.natDegree hD
      rw [Polynomial.natDegree_mul (hqdeg 3 j (by norm_num)).2 hP_ne,
        (hqdeg 1 (3 * j) one_pos).1, (hqdeg 3 j (by norm_num)).1] at hd
      have ht1 := tri_eq (3 * j)
      have ht2 := tri_eq j
      have hP_deg : P.natDegree = 3 * j * j := by zify at hd ht1 ht2 ⊢; nlinarith
      constructor
      · rw [polyE_P, if_neg h1, if_pos h2]
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_X_pow, hP_deg, h2]
        have : 3 * j * j + 3 * j + 3 * j * j ≤ (3 * j + 1) ^ 2 - (3 * j + 1) - 2 := by
          have hsq : (3 * j + 1) ^ 2 = 9 * j * j + 6 * j + 1 := by ring
          have h9 : 9 * j * j = 3 * (3 * j * j) := by ring
          have h2j : 2 ≤ 3 * j * j := by nlinarith only [hj_pos]
          omega
        exact this
      · rw [polyF_P, if_neg h1, if_pos ⟨h2, by nlinarith⟩]
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_X_pow, hP_deg, h2]
        have : 3 * j * j - 2 + 3 * j * j ≤ (3 * j + 1) ^ 2 - (3 * j + 1) - 2 := by
          have hsq : (3 * j + 1) ^ 2 = 9 * j * j + 6 * j + 1 := by ring
          have h9 : 9 * j * j = 3 * (3 * j * j) := by ring
          have h2j : 2 ≤ 3 * j * j := by nlinarith only [hj_pos]
          omega
        exact this
    · rw [polyE_P, polyF_P, if_neg h1, if_neg h2, if_neg h1, if_neg (by intro h; exact h2 h.1)]; simp
lemma polyD_P_palindromic (n j : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : m ≤ n ^ 2 - n - 2) :
    (polyD_P n j).coeff m = (polyD_P n j).coeff (n ^ 2 - n - 2 - m) := by
  refine coeff_eq_rev_of_eval_gt_one (polyD_P n j) (polyD_P n j) (n ^ 2 - n - 2)
    (polyD_P_natDegree_le n j hn) (polyD_P_natDegree_le n j hn) (fun x hx => ?_) m hm
  by_cases h1 : 3 * j + 1 < n
  · have hxin : x⁻¹ ≠ 0 := inv_ne_zero (by linarith)
    have hxne : x ≠ 0 := by linarith
    have hmul : polyD_P n j * qPoch 1 (n - 3 * j - 1) * qPoch 3 (2 * j + 1) * qPoch 3 j =
        Polynomial.X ^ (3 * j * j + 3 * j) * qPoch 3 (n - j - 1) * qPoch 1 (3 * j + 1) := by
      have hps := toPS_polyD_P n j; rw [termD, if_pos h1] at hps
      have hcQ1 := qPoch_constantCoeff 1 (n - 3 * j - 1) one_pos
      have hcQ3 := qPoch_constantCoeff 3 (2 * j + 1) (by norm_num)
      have hcQj := qPoch_constantCoeff 3 j (by norm_num)
      have hmul_ps := congr_arg (fun z => z * (toPS (qPoch 1 (n - 3 * j - 1)) *
          toPS (qPoch 3 (2 * j + 1)) * toPS (qPoch 3 j))) hps
      have hcanc : ((toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ * toPS (qPoch 1 (n - 3 * j - 1))) *
          ((toPS (qPoch 3 (2 * j + 1)))⁻¹ * toPS (qPoch 3 (2 * j + 1))) *
          ((toPS (qPoch 3 j))⁻¹ * toPS (qPoch 3 j)) = 1 := by
        rw [ps_mul_inv_cancel hcQ1, ps_mul_inv_cancel hcQ3, ps_mul_inv_cancel hcQj]; ring
      have heq_ps : toPS (polyD_P n j * qPoch 1 (n - 3 * j - 1) * qPoch 3 (2 * j + 1) * qPoch 3 j) =
          toPS (Polynomial.X ^ (3 * j * j + 3 * j) * qPoch 3 (n - j - 1) * qPoch 1 (3 * j + 1)) := by
        simp only [toPS_mul', toPS_X_pow]
        linear_combination hmul_ps +
          PowerSeries.X ^ (3 * j * j + 3 * j) * toPS (qPoch 3 (n - j - 1)) * toPS (qPoch 1 (3 * j + 1)) * hcanc
      ext k; have hc := congr_arg (PowerSeries.coeff k) heq_ps
      rw [toPS_coeff, toPS_coeff] at hc; exact_mod_cast hc
    have hev_inv := congr_arg (Polynomial.eval₂ (Int.castRingHom ℚ) x⁻¹) hmul
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hev_inv
    set e1 := 1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2)
    set e2 := 3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2)
    set e3 := 3 * (j * (j + 1) / 2)
    set e4 := 3 * ((n - j - 1) * (n - j - 1 + 1) / 2)
    set e5 := 1 * ((3 * j + 1) * (3 * j + 1 + 1) / 2)
    have hdeg_eq : (n ^ 2 - n - 2) + e1 + e2 + e3 = e4 + e5 + 2 * (3 * j * j + 3 * j) := by
      dsimp only [e1, e2, e3, e4, e5]
      have ht1 := tri_eq (n - 3 * j - 1); have ht2 := tri_eq (2 * j + 1); have ht3 := tri_eq j
      have ht4 := tri_eq (n - j - 1); have ht5 := tri_eq (3 * j + 1)
      have hle1 : n ≤ n ^ 2 := by nlinarith only [hn]
      have hle2 : 2 ≤ n ^ 2 - n := by
        have : n + 2 ≤ n ^ 2 := by nlinarith only [hn]
        omega
      have h1' : 1 ≤ n - 3 * j := by omega
      have h2' : 1 ≤ n - j := by omega
      zify [hle1, hle2, h1', h2', (by omega : 3 * j ≤ n), (by omega : 3 * j + 1 ≤ n),
        (by omega : j ≤ n), (by omega : j + 1 ≤ n)] at ht1 ht2 ht3 ht4 ht5 ⊢
      nlinarith
    have hsgn : (-1 : ℚ) ^ (n - 3 * j - 1) * (-1) ^ (2 * j + 1) * (-1) ^ j =
        (-1 : ℚ) ^ (n - j - 1) * (-1) ^ (3 * j + 1) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      rw [show (n - j - 1) + (3 * j + 1) = (n - 3 * j - 1) + (2 * j + 1) + j + 2 * j by omega]
      rw [pow_add (-1 : ℚ) _ (2 * j), pow_mul]; norm_num
    have hmul_pow := congr_arg (fun z => x ^ ((n ^ 2 - n - 2) + e1 + e2 + e3) * z) hev_inv
    have hLHS : x ^ ((n ^ 2 - n - 2) + e1 + e2 + e3) *
        ((polyD_P n j).eval₂ (Int.castRingHom ℚ) x⁻¹ *
          (qPoch 1 (n - 3 * j - 1)).eval₂ (Int.castRingHom ℚ) x⁻¹ *
          (qPoch 3 (2 * j + 1)).eval₂ (Int.castRingHom ℚ) x⁻¹ *
          (qPoch 3 j).eval₂ (Int.castRingHom ℚ) x⁻¹) =
        x ^ (n ^ 2 - n - 2) * (polyD_P n j).eval₂ (Int.castRingHom ℚ) x⁻¹ *
        ((-1 : ℚ) ^ (n - 3 * j - 1) * (-1) ^ (2 * j + 1) * (-1) ^ j) *
        ((qPoch 1 (n - 3 * j - 1)).eval₂ (Int.castRingHom ℚ) x *
         (qPoch 3 (2 * j + 1)).eval₂ (Int.castRingHom ℚ) x *
         (qPoch 3 j).eval₂ (Int.castRingHom ℚ) x) := by
      have q1 := qPoch_eval_inv 1 (n - 3 * j - 1) x hxne
      have q2 := qPoch_eval_inv 3 (2 * j + 1) x hxne
      have q3 := qPoch_eval_inv 3 j x hxne
      calc _ = (x ^ (n ^ 2 - n - 2) * (polyD_P n j).eval₂ (Int.castRingHom ℚ) x⁻¹) *
              (x ^ e1 * (qPoch 1 (n - 3 * j - 1)).eval₂ (Int.castRingHom ℚ) x⁻¹) *
              (x ^ e2 * (qPoch 3 (2 * j + 1)).eval₂ (Int.castRingHom ℚ) x⁻¹) *
              (x ^ e3 * (qPoch 3 j).eval₂ (Int.castRingHom ℚ) x⁻¹) := by simp only [pow_add]; ring
        _ = _ := by rw [q1, q2, q3]; ring
    have hRHS : x ^ ((n ^ 2 - n - 2) + e1 + e2 + e3) *
        ((x⁻¹) ^ (3 * j * j + 3 * j) * (qPoch 3 (n - j - 1)).eval₂ (Int.castRingHom ℚ) x⁻¹ *
          (qPoch 1 (3 * j + 1)).eval₂ (Int.castRingHom ℚ) x⁻¹) =
        ((-1 : ℚ) ^ (n - j - 1) * (-1) ^ (3 * j + 1)) *
        (x ^ (3 * j * j + 3 * j) * (qPoch 3 (n - j - 1)).eval₂ (Int.castRingHom ℚ) x *
         (qPoch 1 (3 * j + 1)).eval₂ (Int.castRingHom ℚ) x) := by
      rw [hdeg_eq, show 2 * (3 * j * j + 3 * j) = (3 * j * j + 3 * j) + (3 * j * j + 3 * j) by ring,
        pow_add, pow_add, pow_add]
      have q4 := qPoch_eval_inv 3 (n - j - 1) x hxne
      have q5 := qPoch_eval_inv 1 (3 * j + 1) x hxne
      have hxx : x ^ (3 * j * j + 3 * j) * (x⁻¹) ^ (3 * j * j + 3 * j) = 1 := by
        rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hxne)]
      calc _ = x ^ (3 * j * j + 3 * j) * (x ^ (3 * j * j + 3 * j) * (x⁻¹) ^ (3 * j * j + 3 * j)) *
              (x ^ e4 * (qPoch 3 (n - j - 1)).eval₂ (Int.castRingHom ℚ) x⁻¹) *
              (x ^ e5 * (qPoch 1 (3 * j + 1)).eval₂ (Int.castRingHom ℚ) x⁻¹) := by ring
        _ = _ := by rw [hxx, mul_one, q4, q5]; ring
    rw [hLHS, hRHS, hsgn] at hmul_pow
    have hsgn_ne : (-1 : ℚ) ^ (n - j - 1) * (-1) ^ (3 * j + 1) ≠ 0 := by positivity
    have hden_ne : (qPoch 1 (n - 3 * j - 1)).eval₂ (Int.castRingHom ℚ) x *
        (qPoch 3 (2 * j + 1)).eval₂ (Int.castRingHom ℚ) x *
        (qPoch 3 j).eval₂ (Int.castRingHom ℚ) x ≠ 0 :=
      mul_ne_zero (mul_ne_zero (qPoch_eval_ne_zero_of_one_lt 1 _ one_pos x hx)
        (qPoch_eval_ne_zero_of_one_lt 3 _ (by norm_num) x hx))
        (qPoch_eval_ne_zero_of_one_lt 3 _ (by norm_num) x hx)
    have hval : x ^ (n ^ 2 - n - 2) * (polyD_P n j).eval₂ (Int.castRingHom ℚ) x⁻¹ *
        ((qPoch 1 (n - 3 * j - 1)).eval₂ (Int.castRingHom ℚ) x *
         (qPoch 3 (2 * j + 1)).eval₂ (Int.castRingHom ℚ) x *
         (qPoch 3 j).eval₂ (Int.castRingHom ℚ) x) =
        x ^ (3 * j * j + 3 * j) * (qPoch 3 (n - j - 1)).eval₂ (Int.castRingHom ℚ) x *
         (qPoch 1 (3 * j + 1)).eval₂ (Int.castRingHom ℚ) x :=
      mul_left_cancel₀ hsgn_ne (by
        calc _ = x ^ (n ^ 2 - n - 2) * (polyD_P n j).eval₂ (Int.castRingHom ℚ) x⁻¹ *
                ((-1 : ℚ) ^ (n - j - 1) * (-1) ^ (3 * j + 1)) *
                ((qPoch 1 (n - 3 * j - 1)).eval₂ (Int.castRingHom ℚ) x *
                 (qPoch 3 (2 * j + 1)).eval₂ (Int.castRingHom ℚ) x *
                 (qPoch 3 j).eval₂ (Int.castRingHom ℚ) x) := by ring
          _ = ((-1 : ℚ) ^ (n - j - 1) * (-1) ^ (3 * j + 1)) *
                (x ^ (3 * j * j + 3 * j) * (qPoch 3 (n - j - 1)).eval₂ (Int.castRingHom ℚ) x *
                 (qPoch 1 (3 * j + 1)).eval₂ (Int.castRingHom ℚ) x) := hmul_pow)
    rw [polyD_P_eval_eq n j h1 x hx, eq_div_iff hden_ne]
    exact hval
  · rw [polyD_P, if_neg h1]; simp
lemma polyEF_P_reciprocal (n j : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : m ≤ n ^ 2 - n - 2) :
    (polyE_P n j).coeff m = (polyF_P n j).coeff (n ^ 2 - n - 2 - m) := by
  refine coeff_eq_rev_of_eval_gt_one (polyE_P n j) (polyF_P n j) (n ^ 2 - n - 2)
    (polyEF_P_natDegree_le n j hn).1 (polyEF_P_natDegree_le n j hn).2 (fun x hx => ?_) m hm
  have hxne : x ≠ 0 := by linarith
  by_cases h1 : 3 * j + 1 < n
  · rw [polyF_P, if_pos h1, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
    have hmul : polyE_P n j * qPoch 1 (n - 3 * j - 1) * qPoch 3 (2 * j + 1) * qPoch 3 j =
        Polynomial.X ^ (3 * j * j + 3 * j) * (1 - Polynomial.X) * qPoch 3 (n - j - 1) * qPoch 1 (3 * j) := by
      have hps := toPS_polyE_P n j; rw [termE, if_pos h1] at hps
      have hcQ1 := qPoch_constantCoeff 1 (n - 3 * j - 1) one_pos
      have hcQ3 := qPoch_constantCoeff 3 (2 * j + 1) (by norm_num)
      have hcQj := qPoch_constantCoeff 3 j (by norm_num)
      have hmul_ps := congr_arg (fun z => z * (toPS (qPoch 1 (n - 3 * j - 1)) *
          toPS (qPoch 3 (2 * j + 1)) * toPS (qPoch 3 j))) hps
      have hcanc : ((toPS (qPoch 1 (n - 3 * j - 1)))⁻¹ * toPS (qPoch 1 (n - 3 * j - 1))) *
          ((toPS (qPoch 3 (2 * j + 1)))⁻¹ * toPS (qPoch 3 (2 * j + 1))) *
          ((toPS (qPoch 3 j))⁻¹ * toPS (qPoch 3 j)) = 1 := by
        rw [ps_mul_inv_cancel hcQ1, ps_mul_inv_cancel hcQ3, ps_mul_inv_cancel hcQj]; ring
      have heq_ps : toPS (polyE_P n j * qPoch 1 (n - 3 * j - 1) * qPoch 3 (2 * j + 1) * qPoch 3 j) =
          toPS (Polynomial.X ^ (3 * j * j + 3 * j) * (1 - Polynomial.X) * qPoch 3 (n - j - 1) * qPoch 1 (3 * j)) := by
        simp only [toPS_mul', toPS_X_pow, show toPS (1 - Polynomial.X) = 1 - PowerSeries.X by
          simp [toPS, Polynomial.map_sub, Polynomial.coe_sub]]
        linear_combination hmul_ps +
          PowerSeries.X ^ (3 * j * j + 3 * j) * (1 - PowerSeries.X) * toPS (qPoch 3 (n - j - 1)) *
            toPS (qPoch 1 (3 * j)) * hcanc
      ext k; have hc := congr_arg (PowerSeries.coeff k) heq_ps
      rw [toPS_coeff, toPS_coeff] at hc; exact_mod_cast hc
    have hev_inv := congr_arg (Polynomial.eval₂ (Int.castRingHom ℚ) x⁻¹) hmul
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_X_pow] at hev_inv
    set e1 := 1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2)
    set e2 := 3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2)
    set e3 := 3 * (j * (j + 1) / 2)
    set e4 := 3 * ((n - j - 1) * (n - j - 1 + 1) / 2)
    set e5 := 1 * ((3 * j) * (3 * j + 1) / 2)
    have hdeg_eq : (n ^ 2 - n - 2) + e1 + e2 + e3 = e4 + e5 + 1 + (3 * j * j + 6 * j) + (3 * j * j + 3 * j) := by
      dsimp only [e1, e2, e3, e4, e5]
      have ht1 := tri_eq (n - 3 * j - 1); have ht2 := tri_eq (2 * j + 1); have ht3 := tri_eq j
      have ht4 := tri_eq (n - j - 1); have ht5 := tri_eq (3 * j)
      have hle1 : n ≤ n ^ 2 := by nlinarith only [hn]
      have hle2 : 2 ≤ n ^ 2 - n := by
        have : n + 2 ≤ n ^ 2 := by nlinarith only [hn]
        omega
      have h1' : 1 ≤ n - 3 * j := by omega
      have h2' : 1 ≤ n - j := by omega
      zify [hle1, hle2, h1', h2', (by omega : 3 * j ≤ n), (by omega : 3 * j + 1 ≤ n),
        (by omega : j ≤ n), (by omega : j + 1 ≤ n)] at ht1 ht2 ht3 ht4 ht5 ⊢
      nlinarith
    have hsgn : (-1 : ℚ) ^ (n - 3 * j - 1) * (-1) ^ (2 * j + 1) * (-1) ^ j =
        (-1 : ℚ) * (-1) ^ (n - j - 1) * (-1) ^ (3 * j) := by
      rw [← pow_add, ← pow_add, show (-1 : ℚ) * (-1) ^ (n - j - 1) = (-1) ^ (n - j) by
        rw [show n - j = (n - j - 1) + 1 by omega, pow_succ']; simp [Nat.add_sub_cancel_left], ← pow_add]
      rw [show (n - j) + (3 * j) = (n - 3 * j - 1) + (2 * j + 1) + j + 2 * j by omega]
      rw [pow_add (-1 : ℚ) _ (2 * j), pow_mul]; norm_num
    have hmul_pow := congr_arg (fun z => x ^ ((n ^ 2 - n - 2) + e1 + e2 + e3) * z) hev_inv
    have hLHS : x ^ ((n ^ 2 - n - 2) + e1 + e2 + e3) *
        ((polyE_P n j).eval₂ (Int.castRingHom ℚ) x⁻¹ *
          (qPoch 1 (n - 3 * j - 1)).eval₂ (Int.castRingHom ℚ) x⁻¹ *
          (qPoch 3 (2 * j + 1)).eval₂ (Int.castRingHom ℚ) x⁻¹ *
          (qPoch 3 j).eval₂ (Int.castRingHom ℚ) x⁻¹) =
        x ^ (n ^ 2 - n - 2) * (polyE_P n j).eval₂ (Int.castRingHom ℚ) x⁻¹ *
        ((-1 : ℚ) ^ (n - 3 * j - 1) * (-1) ^ (2 * j + 1) * (-1) ^ j) *
        ((qPoch 1 (n - 3 * j - 1)).eval₂ (Int.castRingHom ℚ) x *
         (qPoch 3 (2 * j + 1)).eval₂ (Int.castRingHom ℚ) x *
         (qPoch 3 j).eval₂ (Int.castRingHom ℚ) x) := by
      have q1 := qPoch_eval_inv 1 (n - 3 * j - 1) x hxne
      have q2 := qPoch_eval_inv 3 (2 * j + 1) x hxne
      have q3 := qPoch_eval_inv 3 j x hxne
      calc _ = (x ^ (n ^ 2 - n - 2) * (polyE_P n j).eval₂ (Int.castRingHom ℚ) x⁻¹) *
              (x ^ e1 * (qPoch 1 (n - 3 * j - 1)).eval₂ (Int.castRingHom ℚ) x⁻¹) *
              (x ^ e2 * (qPoch 3 (2 * j + 1)).eval₂ (Int.castRingHom ℚ) x⁻¹) *
              (x ^ e3 * (qPoch 3 j).eval₂ (Int.castRingHom ℚ) x⁻¹) := by simp only [pow_add]; ring
        _ = _ := by rw [q1, q2, q3]; ring
    have hRHS : x ^ ((n ^ 2 - n - 2) + e1 + e2 + e3) *
        ((x⁻¹) ^ (3 * j * j + 3 * j) * (1 - x⁻¹) *
          (qPoch 3 (n - j - 1)).eval₂ (Int.castRingHom ℚ) x⁻¹ *
          (qPoch 1 (3 * j)).eval₂ (Int.castRingHom ℚ) x⁻¹) =
        ((-1 : ℚ) * (-1) ^ (n - j - 1) * (-1) ^ (3 * j)) *
        (x ^ (3 * j) * (x ^ (3 * j * j + 3 * j) * (1 - x) *
          (qPoch 3 (n - j - 1)).eval₂ (Int.castRingHom ℚ) x *
          (qPoch 1 (3 * j)).eval₂ (Int.castRingHom ℚ) x)) := by
      rw [hdeg_eq]; simp only [pow_add, pow_one]
      have q4 := qPoch_eval_inv 3 (n - j - 1) x hxne
      have q5 := qPoch_eval_inv 1 (3 * j) x hxne
      have hxx : x ^ (3 * j * j + 3 * j) * (x⁻¹) ^ (3 * j * j + 3 * j) = 1 := by
        rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hxne)]
      have hx1 : x * (1 - x⁻¹) = -(1 - x) := by field_simp [hxne]; ring
      have h63 : x ^ (3 * j * j + 6 * j) = x ^ (3 * j) * x ^ (3 * j * j + 3 * j) := by
        rw [← pow_add]; congr 1; ring
      calc _ = x ^ (3 * j * j + 6 * j) *
              (x ^ (3 * j * j + 3 * j) * (x⁻¹) ^ (3 * j * j + 3 * j)) *
              (x * (1 - x⁻¹)) *
              (x ^ e4 * (qPoch 3 (n - j - 1)).eval₂ (Int.castRingHom ℚ) x⁻¹) *
              (x ^ e5 * (qPoch 1 (3 * j)).eval₂ (Int.castRingHom ℚ) x⁻¹) := by ring
        _ = _ := by rw [hxx, hx1, q4, q5, h63]; ring
    rw [hLHS, hRHS, hsgn] at hmul_pow
    have hsgn_ne : (-1 : ℚ) * (-1) ^ (n - j - 1) * (-1) ^ (3 * j) ≠ 0 := by positivity
    have hden_ne : (qPoch 1 (n - 3 * j - 1)).eval₂ (Int.castRingHom ℚ) x *
        (qPoch 3 (2 * j + 1)).eval₂ (Int.castRingHom ℚ) x *
        (qPoch 3 j).eval₂ (Int.castRingHom ℚ) x ≠ 0 :=
      mul_ne_zero (mul_ne_zero (qPoch_eval_ne_zero_of_one_lt 1 _ one_pos x hx)
        (qPoch_eval_ne_zero_of_one_lt 3 _ (by norm_num) x hx))
        (qPoch_eval_ne_zero_of_one_lt 3 _ (by norm_num) x hx)
    have hval : x ^ (n ^ 2 - n - 2) * (polyE_P n j).eval₂ (Int.castRingHom ℚ) x⁻¹ *
        ((qPoch 1 (n - 3 * j - 1)).eval₂ (Int.castRingHom ℚ) x *
         (qPoch 3 (2 * j + 1)).eval₂ (Int.castRingHom ℚ) x *
         (qPoch 3 j).eval₂ (Int.castRingHom ℚ) x) =
        x ^ (3 * j) * (x ^ (3 * j * j + 3 * j) * (1 - x) *
          (qPoch 3 (n - j - 1)).eval₂ (Int.castRingHom ℚ) x *
          (qPoch 1 (3 * j)).eval₂ (Int.castRingHom ℚ) x) :=
      mul_left_cancel₀ hsgn_ne (by
        calc _ = x ^ (n ^ 2 - n - 2) * (polyE_P n j).eval₂ (Int.castRingHom ℚ) x⁻¹ *
                ((-1 : ℚ) * (-1) ^ (n - j - 1) * (-1) ^ (3 * j)) *
                ((qPoch 1 (n - 3 * j - 1)).eval₂ (Int.castRingHom ℚ) x *
                 (qPoch 3 (2 * j + 1)).eval₂ (Int.castRingHom ℚ) x *
                 (qPoch 3 j).eval₂ (Int.castRingHom ℚ) x) := by ring
          _ = ((-1 : ℚ) * (-1) ^ (n - j - 1) * (-1) ^ (3 * j)) *
                (x ^ (3 * j) * (x ^ (3 * j * j + 3 * j) * (1 - x) *
                  (qPoch 3 (n - j - 1)).eval₂ (Int.castRingHom ℚ) x *
                  (qPoch 1 (3 * j)).eval₂ (Int.castRingHom ℚ) x)) := hmul_pow)
    rw [polyE_P_eval_eq n j h1 x hx, mul_div_assoc', eq_div_iff hden_ne]
    exact hval
  · by_cases h2 : n = 3 * j + 1
    · have hj_pos : 1 ≤ j := by omega
      rw [polyE_P, polyF_P, if_neg h1, if_pos h2, if_neg h1, if_pos ⟨h2, by nlinarith⟩]
      set P := ∏ k ∈ (Finset.Icc 1 (3 * j)).filter (fun k => ¬ 3 ∣ k), (1 - (Polynomial.X : Polynomial ℤ) ^ k)
      have hD := qPoch1_mul_qPoch3_div_eq (3 * j) 0 (Nat.zero_le _)
      simp only [Nat.zero_div, qPoch_zero, mul_one, show 3 * j / 3 = j by omega, zero_add] at hD
      have hP_inv : x ^ (3 * j * j) * P.eval₂ (Int.castRingHom ℚ) x⁻¹ = P.eval₂ (Int.castRingHom ℚ) x := by
        have h1' := congr_arg (Polynomial.eval₂ (Int.castRingHom ℚ) x⁻¹) hD
        rw [Polynomial.eval₂_mul] at h1'
        have hmul_p := congr_arg (fun z => x ^ (3 * j * j + 3 * (j * (j + 1) / 2)) * z) h1'
        have hdeg : 3 * j * j + 3 * (j * (j + 1) / 2) = 1 * ((3 * j) * (3 * j + 1) / 2) := by
          have ht1 := tri_eq (3 * j); have ht2 := tri_eq j; nlinarith
        have q1 := qPoch_eval_inv 1 (3 * j) x hxne
        have q2 := qPoch_eval_inv 3 j x hxne
        have hsgn : (-1 : ℚ) ^ (3 * j) = (-1 : ℚ) ^ j := by
          rw [show 3 * j = j + 2 * j by ring, pow_add, pow_mul]; norm_num
        rw [hdeg, q1, hsgn] at hmul_p
        have hR : x ^ (1 * ((3 * j) * (3 * j + 1) / 2)) *
            ((qPoch 3 j).eval₂ (Int.castRingHom ℚ) x⁻¹ * P.eval₂ (Int.castRingHom ℚ) x⁻¹) =
            (-1 : ℚ) ^ j * (qPoch 3 j).eval₂ (Int.castRingHom ℚ) x *
              (x ^ (3 * j * j) * P.eval₂ (Int.castRingHom ℚ) x⁻¹) := by
          rw [← hdeg, pow_add]; calc _ = (x ^ (3 * (j * (j + 1) / 2)) * (qPoch 3 j).eval₂ (Int.castRingHom ℚ) x⁻¹) *
              (x ^ (3 * j * j) * P.eval₂ (Int.castRingHom ℚ) x⁻¹) := by ring
            _ = _ := by rw [q2]
        rw [hR] at hmul_p
        have h2' := congr_arg (Polynomial.eval₂ (Int.castRingHom ℚ) x) hD
        rw [Polynomial.eval₂_mul] at h2'
        rw [h2'] at hmul_p
        exact mul_left_cancel₀
          (mul_ne_zero (pow_ne_zero j (by norm_num : (-1 : ℚ) ≠ 0)) (qPoch_eval_ne_zero_of_one_lt 3 j (by norm_num) x hx))
          (by simpa only [P, mul_assoc] using hmul_p.symm)
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
      have hsub : (n ^ 2 - n - 2) = (3 * j * j - 2) + 3 * j * j + (3 * j * j + 3 * j) := by
        rw [h2]; have hsq : (3 * j + 1) ^ 2 = 9 * j * j + 6 * j + 1 := by ring
        have h9 : 9 * j * j = 3 * (3 * j * j) := by ring
        have h2j : 2 ≤ 3 * j * j := by nlinarith
        omega
      rw [hsub, pow_add, pow_add]
      have hxx : x ^ (3 * j * j + 3 * j) * (x⁻¹) ^ (3 * j * j + 3 * j) = 1 := by
        rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hxne)]
      calc x ^ (3 * j * j - 2) * x ^ (3 * j * j) * x ^ (3 * j * j + 3 * j) *
            ((x⁻¹) ^ (3 * j * j + 3 * j) * P.eval₂ (Int.castRingHom ℚ) x⁻¹)
          = x ^ (3 * j * j - 2) * (x ^ (3 * j * j + 3 * j) * (x⁻¹) ^ (3 * j * j + 3 * j)) *
            (x ^ (3 * j * j) * P.eval₂ (Int.castRingHom ℚ) x⁻¹) := by ring
        _ = x ^ (3 * j * j - 2) * P.eval₂ (Int.castRingHom ℚ) x := by rw [hxx, mul_one, hP_inv]
    · rw [polyE_P, polyF_P, if_neg h1, if_neg h2, if_neg h1, if_neg (by intro h; exact h2 h.1)]; simp
lemma polyDEF_sum_natDegree_le (n : ℕ) (hn : 2 ≤ n) :
    (polyD_sum n).natDegree ≤ n ^ 2 - n - 2 ∧
    (polyE_sum n).natDegree ≤ n ^ 2 - n - 2 ∧
    (polyF_sum n).natDegree ≤ n ^ 2 - n - 2 :=
  ⟨le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j _ => polyD_P_natDegree_le n j hn),
   le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j _ => (polyEF_P_natDegree_le n j hn).1),
   le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j _ => (polyEF_P_natDegree_le n j hn).2)⟩
lemma polyD_sum_palindromic (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : m ≤ n ^ 2 - n - 2) :
    (polyD_sum n).coeff m = (polyD_sum n).coeff (n ^ 2 - n - 2 - m) := by
  simp only [polyD_sum, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun j _ => polyD_P_palindromic n j hn m hm
lemma polyEF_sum_reciprocal (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : m ≤ n ^ 2 - n - 2) :
    (polyE_sum n).coeff m = (polyF_sum n).coeff (n ^ 2 - n - 2 - m) := by
  simp only [polyE_sum, polyF_sum, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun j _ => polyEF_P_reciprocal n j hn m hm
private noncomputable def tildeD (n j : ℕ) (r : ℝ) : ℝ :=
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
private noncomputable def tildeE (n j : ℕ) (r : ℝ) : ℝ :=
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
private noncomputable def tildeF (n j : ℕ) (r : ℝ) : ℝ :=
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
lemma integral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
    if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp; ring
  · rw [if_neg hk]
    have hc : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hderiv : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) / ((k : ℂ) * Complex.I))
        (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ
      have h1 : HasDerivAt (fun t : ℝ => (k : ℂ) * (t : ℂ) * Complex.I) ((k : ℂ) * Complex.I) θ := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((Complex.ofRealCLM.hasDerivAt).const_mul ((k : ℂ) * Complex.I))
      have h2 := h1.cexp.div_const ((k : ℂ) * Complex.I)
      simpa [mul_div_cancel_right₀ _ hc] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
      ((by continuity : Continuous (fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))).intervalIntegrable _ _)]
    have heq : Complex.exp ((k : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp ((k : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) :=
      Complex.exp_eq_exp_iff_exists_int.mpr ⟨k, by push_cast; ring⟩
    rw [heq, sub_self]
theorem coeff_eq_circle_integral (p : Polynomial ℤ) (r : ℝ) (hr : 0 < r) (m : ℕ) :
    (p.coeff m : ℝ) = r ^ (-(m : ℤ)) / (2 * Real.pi) *
      ∫ θ in (-Real.pi)..Real.pi,
        (p.eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)).re := by
  have hint : ∀ k : ℕ,
      ∫ θ in (-Real.pi)..Real.pi,
        ((p.coeff k : ℂ) * (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k *
          Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I))) =
      if k = m then (p.coeff m : ℂ) * (r : ℂ) ^ m * (2 * Real.pi : ℂ) else 0 := by
    intro k
    have hrew : ∀ θ : ℝ,
        (p.coeff k : ℂ) * (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k *
          Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)) =
        ((p.coeff k : ℂ) * (r : ℂ) ^ k) * Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      intro θ
      rw [mul_pow, ← Complex.exp_nat_mul]
      have he : Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I)) * Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) =
          Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (p.coeff k : ℂ) * (r : ℂ) ^ k * he
    simp_rw [hrew, intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    by_cases hkm : k = m
    · subst hkm; simp
    · rw [if_neg (by omega), if_neg hkm, mul_zero]
  have hsum : ∫ θ in (-Real.pi)..Real.pi,
        p.eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) =
      (p.coeff m : ℂ) * (r : ℂ) ^ m * (2 * Real.pi : ℂ) := by
    have heq_f : ∀ θ : ℝ,
        p.eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I) =
        ∑ k ∈ Finset.range (max p.natDegree m + 1),
          (p.coeff k : ℂ) * (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k *
            Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)) := by
      intro θ
      rw [Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℂ) (by omega : p.natDegree < max p.natDegree m + 1),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by simp [mul_assoc]
    simp_rw [heq_f]
    rw [intervalIntegral.integral_finsetSum fun k _ => (by continuity : Continuous _).intervalIntegrable _ _]
    simp_rw [hint]
    rw [Finset.sum_ite_eq' _ m]
    exact by simp [Finset.mem_range.mpr (by omega : m < max p.natDegree m + 1)]
  have hre : ∫ θ in (-Real.pi)..Real.pi,
        (p.eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)).re =
      (p.coeff m : ℝ) * r ^ m * (2 * Real.pi) := by
    have := congr_arg Complex.re hsum
    have hcont : Continuous (fun θ : ℝ => p.eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)) := by
      simp only [Polynomial.eval₂_eq_sum_range]
      exact (continuous_finset_sum _ fun k _ => by continuity).mul (by continuity)
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable (-Real.pi) Real.pi)
    rw [show (Complex.reCLM : ℂ → ℝ) = Complex.re from rfl] at hcomm
    rw [hcomm, this]
    simp [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hre]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hrm : r ^ (-(m : ℤ)) * r ^ m = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m hr.ne')]
  calc (p.coeff m : ℝ) = (p.coeff m : ℝ) * (r ^ (-(m : ℤ)) * r ^ m) := by rw [hrm, mul_one]
    _ = r ^ (-(m : ℤ)) / (2 * Real.pi) * ((p.coeff m : ℝ) * r ^ m * (2 * Real.pi)) := by field_simp [hpi]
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
lemma norm_polyD_P_le_tildeD (n j : ℕ) (r : ℝ) (hr : 0 ≤ r) (θ : ℝ) :
    ‖(polyD_P n j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
    tildeD n j r := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz : ‖z‖ = r := by simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]
  by_cases h1 : 3 * j + 1 < n
  · by_cases h2 : 6 * j + 2 ≤ n
    · refine le_trans (norm_polyD_P_le_tildeD_prod n j r hr θ h2) ?_
      have hprod_le1 : ∏ m ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
          (‖1 + z ^ m + z ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) ≤ 1 := by
        refine Finset.prod_le_one (fun m _ => div_nonneg (norm_nonneg _) (by positivity)) fun m _ => ?_
        rw [div_le_one (by positivity)]
        calc ‖1 + z ^ m + z ^ (2 * m)‖ ≤ ‖1 + z ^ m‖ + ‖z ^ (2 * m)‖ := norm_add_le _ _
          _ ≤ 1 + ‖z ^ m‖ + ‖z ^ (2 * m)‖ := by gcongr; simpa using norm_add_le (1 : ℂ) (z ^ m)
          _ = 1 + r ^ m + r ^ (2 * m) := by simp [norm_pow, hz]
      have ht_nn : 0 ≤ tildeD n j r := by
        rw [tildeD, if_pos h1, if_pos h2]
        refine mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr _)
          (Finset.prod_nonneg fun _ _ => by positivity)) ?_)
          (Finset.prod_nonneg fun _ _ => by positivity)
        rw [Polynomial.eval₂_eq_sum]
        refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (pow_nonneg hr _)
        simp only [eq_intCast]
        exact_mod_cast poly_comp_X3_coeff_nn (qBinom (3 * j + 1) j) (qBinom_coeff_nonneg _ _) k
      calc tildeD n j r * _ ≤ tildeD n j r * 1 := mul_le_mul_of_nonneg_left hprod_le1 ht_nn
        _ = tildeD n j r := mul_one _
    · rw [polyD_P, tildeD, if_pos h1, if_neg h2, if_pos h1, if_neg h2]
      dsimp only
      set K := (n - 1) / 3
      have hqB_nn : ∀ k, 0 ≤ ((qBinom (K + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3)).coeff k :=
        poly_comp_X3_coeff_nn _ (qBinom_coeff_nonneg _ _)
      have hqB_le := norm_eval_nonneg_le _ hqB_nn r hr θ
      simp only [Polynomial.eval₂_mul, eval₂_prod_int, Polynomial.eval₂_sub, Polynomial.eval₂_one,
        Polynomial.eval₂_X_pow, norm_mul, norm_prod, norm_pow, hz]
      have hp1 : ∏ k ∈ Finset.Icc (K + j + 2) (n - j - 1), ‖1 - z ^ (3 * k)‖ ≤
          ∏ k ∈ Finset.Icc (K + j + 2) (n - j - 1), (1 + r ^ (3 * k)) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => norm_one_sub_pow_le r hr θ (3 * k))
      have hp2 : ∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), ‖1 - z ^ k‖ ≤
          ∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => norm_one_sub_pow_le r hr θ k)
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hqB_le (pow_nonneg hr _)) hp1
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg (pow_nonneg hr _) (le_trans (norm_nonneg _) hqB_le))) hp2
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg (mul_nonneg (pow_nonneg hr _) (le_trans (norm_nonneg _) hqB_le))
          (Finset.prod_nonneg fun _ _ => by positivity))
  · rw [polyD_P, tildeD, if_neg h1, if_neg h1]; simp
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
lemma norm_polyE_P_le_tildeE (n j : ℕ) (r : ℝ) (hr : 0 ≤ r) (θ : ℝ) :
    ‖(polyE_P n j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
    tildeE n j r := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz : ‖z‖ = r := by simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]
  by_cases h1 : 3 * j + 1 < n
  · by_cases h2 : 6 * j + 2 ≤ n
    · refine le_trans (norm_polyE_P_le_tildeE_prod n j r hr θ h2) ?_
      have hprod_le1 : ∏ m ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1),
          (‖1 + z ^ m + z ^ (2 * m)‖ / (1 + r ^ m + r ^ (2 * m))) ≤ 1 := by
        refine Finset.prod_le_one (fun m _ => div_nonneg (norm_nonneg _) (by positivity)) fun m _ => ?_
        rw [div_le_one (by positivity)]
        calc ‖1 + z ^ m + z ^ (2 * m)‖ ≤ ‖1 + z ^ m‖ + ‖z ^ (2 * m)‖ := norm_add_le _ _
          _ ≤ 1 + ‖z ^ m‖ + ‖z ^ (2 * m)‖ := by gcongr; simpa using norm_add_le (1 : ℂ) (z ^ m)
          _ = 1 + r ^ m + r ^ (2 * m) := by simp [norm_pow, hz]
      have ht_nn : 0 ≤ tildeE n j r := by
        rw [tildeE, if_pos h1, if_pos h2]
        refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr _)
          (Finset.prod_nonneg fun _ _ => by positivity)) ?_)
          (Finset.sum_nonneg fun _ _ => pow_nonneg hr _))
          (Finset.prod_nonneg fun _ _ => by positivity)
        rw [Polynomial.eval₂_eq_sum]
        refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (pow_nonneg hr _)
        simp only [eq_intCast]
        exact_mod_cast poly_comp_X3_coeff_nn (qFC j) (qFC_coeff_nonneg j) k
      calc tildeE n j r * _ ≤ tildeE n j r * 1 := mul_le_mul_of_nonneg_left hprod_le1 ht_nn
        _ = tildeE n j r := mul_one _
    · rw [polyE_P, tildeE, if_pos h1, if_neg h2, if_pos h1, if_neg h2]; dsimp only
      set K := (n - 1) / 3
      have hqB_nn : ∀ k, 0 ≤ ((qBinom (K + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3)).coeff k :=
        poly_comp_X3_coeff_nn _ (qBinom_coeff_nonneg _ _)
      have hqB_le := norm_eval_nonneg_le _ hqB_nn r hr θ
      simp only [Polynomial.eval₂_mul, eval₂_prod_int, Polynomial.eval₂_sub, Polynomial.eval₂_one,
        Polynomial.eval₂_X, Polynomial.eval₂_X_pow, norm_mul, norm_prod, norm_pow, hz]
      have h1r : ‖1 - z‖ ≤ 1 + r := le_trans (norm_sub_le _ _) (by simp [hz])
      have hp1 : ∏ k ∈ Finset.Icc (K + j + 2) (n - j - 1), ‖1 - z ^ (3 * k)‖ ≤
          ∏ k ∈ Finset.Icc (K + j + 2) (n - j - 1), (1 + r ^ (3 * k)) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => norm_one_sub_pow_le r hr θ (3 * k))
      have hp2 : ∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬ 3 ∣ k), ‖1 - z ^ k‖ ≤
          ∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => norm_one_sub_pow_le r hr θ k)
      have hqb0 := le_trans (norm_nonneg _) hqB_le
      exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hqB_le (pow_nonneg hr _)) h1r
        (norm_nonneg _) (mul_nonneg (pow_nonneg hr _) hqb0)) hp1
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg (mul_nonneg (pow_nonneg hr _) hqb0) (by positivity))) hp2
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr _) hqb0) (by positivity))
          (Finset.prod_nonneg fun _ _ => by positivity))
  · by_cases h2 : n = 3 * j + 1
    · rw [polyE_P, tildeE, if_neg h1, if_pos h2, if_neg h1, if_pos h2]
      simp only [Polynomial.eval₂_mul, eval₂_prod_int, Polynomial.eval₂_sub, Polynomial.eval₂_one,
        Polynomial.eval₂_X_pow, norm_mul, norm_prod, norm_pow, hz]
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun k _ => norm_one_sub_pow_le r hr θ k)) (pow_nonneg hr _)
    · rw [polyE_P, tildeE, if_neg h1, if_neg h2, if_neg h1, if_neg h2]; simp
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
lemma norm_polyF_P_le_tildeF (n j : ℕ) (r : ℝ) (hr : 0 ≤ r) (θ : ℝ) :
    ‖(polyF_P n j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
    tildeF n j r := by
  set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz : ‖z‖ = r := by simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]
  by_cases h1 : 3 * j + 1 < n
  · rw [polyF_P, tildeF, if_pos h1, if_pos h1, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
      norm_mul, norm_pow, hz]
    exact mul_le_mul_of_nonneg_left (norm_polyE_P_le_tildeE n j r hr θ) (pow_nonneg hr _)
  · by_cases h2 : n = 3 * j + 1 ∧ 2 ≤ 3 * j * j
    · rw [polyF_P, tildeF, if_neg h1, if_pos h2, if_neg h1, if_pos h2]
      simp only [Polynomial.eval₂_mul, eval₂_prod_int, Polynomial.eval₂_sub, Polynomial.eval₂_one,
        Polynomial.eval₂_X_pow, norm_mul, norm_prod, norm_pow, hz]
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun k _ => norm_one_sub_pow_le r hr θ k)) (pow_nonneg hr _)
    · rw [polyF_P, tildeF, if_neg h1, if_neg h2, if_neg h1, if_neg h2]; simp
end

section
open scoped BigOperators Real
open Polynomial Finset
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
end

section
open scoped BigOperators Real
open Finset
private def powSum (m n : ℕ) (r : ℝ) : ℝ := ∑ k ∈ Icc 1 n, (k : ℝ) ^ m * r ^ k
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
open Real
private noncomputable def alpha : ℝ := 2 / √3
lemma alpha_pos : 0 < alpha := by dsimp [alpha]; positivity
lemma alpha_lt : alpha < 1.15471 := by
  dsimp [alpha]; rw [div_lt_iff₀ (by positivity)]
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sqrt_nonneg 3]
lemma alpha_gt : 1.1547 < alpha := by
  dsimp [alpha]; rw [lt_div_iff₀ (by positivity)]
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sqrt_nonneg 3]
private noncomputable def r0 (n : ℕ) : ℝ := exp (-√(alpha / n))
private noncomputable def theta0 (n : ℕ) (r : ℝ) : ℝ :=
  if r < 1 then (1 - r) / (3 * (1 - r ^ n)) else 1 / (3 * n)
private def j0 (n : ℕ) : ℕ := Nat.log 2 n
private noncomputable def lam (n : ℕ) (r : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 n, r ^ k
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
private noncomputable def f_P (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * (2 * r ^ (2 * k) + r ^ k) / (1 + r ^ k + r ^ (2 * k))
private noncomputable def g_P (n : ℕ) (r : ℝ) : ℝ :=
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
open Polynomial Finset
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
end

section
open Real Complex MeasureTheory Filter Topology
set_option maxHeartbeats 400000 in
private lemma polyDEF_coeff_nonneg_mid (hH2 : OMA.R_mo_29233_R1_H2_R1.H2) (hH3 : OMA.R_mo_29233_R1_H2_R1.H3) (hH4 : OMA.R_mo_29233_R1_H2_R1.H4) {n m : ℕ} (hn : 7000 < n) (hm1 : n ≤ m)
    (hm2 : 2 * m ≤ n ^ 2 - n - 2) :
    0 ≤ (polyD_sum n).coeff m ∧ 0 ≤ (polyE_sum n).coeff m ∧ 0 ≤ (polyF_sum n).coeff m := by
  have hr_pick : ∃ r : ℝ, r0 n < r ∧ r < 1 ∧ |f_P n r - (m : ℝ)| * theta0 n r < 0.001 := by
    by_cases hlt : 2 * m < n ^ 2 - n - 2
    · obtain ⟨r, hr0, hr1, hsad⟩ := exists_saddle (by omega) hm1 hm2
      have hr_lt1 : r < 1 := by
        refine lt_of_le_of_ne hr1 fun heq => ?_
        rw [heq, f_P_one (by omega)] at hsad
        have hnat : 2 * m = n ^ 2 - n - 2 := by
          have : (2 : ℝ) * m = ((n ^ 2 - n - 2 : ℕ) : ℝ) := by linarith
          exact_mod_cast this
        omega
      exact ⟨r, hr0, hr_lt1, by rw [hsad, sub_self, abs_zero, zero_mul]; norm_num⟩
    · have hmid : 2 * m = n ^ 2 - n - 2 := by omega
      have hf1 : f_P n 1 = (m : ℝ) := by
        rw [f_P_one (by omega)]
        have : ((n ^ 2 - n - 2 : ℕ) : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hmid.symm
        linarith
      have hcont : ContinuousAt (f_P n) 1 :=
        (f_P_hasDerivAt n (by norm_num : (0 : ℝ) < 1)).continuousAt
      obtain ⟨δ', hδ', hball'⟩ := Metric.continuousAt_iff.mp hcont 0.001 (by norm_num)
      set r' : ℝ := max ((r0 n + 1) / 2) (1 - δ' / 2)
      have hr0' : r0 n < r' := lt_of_lt_of_le (by linarith [r0_lt_one (by omega : 1 ≤ n)]) (le_max_left _ _)
      have hr1' : r' < 1 := max_lt (by linarith [r0_lt_one (by omega : 1 ≤ n)]) (by linarith)
      have hrp' : 0 < r' := lt_trans (r0_pos n) hr0'
      have hd' : |f_P n r' - (m : ℝ)| < 0.001 := by
        have hdist : dist r' 1 < δ' := by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [le_max_right ((r0 n + 1) / 2) (1 - δ' / 2)]
        have := hball' hdist; rwa [hf1, Real.dist_eq] at this
      have hθ1 : theta0 n r' ≤ 1 := by
        rw [theta0_eq_div_lam (by omega) hrp' hr1'.le, div_le_one (by have := lam_pos (by omega : 1 ≤ n) hrp'; positivity)]
        linarith [lam_gt_77 hn hr0']
      exact ⟨r', hr0', hr1', by nlinarith [show 0 < theta0 n r' by rw [theta0_eq_div_lam (by omega) hrp' hr1'.le]; exact div_pos hrp' (mul_pos (by norm_num) (lam_pos (by omega) hrp'))]⟩
  have hj0_ub_fn : ∀ k : ℕ, 7000 < k → 6 * j0 k + 2 ≤ k := fun k hk => by
    have hpow : 2 ^ j0 k ≤ k := Nat.pow_log_le_self 2 (by omega)
    have h1 : ∀ t : ℕ, 12 ≤ t → 6 * t + 2 ≤ 2 ^ t := fun t ht => by
      induction t, ht using Nat.le_induction with
      | base => norm_num
      | succ s hs ih =>
        have h2s : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
        omega
    have h12 : 12 ≤ j0 k := by
      have : Nat.log 2 4096 ≤ Nat.log 2 k := Nat.log_mono_right (by omega)
      have : Nat.log 2 4096 = 12 := by decide
      dsimp [j0]; omega
    exact le_trans (h1 _ h12) hpow
  have h2_all : ∀ k, 7000 < k → ∀ r' : ℝ, r0 k < r' → r' < 1 →
      let t0 := theta0 k r'; let f := f_P k r'; let g := g_P k r'; let P0 := (polyD_P k 0).eval₂ (Int.castRingHom ℝ) r'
      ‖(√(g / (2 * π)) : ℂ) * (∫ θ in (-t0)..t0, ((polyD_P k 0).eval₂ (Int.castRingHom ℂ) ((r' : ℂ) * Complex.exp (θ * I)) / (P0 : ℂ)) * Complex.exp (-(f : ℂ) * θ * I)) - 1‖ < 0.5621 ∧
      √(g / (2 * π)) * (∫ θ in (-t0)..t0, ‖(polyD_P k 0).eval₂ (Int.castRingHom ℂ) ((r' : ℂ) * Complex.exp (θ * I))‖ / P0) < 1.0492 ∧
      (∑ j ∈ Finset.Icc 1 (j0 k), √(g / (2 * π)) * ∫ θ in (-t0)..t0, ‖(polyD_P k j).eval₂ (Int.castRingHom ℂ) ((r' : ℂ) * Complex.exp (θ * I))‖ / P0) < 0.1953 ∧
      (∑ j ∈ Finset.Icc 1 (j0 k), √(g / (2 * π)) * ∫ θ in (-t0)..t0, ‖(polyE_P k j).eval₂ (Int.castRingHom ℂ) ((r' : ℂ) * Complex.exp (θ * I))‖ / P0) < 0.0454 ∧
      (∑ j ∈ Finset.Icc 1 (j0 k), √(g / (2 * π)) * ∫ θ in (-t0)..t0, ‖(polyF_P k j).eval₂ (Int.castRingHom ℂ) ((r' : ℂ) * Complex.exp (θ * I))‖ / P0) < 0.0443 := fun k hk r' hr0' hr1' => by
    have ht := hH2 k hk r' hr0' hr1'
    have hj0_u := hj0_ub_fn k hk
    dsimp only [j0] at hj0_u
    have ht0 : theta0 k r' = (1 - r') / (3 * (1 - r' ^ k)) := by simp [theta0, hr1']
    have hpD : ∀ j ≤ Nat.log 2 k,
        (Polynomial.X ^ (3 * j * j + 3 * j) * (∏ i ∈ Finset.Icc (3 * j + 2) (k - 3 * j - 1), (1 + Polynomial.X ^ i + Polynomial.X ^ (2 * i))) * (∏ i ∈ Finset.Icc (k - 3 * j) (k - j - 1), (1 - Polynomial.X ^ (3 * i)))) * (qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) = polyD_P k j := fun j hj => by
      rw [polyD_P, if_pos (by omega), if_pos (by omega)]; ring
    have hpE : ∀ j ≤ Nat.log 2 k,
        (Polynomial.X ^ (3 * j * j + 3 * j) * (∏ i ∈ Finset.Icc (3 * j + 2) (k - 3 * j - 1), (1 + Polynomial.X ^ i + Polynomial.X ^ (2 * i))) * (∏ i ∈ Finset.Icc (k - 3 * j) (k - j - 1), (1 - Polynomial.X ^ (3 * i)))) * (((Polynomial.X - 1) * qBinom (3 * j + 1) j) /ₘ (Polynomial.X ^ (3 * j + 1) - 1)).comp (Polynomial.X ^ 3) * qCyc j = polyE_P k j := fun j hj => by
      rw [polyE_P, if_pos (by omega), if_pos (by omega), qFC]; ring
    have hpF : ∀ j ≤ Nat.log 2 k, Polynomial.X ^ (3 * j) * polyE_P k j = polyF_P k j := fun j hj => by
      rw [polyF_P, if_pos (by omega)]
    rw [ht0]
    dsimp only [f_P, g_P, j0, qCyc] at ht hpD hpE hpF ⊢
    rw [qB_fn_eq] at ht
    have hqm : ∀ a b : ℕ, (match b with | 0 => 1 | i + 1 => qBinom a (i + 1) + (Polynomial.X : Polynomial ℤ) ^ (a - i) * qBinom a i) = qBinom (a + 1) b := fun a b => by cases b <;> rfl
    have hq10 : (1 : Polynomial ℤ) = qBinom 1 0 := rfl
    simp only [hqm] at ht
    have ht1 := ht.1; have ht2 := ht.2.1; have ht3 := ht.2.2.1; have ht4 := ht.2.2.2.1; have ht5 := ht.2.2.2.2
    have h0D := hpD 0 (Nat.zero_le _)
    have h0D' : (Polynomial.X ^ (3 * 0 * 0 + 3 * 0) * (∏ i ∈ Finset.Icc (3 * 0 + 2) (k - 3 * 0 - 1), (1 + Polynomial.X ^ i + Polynomial.X ^ (2 * i))) * (∏ i ∈ Finset.Icc (k - 3 * 0) (k - 0 - 1), (1 - Polynomial.X ^ (3 * i)))) * (1 : Polynomial ℤ).comp (Polynomial.X ^ 3) = polyD_P k 0 := by rw [hq10]; exact h0D
    have hpD_sum : ∀ j ∈ Finset.Icc 1 (Nat.log 2 k), polyD_P k j = _ := fun j hj => (hpD j (Finset.mem_Icc.mp hj).2).symm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine lt_of_eq_of_lt ?_ ht1; simp only [h0D']
    · refine lt_of_eq_of_lt ?_ ht2; simp only [h0D']
    · refine lt_of_eq_of_lt ?_ ht3; simp only [h0D']; refine Finset.sum_congr rfl fun j hj => ?_; simp only [hpD j (Finset.mem_Icc.mp hj).2]
    · refine lt_of_eq_of_lt ?_ ht4; simp only [h0D']; refine Finset.sum_congr rfl fun j hj => ?_; simp only [hpE j (Finset.mem_Icc.mp hj).2]
    · refine lt_of_eq_of_lt ?_ ht5; simp only [h0D']; refine Finset.sum_congr rfl fun j hj => ?_; simp only [← hpF j (Finset.mem_Icc.mp hj).2, hpE j (Finset.mem_Icc.mp hj).2]
  have h2_main := fun k hk r' hr0' hr1' => (h2_all k hk r' hr0' hr1').1
  have h2_peak2 := fun k hk r' hr0' hr1' => (h2_all k hk r' hr0' hr1').2.1
  have h2_peak := fun k hk r' hr0' hr1' => (h2_all k hk r' hr0' hr1').2.2
  have h3_large : ∀ k, 7000 < k → ∀ r' : ℝ, r0 k < r' → r' < 1 →
      let g := g_P k r'
      (√(2 * π * g) * ∑ j ∈ Finset.Icc (j0 k + 1) (k / 3), tildeD k j r' / tildeD k 0 r' < 0.004) ∧
      (√(2 * π * g) * ∑ j ∈ Finset.Icc (j0 k + 1) (k / 3), tildeE k j r' / tildeE k 0 r' < 0.013) ∧
      (√(2 * π * g) * ∑ j ∈ Finset.Icc (j0 k + 1) (k / 3), tildeF k j r' / tildeF k 0 r' < 0.013) := fun k hk r' hr0' hr1' => by
    have hrp' : 0 < r' := lt_trans (r0_pos k) hr0'
    have ht := hH3 k hk r' hr0' hr1'
    have h0D : tildeD k 0 r' = ∏ i ∈ Finset.Icc 2 (k - 1), (1 + r' ^ i + r' ^ (2 * i)) := by
      rw [tildeD, if_pos (by omega), if_pos (by omega)]
      simp [qBinom, Finset.Icc_eq_empty (by omega : ¬ k ≤ k - 1)]
    have h0E : tildeE k 0 r' = tildeD k 0 r' := by
      rw [tildeE, tildeD, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      simp [qFC_comp_X3_evalR 0 hrp' hr1']
      norm_num [Finset.sum_range_succ, qPoch_evalR, Finset.prod_Icc_succ_top]
      left; rw [div_self (sub_pos.mpr (pow_lt_one₀ hrp'.le hr1' (by norm_num))).ne', mul_one]
    have h0F : tildeF k 0 r' = tildeD k 0 r' := by rw [tildeF, if_pos (by omega)]; simp [h0E]
    rw [h0F, h0E, h0D]
    dsimp only [g_P, j0] at ht ⊢
    rw [qB_fn_eq] at ht
    have hqm : ∀ a b : ℕ, (match b with | 0 => 1 | i + 1 => qBinom a (i + 1) + (Polynomial.X : Polynomial ℤ) ^ (a - i) * qBinom a i) = qBinom (a + 1) b := fun a b => by cases b <;> rfl
    have hqm2 : ∀ a b : ℕ, qBinom a (b + 1) + (Polynomial.X : Polynomial ℤ) ^ (a - b) * qBinom a b = qBinom (a + 1) (b + 1) := fun a b => rfl
    have hqm3 : ∀ a b : ℕ, (match b with | 0 => 1 | i + 1 => qBinom a (i + 1)) = qBinom a b := fun a b => by cases b <;> cases a <;> simp [qBinom]
    simp only [hqm, hqm2, hqm3] at ht
    refine ⟨lt_of_eq_of_lt ?_ ht.1, lt_of_eq_of_lt ?_ ht.2.1, lt_of_eq_of_lt ?_ ht.2.2⟩
    · refine congrArg (fun s => _ * s) (Finset.sum_congr rfl fun j _ => ?_); dsimp only [tildeD]
    · refine congrArg (fun s => _ * s) (Finset.sum_congr rfl fun j _ => ?_); dsimp only [tildeE, qFC]
    · refine congrArg (fun s => _ * s) (Finset.sum_congr rfl fun j _ => ?_); dsimp only [tildeF, tildeE, qFC]
  have h4_tail : ∀ k, 7000 < k → ∀ r' : ℝ, r0 k < r' → r' < 1 →
      let g := g_P k r'
      (√(g / (2 * π)) * ∑ j ∈ Finset.Icc 0 (j0 k), ∫ θ in (theta0 k r')..(2 * π - theta0 k r'), ‖(polyD_P k j).eval₂ (Int.castRingHom ℂ) ((r' : ℂ) * Complex.exp (θ * I))‖ / tildeD k 0 r' < 0.2375) ∧
      (√(g / (2 * π)) * ∑ j ∈ Finset.Icc 0 (j0 k), ∫ θ in (theta0 k r')..(2 * π - theta0 k r'), ‖(polyE_P k j).eval₂ (Int.castRingHom ℂ) ((r' : ℂ) * Complex.exp (θ * I))‖ / tildeE k 0 r' < 0.2700) ∧
      (√(g / (2 * π)) * ∑ j ∈ Finset.Icc 0 (j0 k), ∫ θ in (theta0 k r')..(2 * π - theta0 k r'), ‖(polyF_P k j).eval₂ (Int.castRingHom ℂ) ((r' : ℂ) * Complex.exp (θ * I))‖ / tildeF k 0 r' < 0.2665) := fun k hk r' hr0' hr1' => by
    have hrp' : 0 < r' := lt_trans (r0_pos k) hr0'
    have hj0_u := hj0_ub_fn k hk
    dsimp only [j0] at hj0_u
    have ht := hH4 k hk r' hr0' hr1'
    have h0D : tildeD k 0 r' = ∏ i ∈ Finset.Icc 2 (k - 1), (1 + r' ^ i + r' ^ (2 * i)) := by
      rw [tildeD, if_pos (by omega), if_pos (by omega)]
      simp [qBinom, Finset.Icc_eq_empty (by omega : ¬ k ≤ k - 1)]
    have h0E : tildeE k 0 r' = tildeD k 0 r' := by
      rw [tildeE, tildeD, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      simp [qFC_comp_X3_evalR 0 hrp' hr1']
      norm_num [Finset.sum_range_succ, qPoch_evalR, Finset.prod_Icc_succ_top]
      left; rw [div_self (sub_pos.mpr (pow_lt_one₀ hrp'.le hr1' (by norm_num))).ne', mul_one]
    have h0F : tildeF k 0 r' = tildeD k 0 r' := by rw [tildeF, if_pos (by omega)]; simp [h0E]
    have ht0 : theta0 k r' = (1 - r') / (3 * (1 - r' ^ k)) := by simp [theta0, hr1']
    rw [h0F, h0E, h0D, ht0]
    have hpD : ∀ j ≤ Nat.log 2 k,
        (Polynomial.X ^ (3 * j * j + 3 * j) * (∏ i ∈ Finset.Icc (3 * j + 2) (k - 3 * j - 1), (1 + Polynomial.X ^ i + Polynomial.X ^ (2 * i))) * (∏ i ∈ Finset.Icc (k - 3 * j) (k - j - 1), (1 - Polynomial.X ^ (3 * i)))) * (qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) = polyD_P k j := fun j hj => by
      rw [polyD_P, if_pos (by omega), if_pos (by omega)]; ring
    have hpE : ∀ j ≤ Nat.log 2 k,
        (Polynomial.X ^ (3 * j * j + 3 * j) * (∏ i ∈ Finset.Icc (3 * j + 2) (k - 3 * j - 1), (1 + Polynomial.X ^ i + Polynomial.X ^ (2 * i))) * (∏ i ∈ Finset.Icc (k - 3 * j) (k - j - 1), (1 - Polynomial.X ^ (3 * i)))) * (((Polynomial.X - 1) * qBinom (3 * j + 1) j) /ₘ (Polynomial.X ^ (3 * j + 1) - 1)).comp (Polynomial.X ^ 3) * qCyc j = polyE_P k j := fun j hj => by
      rw [polyE_P, if_pos (by omega), if_pos (by omega), qFC]; ring
    have hpF : ∀ j ≤ Nat.log 2 k, Polynomial.X ^ (3 * j) * polyE_P k j = polyF_P k j := fun j hj => by
      rw [polyF_P, if_pos (by omega)]
    dsimp only [g_P, j0, qCyc] at ht hpD hpE hpF ⊢
    rw [qB_fn_eq] at ht
    have hqm : ∀ a b : ℕ, (match b with | 0 => 1 | i + 1 => qBinom a (i + 1) + (Polynomial.X : Polynomial ℤ) ^ (a - i) * qBinom a i) = qBinom (a + 1) b := fun a b => by cases b <;> rfl
    simp only [hqm] at ht
    refine ⟨lt_of_eq_of_lt ?_ ht.1, lt_of_eq_of_lt ?_ ht.2.1, lt_of_eq_of_lt ?_ ht.2.2⟩
    · refine congrArg (fun s => _ * s) (Finset.sum_congr rfl fun j hj => ?_); simp only [← hpD j (Finset.mem_Icc.mp hj).2]
    · refine congrArg (fun s => _ * s) (Finset.sum_congr rfl fun j hj => ?_); simp only [← hpE j (Finset.mem_Icc.mp hj).2]
    · refine congrArg (fun s => _ * s) (Finset.sum_congr rfl fun j hj => ?_); simp only [← hpF j (Finset.mem_Icc.mp hj).2, ← hpE j (Finset.mem_Icc.mp hj).2]
  obtain ⟨r, hr0, hr1, hμ_err⟩ := hr_pick
  have hrp : 0 < r := lt_trans (r0_pos n) hr0
  have hθ0_pos : 0 < theta0 n r := by
    rw [theta0_eq_div_lam (by omega) hrp hr1.le]
    exact div_pos hrp (mul_pos (by norm_num) (lam_pos (by omega) hrp))
  have hθ0_lt_pi : theta0 n r < π := by
    have := lam_gt_77 hn hr0
    rw [theta0_eq_div_lam (by omega) hrp hr1.le, div_lt_iff₀ (by positivity)]
    nlinarith [pi_gt_three]
  have hP0_pos : 0 < (polyD_P n 0).eval₂ (Int.castRingHom ℝ) r := by
    rw [polyD_P_zero n (by omega)]
    simp only [Polynomial.eval₂_finsetProd, Polynomial.eval₂_add, Polynomial.eval₂_one,
      Polynomial.eval₂_pow, Polynomial.eval₂_X]
    exact Finset.prod_pos fun k _ => by positivity
  set P0 : ℝ := (polyD_P n 0).eval₂ (Int.castRingHom ℝ) r
  set g : ℝ := g_P n r
  have hg_pos : 0 < g := g_P_pos (by omega) hrp
  have hfac_pos : 0 < √(g / (2 * π)) * (2 * π * r ^ m) / P0 := by positivity
  have hD0_eq : tildeD n 0 r = P0 := by
    rw [tildeD, if_pos (by omega), if_pos (by omega)]
    dsimp [P0]; rw [polyD_P_zero n (by omega)]
    simp [qBinom, Polynomial.eval₂_finsetProd, Polynomial.eval₂_add, Polynomial.eval₂_one,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Finset.Icc_eq_empty (by omega : ¬ n ≤ n - 1)]
  have hE0_eq : tildeE n 0 r = P0 := by
    rw [← hD0_eq, tildeE, tildeD, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    simp [qFC_comp_X3_evalR 0 hrp hr1, qBinom_comp_X3_evalR 1 0 (by omega) hrp hr1, qCyc]
    norm_num [Finset.sum_range_succ, qPoch_evalR, Finset.prod_Icc_succ_top]
    left
    have h3 : 1 - r ^ 3 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hrp.le hr1 (by norm_num))).ne'
    rw [div_self h3, mul_one]
  have hF0_eq : tildeF n 0 r = P0 := by rw [tildeF, if_pos (by omega)]; simpa using hE0_eq
  have hmain_m : 1 - 0.5621 - 0.00105 ≤
      √(g / (2 * π)) * (∫ θ in (-theta0 n r)..(theta0 n r),
        (((polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) / (P0 : ℂ)) *
          Complex.exp (-(m : ℂ) * θ * I)).re) := by
    have h0 := h2_main n hn r hr0 hr1
    have hshift : ‖(√(g / (2 * π)) : ℂ) *
        (∫ θ in (-theta0 n r)..(theta0 n r),
          ((polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) / (P0 : ℂ)) *
            (Complex.exp (-(m : ℂ) * θ * I) - Complex.exp (-(f_P n r : ℂ) * θ * I)))‖ ≤ 0.00105 := by
      have hc_p : Continuous fun θ : ℝ => ‖(polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0 :=
        (((polyD_P n 0).continuous_eval₂ (Int.castRingHom ℂ)).comp (by fun_prop)).norm.div_const P0
      have hlip_e : ∀ θ : ℝ, ‖Complex.exp (-(m : ℂ) * θ * I) - Complex.exp (-(f_P n r : ℂ) * θ * I)‖ ≤ |f_P n r - (m : ℝ)| * |θ| := fun θ => by
        have h1 : Complex.exp (-(m : ℂ) * θ * I) - Complex.exp (-(f_P n r : ℂ) * θ * I) =
            Complex.exp (-(f_P n r : ℂ) * θ * I) * (Complex.exp (((f_P n r - (m : ℝ)) * θ : ℝ) * I) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
        have h2 : ‖Complex.exp (((f_P n r - (m : ℝ)) * θ : ℝ) * I) - 1‖ ≤ |(f_P n r - (m : ℝ)) * θ| := by
          set u : ℝ := (f_P n r - (m : ℝ)) * θ
          have he : Complex.exp ((u : ℂ) * I) - 1 = 2 * I * Complex.exp (((u / 2 : ℝ) : ℂ) * I) * (Real.sin (u / 2) : ℂ) := by
            rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
              ← Complex.ofReal_cos, ← Complex.ofReal_sin]
            have hcos := Real.cos_two_mul' (u / 2)
            have hsin := Real.sin_two_mul (u / 2)
            have hsc := Real.sin_sq_add_cos_sq (u / 2)
            rw [show 2 * (u / 2) = u by ring] at hcos hsin
            rw [hcos, hsin]
            have h2re : (2 : ℂ).re = 2 := by norm_num
            have h2im : (2 : ℂ).im = 0 := by norm_num
            apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, h2re, h2im,
              mul_zero, mul_one, sub_zero, add_zero, zero_add] <;> nlinarith [hsc]
          rw [he, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
            Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs]
          have hs := Real.abs_sin_le_abs (x := u / 2)
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs; linarith
        rw [h1, norm_mul, show -(f_P n r : ℂ) * θ * I = ((-(f_P n r * θ) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
        simpa [abs_mul] using h2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _)]
      have hni : ‖∫ θ in (-theta0 n r)..(theta0 n r),
            ((polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) / (P0 : ℂ)) *
              (Complex.exp (-(m : ℂ) * θ * I) - Complex.exp (-(f_P n r : ℂ) * θ * I))‖ ≤
          (|f_P n r - (m : ℝ)| * theta0 n r) * ∫ θ in (-theta0 n r)..(theta0 n r),
            ‖(polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0 := by
        calc _ ≤ ∫ θ in (-theta0 n r)..(theta0 n r),
              ‖((polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) / (P0 : ℂ)) *
                (Complex.exp (-(m : ℂ) * θ * I) - Complex.exp (-(f_P n r : ℂ) * θ * I))‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ θ in (-theta0 n r)..(theta0 n r),
              (|f_P n r - (m : ℝ)| * theta0 n r) * (‖(polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0) := by
              refine intervalIntegral.integral_mono_on (by linarith) ?_ ((hc_p.const_mul _).intervalIntegrable _ _) fun θ hθ => ?_
              · exact ((((polyD_P n 0).continuous_eval₂ (Int.castRingHom ℂ)).comp (by fun_prop)).div_const _ |>.mul (by fun_prop)).norm.intervalIntegrable _ _
              · rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hP0_pos.le]
                have hθ_abs : |θ| ≤ theta0 n r := abs_le.mpr hθ
                have := le_trans (hlip_e θ) (mul_le_mul_of_nonneg_left hθ_abs (abs_nonneg _))
                calc _ ≤ (‖(polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0) * (|f_P n r - (m : ℝ)| * theta0 n r) :=
                        mul_le_mul_of_nonneg_left this (by positivity)
                  _ = _ := by ring
          _ = _ := intervalIntegral.integral_const_mul _ _
      have hp2 := (h2_peak2 n hn r hr0 hr1).le
      calc _ ≤ √(g / (2 * π)) * ((|f_P n r - (m : ℝ)| * theta0 n r) * ∫ θ in (-theta0 n r)..(theta0 n r),
              ‖(polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0) :=
              mul_le_mul_of_nonneg_left hni (sqrt_nonneg _)
        _ = (|f_P n r - (m : ℝ)| * theta0 n r) * (√(g / (2 * π)) * ∫ θ in (-theta0 n r)..(theta0 n r),
              ‖(polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0) := by ring
        _ ≤ 0.001 * 1.0492 := mul_le_mul hμ_err.le hp2 (mul_nonneg (sqrt_nonneg _) (intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity)) (by norm_num)
        _ ≤ 0.00105 := by norm_num
    set Im := (√(g / (2 * π)) : ℂ) * ∫ θ in (-theta0 n r)..(theta0 n r),
      ((polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) / (P0 : ℂ)) * Complex.exp (-(m : ℂ) * θ * I)
    set Iμ := (√(g / (2 * π)) : ℂ) * ∫ θ in (-theta0 n r)..(theta0 n r),
      ((polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) / (P0 : ℂ)) * Complex.exp (-(f_P n r : ℂ) * θ * I)
    have hdiff : ‖Im - Iμ‖ ≤ 0.00105 := by
      have hc1 : Continuous fun θ : ℝ => ((polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) / (P0 : ℂ)) * Complex.exp (-(m : ℂ) * θ * I) :=
        (((polyD_P n 0).continuous_eval₂ (Int.castRingHom ℂ)).comp (by fun_prop)).div_const _ |>.mul (by fun_prop)
      have hc2 : Continuous fun θ : ℝ => ((polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) / (P0 : ℂ)) * Complex.exp (-(f_P n r : ℂ) * θ * I) :=
        (((polyD_P n 0).continuous_eval₂ (Int.castRingHom ℂ)).comp (by fun_prop)).div_const _ |>.mul (by fun_prop)
      have heq : Im - Iμ = (√(g / (2 * π)) : ℂ) * ∫ θ in (-theta0 n r)..(theta0 n r),
          ((polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) / (P0 : ℂ)) *
            (Complex.exp (-(m : ℂ) * θ * I) - Complex.exp (-(f_P n r : ℂ) * θ * I)) := by
        dsimp [Im, Iμ]; rw [← mul_sub, ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
        congr 1; exact intervalIntegral.integral_congr fun _ _ => by ring
      rwa [heq]
    have htri : ‖Im - 1‖ < 0.5621 + 0.00105 := by
      have := norm_add_le (Im - Iμ) (Iμ - 1)
      rw [show (Im - Iμ) + (Iμ - 1) = Im - 1 by ring] at this; linarith
    have hre_ge : 1 - Im.re ≤ ‖Im - 1‖ := by
      have := Complex.re_le_norm (1 - Im); rw [norm_sub_rev] at this; simpa using this
    have hIm_re : Im.re = √(g / (2 * π)) * ∫ θ in (-theta0 n r)..(theta0 n r),
        (((polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) / (P0 : ℂ)) * Complex.exp (-(m : ℂ) * θ * I)).re := by
      dsimp [Im]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      have hc1 : Continuous fun θ : ℝ => ((polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) / (P0 : ℂ)) * Complex.exp (-(m : ℂ) * θ * I) :=
        (((polyD_P n 0).continuous_eval₂ (Int.castRingHom ℂ)).comp (by fun_prop)).div_const _ |>.mul (by fun_prop)
      exact (Complex.reCLM.intervalIntegral_comp_comm (hc1.intervalIntegrable _ _)).symm
    linarith
  have hcombine : ∀ (PF : ℕ → Polynomial ℤ) (TF : ℕ → ℝ) (e1 e2 e3 : ℝ),
      PF 0 = polyD_P n 0 ∨ (∀ q : ℂ, (PF 0).eval₂ (Int.castRingHom ℂ) q = (polyD_P n 0).eval₂ (Int.castRingHom ℂ) q) →
      TF 0 = P0 →
      (∀ j ∈ Finset.Icc (j0 n + 1) (n / 3), ∀ θ : ℝ, ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ ≤ TF j) →
      (∑ j ∈ Finset.Icc 1 (j0 n), √(g / (2 * π)) * ∫ θ in (-theta0 n r)..(theta0 n r), ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0 < e1) →
      (√(g / (2 * π)) * ∑ j ∈ Finset.Icc 0 (j0 n), ∫ θ in (theta0 n r)..(2 * π - theta0 n r), ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / TF 0 < e2) →
      (√(2 * π * g) * ∑ j ∈ Finset.Icc (j0 n + 1) (n / 3), TF j / TF 0 < e3) →
      0.5621 + 0.00105 + e1 + e2 + e3 < 1 →
      0 ≤ (∑ j ∈ Finset.range (n / 3 + 1), PF j).coeff m := fun PF TF e1 e2 e3 h0eq hT0 hleT he1 he2 he3 htot => by
    set PS := ∑ j ∈ Finset.range (n / 3 + 1), PF j
    have hci := coeff_eq_circle_integral PS r hrp m
    have hper : ∫ θ in (-π)..π, (PS.eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re =
        ∫ θ in (-theta0 n r)..(2 * π - theta0 n r), (PS.eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re := by
      have hp : Function.Periodic (fun θ : ℝ => (PS.eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re) (2 * π) := fun θ => by
        dsimp only
        have h1 : Complex.exp (((θ + 2 * π : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
          rw [show ((θ + 2 * π : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * π * I by push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        have h2 : Complex.exp (-(m : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * I) = Complex.exp (-(m : ℂ) * (θ : ℂ) * I) := by
          rw [show -(m : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * I = -(m : ℂ) * (θ : ℂ) * I + (-m : ℤ) * (2 * π * I) by push_cast; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [h1, h2]
      simpa [show -theta0 n r + 2 * π = 2 * π - theta0 n r by ring, show -π + 2 * π = π by ring] using
        hp.intervalIntegral_add_eq (-π) (-theta0 n r)
    rw [hper] at hci
    have hscaled : (PS.coeff m : ℝ) * (√(g / (2 * π)) * (2 * π * r ^ m) / P0) =
        √(g / (2 * π)) / P0 * ∫ θ in (-theta0 n r)..(2 * π - theta0 n r),
          (PS.eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re := by
      rw [hci, show r ^ (-(m : ℤ)) = (r ^ m)⁻¹ by rw [zpow_neg, zpow_natCast]]
      field_simp [hrp.ne', pi_pos.ne', hP0_pos.ne']
      congr 1; funext θ
      rw [show (θ : ℂ) * I = I * (θ : ℂ) by ring, show -(I * (θ : ℂ) * (m : ℂ)) = -(I * (m : ℂ) * (θ : ℂ)) by ring]
    have hcont_j : ∀ j : ℕ, Continuous fun θ : ℝ => ((PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re :=
      fun j => Complex.continuous_re.comp ((((PF j).continuous_eval₂ (Int.castRingHom ℂ)).comp (by fun_prop)).mul (by fun_prop))
    have hj0_le : j0 n ≤ n / 3 := by
      have hpow : 2 ^ j0 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      have h1 : ∀ k : ℕ, 12 ≤ k → 3 * k ≤ 2 ^ k := fun k hk => by
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ s hs ih =>
          have h2s : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
          omega
      have h12 : 12 ≤ j0 n := by
        have := Nat.log_mono_right (b := 2) (show 4096 ≤ n by omega)
        have : Nat.log 2 4096 = 12 := by decide
        dsimp [j0]; omega
      have := le_trans (h1 _ h12) hpow; omega
    have hsplit_sum : √(g / (2 * π)) / P0 * ∫ θ in (-theta0 n r)..(2 * π - theta0 n r),
        (PS.eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re =
        (√(g / (2 * π)) * ∫ θ in (-theta0 n r)..(theta0 n r),
          (((polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) / (P0 : ℂ)) * Complex.exp (-(m : ℂ) * θ * I)).re) +
        (∑ j ∈ Finset.Icc 1 (j0 n), √(g / (2 * π)) / P0 * ∫ θ in (-theta0 n r)..(theta0 n r),
          ((PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re) +
        (∑ j ∈ Finset.Icc 0 (j0 n), √(g / (2 * π)) / P0 * ∫ θ in (theta0 n r)..(2 * π - theta0 n r),
          ((PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re) +
        (∑ j ∈ Finset.Icc (j0 n + 1) (n / 3), √(g / (2 * π)) / P0 * ∫ θ in (-theta0 n r)..(2 * π - theta0 n r),
          ((PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re) := by
      have hps_ev : ∀ θ : ℝ, (PS.eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re =
          ∑ j ∈ Finset.range (n / 3 + 1), ((PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re := fun θ => by
        dsimp [PS]; rw [Polynomial.eval₂_finsetSum, Finset.sum_mul, Complex.re_sum]
      simp_rw [hps_ev, intervalIntegral.integral_finsetSum fun j _ => (hcont_j j).intervalIntegrable _ _]
      rw [Finset.mul_sum]
      have hpart : Finset.range (n / 3 + 1) = Finset.Icc 0 (j0 n) ∪ Finset.Icc (j0 n + 1) (n / 3) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      rw [hpart, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 => by simp at h1 h2; omega)]
      have hsp_j0 : ∑ j ∈ Finset.Icc 0 (j0 n), √(g / (2 * π)) / P0 * ∫ θ in (-theta0 n r)..(2 * π - theta0 n r),
            ((PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re =
          (∑ j ∈ Finset.Icc 0 (j0 n), √(g / (2 * π)) / P0 * ∫ θ in (-theta0 n r)..(theta0 n r),
            ((PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re) +
          ∑ j ∈ Finset.Icc 0 (j0 n), √(g / (2 * π)) / P0 * ∫ θ in (theta0 n r)..(2 * π - theta0 n r),
            ((PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals ((hcont_j j).intervalIntegrable _ _) ((hcont_j j).intervalIntegrable _ _)]
      rw [hsp_j0]
      have h0_mem : 0 ∈ Finset.Icc 0 (j0 n) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
      have herase : (Finset.Icc 0 (j0 n)).erase 0 = Finset.Icc 1 (j0 n) := by ext j; simp; omega
      rw [← Finset.add_sum_erase _ _ h0_mem, herase]
      have h0_term : √(g / (2 * π)) / P0 * ∫ θ in (-theta0 n r)..(theta0 n r),
          ((PF 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re =
          √(g / (2 * π)) * ∫ θ in (-theta0 n r)..(theta0 n r),
            (((polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) / (P0 : ℂ)) * Complex.exp (-(m : ℂ) * θ * I)).re := by
        have hf0 : ∀ θ : ℝ, ((PF 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re / P0 =
            (((polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) / (P0 : ℂ)) * Complex.exp (-(m : ℂ) * θ * I)).re := fun θ => by
          have heq0 : (PF 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) = (polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) := by
            rcases h0eq with h | h
            · rw [h]
            · exact h _
          rw [heq0, div_mul_eq_mul_div, Complex.div_ofReal_re]
        rw [div_mul_eq_mul_div, mul_div_assoc, ← intervalIntegral.integral_div]
        congr 1; exact intervalIntegral.integral_congr fun θ _ => hf0 θ
      rw [h0_term]
    have hneg_bd : ∀ (j : ℕ) (a b : ℝ), a ≤ b →
        -(∫ θ in a..b, ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0) ≤
        (1 / P0) * ∫ θ in a..b, ((PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re := fun j a b hab => by
      have hc : Continuous fun θ : ℝ => ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0 :=
        (((PF j).continuous_eval₂ (Int.castRingHom ℂ)).comp (by fun_prop)).norm.div_const P0
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab (hc.neg.intervalIntegrable a b) ((hcont_j j).const_mul (1 / P0) |>.intervalIntegrable a b) fun θ _ => ?_
      have hn1 : ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)‖ =
          ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ := by
        rw [norm_mul, show -(m : ℂ) * θ * I = ((-(m * θ) : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hre := (abs_le.mp (Complex.abs_re_le_norm ((PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)))).1
      rw [hn1] at hre
      have := mul_le_mul_of_nonneg_left hre (inv_nonneg.mpr hP0_pos.le)
      simpa [div_eq_inv_mul, one_div] using this
    have hb1 : -e1 < ∑ j ∈ Finset.Icc 1 (j0 n), √(g / (2 * π)) / P0 * ∫ θ in (-theta0 n r)..(theta0 n r),
        ((PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re := by
      have : -(∑ j ∈ Finset.Icc 1 (j0 n), √(g / (2 * π)) * ∫ θ in (-theta0 n r)..(theta0 n r), ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0) ≤
          ∑ j ∈ Finset.Icc 1 (j0 n), √(g / (2 * π)) / P0 * ∫ θ in (-theta0 n r)..(theta0 n r),
            ((PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j _ => ?_
        have := mul_le_mul_of_nonneg_left (hneg_bd j (-theta0 n r) (theta0 n r) (by linarith)) (sqrt_nonneg (g / (2 * π)))
        simpa [mul_assoc, div_eq_mul_inv] using this
      linarith
    have hb2 : -e2 < ∑ j ∈ Finset.Icc 0 (j0 n), √(g / (2 * π)) / P0 * ∫ θ in (theta0 n r)..(2 * π - theta0 n r),
        ((PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re := by
      have : -(√(g / (2 * π)) * ∑ j ∈ Finset.Icc 0 (j0 n), ∫ θ in (theta0 n r)..(2 * π - theta0 n r), ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / TF 0) ≤
          ∑ j ∈ Finset.Icc 0 (j0 n), √(g / (2 * π)) / P0 * ∫ θ in (theta0 n r)..(2 * π - theta0 n r),
            ((PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re := by
        rw [hT0, Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j _ => ?_
        have := mul_le_mul_of_nonneg_left (hneg_bd j (theta0 n r) (2 * π - theta0 n r) (by linarith)) (sqrt_nonneg (g / (2 * π)))
        simpa [mul_assoc, div_eq_mul_inv] using this
      linarith
    have hb3 : -e3 < ∑ j ∈ Finset.Icc (j0 n + 1) (n / 3), √(g / (2 * π)) / P0 * ∫ θ in (-theta0 n r)..(2 * π - theta0 n r),
        ((PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re := by
      have : -(√(2 * π * g) * ∑ j ∈ Finset.Icc (j0 n + 1) (n / 3), TF j / TF 0) ≤
          ∑ j ∈ Finset.Icc (j0 n + 1) (n / 3), √(g / (2 * π)) / P0 * ∫ θ in (-theta0 n r)..(2 * π - theta0 n r),
            ((PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re := by
        rw [hT0, Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j hj => ?_
        have hlen := hneg_bd j (-theta0 n r) (2 * π - theta0 n r) (by linarith)
        have hbd : ∫ θ in (-theta0 n r)..(2 * π - theta0 n r), ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0 ≤
            (TF j / P0) * (2 * π) := by
          have hc : Continuous fun θ : ℝ => ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0 :=
            (((PF j).continuous_eval₂ (Int.castRingHom ℂ)).comp (by fun_prop)).norm.div_const P0
          have hm := intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable (μ := volume) (-theta0 n r) (2 * π - theta0 n r)) intervalIntegrable_const fun θ _ =>
            div_le_div_of_nonneg_right (hleT j hj θ) hP0_pos.le
          rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * π - theta0 n r - -theta0 n r = 2 * π by ring] at hm
          exact le_trans hm (le_of_eq (by ring))
        have hsq : √(g / (2 * π)) * (2 * π) = √(2 * π * g) := by
          have h2pi_p : 0 < 2 * π := by positivity
          rw [sqrt_div hg_pos.le, show √(2 * π * g) = √(2 * π) * √g by exact sqrt_mul h2pi_p.le _]
          have hsq2 : √(2 * π) * √(2 * π) = 2 * π := mul_self_sqrt h2pi_p.le
          field_simp [(sqrt_pos.mpr h2pi_p).ne']
          exact (sq_sqrt h2pi_p.le).symm
        have h1 := mul_le_mul_of_nonneg_left (le_trans (neg_le_neg hbd) hlen) (sqrt_nonneg (g / (2 * π)))
        rw [mul_neg, ← mul_assoc, mul_comm (√(g / (2 * π))) (TF j / P0), mul_assoc, hsq] at h1
        calc -(√(2 * π * g) * (TF j / P0)) = -(TF j / P0 * √(2 * π * g)) := by ring
          _ ≤ √(g / (2 * π)) * (1 / P0 * ∫ θ in (-theta0 n r)..(2 * π - theta0 n r),
                ((PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re) := h1
          _ = √(g / (2 * π)) / P0 * ∫ θ in (-theta0 n r)..(2 * π - theta0 n r),
                ((PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) * Complex.exp (-(m : ℂ) * θ * I)).re := by ring
      linarith
    have hpos : 0 < (PS.coeff m : ℝ) * (√(g / (2 * π)) * (2 * π * r ^ m) / P0) := by linarith
    have : 0 < (PS.coeff m : ℝ) := pos_of_mul_pos_left hpos hfac_pos.le
    exact_mod_cast this.le
  have hpeak := h2_peak n hn r hr0 hr1
  have htail := h4_tail n hn r hr0 hr1
  have hlarge := h3_large n hn r hr0 hr1
  exact ⟨hcombine (polyD_P n) (fun j => tildeD n j r) 0.1953 0.2375 0.004 (Or.inl rfl) hD0_eq (fun j _ θ => norm_polyD_P_le_tildeD n j r hrp.le θ) hpeak.1 htail.1 hlarge.1 (by norm_num),
    hcombine (polyE_P n) (fun j => tildeE n j r) 0.0454 0.2700 0.013 (Or.inr fun q => by rw [polyE_P_zero n (by omega), polyD_P_zero n (by omega)]) hE0_eq (fun j _ θ => norm_polyE_P_le_tildeE n j r hrp.le θ) hpeak.2.1 htail.2.1 hlarge.2.1 (by norm_num),
    hcombine (polyF_P n) (fun j => tildeF n j r) 0.0443 0.2665 0.013 (Or.inr fun q => by rw [polyF_P_zero n (by omega), polyD_P_zero n (by omega)]) hF0_eq (fun j _ θ => norm_polyF_P_le_tildeF n j r hrp.le θ) hpeak.2.2 htail.2.2 hlarge.2.2 (by norm_num)⟩
private theorem main_H2 (hH1 : OMA.R_mo_29233_R1_H2_R1.H1) (hH2 : OMA.R_mo_29233_R1_H2_R1.H2) (hH3 : OMA.R_mo_29233_R1_H2_R1.H3) (hH4 : OMA.R_mo_29233_R1_H2_R1.H4) : ∀ n k : ℕ, 7000 < n → k ≤ 3 * n ^ 2 → ¬ 3 ∣ k →
    (∏ j ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1)) * (1 - Polynomial.X ^ (3 * j + 2))).coeff k ≤ 0 := by
  intro n k hn hk h3
  have hDEF_nn : ∀ m : ℕ, 0 ≤ (polyD_sum n).coeff m ∧ 0 ≤ (polyE_sum n).coeff m ∧ 0 ≤ (polyF_sum n).coeff m := fun m => by
    by_cases hlt : m < n
    · have hh : 0 ≤ PowerSeries.coeff m (polyD n) ∧ 0 ≤ PowerSeries.coeff m (polyE n) ∧ 0 ≤ PowerSeries.coeff m (polyF n) := by
        have tP_eq : ∀ p : Polynomial ℤ, PowerSeries.map (Int.castRingHom ℚ) (p : PowerSeries ℤ) = toPS p := fun p => by ext i; rw [PowerSeries.coeff_map, Polynomial.coeff_coe, toPS_coeff]; rfl
        dsimp only [OMA.R_mo_29233_R1_H2_R1.H1] at hH1
        simpa only [tP_eq, polyD, polyE, polyF, termD, termE, termF, qPoch] using (hH1 n (by omega)).2 m hlt
      have hcd : (((polyD_sum n).coeff m : ℤ) : ℚ) = (PowerSeries.coeff m) (polyD n) := by rw [← toPS_polyD_sum, toPS_coeff]
      have hce : (((polyE_sum n).coeff m : ℤ) : ℚ) = (PowerSeries.coeff m) (polyE n) := by rw [← toPS_polyE_sum, toPS_coeff]
      have hcf : (((polyF_sum n).coeff m : ℤ) : ℚ) = (PowerSeries.coeff m) (polyF n) := by rw [← toPS_polyF_sum, toPS_coeff]
      exact ⟨by exact_mod_cast hcd.symm ▸ hh.1, by exact_mod_cast hce.symm ▸ hh.2.1, by exact_mod_cast hcf.symm ▸ hh.2.2⟩
    · by_cases hmid : 2 * m ≤ n ^ 2 - n - 2
      · exact polyDEF_coeff_nonneg_mid hH2 hH3 hH4 hn (by omega) hmid
      · by_cases hdeg : m ≤ n ^ 2 - n - 2
        · by_cases hsmall : n ^ 2 - n - 2 - m < n
          · have hh : 0 ≤ PowerSeries.coeff (n ^ 2 - n - 2 - m) (polyD n) ∧ 0 ≤ PowerSeries.coeff (n ^ 2 - n - 2 - m) (polyE n) ∧ 0 ≤ PowerSeries.coeff (n ^ 2 - n - 2 - m) (polyF n) := by
              have tP_eq : ∀ p : Polynomial ℤ, PowerSeries.map (Int.castRingHom ℚ) (p : PowerSeries ℤ) = toPS p := fun p => by ext i; rw [PowerSeries.coeff_map, Polynomial.coeff_coe, toPS_coeff]; rfl
              dsimp only [OMA.R_mo_29233_R1_H2_R1.H1] at hH1
              simpa only [tP_eq, polyD, polyE, polyF, termD, termE, termF, qPoch] using (hH1 n (by omega)).2 (n ^ 2 - n - 2 - m) hsmall
            have hd' : (polyD_sum n).coeff m = (polyD_sum n).coeff (n ^ 2 - n - 2 - m) := polyD_sum_palindromic n (by omega) m hdeg
            have he' : (polyE_sum n).coeff m = (polyF_sum n).coeff (n ^ 2 - n - 2 - m) := polyEF_sum_reciprocal n (by omega) m hdeg
            have hf' : (polyF_sum n).coeff m = (polyE_sum n).coeff (n ^ 2 - n - 2 - m) := by
              have := polyEF_sum_reciprocal n (by omega) (n ^ 2 - n - 2 - m) (Nat.sub_le _ _)
              rw [show n ^ 2 - n - 2 - (n ^ 2 - n - 2 - m) = m by omega] at this; exact this.symm
            have hcd : (polyD_sum n).coeff (n ^ 2 - n - 2 - m) = (PowerSeries.coeff (n ^ 2 - n - 2 - m)) (polyD n) := by rw [← toPS_polyD_sum, toPS_coeff]
            have hcf : (polyF_sum n).coeff (n ^ 2 - n - 2 - m) = (PowerSeries.coeff (n ^ 2 - n - 2 - m)) (polyF n) := by rw [← toPS_polyF_sum, toPS_coeff]
            have hce : (polyE_sum n).coeff (n ^ 2 - n - 2 - m) = (PowerSeries.coeff (n ^ 2 - n - 2 - m)) (polyE n) := by rw [← toPS_polyE_sum, toPS_coeff]
            rw [hd', he', hf']
            exact ⟨by exact_mod_cast hcd ▸ hh.1, by exact_mod_cast hcf ▸ hh.2.2, by exact_mod_cast hce ▸ hh.2.1⟩
          · have hm' : n ≤ n ^ 2 - n - 2 - m ∧ 2 * (n ^ 2 - n - 2 - m) ≤ n ^ 2 - n - 2 := by omega
            have hh := polyDEF_coeff_nonneg_mid hH2 hH3 hH4 hn hm'.1 hm'.2
            have hd' := polyD_sum_palindromic n (by omega) m hdeg
            have he' := polyEF_sum_reciprocal n (by omega) m hdeg
            have hf' : (polyF_sum n).coeff m = (polyE_sum n).coeff (n ^ 2 - n - 2 - m) := by
              have := polyEF_sum_reciprocal n (by omega) (n ^ 2 - n - 2 - m) (Nat.sub_le _ _)
              rw [show n ^ 2 - n - 2 - (n ^ 2 - n - 2 - m) = m by omega] at this; exact this.symm
            exact ⟨hd' ▸ hh.1, he' ▸ hh.2.2, hf' ▸ hh.2.1⟩
        · have hd := polyDEF_sum_natDegree_le n (by omega)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd.1 (by omega)),
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd.2.1 (by omega)),
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd.2.2 (by omega))]
          exact ⟨le_rfl, le_rfl, le_rfl⟩
  have hB_nn : ∀ m : ℕ, 0 ≤ (PowerSeries.coeff m) (borweinB n) := fun m => by
    have h1_eq : borweinB n = PowerSeries.X * (1 + PowerSeries.X ^ n) * polyD n + polyE n := by
      have tP_eq : ∀ p : Polynomial ℤ, PowerSeries.map (Int.castRingHom ℚ) (p : PowerSeries ℤ) = toPS p := fun p => by ext i; rw [PowerSeries.coeff_map, Polynomial.coeff_coe, toPS_coeff]; rfl
      dsimp only [OMA.R_mo_29233_R1_H2_R1.H1] at hH1
      simpa only [tP_eq, borweinB, borweinPoly, polyD, polyE, polyF, termD, termE, termF, qPoch] using (hH1 n (by omega)).1
    rw [h1_eq, show PowerSeries.X * (1 + PowerSeries.X ^ n) * polyD n + polyE n =
      PowerSeries.X * polyD n + PowerSeries.X ^ (n + 1) * polyD n + polyE n by rw [pow_succ']; ring]
    rw [map_add, map_add]
    have h1 : 0 ≤ (PowerSeries.coeff m) (PowerSeries.X * polyD n) := by
      cases m with
      | zero => simp
      | succ k => rw [PowerSeries.coeff_succ_X_mul, ← toPS_polyD_sum, toPS_coeff]; exact_mod_cast (hDEF_nn k).1
    have h2 : 0 ≤ (PowerSeries.coeff m) (PowerSeries.X ^ (n + 1) * polyD n) := by
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs
      · rw [← toPS_polyD_sum, toPS_coeff]; exact_mod_cast (hDEF_nn _).1
      · exact le_rfl
    have h3 : 0 ≤ (PowerSeries.coeff m) (polyE n) := by
      rw [← toPS_polyE_sum, toPS_coeff]; exact_mod_cast (hDEF_nn m).2.1
    linarith
  exact borweinPoly_nonneg_of_B hB_nn k hk h3
end

end Helpers
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_29233_R1.H2 := by
  intro h1 h2 h3 h4
  exact Helpers.main_H2 h1 h2 h3 h4
end OMA.R_mo_29233_R1_H2_R1
