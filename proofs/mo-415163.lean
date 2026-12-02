import OMAStatements.S_mo_415163

/-!
# Marcel's equal-variable factorial series

Credit: @laurilehtinen

The Vandermonde reduction is due to thedude (https://mathoverflow.net/a/415958).
Summing the first moments of the two remaining binomial weights gives Marcel's
closed form at every degree.
-/

namespace MarcelSeries

open Finset Polynomial
open Ring (choose multichoose)

variable {F : Type*} [Field F] [CharZero F]

private theorem neg_choose (x : F) (n : ℕ) :
    choose (-x) n = (-1 : F)^n * multichoose x n := by
  simpa only [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast] using Ring.choose_neg' x n

private theorem rising_convolution (x y : F) (n : ℕ) :
    ∑ p ∈ antidiagonal n, multichoose x p.1 * multichoose y p.2 = multichoose (x+y) n := by
  have h := Ring.add_choose_eq n (Commute.all (-x) (-y))
  rw [← neg_add, neg_choose] at h
  apply mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr (one_ne_zero : (1:F) ≠ 0)))
  rw [Finset.mul_sum, h]
  apply sum_congr rfl
  intro p hp
  rw [← mem_antidiagonal.mp hp, pow_add, neg_choose, neg_choose]
  ring

private theorem rising_sum (x : F) (n : ℕ) :
    ∑ j ∈ range (n+1), multichoose x j = multichoose (x+1) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Ring.multichoose_succ_succ, add_comm]

private theorem next_weight (x : F) (n : ℕ) :
    (n+1 : F) * multichoose x (n+1) = x * multichoose (x+1) n := by
  have poch (a : F) (k : ℕ) :
      (k.factorial : F) * multichoose a k = (ascPochhammer F k).eval a := by
    simpa only [nsmul_eq_mul, ascPochhammer_smeval_eq_eval] using
      Ring.factorial_nsmul_multichoose_eq_ascPochhammer a k
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : F) ≠ 0)
  calc _ = ((n+1).factorial : F) * multichoose x (n+1) := by
             rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; ring
       _ = x * ((n.factorial : F) * multichoose (x+1) n) := by
             rw [poch, poch, ascPochhammer_succ_left]; simp
       _ = _ := by ring

private theorem first_moment (x : F) (n : ℕ) :
    (x+1) * (∑ j ∈ range (n+1), (j : F) * multichoose x j) =
      (n : F) * x * multichoose (x+1) n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_succ, next_weight,
      ← Finset.mul_sum, rising_sum]
    have h := next_weight (x+1) n
    linear_combination -x * h

private noncomputable def weight (x : F) (n j : ℕ) : F :=
  multichoose x j / multichoose (x+1) n

private theorem affine_sum (x : F) (n : ℕ) (C : F) (hx : x+1 ≠ 0)
    (hn : multichoose (x+1) n ≠ 0) :
    ∑ j ∈ range (n+1), (C-j) * weight x n j = C - n*x/(x+1) := by
  have total : ∑ j ∈ range (n+1), weight x n j = 1 := by
    simp only [weight, ← sum_div, rising_sum, div_self hn]
  have moment : ∑ j ∈ range (n+1), (j : F) * weight x n j = n*x/(x+1) := by
    simp only [weight, ← mul_div_assoc, ← sum_div]
    apply (div_eq_div_iff hn hx).mpr
    linear_combination first_moment x n
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, total, moment, mul_one]

private theorem signed_weight (z : F) (v t : ℕ) (ht : t ≤ v) :
    (-1 : F)^(v-t) * choose z t / choose (z-1) v = weight (-z) v t := by
  have a : choose z t = (-1 : F)^t * multichoose (-z) t := by
    simpa using neg_choose (-z) t
  have b : choose (z-1) v = (-1 : F)^v * multichoose (-z+1) v := by
    simpa only [neg_add, neg_neg, sub_eq_add_neg] using neg_choose (-z+1) v
  rw [a, b, ← mul_assoc, ← pow_add, Nat.sub_add_cancel ht]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

private theorem rectangle (z : F) (u v : ℕ) (hz : z+1 ≠ 0) (hz' : -z+1 ≠ 0)
    (hu : multichoose (z+1) u ≠ 0) (hv : multichoose (-z+1) v ≠ 0) :
    (∑ j ∈ range (u+1), ∑ t ∈ range (v+1),
      ((u-j+(v-t)+1 : ℕ) : F) * weight z u j * weight (-z) v t) =
      (u+v+1 : F) - u*z/(z+1) - v*(-z)/(-z+1) := by
  calc _ = ∑ j ∈ range (u+1), weight z u j *
             (((u+v+1 : F)-j) - v*(-z)/(-z+1)) := by
             apply sum_congr rfl
             intro j hj
             rw [← affine_sum (-z) v _ hz' hv, mul_sum]
             apply sum_congr rfl
             intro t ht
             have hj' : j ≤ u := by have := mem_range.mp hj; omega
             have ht' : t ≤ v := by have := mem_range.mp ht; omega
             push_cast [Nat.cast_sub hj', Nat.cast_sub ht']
             ring
       _ = ∑ j ∈ range (u+1), (((u+v+1 : F) - v*(-z)/(-z+1)) - j) * weight z u j := by
             apply sum_congr rfl
             intro j _
             ring
       _ = _ := by rw [affine_sum z u _ hz hu]; ring

private theorem diagonal_halves (d : ℕ) :
    (∑ p ∈ antidiagonal d, (p.1 : F)) = (d:F)*(d+1)/2 ∧
    (∑ p ∈ antidiagonal d, (p.2 : F)) = (d:F)*(d+1)/2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    constructor
    · rw [Finset.Nat.sum_antidiagonal_succ', ih.1]
      push_cast
      ring
    · rw [Finset.Nat.sum_antidiagonal_succ, ih.2]
      push_cast
      ring

private theorem rectangle_coefficient (x y : F) (u v : ℕ)
    (hz : x+y+1 ≠ 0) (hm : x+y-1 ≠ 0)
    (hu : multichoose (x+y+1) u ≠ 0) (hv : choose (x+y-1) v ≠ 0) :
    (∑ j ∈ range (u+1), ∑ t ∈ range (v+1),
      ((u-j+(v-t)+1 : ℕ) : F) * (-1)^(v-t) *
      (∑ ir ∈ antidiagonal j, multichoose x ir.1 * multichoose y ir.2) *
      (∑ lq ∈ antidiagonal t, choose x lq.1 * choose y lq.2) /
      (multichoose (x+y+1) u * choose (x+y-1) v)) =
      (u+v+1 : F) - u*((x+y)/(x+y+1)) - v*((x+y)/(x+y-1)) := by
  let z := x+y
  have hneg : -z+1 ≠ 0 := by dsimp [z]; intro h; apply hm; linear_combination -h
  have hv' : multichoose (-z+1) v ≠ 0 := by
    intro h
    apply hv
    change choose (z-1) v = 0
    rw [show z-1 = -(-z+1) by ring, neg_choose, h, mul_zero]
  calc _ = ∑ j ∈ range (u+1), ∑ t ∈ range (v+1),
             ((u-j+(v-t)+1 : ℕ) : F) * weight z u j * weight (-z) v t := by
             apply sum_congr rfl
             intro j _
             apply sum_congr rfl
             intro t ht
             have ht' : t ≤ v := by have := mem_range.mp ht; omega
             rw [rising_convolution, ← Ring.add_choose_eq t (Commute.all x y),
               ← signed_weight z v t ht']
             dsimp [weight, z]
             simp only [div_eq_mul_inv, mul_inv_rev]
             ring
       _ = _ := by
             rw [rectangle z u v hz hneg hu hv']
             change _ = (u+v+1 : F) - u*(z/(z+1)) - v*(z/(z-1))
             rw [show -z+1 = -(z-1) by ring]
             simp only [mul_neg, neg_div_neg_eq, mul_div_assoc]

private theorem diagonal_average (C A B : F) (d : ℕ) :
    (∑ p ∈ antidiagonal d, (C - (p.1 : F)*A - (p.2 : F)*B)) =
      (d+1)*C - (d:F)*(d+1)/2*A - (d:F)*(d+1)/2*B := by
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul,
    (diagonal_halves d).1, (diagonal_halves d).2]
  simp

end MarcelSeries

open Finset MarcelSeries OMA.S_mo_415163 in
theorem OMA.solution : type_of% @OMA.S_mo_415163.main := by
  intro F _ _ x y d hm hp h
  let z := x+y
  have hcoef : coefficient x y d =
      (∑ uv ∈ antidiagonal d,
        ((d+1 : F) - (uv.1 : F)*(z/(z+1)) - (uv.2 : F)*(z/(z-1)))) / (d+1) := by
    unfold coefficient
    congr 1
    apply sum_congr rfl
    rintro ⟨u,v⟩ huv
    have huv' : u+v = d := mem_antidiagonal.mp huv
    have hd : (u : F)+v = d := by exact_mod_cast huv'
    simpa only [hd] using rectangle_coefficient x y u v hp hm (h u (by omega)).1 (h v (by omega)).2
  rw [hcoef, diagonal_average]
  change _ = (d+1 : F) - d*z^2/((z-1)*(z+1))
  have hd : (d+1 : F) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  change z-1 ≠ 0 at hm
  change z+1 ≠ 0 at hp
  field_simp [hd, hm, hp]
  ring
