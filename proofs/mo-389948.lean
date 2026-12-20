import OMAStatements.S_mo_389948
import Mathlib

/-!
# Proof of `mo-389948` (generic rank of proper pushforward of `O_X`)

Constructs the projective elliptic curve `E : y^2 z = x^3 - x z^2` over
`K := ULift.{u} ℚ` with its Bosma-Lenstra group scheme structure, proves
it is proper, smooth, integral, and of topological Krull dimension 1 over
`Spec K` (dimension 0), and instantiates `AbelianPushforwardData.{u}` with
`pushQ = 0`; the equal-dimension clause follows directly from
`rank_of_dim_eq` and `degree_pos`.
-/

-- ===== Laws.lean =====
/-!
# Bosma-Lenstra complete addition laws for `E : y^2 z = x^3 - x z^2`

Pure commutative-ring identities (over any `CommRing R`) and completeness
(over any `Field F` with `(2 : F) ≠ 0`) for the three bidegree-`(2, 2)`
Bosma-Lenstra addition laws on the Weierstrass curve `y^2 z = x^3 - x z^2`.
-/

namespace OMA.P_mo_389948.Laws

variable {R : Type*} [CommRing R]

/-- The homogeneous curve polynomial `y^2 z - x^3 + x z^2`. -/
def curveEq (x y z : R) : R := y ^ 2 * z - x ^ 3 + x * z ^ 2

def l0X (x₁ y₁ z₁ x₂ y₂ z₂ : R) : R :=
  x₁ ^ 2 * x₂ * z₂ - x₁ ^ 2 * y₂ ^ 2 - x₁ * z₁ * x₂ ^ 2 + x₁ * z₁ * z₂ ^ 2 +
    y₁ ^ 2 * x₂ ^ 2 - z₁ ^ 2 * x₂ * z₂

def l0Y (x₁ y₁ z₁ x₂ y₂ z₂ : R) : R :=
  x₁ ^ 2 * y₂ * z₂ - 2 * x₁ * y₁ * x₂ * z₂ - x₁ * y₁ * y₂ ^ 2 + 2 * x₁ * z₁ * x₂ * y₂ +
    y₁ ^ 2 * x₂ * y₂ - y₁ * z₁ * x₂ ^ 2 - y₁ * z₁ * z₂ ^ 2 + z₁ ^ 2 * y₂ * z₂

def l0Z (x₁ y₁ z₁ x₂ y₂ z₂ : R) : R :=
  -x₁ ^ 2 * z₂ ^ 2 + 2 * x₁ * y₁ * y₂ * z₂ - x₁ * z₁ * y₂ ^ 2 +
    y₁ ^ 2 * x₂ * z₂ - 2 * y₁ * z₁ * x₂ * y₂ + z₁ ^ 2 * x₂ ^ 2

def l1X (x₁ y₁ z₁ x₂ y₂ z₂ : R) : R :=
  -x₁ ^ 2 * y₂ * z₂ - 2 * x₁ * y₁ * x₂ * z₂ - x₁ * y₁ * y₂ ^ 2 - 2 * x₁ * z₁ * x₂ * y₂ -
    y₁ ^ 2 * x₂ * y₂ - y₁ * z₁ * x₂ ^ 2 - y₁ * z₁ * z₂ ^ 2 - z₁ ^ 2 * y₂ * z₂

def l1Y (x₁ y₁ z₁ x₂ y₂ z₂ : R) : R :=
  3 * x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * z₂ ^ 2 + 4 * x₁ * z₁ * x₂ * z₂ -
    y₁ ^ 2 * y₂ ^ 2 + z₁ ^ 2 * x₂ ^ 2 - z₁ ^ 2 * z₂ ^ 2

def l1Z (x₁ y₁ z₁ x₂ y₂ z₂ : R) : R :=
  -3 * x₁ ^ 2 * x₂ * y₂ - 3 * x₁ * y₁ * x₂ ^ 2 + x₁ * y₁ * z₂ ^ 2 +
    2 * x₁ * z₁ * y₂ * z₂ - y₁ ^ 2 * y₂ * z₂ + 2 * y₁ * z₁ * x₂ * z₂ -
    y₁ * z₁ * y₂ ^ 2 + z₁ ^ 2 * x₂ * y₂

def l2X (x₁ y₁ z₁ x₂ y₂ z₂ : R) : R :=
  x₁ ^ 2 * z₂ ^ 2 + 2 * x₁ * y₁ * y₂ * z₂ + x₁ * z₁ * y₂ ^ 2 -
    y₁ ^ 2 * x₂ * z₂ - 2 * y₁ * z₁ * x₂ * y₂ - z₁ ^ 2 * x₂ ^ 2

def l2Y (x₁ y₁ z₁ x₂ y₂ z₂ : R) : R :=
  -3 * x₁ ^ 2 * x₂ * y₂ + 3 * x₁ * y₁ * x₂ ^ 2 - x₁ * y₁ * z₂ ^ 2 +
    2 * x₁ * z₁ * y₂ * z₂ - y₁ ^ 2 * y₂ * z₂ - 2 * y₁ * z₁ * x₂ * z₂ +
    y₁ * z₁ * y₂ ^ 2 + z₁ ^ 2 * x₂ * y₂

def l2Z (x₁ y₁ z₁ x₂ y₂ z₂ : R) : R :=
  3 * x₁ ^ 2 * x₂ * z₂ - 3 * x₁ * z₁ * x₂ ^ 2 - x₁ * z₁ * z₂ ^ 2 -
    y₁ ^ 2 * z₂ ^ 2 + z₁ ^ 2 * x₂ * z₂ + z₁ ^ 2 * y₂ ^ 2

def lawX (k : Fin 3) (x₁ y₁ z₁ x₂ y₂ z₂ : R) : R :=
  match k with
  | 0 => l0X x₁ y₁ z₁ x₂ y₂ z₂
  | 1 => l1X x₁ y₁ z₁ x₂ y₂ z₂
  | 2 => l2X x₁ y₁ z₁ x₂ y₂ z₂

def lawY (k : Fin 3) (x₁ y₁ z₁ x₂ y₂ z₂ : R) : R :=
  match k with
  | 0 => l0Y x₁ y₁ z₁ x₂ y₂ z₂
  | 1 => l1Y x₁ y₁ z₁ x₂ y₂ z₂
  | 2 => l2Y x₁ y₁ z₁ x₂ y₂ z₂

def lawZ (k : Fin 3) (x₁ y₁ z₁ x₂ y₂ z₂ : R) : R :=
  match k with
  | 0 => l0Z x₁ y₁ z₁ x₂ y₂ z₂
  | 1 => l1Z x₁ y₁ z₁ x₂ y₂ z₂
  | 2 => l2Z x₁ y₁ z₁ x₂ y₂ z₂

/-- All three laws are homogeneous of degree 2 in the first triple. -/
lemma lawX_scale₁ (k : Fin 3) (c x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    lawX k (c * x₁) (c * y₁) (c * z₁) x₂ y₂ z₂ = c ^ 2 * lawX k x₁ y₁ z₁ x₂ y₂ z₂ := by
  fin_cases k <;> simp [lawX, l0X, l1X, l2X] <;> ring

lemma lawY_scale₁ (k : Fin 3) (c x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    lawY k (c * x₁) (c * y₁) (c * z₁) x₂ y₂ z₂ = c ^ 2 * lawY k x₁ y₁ z₁ x₂ y₂ z₂ := by
  fin_cases k <;> simp [lawY, l0Y, l1Y, l2Y] <;> ring

lemma lawZ_scale₁ (k : Fin 3) (c x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    lawZ k (c * x₁) (c * y₁) (c * z₁) x₂ y₂ z₂ = c ^ 2 * lawZ k x₁ y₁ z₁ x₂ y₂ z₂ := by
  fin_cases k <;> simp [lawZ, l0Z, l1Z, l2Z] <;> ring

/-- All three laws are homogeneous of degree 2 in the second triple. -/
lemma lawX_scale₂ (k : Fin 3) (c x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    lawX k x₁ y₁ z₁ (c * x₂) (c * y₂) (c * z₂) = c ^ 2 * lawX k x₁ y₁ z₁ x₂ y₂ z₂ := by
  fin_cases k <;> simp [lawX, l0X, l1X, l2X] <;> ring

lemma lawY_scale₂ (k : Fin 3) (c x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    lawY k x₁ y₁ z₁ (c * x₂) (c * y₂) (c * z₂) = c ^ 2 * lawY k x₁ y₁ z₁ x₂ y₂ z₂ := by
  fin_cases k <;> simp [lawY, l0Y, l1Y, l2Y] <;> ring

lemma lawZ_scale₂ (k : Fin 3) (c x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    lawZ k x₁ y₁ z₁ (c * x₂) (c * y₂) (c * z₂) = c ^ 2 * lawZ k x₁ y₁ z₁ x₂ y₂ z₂ := by
  fin_cases k <;> simp [lawZ, l0Z, l1Z, l2Z] <;> ring

/-- On the affine chart `z₁ = z₂ = 1`, `l2Z = (x₂ - x₁)^3`. -/
lemma l2Z_affine {x₁ y₁ x₂ y₂ : R}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 - x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 - x₂) :
    l2Z x₁ y₁ 1 x₂ y₂ 1 = (x₂ - x₁) ^ 3 := by
  unfold l2Z; rw [h₁, h₂]; ring

/-- On the affine chart `z₁ = z₂ = 1`, `l2` agrees with the secant/chord addition formula. -/
lemma l2_match_chord_x {x₁ y₁ x₂ y₂ : R}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 - x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 - x₂) :
    l2X x₁ y₁ 1 x₂ y₂ 1 =
      (x₂ - x₁) * ((y₂ - y₁) ^ 2 - (x₁ + x₂) * (x₂ - x₁) ^ 2) := by
  unfold l2X
  linear_combination (2 * x₁ - x₂) * h₂ + (x₁ - 2 * x₂) * h₁

lemma l2_match_chord_y {x₁ y₁ x₂ y₂ : R}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 - x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 - x₂) :
    l2Y x₁ y₁ 1 x₂ y₂ 1 =
      (y₂ - y₁) * (x₁ * (x₂ - x₁) ^ 2 - ((y₂ - y₁) ^ 2 - (x₁ + x₂) * (x₂ - x₁) ^ 2)) -
        y₁ * (x₂ - x₁) ^ 3 := by
  unfold l2Y
  linear_combination (2 * y₂ - y₁) * h₁ + (y₂ - 2 * y₁) * h₂

/-- Completeness over any field of characteristic `≠ 2`: at least one of `lawY k` or `lawZ k`
is nonzero for every pair of points on `E`. -/
lemma laws_cover {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {x₁ y₁ z₁ x₂ y₂ z₂ : F}
    (hc₁ : curveEq x₁ y₁ z₁ = 0) (hc₂ : curveEq x₂ y₂ z₂ = 0)
    (hn₁ : x₁ ≠ 0 ∨ y₁ ≠ 0 ∨ z₁ ≠ 0) (hn₂ : x₂ ≠ 0 ∨ y₂ ≠ 0 ∨ z₂ ≠ 0) :
    ∃ k : Fin 3, lawY k x₁ y₁ z₁ x₂ y₂ z₂ ≠ 0 ∨ lawZ k x₁ y₁ z₁ x₂ y₂ z₂ ≠ 0 := by
  have hy₁ : y₁ ^ 2 * z₁ = x₁ ^ 3 - x₁ * z₁ ^ 2 := by
    unfold curveEq at hc₁; linear_combination hc₁
  have hy₂ : y₂ ^ 2 * z₂ = x₂ ^ 3 - x₂ * z₂ ^ 2 := by
    unfold curveEq at hc₂; linear_combination hc₂
  by_cases hz₁ : z₁ = 0
  · subst hz₁
    have hx₁ : x₁ = 0 := by
      have : x₁ ^ 3 = 0 := by simpa using hy₁.symm
      exact eq_zero_of_pow_eq_zero this
    subst hx₁
    have hyn₁ : y₁ ≠ 0 := by rcases hn₁ with h | h | h <;> simp_all
    by_cases hz₂ : z₂ = 0
    · subst hz₂
      have hx₂ : x₂ = 0 := by
        have : x₂ ^ 3 = 0 := by simpa using hy₂.symm
        exact eq_zero_of_pow_eq_zero this
      subst hx₂
      have hyn₂ : y₂ ≠ 0 := by rcases hn₂ with h | h | h <;> simp_all
      refine ⟨1, Or.inl ?_⟩
      simp [lawY, l1Y, hyn₁, hyn₂]
    · refine ⟨2, Or.inr ?_⟩
      simp [lawZ, l2Z, hyn₁, hz₂]
  · by_cases hz₂ : z₂ = 0
    · subst hz₂
      have hx₂ : x₂ = 0 := by
        have : x₂ ^ 3 = 0 := by simpa using hy₂.symm
        exact eq_zero_of_pow_eq_zero this
      subst hx₂
      have hyn₂ : y₂ ≠ 0 := by rcases hn₂ with h | h | h <;> simp_all
      by_cases hx₁ : x₁ = 0
      · subst hx₁
        by_cases hy₁0 : y₁ = 0
        · subst hy₁0
          refine ⟨2, Or.inr ?_⟩
          simp [lawZ, l2Z, hz₁, hyn₂]
        · refine ⟨2, Or.inl ?_⟩
          simp [lawY, l2Y, hz₁, hyn₂, hy₁0]
      · refine ⟨0, Or.inr ?_⟩
        simp [lawZ, l0Z, hz₁, hyn₂, hx₁]
    · -- Both affine: rescale by z₁⁻¹ and z₂⁻¹
      have h₁ : (y₁ / z₁) ^ 2 = (x₁ / z₁) ^ 3 - (x₁ / z₁) := by
        field_simp [hz₁]
        linear_combination hy₁
      have h₂ : (y₂ / z₂) ^ 2 = (x₂ / z₂) ^ 3 - (x₂ / z₂) := by
        field_simp [hz₂]
        linear_combination hy₂
      set a := x₁ / z₁; set b := y₁ / z₁; set c := x₂ / z₂; set d := y₂ / z₂
      suffices ∃ k : Fin 3, lawY k a b 1 c d 1 ≠ 0 ∨ lawZ k a b 1 c d 1 ≠ 0 by
        obtain ⟨k, hk⟩ := this
        refine ⟨k, ?_⟩
        have hY : lawY k x₁ y₁ z₁ x₂ y₂ z₂ = (z₁ * z₂) ^ 2 * lawY k a b 1 c d 1 := by
          have := lawY_scale₁ k z₁ a b 1 x₂ y₂ z₂
          have h1s : z₁ * a = x₁ := mul_div_cancel₀ x₁ hz₁
          have h2s : z₁ * b = y₁ := mul_div_cancel₀ y₁ hz₁
          have h3s : z₁ * 1 = z₁ := mul_one z₁
          rw [h1s, h2s, h3s] at this
          rw [this]
          have := lawY_scale₂ k z₂ a b 1 c d 1
          have h4s : z₂ * c = x₂ := mul_div_cancel₀ x₂ hz₂
          have h5s : z₂ * d = y₂ := mul_div_cancel₀ y₂ hz₂
          have h6s : z₂ * 1 = z₂ := mul_one z₂
          rw [h4s, h5s, h6s] at this
          rw [this]; ring
        have hZ : lawZ k x₁ y₁ z₁ x₂ y₂ z₂ = (z₁ * z₂) ^ 2 * lawZ k a b 1 c d 1 := by
          have := lawZ_scale₁ k z₁ a b 1 x₂ y₂ z₂
          have h1s : z₁ * a = x₁ := mul_div_cancel₀ x₁ hz₁
          have h2s : z₁ * b = y₁ := mul_div_cancel₀ y₁ hz₁
          have h3s : z₁ * 1 = z₁ := mul_one z₁
          rw [h1s, h2s, h3s] at this
          rw [this]
          have := lawZ_scale₂ k z₂ a b 1 c d 1
          have h4s : z₂ * c = x₂ := mul_div_cancel₀ x₂ hz₂
          have h5s : z₂ * d = y₂ := mul_div_cancel₀ y₂ hz₂
          have h6s : z₂ * 1 = z₂ := mul_one z₂
          rw [h4s, h5s, h6s] at this
          rw [this]; ring
        have hzz : (z₁ * z₂) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hz₁ hz₂)
        rcases hk with hk | hk
        · left; rw [hY]; exact mul_ne_zero hzz hk
        · right; rw [hZ]; exact mul_ne_zero hzz hk
      by_cases hxc : a = c
      · rw [← hxc] at h₂ ⊢
        have hd2 : d ^ 2 = b ^ 2 := by rw [h₂, h₁]
        have hbd : d = b ∨ d = -b := sq_eq_sq_iff_eq_or_eq_neg.mp hd2
        have hL1Y : l1Y a b 1 a (-b) 1 = -a ^ 6 + 5 * a ^ 4 + 5 * a ^ 2 - 1 := by
          unfold l1Y; linear_combination -b ^ 2 * h₁ - (a ^ 3 - a) * h₁
        have hL1Y' : l1Y a b 1 a b 1 = -a ^ 6 + 5 * a ^ 4 + 5 * a ^ 2 - 1 := by
          unfold l1Y; linear_combination -b ^ 2 * h₁ - (a ^ 3 - a) * h₁
        have h8 : (8 : F) ≠ 0 := by
          rw [show (8 : F) = 2 ^ 3 by norm_num]; exact pow_ne_zero 3 h2
        have hb_nonzero : b = 0 → l1Y a b 1 a b 1 ≠ 0 := by
          intro hb
          have ha : a * (a - 1) * (a + 1) = 0 := by
            have : a ^ 3 - a = 0 := by rw [← h₁, hb]; ring
            linear_combination this
          have : a = 0 ∨ a = 1 ∨ a = -1 := by
            rcases mul_eq_zero.mp ha with h | h
            · rcases mul_eq_zero.mp h with h | h
              · left; exact h
              · right; left; linear_combination h
            · right; right; linear_combination h
          rw [hL1Y']
          rcases this with ha0 | ha1 | ham1
          · rw [ha0]; norm_num
          · rw [ha1]; norm_num [h8]
          · rw [ham1]; norm_num [h8]
        rcases hbd with hdb | hdb
        · rw [hdb]
          by_cases hb : b = 0
          · exact ⟨1, Or.inl (hb_nonzero hb)⟩
          · refine ⟨1, Or.inr ?_⟩
            have hL1Z : l1Z a b 1 a b 1 = -8 * b ^ 3 := by
              unfold l1Z; linear_combination 6 * b * h₁
            simp only [lawZ, hL1Z]
            exact mul_ne_zero (neg_ne_zero.mpr h8) (pow_ne_zero 3 hb)
        · rw [hdb]
          by_cases hb : b = 0
          · refine ⟨1, Or.inl ?_⟩
            have := hb_nonzero hb
            rw [hL1Y', ← hL1Y] at this
            exact this
          · refine ⟨2, Or.inl ?_⟩
            have hL2Y : l2Y a b 1 a (-b) 1 = 8 * b ^ 3 := by
              unfold l2Y; linear_combination -6 * b * h₁
            simp only [lawY, hL2Y]
            exact mul_ne_zero h8 (pow_ne_zero 3 hb)
      · refine ⟨2, Or.inr ?_⟩
        simp only [lawZ, l2Z_affine h₁ h₂]
        exact pow_ne_zero 3 (sub_ne_zero.mpr (Ne.symm hxc))

lemma l0_on_curve {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : curveEq x₁ y₁ z₁ = 0) (h₂ : curveEq x₂ y₂ z₂ = 0) :
    curveEq (l0X x₁ y₁ z₁ x₂ y₂ z₂) (l0Y x₁ y₁ z₁ x₂ y₂ z₂) (l0Z x₁ y₁ z₁ x₂ y₂ z₂) = 0 := by
  unfold curveEq at h₁ h₂ ⊢
  unfold l0X l0Y l0Z
  linear_combination (5 * z₁ ^ 3 * x₂ * y₂ ^ 2 * z₂ ^ 3 + z₁ ^ 3 * x₂ ^ 2 * z₂ ^ 4 + 2 * z₁ ^ 3 * x₂ ^ 3 * y₂ ^ 2 * z₂ - 3 * z₁ ^ 3 * x₂ ^ 4 * z₂ ^ 2 + 2 * z₁ ^ 3 * x₂ ^ 6 - 4 * y₁ * z₁ ^ 2 * x₂ * y₂ * z₂ ^ 4 - 4 * y₁ * z₁ ^ 2 * x₂ ^ 2 * y₂ ^ 3 * z₂ - 4 * y₁ * z₁ ^ 2 * x₂ ^ 3 * y₂ * z₂ ^ 2 - 8 * y₁ * z₁ ^ 2 * x₂ ^ 5 * y₂ + y₁ ^ 2 * z₁ * x₂ * z₂ ^ 5 + 6 * y₁ ^ 2 * z₁ * x₂ ^ 2 * y₂ ^ 2 * z₂ ^ 2 + y₁ ^ 2 * z₁ * x₂ ^ 3 * z₂ ^ 3 + 9 * y₁ ^ 2 * z₁ * x₂ ^ 4 * y₂ ^ 2 + 6 * y₁ ^ 2 * z₁ * x₂ ^ 5 * z₂ - 2 * y₁ ^ 3 * x₂ ^ 2 * y₂ * z₂ ^ 3 - 2 * y₁ ^ 3 * x₂ ^ 3 * y₂ ^ 3 - 6 * y₁ ^ 3 * x₂ ^ 4 * y₂ * z₂ - 5 * x₁ * z₁ ^ 2 * y₂ ^ 2 * z₂ ^ 4 - x₁ * z₁ ^ 2 * x₂ * z₂ ^ 5 + 2 * x₁ * z₁ ^ 2 * x₂ * y₂ ^ 4 * z₂ + 24 * x₁ * z₁ ^ 2 * x₂ ^ 2 * y₂ ^ 2 * z₂ ^ 2 + 11 * x₁ * z₁ ^ 2 * x₂ ^ 3 * z₂ ^ 3 - 2 * x₁ * z₁ ^ 2 * x₂ ^ 4 * y₂ ^ 2 - 10 * x₁ * z₁ ^ 2 * x₂ ^ 5 * z₂ + 2 * x₁ * y₁ * z₁ * y₂ * z₂ ^ 5 - 18 * x₁ * y₁ * z₁ * x₂ ^ 2 * y₂ * z₂ ^ 3 - 6 * x₁ * y₁ * z₁ * x₂ ^ 3 * y₂ ^ 3 - 2 * x₁ * y₁ ^ 2 * x₂ * y₂ ^ 2 * z₂ ^ 3 + 5 * x₁ * y₁ ^ 2 * x₂ ^ 2 * z₂ ^ 4 + 3 * x₁ * y₁ ^ 2 * x₂ ^ 2 * y₂ ^ 4 + 3 * x₁ * y₁ ^ 2 * x₂ ^ 6 - x₁ ^ 2 * z₁ * z₂ ^ 6 - 6 * x₁ ^ 2 * z₁ * y₂ ^ 4 * z₂ ^ 2 - 28 * x₁ ^ 2 * z₁ * x₂ * y₂ ^ 2 * z₂ ^ 3 - 8 * x₁ ^ 2 * z₁ * x₂ ^ 2 * z₂ ^ 4 - 3 * x₁ ^ 2 * z₁ * x₂ ^ 2 * y₂ ^ 4 + 24 * x₁ ^ 2 * z₁ * x₂ ^ 3 * y₂ ^ 2 * z₂ + 15 * x₁ ^ 2 * z₁ * x₂ ^ 4 * z₂ ^ 2 - 6 * x₁ ^ 2 * z₁ * x₂ ^ 6 + 4 * x₁ ^ 2 * y₁ * y₂ ^ 3 * z₂ ^ 3 + 12 * x₁ ^ 2 * y₁ * x₂ * y₂ * z₂ ^ 4 - 12 * x₁ ^ 2 * y₁ * x₂ ^ 3 * y₂ * z₂ ^ 2 - 2 * x₁ ^ 3 * y₂ ^ 2 * z₂ ^ 4 - x₁ ^ 3 * y₂ ^ 6 - 5 * x₁ ^ 3 * x₂ * z₂ ^ 5 - 18 * x₁ ^ 3 * x₂ ^ 2 * y₂ ^ 2 * z₂ ^ 2 - 7 * x₁ ^ 3 * x₂ ^ 3 * z₂ ^ 3 + 3 * x₁ ^ 3 * x₂ ^ 4 * y₂ ^ 2 + 12 * x₁ ^ 3 * x₂ ^ 5 * z₂) * h₁ + (z₁ ^ 6 * x₂ ^ 2 * z₂ - 2 * y₁ * z₁ ^ 5 * x₂ * y₂ * z₂ + y₁ ^ 6 * x₂ ^ 3 - x₁ * z₁ ^ 5 * y₂ ^ 2 * z₂ - 4 * x₁ * z₁ ^ 5 * x₂ * z₂ ^ 2 + 3 * x₁ * z₁ ^ 5 * x₂ ^ 3 + 4 * x₁ * y₁ * z₁ ^ 4 * y₂ * z₂ ^ 2 - 8 * x₁ * y₁ * z₁ ^ 4 * x₂ ^ 2 * y₂ + 4 * x₁ ^ 2 * z₁ ^ 4 * z₂ ^ 3 - 7 * x₁ ^ 2 * z₁ ^ 4 * x₂ * y₂ ^ 2 - 14 * x₁ ^ 2 * z₁ ^ 4 * x₂ ^ 2 * z₂ + 2 * x₁ ^ 2 * y₁ * z₁ ^ 3 * y₂ ^ 3 + 18 * x₁ ^ 2 * y₁ * z₁ ^ 3 * x₂ * y₂ * z₂ - 3 * x₁ ^ 2 * y₁ ^ 4 * x₂ * y₂ ^ 2 + 3 * x₁ ^ 2 * y₁ ^ 4 * x₂ ^ 2 * z₂ + 5 * x₁ ^ 3 * z₁ ^ 3 * y₂ ^ 2 * z₂ + 16 * x₁ ^ 3 * z₁ ^ 3 * x₂ * z₂ ^ 2 - 9 * x₁ ^ 3 * z₁ ^ 3 * x₂ ^ 3 + 8 * x₁ ^ 3 * y₁ * z₁ ^ 2 * x₂ ^ 2 * y₂ + 2 * x₁ ^ 3 * y₁ ^ 3 * y₂ ^ 3 + 6 * x₁ ^ 3 * y₁ ^ 3 * x₂ * y₂ * z₂ + 2 * x₁ ^ 4 * z₁ ^ 2 * x₂ * y₂ ^ 2 + 25 * x₁ ^ 4 * z₁ ^ 2 * x₂ ^ 2 * z₂ + 6 * x₁ ^ 4 * y₁ * z₁ * y₂ ^ 3 - 9 * x₁ ^ 4 * y₁ ^ 2 * y₂ ^ 2 * z₂ - 3 * x₁ ^ 4 * y₁ ^ 2 * x₂ ^ 3 - 12 * x₁ ^ 5 * z₁ * y₂ ^ 2 * z₂ - 12 * x₁ ^ 5 * z₁ * x₂ * z₂ ^ 2 + 6 * x₁ ^ 5 * z₁ * x₂ ^ 3 + 12 * x₁ ^ 5 * y₁ * y₂ * z₂ ^ 2 - 4 * x₁ ^ 6 * z₂ ^ 3 - 3 * x₁ ^ 6 * x₂ * y₂ ^ 2 - 12 * x₁ ^ 6 * x₂ ^ 2 * z₂) * h₂

lemma l1_on_curve {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : curveEq x₁ y₁ z₁ = 0) (h₂ : curveEq x₂ y₂ z₂ = 0) :
    curveEq (l1X x₁ y₁ z₁ x₂ y₂ z₂) (l1Y x₁ y₁ z₁ x₂ y₂ z₂) (l1Z x₁ y₁ z₁ x₂ y₂ z₂) = 0 := by
  unfold curveEq at h₁ h₂ ⊢
  unfold l1X l1Y l1Z
  linear_combination (2 * z₁ ^ 3 * y₂ * z₂ ^ 5 - z₁ ^ 3 * y₂ ^ 5 * z₂ + 13 * z₁ ^ 3 * x₂ * y₂ ^ 3 * z₂ ^ 2 - z₁ ^ 3 * x₂ ^ 3 * y₂ ^ 3 - 2 * z₁ ^ 3 * x₂ ^ 4 * y₂ * z₂ + y₁ * z₁ ^ 2 * z₂ ^ 6 - 5 * y₁ * z₁ ^ 2 * y₂ ^ 4 * z₂ ^ 2 + 20 * y₁ * z₁ ^ 2 * x₂ * y₂ ^ 2 * z₂ ^ 3 - y₁ * z₁ ^ 2 * x₂ ^ 2 * z₂ ^ 4 + 3 * y₁ * z₁ ^ 2 * x₂ ^ 2 * y₂ ^ 4 + 4 * y₁ * z₁ ^ 2 * x₂ ^ 3 * y₂ ^ 2 * z₂ - y₁ * z₁ ^ 2 * x₂ ^ 4 * z₂ ^ 2 + y₁ * z₁ ^ 2 * x₂ ^ 6 - 5 * y₁ ^ 2 * z₁ * y₂ ^ 3 * z₂ ^ 3 + 7 * y₁ ^ 2 * z₁ * x₂ * y₂ * z₂ ^ 4 + 9 * y₁ ^ 2 * z₁ * x₂ ^ 2 * y₂ ^ 3 * z₂ + 6 * y₁ ^ 2 * z₁ * x₂ ^ 3 * y₂ * z₂ ^ 2 + 3 * y₁ ^ 2 * z₁ * x₂ ^ 5 * y₂ - y₁ ^ 3 * y₂ ^ 2 * z₂ ^ 4 - y₁ ^ 3 * y₂ ^ 6 + 6 * y₁ ^ 3 * x₂ ^ 2 * y₂ ^ 2 * z₂ ^ 2 + 3 * y₁ ^ 3 * x₂ ^ 4 * y₂ ^ 2 + 25 * x₁ * z₁ ^ 2 * y₂ ^ 3 * z₂ ^ 3 + 5 * x₁ * z₁ ^ 2 * x₂ * y₂ * z₂ ^ 4 + 3 * x₁ * z₁ ^ 2 * x₂ ^ 2 * y₂ ^ 3 * z₂ + 2 * x₁ * z₁ ^ 2 * x₂ ^ 3 * y₂ * z₂ ^ 2 + 9 * x₁ * z₁ ^ 2 * x₂ ^ 5 * y₂ + 14 * x₁ * y₁ * z₁ * y₂ ^ 2 * z₂ ^ 4 + 2 * x₁ * y₁ * z₁ * x₂ * z₂ ^ 5 + 18 * x₁ * y₁ * z₁ * x₂ * y₂ ^ 4 * z₂ + 12 * x₁ * y₁ * z₁ * x₂ ^ 3 * z₂ ^ 3 + 18 * x₁ * y₁ * z₁ * x₂ ^ 4 * y₂ ^ 2 + 18 * x₁ * y₁ * z₁ * x₂ ^ 5 * z₂ + 2 * x₁ * y₁ ^ 2 * y₂ * z₂ ^ 5 + 18 * x₁ * y₁ ^ 2 * x₂ * y₂ ^ 3 * z₂ ^ 2 + 12 * x₁ * y₁ ^ 2 * x₂ ^ 2 * y₂ * z₂ ^ 3 + 6 * x₁ * y₁ ^ 2 * x₂ ^ 3 * y₂ ^ 3 + 18 * x₁ * y₁ ^ 2 * x₂ ^ 4 * y₂ * z₂ - 2 * x₁ ^ 2 * z₁ * y₂ * z₂ ^ 5 + 6 * x₁ ^ 2 * z₁ * y₂ ^ 5 * z₂ - 12 * x₁ ^ 2 * z₁ * x₂ * y₂ ^ 3 * z₂ ^ 2 + 12 * x₁ ^ 2 * z₁ * x₂ ^ 2 * y₂ * z₂ ^ 3 + 12 * x₁ ^ 2 * z₁ * x₂ ^ 3 * y₂ ^ 3 + 54 * x₁ ^ 2 * z₁ * x₂ ^ 4 * y₂ * z₂ - x₁ ^ 2 * y₁ * z₂ ^ 6 + 9 * x₁ ^ 2 * y₁ * y₂ ^ 4 * z₂ ^ 2 + 12 * x₁ ^ 2 * y₁ * x₂ * y₂ ^ 2 * z₂ ^ 3 + 9 * x₁ ^ 2 * y₁ * x₂ ^ 2 * z₂ ^ 4 + 9 * x₁ ^ 2 * y₁ * x₂ ^ 2 * y₂ ^ 4 + 60 * x₁ ^ 2 * y₁ * x₂ ^ 3 * y₂ ^ 2 * z₂ + 33 * x₁ ^ 2 * y₁ * x₂ ^ 4 * z₂ ^ 2 - 9 * x₁ ^ 2 * y₁ * x₂ ^ 6 - x₁ ^ 3 * y₂ ^ 3 * z₂ ^ 3 + 3 * x₁ ^ 3 * x₂ * y₂ * z₂ ^ 4 + 69 * x₁ ^ 3 * x₂ ^ 2 * y₂ ^ 3 * z₂ + 78 * x₁ ^ 3 * x₂ ^ 3 * y₂ * z₂ ^ 2 - 33 * x₁ ^ 3 * x₂ ^ 5 * y₂) * h₁ + (z₁ ^ 6 * y₂ * z₂ ^ 2 - z₁ ^ 6 * x₂ ^ 2 * y₂ + 2 * y₁ * z₁ ^ 5 * z₂ ^ 3 + 2 * y₁ * z₁ ^ 5 * x₂ * y₂ ^ 2 - 2 * y₁ * z₁ ^ 5 * x₂ ^ 2 * z₂ - y₁ ^ 6 * y₂ ^ 3 + x₁ * z₁ ^ 5 * y₂ ^ 3 - 12 * x₁ * z₁ ^ 5 * x₂ * y₂ * z₂ + 12 * x₁ * y₁ * z₁ ^ 4 * y₂ ^ 2 * z₂ - 20 * x₁ * y₁ * z₁ ^ 4 * x₂ * z₂ ^ 2 + 4 * x₁ * y₁ * z₁ ^ 4 * x₂ ^ 3 - 26 * x₁ ^ 2 * z₁ ^ 4 * y₂ * z₂ ^ 2 + 6 * x₁ ^ 2 * z₁ ^ 4 * x₂ ^ 2 * y₂ - 14 * x₁ ^ 2 * y₁ * z₁ ^ 3 * z₂ ^ 3 - 6 * x₁ ^ 2 * y₁ * z₁ ^ 3 * x₂ * y₂ ^ 2 + 30 * x₁ ^ 2 * y₁ * z₁ ^ 3 * x₂ ^ 2 * z₂ + 3 * x₁ ^ 2 * y₁ ^ 4 * y₂ * z₂ ^ 2 + 9 * x₁ ^ 2 * y₁ ^ 4 * x₂ ^ 2 * y₂ - 7 * x₁ ^ 3 * z₁ ^ 3 * y₂ ^ 3 + 44 * x₁ ^ 3 * z₁ ^ 3 * x₂ * y₂ * z₂ - 8 * x₁ ^ 3 * y₁ * z₁ ^ 2 * y₂ ^ 2 * z₂ + 24 * x₁ ^ 3 * y₁ * z₁ ^ 2 * x₂ * z₂ ^ 2 + 8 * x₁ ^ 3 * y₁ * z₁ ^ 2 * x₂ ^ 3 - 2 * x₁ ^ 3 * y₁ ^ 3 * z₂ ^ 3 + 6 * x₁ ^ 3 * y₁ ^ 3 * x₂ * y₂ ^ 2 + 18 * x₁ ^ 3 * y₁ ^ 3 * x₂ ^ 2 * z₂ + 25 * x₁ ^ 4 * z₁ ^ 2 * y₂ * z₂ ^ 2 - 33 * x₁ ^ 4 * z₁ ^ 2 * x₂ ^ 2 * y₂ + 12 * x₁ ^ 4 * y₁ * z₁ * z₂ ^ 3 + 36 * x₁ ^ 4 * y₁ * z₁ * x₂ * y₂ ^ 2 + 36 * x₁ ^ 4 * y₁ * z₁ * x₂ ^ 2 * z₂ + 3 * x₁ ^ 4 * y₁ ^ 2 * y₂ ^ 3 + 36 * x₁ ^ 4 * y₁ ^ 2 * x₂ * y₂ * z₂ + 6 * x₁ ^ 5 * z₁ * y₂ ^ 3 + 12 * x₁ ^ 5 * y₁ * y₂ ^ 2 * z₂ + 12 * x₁ ^ 5 * y₁ * x₂ * z₂ ^ 2 + 36 * x₁ ^ 5 * y₁ * x₂ ^ 3 + 60 * x₁ ^ 6 * x₂ ^ 2 * y₂) * h₂

lemma l2_on_curve {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : curveEq x₁ y₁ z₁ = 0) (h₂ : curveEq x₂ y₂ z₂ = 0) :
    curveEq (l2X x₁ y₁ z₁ x₂ y₂ z₂) (l2Y x₁ y₁ z₁ x₂ y₂ z₂) (l2Z x₁ y₁ z₁ x₂ y₂ z₂) = 0 := by
  unfold curveEq at h₁ h₂ ⊢
  unfold l2X l2Y l2Z
  linear_combination (z₁ ^ 3 * y₂ ^ 6 - 6 * z₁ ^ 3 * x₂ * y₂ ^ 4 * z₂ - 3 * z₁ ^ 3 * x₂ ^ 2 * y₂ ^ 2 * z₂ ^ 2 + 5 * z₁ ^ 3 * x₂ ^ 3 * z₂ ^ 3 + 12 * z₁ ^ 3 * x₂ ^ 4 * y₂ ^ 2 + 3 * z₁ ^ 3 * x₂ ^ 5 * z₂ - 2 * y₁ * z₁ ^ 2 * y₂ ^ 5 * z₂ + 4 * y₁ * z₁ ^ 2 * x₂ * y₂ ^ 3 * z₂ ^ 2 + 12 * y₁ * z₁ ^ 2 * x₂ ^ 2 * y₂ * z₂ ^ 3 + 8 * y₁ * z₁ ^ 2 * x₂ ^ 3 * y₂ ^ 3 + 12 * y₁ * z₁ ^ 2 * x₂ ^ 4 * y₂ * z₂ + 9 * y₁ ^ 2 * z₁ * x₂ * y₂ ^ 2 * z₂ ^ 3 - 3 * y₁ ^ 2 * z₁ * x₂ ^ 2 * z₂ ^ 4 + 12 * y₁ ^ 2 * z₁ * x₂ ^ 3 * y₂ ^ 2 * z₂ + 3 * y₁ ^ 2 * z₁ * x₂ ^ 4 * z₂ ^ 2 + 2 * y₁ ^ 3 * y₂ ^ 3 * z₂ ^ 3 - 6 * y₁ ^ 3 * x₂ * y₂ * z₂ ^ 4 + 6 * y₁ ^ 3 * x₂ ^ 3 * y₂ * z₂ ^ 2 - 9 * x₁ * z₁ ^ 2 * y₂ ^ 4 * z₂ ^ 2 - 9 * x₁ * z₁ ^ 2 * x₂ * y₂ ^ 2 * z₂ ^ 3 + 3 * x₁ * z₁ ^ 2 * x₂ ^ 2 * z₂ ^ 4 - 9 * x₁ * z₁ ^ 2 * x₂ ^ 2 * y₂ ^ 4 - 24 * x₁ * z₁ ^ 2 * x₂ ^ 3 * y₂ ^ 2 * z₂ - 27 * x₁ * z₁ ^ 2 * x₂ ^ 4 * z₂ ^ 2 - 6 * x₁ * y₁ * z₁ * y₂ ^ 3 * z₂ ^ 3 + 6 * x₁ * y₁ * z₁ * x₂ * y₂ * z₂ ^ 4 - 36 * x₁ * y₁ * z₁ * x₂ ^ 2 * y₂ ^ 3 * z₂ - 54 * x₁ * y₁ * z₁ * x₂ ^ 3 * y₂ * z₂ ^ 2 + 6 * x₁ * y₁ ^ 2 * y₂ ^ 2 * z₂ ^ 4 - 6 * x₁ * y₁ ^ 2 * x₂ * z₂ ^ 5 - 36 * x₁ * y₁ ^ 2 * x₂ ^ 2 * y₂ ^ 2 * z₂ ^ 2 + 6 * x₁ * y₁ ^ 2 * x₂ ^ 3 * z₂ ^ 3 - 3 * x₁ ^ 2 * z₁ * y₂ ^ 2 * z₂ ^ 4 + 36 * x₁ ^ 2 * z₁ * x₂ * y₂ ^ 4 * z₂ + 36 * x₁ ^ 2 * z₁ * x₂ ^ 2 * y₂ ^ 2 * z₂ ^ 2 - 12 * x₁ ^ 2 * z₁ * x₂ ^ 3 * z₂ ^ 3 - 9 * x₁ ^ 2 * z₁ * x₂ ^ 4 * y₂ ^ 2 + 36 * x₁ ^ 2 * z₁ * x₂ ^ 5 * z₂ + 6 * x₁ ^ 2 * y₁ * y₂ * z₂ ^ 5 + 36 * x₁ ^ 2 * y₁ * x₂ * y₂ ^ 3 * z₂ ^ 2 + 18 * x₁ ^ 2 * y₁ * x₂ ^ 4 * y₂ * z₂ + x₁ ^ 3 * z₂ ^ 6 - 12 * x₁ ^ 3 * y₂ ^ 4 * z₂ ^ 2 + 21 * x₁ ^ 3 * x₂ * y₂ ^ 2 * z₂ ^ 3 + 24 * x₁ ^ 3 * x₂ ^ 2 * z₂ ^ 4 + 12 * x₁ ^ 3 * x₂ ^ 3 * y₂ ^ 2 * z₂ - 6 * x₁ ^ 3 * x₂ ^ 4 * z₂ ^ 2 - 27 * x₁ ^ 3 * x₂ ^ 6) * h₁ + (-z₁ ^ 6 * x₂ ^ 3 - 6 * y₁ * z₁ ^ 5 * x₂ ^ 2 * y₂ - y₁ ^ 6 * z₂ ^ 3 + 12 * x₁ * z₁ ^ 5 * x₂ * y₂ ^ 2 - 3 * x₁ * z₁ ^ 5 * x₂ ^ 2 * z₂ + 8 * x₁ * y₁ * z₁ ^ 4 * y₂ ^ 3 - 12 * x₁ * y₁ * z₁ ^ 4 * x₂ * y₂ * z₂ + 12 * x₁ ^ 2 * z₁ ^ 4 * y₂ ^ 2 * z₂ - 3 * x₁ ^ 2 * z₁ ^ 4 * x₂ * z₂ ^ 2 + 9 * x₁ ^ 2 * z₁ ^ 4 * x₂ ^ 3 - 6 * x₁ ^ 2 * y₁ * z₁ ^ 3 * y₂ * z₂ ^ 2 + 36 * x₁ ^ 2 * y₁ * z₁ ^ 3 * x₂ ^ 2 * y₂ + 9 * x₁ ^ 2 * y₁ ^ 4 * x₂ * z₂ ^ 2 - 2 * x₁ ^ 3 * z₁ ^ 3 * z₂ ^ 3 - 48 * x₁ ^ 3 * z₁ ^ 3 * x₂ * y₂ ^ 2 + 15 * x₁ ^ 3 * z₁ ^ 3 * x₂ ^ 2 * z₂ - 8 * x₁ ^ 3 * y₁ * z₁ ^ 2 * y₂ ^ 3 + 24 * x₁ ^ 3 * y₁ * z₁ ^ 2 * x₂ * y₂ * z₂ - 6 * x₁ ^ 3 * y₁ ^ 3 * y₂ * z₂ ^ 2 - 6 * x₁ ^ 4 * z₁ ^ 2 * x₂ * z₂ ^ 2 - 27 * x₁ ^ 4 * z₁ ^ 2 * x₂ ^ 3 - 18 * x₁ ^ 4 * y₁ * z₁ * y₂ * z₂ ^ 2 - 54 * x₁ ^ 4 * y₁ * z₁ * x₂ ^ 2 * y₂ - 6 * x₁ ^ 4 * y₁ ^ 2 * z₂ ^ 3 - 27 * x₁ ^ 4 * y₁ ^ 2 * x₂ ^ 2 * z₂ - 6 * x₁ ^ 5 * z₁ * z₂ ^ 3 + 36 * x₁ ^ 5 * z₁ * x₂ * y₂ ^ 2 - 36 * x₁ ^ 5 * z₁ * x₂ ^ 2 * z₂ + 36 * x₁ ^ 5 * y₁ * x₂ * y₂ * z₂ - 12 * x₁ ^ 6 * y₂ ^ 2 * z₂ + 33 * x₁ ^ 6 * x₂ * z₂ ^ 2 + 27 * x₁ ^ 6 * x₂ ^ 3) * h₂

lemma l0_l1_compat_XY {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : curveEq x₁ y₁ z₁ = 0) (h₂ : curveEq x₂ y₂ z₂ = 0) :
    l0X x₁ y₁ z₁ x₂ y₂ z₂ * l1Y x₁ y₁ z₁ x₂ y₂ z₂ =
      l0Y x₁ y₁ z₁ x₂ y₂ z₂ * l1X x₁ y₁ z₁ x₂ y₂ z₂ := by
  unfold curveEq at h₁ h₂
  unfold l0X l0Y l1X l1Y
  linear_combination (-z₁ * z₂ ^ 4 + 3 * z₁ * x₂ * y₂ ^ 2 * z₂ - 3 * z₁ * x₂ ^ 2 * z₂ ^ 2 - 3 * x₁ * y₂ ^ 2 * z₂ ^ 2 - 4 * x₁ * x₂ * z₂ ^ 3 + 3 * x₁ * x₂ ^ 2 * y₂ ^ 2) * h₁ + (z₁ ^ 4 * z₂ + x₁ * z₁ ^ 3 * x₂ + 6 * x₁ ^ 2 * z₁ ^ 2 * z₂ - 3 * x₁ ^ 2 * y₁ ^ 2 * x₂ + 3 * x₁ ^ 3 * z₁ * x₂ - 3 * x₁ ^ 4 * z₂) * h₂

lemma l0_l1_compat_XZ {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : curveEq x₁ y₁ z₁ = 0) (h₂ : curveEq x₂ y₂ z₂ = 0) :
    l0X x₁ y₁ z₁ x₂ y₂ z₂ * l1Z x₁ y₁ z₁ x₂ y₂ z₂ =
      l0Z x₁ y₁ z₁ x₂ y₂ z₂ * l1X x₁ y₁ z₁ x₂ y₂ z₂ := by
  unfold curveEq at h₁ h₂
  unfold l0X l0Z l1X l1Z
  linear_combination (y₁ * x₂ * z₂ ^ 3 - 3 * y₁ * x₂ ^ 2 * y₂ ^ 2 + 3 * y₁ * x₂ ^ 3 * z₂ + x₁ * y₂ * z₂ ^ 3 - 3 * x₁ * x₂ * y₂ ^ 3 + 3 * x₁ * x₂ ^ 2 * y₂ * z₂) * h₁ + (-y₁ * z₁ ^ 3 * x₂ - x₁ * z₁ ^ 3 * y₂ + 3 * x₁ * y₁ ^ 3 * x₂ - 3 * x₁ ^ 2 * y₁ * z₁ * x₂ + 3 * x₁ ^ 2 * y₁ ^ 2 * y₂ - 3 * x₁ ^ 3 * z₁ * y₂) * h₂

lemma l0_l1_compat_YZ {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : curveEq x₁ y₁ z₁ = 0) (h₂ : curveEq x₂ y₂ z₂ = 0) :
    l0Y x₁ y₁ z₁ x₂ y₂ z₂ * l1Z x₁ y₁ z₁ x₂ y₂ z₂ =
      l0Z x₁ y₁ z₁ x₂ y₂ z₂ * l1Y x₁ y₁ z₁ x₂ y₂ z₂ := by
  unfold curveEq at h₁ h₂
  unfold l0Y l0Z l1Y l1Z
  linear_combination (-z₁ * x₂ * z₂ ^ 3 + 3 * z₁ * x₂ ^ 2 * y₂ ^ 2 - 3 * z₁ * x₂ ^ 3 * z₂ + y₁ * y₂ * z₂ ^ 3 - 3 * y₁ * x₂ * y₂ ^ 3 + 3 * y₁ * x₂ ^ 2 * y₂ * z₂ - x₁ * z₂ ^ 4 - 6 * x₁ * x₂ ^ 2 * z₂ ^ 2 + 3 * x₁ * x₂ ^ 4) * h₁ + (z₁ ^ 4 * x₂ - y₁ * z₁ ^ 3 * y₂ + x₁ * z₁ ^ 3 * z₂ + 3 * x₁ * y₁ ^ 3 * y₂ + 6 * x₁ ^ 2 * z₁ ^ 2 * x₂ - 3 * x₁ ^ 2 * y₁ * z₁ * y₂ - 3 * x₁ ^ 2 * y₁ ^ 2 * z₂ + 3 * x₁ ^ 3 * z₁ * z₂ - 3 * x₁ ^ 4 * x₂) * h₂

lemma l0_l2_compat_XY {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : curveEq x₁ y₁ z₁ = 0) (h₂ : curveEq x₂ y₂ z₂ = 0) :
    l0X x₁ y₁ z₁ x₂ y₂ z₂ * l2Y x₁ y₁ z₁ x₂ y₂ z₂ =
      l0Y x₁ y₁ z₁ x₂ y₂ z₂ * l2X x₁ y₁ z₁ x₂ y₂ z₂ := by
  unfold curveEq at h₁ h₂
  unfold l0X l0Y l2X l2Y
  linear_combination (-y₁ * x₂ * z₂ ^ 3 + 3 * y₁ * x₂ ^ 2 * y₂ ^ 2 - 3 * y₁ * x₂ ^ 3 * z₂ + x₁ * y₂ * z₂ ^ 3 - 3 * x₁ * x₂ * y₂ ^ 3 + 3 * x₁ * x₂ ^ 2 * y₂ * z₂) * h₁ + (y₁ * z₁ ^ 3 * x₂ - x₁ * z₁ ^ 3 * y₂ - 3 * x₁ * y₁ ^ 3 * x₂ + 3 * x₁ ^ 2 * y₁ * z₁ * x₂ + 3 * x₁ ^ 2 * y₁ ^ 2 * y₂ - 3 * x₁ ^ 3 * z₁ * y₂) * h₂

lemma l0_l2_compat_XZ {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : curveEq x₁ y₁ z₁ = 0) (h₂ : curveEq x₂ y₂ z₂ = 0) :
    l0X x₁ y₁ z₁ x₂ y₂ z₂ * l2Z x₁ y₁ z₁ x₂ y₂ z₂ =
      l0Z x₁ y₁ z₁ x₂ y₂ z₂ * l2X x₁ y₁ z₁ x₂ y₂ z₂ := by
  unfold curveEq at h₁ h₂
  unfold l0X l0Z l2X l2Z
  linear_combination (z₁ * x₂ * z₂ ^ 3 - 3 * z₁ * x₂ ^ 2 * y₂ ^ 2 + 3 * z₁ * x₂ ^ 3 * z₂ - x₁ * z₂ ^ 4 + 6 * x₁ * x₂ * y₂ ^ 2 * z₂ - 3 * x₁ * x₂ ^ 4) * h₁ + (-z₁ ^ 4 * x₂ + x₁ * z₁ ^ 3 * z₂ - 6 * x₁ ^ 2 * z₁ ^ 2 * x₂ - 3 * x₁ ^ 2 * y₁ ^ 2 * z₂ + 3 * x₁ ^ 3 * z₁ * z₂ + 3 * x₁ ^ 4 * x₂) * h₂

lemma l0_l2_compat_YZ {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : curveEq x₁ y₁ z₁ = 0) (h₂ : curveEq x₂ y₂ z₂ = 0) :
    l0Y x₁ y₁ z₁ x₂ y₂ z₂ * l2Z x₁ y₁ z₁ x₂ y₂ z₂ =
      l0Z x₁ y₁ z₁ x₂ y₂ z₂ * l2Y x₁ y₁ z₁ x₂ y₂ z₂ := by
  unfold curveEq at h₁ h₂
  unfold l0Y l0Z l2Y l2Z
  linear_combination (-z₁ * y₂ * z₂ ^ 3 + 3 * z₁ * x₂ * y₂ ^ 3 - 3 * z₁ * x₂ ^ 2 * y₂ * z₂ + y₁ * z₂ ^ 4 - 3 * y₁ * x₂ * y₂ ^ 2 * z₂ + 3 * y₁ * x₂ ^ 2 * z₂ ^ 2 - 3 * x₁ * y₂ ^ 3 * z₂ - 3 * x₁ * x₂ * y₂ * z₂ ^ 2 + 3 * x₁ * x₂ ^ 3 * y₂) * h₁ + (z₁ ^ 4 * y₂ - y₁ * z₁ ^ 3 * z₂ + 3 * x₁ * y₁ ^ 3 * z₂ + 6 * x₁ ^ 2 * z₁ ^ 2 * y₂ - 3 * x₁ ^ 2 * y₁ * z₁ * z₂ - 3 * x₁ ^ 4 * y₂) * h₂

lemma l1_l2_compat_XY {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : curveEq x₁ y₁ z₁ = 0) (h₂ : curveEq x₂ y₂ z₂ = 0) :
    l1X x₁ y₁ z₁ x₂ y₂ z₂ * l2Y x₁ y₁ z₁ x₂ y₂ z₂ =
      l1Y x₁ y₁ z₁ x₂ y₂ z₂ * l2X x₁ y₁ z₁ x₂ y₂ z₂ := by
  unfold curveEq at h₁ h₂
  unfold l1X l1Y l2X l2Y
  linear_combination (z₁ * x₂ * z₂ ^ 3 - 3 * z₁ * x₂ ^ 2 * y₂ ^ 2 + 3 * z₁ * x₂ ^ 3 * z₂ + y₁ * y₂ * z₂ ^ 3 - 3 * y₁ * x₂ * y₂ ^ 3 + 3 * y₁ * x₂ ^ 2 * y₂ * z₂ + x₁ * z₂ ^ 4 + 6 * x₁ * x₂ ^ 2 * z₂ ^ 2 - 3 * x₁ * x₂ ^ 4) * h₁ + (-z₁ ^ 4 * x₂ - y₁ * z₁ ^ 3 * y₂ - x₁ * z₁ ^ 3 * z₂ + 3 * x₁ * y₁ ^ 3 * y₂ - 6 * x₁ ^ 2 * z₁ ^ 2 * x₂ - 3 * x₁ ^ 2 * y₁ * z₁ * y₂ + 3 * x₁ ^ 2 * y₁ ^ 2 * z₂ - 3 * x₁ ^ 3 * z₁ * z₂ + 3 * x₁ ^ 4 * x₂) * h₂

lemma l1_l2_compat_XZ {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : curveEq x₁ y₁ z₁ = 0) (h₂ : curveEq x₂ y₂ z₂ = 0) :
    l1X x₁ y₁ z₁ x₂ y₂ z₂ * l2Z x₁ y₁ z₁ x₂ y₂ z₂ =
      l1Z x₁ y₁ z₁ x₂ y₂ z₂ * l2X x₁ y₁ z₁ x₂ y₂ z₂ := by
  unfold curveEq at h₁ h₂
  unfold l1X l1Z l2X l2Z
  linear_combination (z₁ * y₂ * z₂ ^ 3 - 3 * z₁ * x₂ * y₂ ^ 3 + 3 * z₁ * x₂ ^ 2 * y₂ * z₂ + y₁ * z₂ ^ 4 - 3 * y₁ * x₂ * y₂ ^ 2 * z₂ + 3 * y₁ * x₂ ^ 2 * z₂ ^ 2 + 3 * x₁ * y₂ ^ 3 * z₂ + 3 * x₁ * x₂ * y₂ * z₂ ^ 2 - 3 * x₁ * x₂ ^ 3 * y₂) * h₁ + (-z₁ ^ 4 * y₂ - y₁ * z₁ ^ 3 * z₂ + 3 * x₁ * y₁ ^ 3 * z₂ - 6 * x₁ ^ 2 * z₁ ^ 2 * y₂ - 3 * x₁ ^ 2 * y₁ * z₁ * z₂ + 3 * x₁ ^ 4 * y₂) * h₂

lemma l1_l2_compat_YZ {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : curveEq x₁ y₁ z₁ = 0) (h₂ : curveEq x₂ y₂ z₂ = 0) :
    l1Y x₁ y₁ z₁ x₂ y₂ z₂ * l2Z x₁ y₁ z₁ x₂ y₂ z₂ =
      l1Z x₁ y₁ z₁ x₂ y₂ z₂ * l2Y x₁ y₁ z₁ x₂ y₂ z₂ := by
  unfold curveEq at h₁ h₂
  unfold l1Y l1Z l2Y l2Z
  linear_combination (z₁ * z₂ ^ 4 - 3 * z₁ * x₂ * y₂ ^ 2 * z₂ + 3 * z₁ * x₂ ^ 2 * z₂ ^ 2 + 3 * x₁ * y₂ ^ 2 * z₂ ^ 2 + 9 * x₁ * x₂ ^ 2 * y₂ ^ 2 - 12 * x₁ * x₂ ^ 3 * z₂) * h₁ + (-z₁ ^ 4 * z₂ + 3 * x₁ * z₁ ^ 3 * x₂ - 6 * x₁ ^ 2 * z₁ ^ 2 * z₂ - 9 * x₁ ^ 2 * y₁ ^ 2 * x₂ + 9 * x₁ ^ 3 * z₁ * x₂ + 3 * x₁ ^ 4 * z₂) * h₂

lemma law_on_curve (k : Fin 3) {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : curveEq x₁ y₁ z₁ = 0) (h₂ : curveEq x₂ y₂ z₂ = 0) :
    curveEq (lawX k x₁ y₁ z₁ x₂ y₂ z₂) (lawY k x₁ y₁ z₁ x₂ y₂ z₂) (lawZ k x₁ y₁ z₁ x₂ y₂ z₂) = 0 := by
  fin_cases k
  · exact l0_on_curve h₁ h₂
  · exact l1_on_curve h₁ h₂
  · exact l2_on_curve h₁ h₂

lemma law_compat_XY (k₁ k₂ : Fin 3) {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : curveEq x₁ y₁ z₁ = 0) (h₂ : curveEq x₂ y₂ z₂ = 0) :
    lawX k₁ x₁ y₁ z₁ x₂ y₂ z₂ * lawY k₂ x₁ y₁ z₁ x₂ y₂ z₂ =
      lawY k₁ x₁ y₁ z₁ x₂ y₂ z₂ * lawX k₂ x₁ y₁ z₁ x₂ y₂ z₂ := by
  fin_cases k₁ <;> fin_cases k₂ <;> simp only [lawX, lawY]
  · ring
  · exact l0_l1_compat_XY h₁ h₂
  · exact l0_l2_compat_XY h₁ h₂
  · have h := l0_l1_compat_XY h₁ h₂; linear_combination -h
  · ring
  · exact l1_l2_compat_XY h₁ h₂
  · have h := l0_l2_compat_XY h₁ h₂; linear_combination -h
  · have h := l1_l2_compat_XY h₁ h₂; linear_combination -h
  · ring

lemma law_compat_XZ (k₁ k₂ : Fin 3) {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : curveEq x₁ y₁ z₁ = 0) (h₂ : curveEq x₂ y₂ z₂ = 0) :
    lawX k₁ x₁ y₁ z₁ x₂ y₂ z₂ * lawZ k₂ x₁ y₁ z₁ x₂ y₂ z₂ =
      lawZ k₁ x₁ y₁ z₁ x₂ y₂ z₂ * lawX k₂ x₁ y₁ z₁ x₂ y₂ z₂ := by
  fin_cases k₁ <;> fin_cases k₂ <;> simp only [lawX, lawZ]
  · ring
  · exact l0_l1_compat_XZ h₁ h₂
  · exact l0_l2_compat_XZ h₁ h₂
  · have h := l0_l1_compat_XZ h₁ h₂; linear_combination -h
  · ring
  · exact l1_l2_compat_XZ h₁ h₂
  · have h := l0_l2_compat_XZ h₁ h₂; linear_combination -h
  · have h := l1_l2_compat_XZ h₁ h₂; linear_combination -h
  · ring

lemma law_compat_YZ (k₁ k₂ : Fin 3) {x₁ y₁ z₁ x₂ y₂ z₂ : R}
    (h₁ : curveEq x₁ y₁ z₁ = 0) (h₂ : curveEq x₂ y₂ z₂ = 0) :
    lawY k₁ x₁ y₁ z₁ x₂ y₂ z₂ * lawZ k₂ x₁ y₁ z₁ x₂ y₂ z₂ =
      lawZ k₁ x₁ y₁ z₁ x₂ y₂ z₂ * lawY k₂ x₁ y₁ z₁ x₂ y₂ z₂ := by
  fin_cases k₁ <;> fin_cases k₂ <;> simp only [lawY, lawZ]
  · ring
  · exact l0_l1_compat_YZ h₁ h₂
  · exact l0_l2_compat_YZ h₁ h₂
  · have h := l0_l1_compat_YZ h₁ h₂; linear_combination -h
  · ring
  · exact l1_l2_compat_YZ h₁ h₂
  · have h := l0_l2_compat_YZ h₁ h₂; linear_combination -h
  · have h := l1_l2_compat_YZ h₁ h₂; linear_combination -h
  · ring

end OMA.P_mo_389948.Laws

-- ===== Algebra.lean =====
/-!
# Graded coordinate ring of the elliptic curve `y^2 z = x^3 - x z^2`

For any field `L`, defines the homogeneous coordinate ring
`curveRing L := MvPolynomial (Fin 3) L ⧸ Ideal.span {y^2 z - x^3 + x z^2}`,
proves it is an integral domain (over every field `L`), equips it with its
standard `ℕ`-grading `curveGrading L`, shows `curveGrading L 0 ≃ₐ[L] L`, and
shows `Algebra.FiniteType (curveGrading L 0) (curveRing L)`.
-/

namespace OMA.P_mo_389948.Alg

open MvPolynomial

universe u

section RingDef

variable (L : Type u) [CommRing L]

/-- The homogeneous Weierstrass polynomial `y^2 z - x^3 + x z^2` in variables `(x, y, z) = (0, 1, 2)`. -/
noncomputable def fPoly : MvPolynomial (Fin 3) L :=
  X 1 ^ 2 * X 2 - X 0 ^ 3 + X 0 * X 2 ^ 2

lemma fPoly_isHomogeneous : (fPoly L).IsHomogeneous 3 := by
  unfold fPoly
  have hx : (X (0 : Fin 3) : MvPolynomial (Fin 3) L).IsHomogeneous 1 := isHomogeneous_X L 0
  have hy : (X (1 : Fin 3) : MvPolynomial (Fin 3) L).IsHomogeneous 1 := isHomogeneous_X L 1
  have hz : (X (2 : Fin 3) : MvPolynomial (Fin 3) L).IsHomogeneous 1 := isHomogeneous_X L 2
  have h1 : (X (1 : Fin 3) ^ 2 * X 2 : MvPolynomial (Fin 3) L).IsHomogeneous 3 := by
    simpa using (hy.pow 2).mul hz
  have h2 : (X (0 : Fin 3) ^ 3 : MvPolynomial (Fin 3) L).IsHomogeneous 3 := by
    simpa using hx.pow 3
  have h3 : (X (0 : Fin 3) * X 2 ^ 2 : MvPolynomial (Fin 3) L).IsHomogeneous 3 := by
    simpa using hx.mul (hz.pow 2)
  exact (h1.sub h2).add h3

noncomputable def curveIdeal : Ideal (MvPolynomial (Fin 3) L) := Ideal.span {fPoly L}

abbrev curveRing : Type u := MvPolynomial (Fin 3) L ⧸ curveIdeal L

noncomputable def mkCurve : MvPolynomial (Fin 3) L →ₐ[L] curveRing L :=
  Ideal.Quotient.mkₐ L (curveIdeal L)

noncomputable def xHom : curveRing L := mkCurve L (X 0)
noncomputable def yHom : curveRing L := mkCurve L (X 1)
noncomputable def zHom : curveRing L := mkCurve L (X 2)

lemma curveEq_hom : yHom L ^ 2 * zHom L - xHom L ^ 3 + xHom L * zHom L ^ 2 = 0 := by
  change Ideal.Quotient.mk (curveIdeal L) (fPoly L) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- The `ℕ`-grading on `curveRing L` inherited from total degree on `MvPolynomial (Fin 3) L`. -/
noncomputable def curveGrading (n : ℕ) : Submodule L (curveRing L) :=
  (MvPolynomial.homogeneousSubmodule (Fin 3) L n).map (mkCurve L).toLinearMap

lemma mem_curveGrading_iff (n : ℕ) (a : curveRing L) :
    a ∈ curveGrading L n ↔
      ∃ p : MvPolynomial (Fin 3) L, p.IsHomogeneous n ∧ mkCurve L p = a := by
  simp [curveGrading, MvPolynomial.mem_homogeneousSubmodule]

lemma xHom_mem : xHom L ∈ curveGrading L 1 :=
  ⟨X 0, isHomogeneous_X L 0, rfl⟩

lemma yHom_mem : yHom L ∈ curveGrading L 1 :=
  ⟨X 1, isHomogeneous_X L 1, rfl⟩

lemma zHom_mem : zHom L ∈ curveGrading L 1 :=
  ⟨X 2, isHomogeneous_X L 2, rfl⟩

noncomputable def curveDecomposeMap :
    MvPolynomial (Fin 3) L →ₗ[L] DirectSum ℕ (fun n => curveGrading L n) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := L)
  (DirectSum.lmap fun n => LinearMap.codRestrict (curveGrading L n)
    ((mkCurve L).toLinearMap.comp (MvPolynomial.homogeneousSubmodule (Fin 3) L n).subtype)
    (fun ⟨p, hp⟩ => ⟨p, hp, rfl⟩)).comp
    (DirectSum.decomposeLinearEquiv (MvPolynomial.homogeneousSubmodule (Fin 3) L)).toLinearMap

noncomputable def curveDecomposeAdd :
    curveRing L →+ DirectSum ℕ (fun n => curveGrading L n) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := L)
  QuotientAddGroup.lift (curveIdeal L).toAddSubgroup (curveDecomposeMap L).toAddMonoidHom (by
    intro p hp
    apply DirectSum.ext
    intro n
    apply Subtype.ext
    change mkCurve L (GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin 3) L) n p) = 0
    have hhom : (curveIdeal L).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 3) L) := by
      refine Ideal.homogeneous_span _ _ ?_
      intro q hq
      rw [Set.mem_singleton_iff.mp hq]
      exact ⟨3, fPoly_isHomogeneous L⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hhom n hp))

lemma curveDecomposeAdd_mkCurve (p : MvPolynomial (Fin 3) L) :
    curveDecomposeAdd L (mkCurve L p) = curveDecomposeMap L p :=
  rfl

noncomputable instance instSetLikeGradedMonoid : SetLike.GradedMonoid (curveGrading L) where
  one_mem := ⟨1, isHomogeneous_one (Fin 3) L, map_one (mkCurve L)⟩
  mul_mem := by
    intro i j a b ha hb
    obtain ⟨pa, hpa, rfl⟩ := (mem_curveGrading_iff L i a).mp ha
    obtain ⟨pb, hpb, rfl⟩ := (mem_curveGrading_iff L j b).mp hb
    exact ⟨pa * pb, hpa.mul hpb, map_mul (mkCurve L) pa pb⟩

noncomputable instance instDecomposition : DirectSum.Decomposition (curveGrading L) where
  decompose' := curveDecomposeAdd L
  left_inv := by
    classical
    letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := L)
    intro a
    refine Submodule.Quotient.induction_on _ a ?_
    intro p
    change DirectSum.coeAddMonoidHom (curveGrading L) (curveDecomposeAdd L (mkCurve L p)) =
      mkCurve L p
    rw [curveDecomposeAdd_mkCurve]
    have hcomp : ∀ x : DirectSum ℕ (fun n => MvPolynomial.homogeneousSubmodule (Fin 3) L n),
        DirectSum.coeAddMonoidHom (curveGrading L)
          ((DirectSum.lmap fun n => LinearMap.codRestrict (curveGrading L n)
            ((mkCurve L).toLinearMap.comp (MvPolynomial.homogeneousSubmodule (Fin 3) L n).subtype)
            (fun ⟨r, hr⟩ => ⟨r, hr, rfl⟩)) x) =
        mkCurve L (DirectSum.coeAddMonoidHom (MvPolynomial.homogeneousSubmodule (Fin 3) L) x) := by
      intro x
      refine DirectSum.induction_on x ?_ ?_ ?_
      · simp
      · intro n ⟨r, hr⟩
        simp [DirectSum.lmap_of, DirectSum.coeAddMonoidHom_of]
      · intro x y hx hy
        simp [map_add, hx, hy]
    change DirectSum.coeAddMonoidHom (curveGrading L)
      ((DirectSum.lmap _) (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) L) p)) = _
    rw [hcomp, DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
    change mkCurve L (∑ i ∈ _, _) = mkCurve L p
    rw [DirectSum.sum_support_decompose (MvPolynomial.homogeneousSubmodule (Fin 3) L) p]
  right_inv := by
    letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := L)
    intro x
    refine DirectSum.induction_on x ?_ ?_ ?_
    · simp
    · intro n ⟨a, ha⟩
      obtain ⟨p, hp, rfl⟩ := (mem_curveGrading_iff L n a).mp ha
      apply DirectSum.ext
      intro m
      apply Subtype.ext
      rw [DirectSum.coeAddMonoidHom_of]
      change ((curveDecomposeAdd L (mkCurve L p)) m).1 =
        (DirectSum.of (fun n => curveGrading L n) n ⟨mkCurve L p, ha⟩ m).1
      rw [curveDecomposeAdd_mkCurve]
      change mkCurve L (GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin 3) L) m p) =
        (DirectSum.of (fun n => curveGrading L n) n ⟨mkCurve L p, ha⟩ m).1
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem (MvPolynomial.homogeneousSubmodule (Fin 3) L) hp]
      by_cases hnm : n = m
      · subst hnm; simp
      · rw [DirectSum.of_eq_of_ne n m _ (Ne.symm hnm), DirectSum.of_eq_of_ne n m _ (Ne.symm hnm)]
        simp
    · intro x y hx hy
      rw [map_add, map_add, hx, hy]

noncomputable instance instGradedAlgebra : GradedAlgebra (curveGrading L) where
  __ := instSetLikeGradedMonoid L
  __ := instDecomposition L

lemma curveGrading_zero_eq_range :
    ∀ a : curveRing L, a ∈ curveGrading L 0 ↔ ∃ c : L, algebraMap L (curveRing L) c = a := by
  intro a
  rw [mem_curveGrading_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨MvPolynomial.coeff 0 p, ?_⟩
    have hdeg : p.totalDegree = 0 := Nat.eq_zero_of_le_zero hp.totalDegree_le
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg]
    simp [mkCurve, MvPolynomial.coeff_C]
  · rintro ⟨c, rfl⟩
    exact ⟨C c, isHomogeneous_C (Fin 3) c, rfl⟩

lemma curveRing_finiteType_over_zero :
    Algebra.FiniteType (curveGrading L 0) (curveRing L) := by
  classical
  refine ⟨⟨{xHom L, yHom L, zHom L}, ?_⟩⟩
  rw [eq_top_iff]
  intro a _
  refine Submodule.Quotient.induction_on _ a ?_
  intro p
  change mkCurve L p ∈ _
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : algebraMap L (curveRing L) c ∈ curveGrading L 0 :=
      (curveGrading_zero_eq_range L _).mpr ⟨c, rfl⟩
    exact Subalgebra.algebraMap_mem _ (⟨algebraMap L (curveRing L) c, hc⟩ : curveGrading L 0)
  | add p q hp hq =>
    rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ?_)
    fin_cases i <;> simp [xHom, yHom, zHom, mkCurve]

end RingDef

section Domain

variable (L : Type u) [Field L]

/-- Swap variable `1` (`y`) to the outer polynomial variable of `(MvPolynomial (Fin 2) L)[X]`. -/
noncomputable def swapEquiv :
    MvPolynomial (Fin 3) L ≃ₐ[L] Polynomial (MvPolynomial (Fin 2) L) :=
  (MvPolynomial.renameEquiv L (Equiv.swap (0 : Fin 3) 1)).trans (MvPolynomial.finSuccEquiv L 2)

lemma swapEquiv_fPoly :
    swapEquiv L (fPoly L) =
      Polynomial.C (X (1 : Fin 2)) * Polynomial.X ^ 2 +
        Polynomial.C (-(X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ 3 + X 0 * X 1 ^ 2) := by
  unfold swapEquiv fPoly
  simp only [AlgEquiv.trans_apply, map_add, map_sub, map_mul, map_pow,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  have s0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have s1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have s2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  rw [s0, s1, s2]
  have e0 : (MvPolynomial.finSuccEquiv L 2) (X 0) = Polynomial.X :=
    MvPolynomial.finSuccEquiv_X_zero
  have e1 : (MvPolynomial.finSuccEquiv L 2) (X 1) = Polynomial.C (X 0) :=
    MvPolynomial.finSuccEquiv_X_succ (j := 0)
  have e2 : (MvPolynomial.finSuccEquiv L 2) (X 2) = Polynomial.C (X 1) :=
    MvPolynomial.finSuccEquiv_X_succ (j := 1)
  rw [e0, e1, e2]
  simp only [map_neg, map_pow]
  ring

private lemma z_not_dvd_rhs :
    ¬ (X (1 : Fin 2) : MvPolynomial (Fin 2) L) ∣ (-(X (0 : Fin 2)) ^ 3 + X 0 * X 1 ^ 2) := by
  rintro ⟨q, hq⟩
  have hev := congrArg (MvPolynomial.eval (![1, (0 : L)] : Fin 2 → L)) hq
  simp at hev

private lemma dvd_z_dichotomy {c : MvPolynomial (Fin 2) L}
    (hc : c ∣ (X (1 : Fin 2) : MvPolynomial (Fin 2) L)) :
    IsUnit c ∨ (X (1 : Fin 2) : MvPolynomial (Fin 2) L) ∣ c := by
  obtain ⟨d, hd⟩ := hc
  have hdeg : c.totalDegree + d.totalDegree = 1 := by
    have hz : (X (1 : Fin 2) : MvPolynomial (Fin 2) L).totalDegree = 1 := by
      simp [MvPolynomial.totalDegree_X]
    have hcd : c ≠ 0 := by intro h; simp [h] at hd
    have hdd : d ≠ 0 := by intro h; simp [h] at hd
    rw [← hz, hd]
    exact (MvPolynomial.totalDegree_mul_of_isDomain hcd hdd).symm
  have hc_deg : c.totalDegree = 0 ∨ d.totalDegree = 0 := by omega
  rcases hc_deg with h0 | h0
  · left
    have hceq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have hcne : MvPolynomial.coeff 0 c ≠ 0 := by
      intro h; rw [hceq, h, map_zero, zero_mul] at hd
      exact MvPolynomial.X_ne_zero 1 hd
    rw [hceq]
    exact (IsUnit.mk0 _ hcne).map C
  · right
    have hdeq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have hdne : MvPolynomial.coeff 0 d ≠ 0 := by
      intro h; rw [hdeq, h, map_zero, mul_zero] at hd
      exact MvPolynomial.X_ne_zero 1 hd
    refine ⟨C (MvPolynomial.coeff 0 d)⁻¹, ?_⟩
    have hd' : X (1 : Fin 2) = c * C (MvPolynomial.coeff 0 d) := by rwa [← hdeq]
    have := congrArg (· * C (MvPolynomial.coeff 0 d)⁻¹) hd'
    rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hdne, map_one, mul_one] at this
    exact this.symm

lemma fPoly_irreducible : Irreducible (fPoly L) := by
  have he : Irreducible (swapEquiv L (fPoly L)) ↔ Irreducible (fPoly L) :=
    MulEquiv.irreducible_iff (swapEquiv L).toMulEquiv
  rw [← he, swapEquiv_fPoly]
  set z : MvPolynomial (Fin 2) L := X 1
  set r : MvPolynomial (Fin 2) L := -(X (0 : Fin 2)) ^ 3 + X 0 * X 1 ^ 2
  set p : Polynomial (MvPolynomial (Fin 2) L) := Polynomial.C z * Polynomial.X ^ 2 + Polynomial.C r
  have hz_ne : z ≠ 0 := MvPolynomial.X_ne_zero 1
  have hr_ne : r ≠ 0 := by
    intro h; exact z_not_dvd_rhs L ⟨0, by simp [r, h]⟩
  have hp_deg : p.natDegree = 2 := by
    have h1 : (Polynomial.C z * Polynomial.X ^ 2 : Polynomial (MvPolynomial (Fin 2) L)).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul_X_pow 2 z hz_ne]
    have h2 : (Polynomial.C r : Polynomial (MvPolynomial (Fin 2) L)).natDegree < 2 := by
      simp [Polynomial.natDegree_C]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hp_lc : p.leadingCoeff = z := by
    rw [Polynomial.leadingCoeff, hp_deg]
    simp [p]
  have hp_c0 : p.coeff 0 = r := by simp [p]
  have hp_c1 : p.coeff 1 = 0 := by simp [p]
  have hp_ne : p ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hp_deg; omega
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha_ne : a ≠ 0 := by intro h; simp [h] at hab; exact hp_ne hab
    have hb_ne : b ≠ 0 := by intro h; simp [h] at hab; exact hp_ne hab
    have hdeg_sum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hp_deg]
    have hcases : a.natDegree = 0 ∨ b.natDegree = 0 ∨ (a.natDegree = 1 ∧ b.natDegree = 1) := by omega
    have hcase0 : ∀ u v : Polynomial (MvPolynomial (Fin 2) L),
        p = u * v → u.natDegree = 0 → IsUnit u := by
      intro u v huv hu0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hu0] at huv ⊢
      have hz_dvd : u.coeff 0 ∣ z := by
        refine ⟨v.coeff 2, ?_⟩
        have := congrArg (fun q : Polynomial _ => q.coeff 2) huv
        simpa [p, Polynomial.coeff_C_mul] using this
      have hr_dvd : u.coeff 0 ∣ r := by
        refine ⟨v.coeff 0, ?_⟩
        have := congrArg (fun q : Polynomial _ => q.coeff 0) huv
        simpa [p, Polynomial.coeff_C_mul] using this
      rcases dvd_z_dichotomy L hz_dvd with hunit | hzd
      · exact hunit.map Polynomial.C
      · exact absurd (dvd_trans hzd hr_dvd) (z_not_dvd_rhs L)
    rcases hcases with ha0 | hb0 | ⟨ha1, hb1⟩
    · exact Or.inl (hcase0 a b hab ha0)
    · exact Or.inr (hcase0 b a (hab.trans (mul_comm a b)) hb0)
    · exfalso
      have ha_eq : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) := by
        apply Polynomial.ext
        intro i
        cases i with
        | zero => simp
        | succ i => cases i with
          | zero => simp
          | succ n =>
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < n + 2)]
      have hb_eq : b = Polynomial.C (b.coeff 1) * Polynomial.X + Polynomial.C (b.coeff 0) := by
        apply Polynomial.ext
        intro i
        cases i with
        | zero => simp
        | succ i => cases i with
          | zero => simp
          | succ n =>
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < n + 2)]
      have hant2 : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
      have hant1 : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
      have hant0 : Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} := by decide
      have h2 : a.coeff 1 * b.coeff 1 = z := by
        have := congrArg (fun q : Polynomial _ => q.coeff 2) hab
        rw [ha_eq, hb_eq] at this
        have hl : p.coeff 2 = z := by simp [p]
        rw [hl, Polynomial.coeff_mul, hant2] at this
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at this
        exact this.symm
      have h1 : a.coeff 1 * b.coeff 0 + a.coeff 0 * b.coeff 1 = 0 := by
        have := congrArg (fun q : Polynomial _ => q.coeff 1) hab
        rw [ha_eq, hb_eq, hp_c1, Polynomial.coeff_mul, hant1] at this
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at this
        linear_combination -this
      have h0 : a.coeff 0 * b.coeff 0 = r := by
        have := congrArg (fun q : Polynomial _ => q.coeff 0) hab
        rw [ha_eq, hb_eq, hp_c0, Polynomial.coeff_mul, hant0] at this
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at this
        exact this.symm
      have hcontra : ∀ (u₁ u₀ v₁ v₀ : MvPolynomial (Fin 2) L),
          u₁ * v₁ = z → u₁ * v₀ + u₀ * v₁ = 0 → u₀ * v₀ = r → z ∣ u₁ → False := by
        intro u₁ u₀ v₁ v₀ hmul hlin hconst ⟨t, ht⟩
        have htv : t * v₁ = 1 := by
          have : z * (t * v₁) = z * 1 := by
            rw [mul_one, ← mul_assoc, ← ht]; exact hmul
          exact mul_left_cancel₀ hz_ne this
        have hdvd_u0 : z ∣ u₀ := by
          refine ⟨-(t * t * v₀), ?_⟩
          have : u₀ * (t * v₁) = -(t * u₁ * v₀) := by linear_combination t * hlin
          rw [htv, mul_one, ht] at this
          linear_combination this
        exact z_not_dvd_rhs L (by
          change z ∣ r
          rw [← hconst]; exact dvd_mul_of_dvd_left hdvd_u0 v₀)
      rcases dvd_z_dichotomy L ⟨b.coeff 1, h2.symm⟩ with hua | hza
      · obtain ⟨t, ht⟩ := hua.exists_right_inv
        have hzb : z ∣ b.coeff 1 := ⟨t, by
          have := congrArg (· * t) h2
          rw [mul_right_comm, ht, one_mul] at this
          exact this⟩
        exact hcontra (b.coeff 1) (b.coeff 0) (a.coeff 1) (a.coeff 0)
          (by linear_combination h2) (by linear_combination h1) (by linear_combination h0) hzb
      · exact hcontra (a.coeff 1) (a.coeff 0) (b.coeff 1) (b.coeff 0) h2 h1 h0 hza

lemma curveIdeal_isPrime : (curveIdeal L).IsPrime := by
  rw [curveIdeal, Ideal.span_singleton_prime]
  · exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp (fPoly_irreducible L))
  · exact (fPoly_irreducible L).ne_zero

instance instIsDomainCurveRing : IsDomain (curveRing L) :=
  (Ideal.Quotient.isDomain_iff_prime (curveIdeal L)).mpr (curveIdeal_isPrime L)

lemma algebraMap_curveRing_zero_bijective :
    Function.Bijective (fun c : L => (⟨algebraMap L (curveRing L) c,
      (curveGrading_zero_eq_range L _).mpr ⟨c, rfl⟩⟩ : curveGrading L 0)) := by
  constructor
  · intro a b hab
    have h1 : algebraMap L (curveRing L) a = algebraMap L (curveRing L) b := congrArg Subtype.val hab
    exact (algebraMap L (curveRing L)).injective h1
  · rintro ⟨a, ha⟩
    obtain ⟨c, rfl⟩ := (curveGrading_zero_eq_range L a).mp ha
    exact ⟨c, rfl⟩

noncomputable def curveGradingZeroEquiv : L ≃+* curveGrading L 0 :=
  RingEquiv.ofBijective
    (RingHom.mk
      (MonoidHom.mk
        ⟨fun c => ⟨algebraMap L (curveRing L) c, (curveGrading_zero_eq_range L _).mpr ⟨c, rfl⟩⟩,
          Subtype.ext (map_one _)⟩
        (fun a b => Subtype.ext (map_mul _ a b)))
      (Subtype.ext (map_zero _))
      (fun a b => Subtype.ext (map_add _ a b)))
    (algebraMap_curveRing_zero_bijective L)

end Domain

end OMA.P_mo_389948.Alg

-- ===== Scheme.lean =====
/-!
# Projective elliptic curve `E : y^2 z = x^3 - x z^2` as a proper, geometrically integral scheme

Defines `K := ULift.{u} ℚ`, the projective curve `E := Proj (curveGrading K)` over `Spec K`,
establishes:
- explicit affine coordinate ring equivalences `affZRing L ≃ₐ[L] Away (curveGrading L) (zHom L)`
  and `affYRing L ≃ₐ[L] Away (curveGrading L) (yHom L)` (for any `Field L`);
- `IsDomain (affZRing L)`, `IsDomain (affYRing L)`, and `yAffZ L ≠ 0`;
- `L ⊗[K] affZRing K ≃ₐ[L] affZRing L` and `L ⊗[K] affYRing K ≃ₐ[L] affYRing L`;
- `IsProper EOver.hom`, `IsSeparated EOver.hom`, `LocallyOfFiniteType EOver.hom`, `Flat EOver.hom`;
- `GeometricallyIntegral EOver.hom` and `IsIntegral EOver.left`;
- `topologicalKrullDim (Spec (.of K)) < topologicalKrullDim EOver.left` (`0 < 1`);
- the identity section `one : 𝟙_ _ ⟶ EOver` (`[0 : 1 : 0]`) and inversion `inv : EOver ⟶ EOver`
  (`(x : y : z) ↦ (x : -y : z)`).
-/

namespace OMA.P_mo_389948.Curve

open CategoryTheory AlgebraicGeometry MvPolynomial OMA.P_mo_389948.Alg
open scoped TensorProduct

universe u

abbrev K : Type u := ULift.{u} ℚ

lemma two_ne_zero_K : (2 : K) ≠ 0 := by
  intro h
  have : (2 : ℚ) = 0 := congrArg ULift.down h
  norm_num at this

private lemma sum_localization_mk {R : Type*} [CommRing R] {S : Submonoid R} {ι : Type*}
    (s : Finset ι) (f : ι → R) (d : S) :
    ∑ i ∈ s, Localization.mk (f i) d = Localization.mk (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Localization.mk_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Localization.add_mk_self]

private lemma loc_mk_eq_zero_iff {R : Type*} [CommRing R] {S : Submonoid R} (a : R) (d : S) :
    Localization.mk a d = 0 ↔ ∃ c : S, (c : R) * a = 0 := by
  rw [← Localization.mk_zero (S := S) 1, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  constructor
  · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩; simpa using hc
  · rintro ⟨c, hc⟩; refine ⟨c, ?_⟩; simpa using hc

section AffineCharts

variable (L : Type u) [Field L]

/-- Affine equation `y^2 - x^3 + x = 0` on `D₊(z)`. -/
noncomputable def affZPoly : MvPolynomial (Fin 2) L :=
  X 1 ^ 2 - X 0 ^ 3 + X 0

noncomputable def affZIdeal : Ideal (MvPolynomial (Fin 2) L) := Ideal.span {affZPoly L}

abbrev affZRing : Type u := MvPolynomial (Fin 2) L ⧸ affZIdeal L

noncomputable def mkAffZ : MvPolynomial (Fin 2) L →ₐ[L] affZRing L :=
  Ideal.Quotient.mkₐ L (affZIdeal L)

noncomputable def xAffZ : affZRing L := mkAffZ L (X 0)
noncomputable def yAffZ : affZRing L := mkAffZ L (X 1)

lemma affZ_eq : yAffZ L ^ 2 - xAffZ L ^ 3 + xAffZ L = 0 := by
  change Ideal.Quotient.mk (affZIdeal L) (affZPoly L) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- Affine equation `w - u^3 + u w^2 = 0` on `D₊(y)`. -/
noncomputable def affYPoly : MvPolynomial (Fin 2) L :=
  X 1 - X 0 ^ 3 + X 0 * X 1 ^ 2

noncomputable def affYIdeal : Ideal (MvPolynomial (Fin 2) L) := Ideal.span {affYPoly L}

abbrev affYRing : Type u := MvPolynomial (Fin 2) L ⧸ affYIdeal L

noncomputable def mkAffY : MvPolynomial (Fin 2) L →ₐ[L] affYRing L :=
  Ideal.Quotient.mkₐ L (affYIdeal L)

noncomputable def uAffY : affYRing L := mkAffY L (X 0)
noncomputable def wAffY : affYRing L := mkAffY L (X 1)

lemma affY_eq : wAffY L - uAffY L ^ 3 + uAffY L * wAffY L ^ 2 = 0 := by
  change Ideal.Quotient.mk (affYIdeal L) (affYPoly L) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- Lift a pair `(x, y)` on `y^2 - x^3 + x = 0` to `affZRing L →ₐ[L] R`. -/
noncomputable def liftAffZ {R : Type*} [CommRing R] [Algebra L R] (x y : R)
    (h : y ^ 2 - x ^ 3 + x = 0) : affZRing L →ₐ[L] R :=
  Ideal.Quotient.liftₐ (affZIdeal L) (MvPolynomial.aeval ![x, y]) (by
    change affZIdeal L ≤ RingHom.ker (MvPolynomial.aeval ![x, y]).toRingHom
    rw [affZIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simpa [affZPoly] using h)

@[simp] lemma liftAffZ_x {R : Type*} [CommRing R] [Algebra L R] (x y : R) (h) :
    liftAffZ L x y h (xAffZ L) = x := by
  change MvPolynomial.aeval ![x, y] (X 0) = x
  simp

@[simp] lemma liftAffZ_y {R : Type*} [CommRing R] [Algebra L R] (x y : R) (h) :
    liftAffZ L x y h (yAffZ L) = y := by
  change MvPolynomial.aeval ![x, y] (X 1) = y
  simp

/-- Lift a pair `(u, w)` on `w - u^3 + u w^2 = 0` to `affYRing L →ₐ[L] R`. -/
noncomputable def liftAffY {R : Type*} [CommRing R] [Algebra L R] (u w : R)
    (h : w - u ^ 3 + u * w ^ 2 = 0) : affYRing L →ₐ[L] R :=
  Ideal.Quotient.liftₐ (affYIdeal L) (MvPolynomial.aeval ![u, w]) (by
    change affYIdeal L ≤ RingHom.ker (MvPolynomial.aeval ![u, w]).toRingHom
    rw [affYIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simpa [affYPoly] using h)

@[simp] lemma liftAffY_u {R : Type*} [CommRing R] [Algebra L R] (u w : R) (h) :
    liftAffY L u w h (uAffY L) = u := by
  change MvPolynomial.aeval ![u, w] (X 0) = u
  simp

@[simp] lemma liftAffY_w {R : Type*} [CommRing R] [Algebra L R] (u w : R) (h) :
    liftAffY L u w h (wAffY L) = w := by
  change MvPolynomial.aeval ![u, w] (X 1) = w
  simp

/-- Lift a triple `(x, y, z)` on `y^2 z - x^3 + x z^2 = 0` to `curveRing L →ₐ[L] R`. -/
noncomputable def liftCurve {R : Type*} [CommRing R] [Algebra L R] (x y z : R)
    (h : y ^ 2 * z - x ^ 3 + x * z ^ 2 = 0) : curveRing L →ₐ[L] R :=
  Ideal.Quotient.liftₐ (curveIdeal L) (MvPolynomial.aeval ![x, y, z]) (by
    change curveIdeal L ≤ RingHom.ker (MvPolynomial.aeval ![x, y, z]).toRingHom
    rw [curveIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simpa [fPoly] using h)

@[simp] lemma liftCurve_x {R : Type*} [CommRing R] [Algebra L R] (x y z : R) (h) :
    liftCurve L x y z h (xHom L) = x := by
  change MvPolynomial.aeval ![x, y, z] (X 0) = x
  simp

@[simp] lemma liftCurve_y {R : Type*} [CommRing R] [Algebra L R] (x y z : R) (h) :
    liftCurve L x y z h (yHom L) = y := by
  change MvPolynomial.aeval ![x, y, z] (X 1) = y
  simp

@[simp] lemma liftCurve_z {R : Type*} [CommRing R] [Algebra L R] (x y z : R) (h) :
    liftCurve L x y z h (zHom L) = z := by
  change MvPolynomial.aeval ![x, y, z] (X 2) = z
  simp

lemma affZRing_hom_ext {R : Type*} [CommRing R] [Algebra L R]
    {f g : affZRing L →ₐ[L] R} (hx : f (xAffZ L) = g (xAffZ L)) (hy : f (yAffZ L) = g (yAffZ L)) :
    f = g := by
  ext a
  refine Submodule.Quotient.induction_on _ a ?_
  intro p
  change f (mkAffZ L p) = g (mkAffZ L p)
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hf := f.commutes c; have hg := g.commutes c
    change f (algebraMap L (affZRing L) c) = g (algebraMap L (affZRing L) c)
    rw [hf, hg]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    fin_cases i
    · exact hx
    · exact hy

lemma affYRing_hom_ext {R : Type*} [CommRing R] [Algebra L R]
    {f g : affYRing L →ₐ[L] R} (hu : f (uAffY L) = g (uAffY L)) (hw : f (wAffY L) = g (wAffY L)) :
    f = g := by
  ext a
  refine Submodule.Quotient.induction_on _ a ?_
  intro p
  change f (mkAffY L p) = g (mkAffY L p)
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hf := f.commutes c; have hg := g.commutes c
    change f (algebraMap L (affYRing L) c) = g (algebraMap L (affYRing L) c)
    rw [hf, hg]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    fin_cases i
    · exact hu
    · exact hw

lemma nontrivial_affZRing : Nontrivial (affZRing L) :=
  (liftAffZ L (0 : L) (0 : L) (by ring)).toRingHom.domain_nontrivial

lemma nontrivial_affYRing : Nontrivial (affYRing L) :=
  (liftAffY L (0 : L) (0 : L) (by ring)).toRingHom.domain_nontrivial

lemma pow_mem_curveGrading {a : curveRing L} (ha : a ∈ curveGrading L 1) (n : ℕ) :
    a ^ n ∈ curveGrading L n := by
  induction n with
  | zero => simpa using SetLike.one_mem_graded (curveGrading L)
  | succ n ih =>
    rw [pow_succ]
    have hmul : a ^ n * a ∈ curveGrading L (n + 1) := SetLike.mul_mem_graded ih ha
    exact hmul

lemma curveGrading_unique_deg {n m : ℕ} {a : curveRing L}
    (hn : a ∈ curveGrading L n) (hm : a ∈ curveGrading L m) (ha : a ≠ 0) : n = m := by
  by_contra hne
  have h1 := DirectSum.decompose_of_mem (curveGrading L) hn
  have h2 := DirectSum.decompose_of_mem (curveGrading L) hm
  have h3 := congrArg (fun x => (x n).1) (h1.symm.trans h2)
  simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne m n _ hne] at h3
  exact ha h3

/-- `Algebra L (HomogeneousLocalization.Away (curveGrading L) f)` via degree-0 constants. -/
noncomputable def awayAlg (f : curveRing L) :
    L →+* HomogeneousLocalization.Away (curveGrading L) f :=
  (HomogeneousLocalization.fromZeroRingHom (curveGrading L) (Submonoid.powers f)).comp
    (curveGradingZeroEquiv L).toRingHom

noncomputable instance instAlgebraAway (f : curveRing L) :
    Algebra L (HomogeneousLocalization.Away (curveGrading L) f) :=
  (awayAlg L f).toAlgebra

private lemma pow_mem_pow {R : Type*} [CommRing R] (f : R) (n : ℕ) :
    f ^ n ∈ Submonoid.powers f :=
  (Submonoid.mem_powers_iff (f ^ n) f).mpr ⟨n, rfl⟩

lemma away_val_algebraMap (f : curveRing L) (c : L) :
    (algebraMap L (HomogeneousLocalization.Away (curveGrading L) f) c).val =
      algebraMap (curveRing L) (Localization.Away f) (algebraMap L (curveRing L) c) :=
  (HomogeneousLocalization.val_mk _).trans (Localization.mk_one_eq_algebraMap _)

/-- Ring homomorphism `HomogeneousLocalization.Away (curveGrading L) f →+* Localization.Away f`. -/
noncomputable def awayValHom (f : curveRing L) :
    HomogeneousLocalization.Away (curveGrading L) f →+* Localization.Away f where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

/-- Element `a / f^n` in `Away (curveGrading L) f` for `a ∈ curveGrading L n` and `f ∈ curveGrading L 1`. -/
noncomputable def mkAway (f : curveRing L) (hf : f ∈ curveGrading L 1)
    (n : ℕ) (a : curveRing L) (ha : a ∈ curveGrading L n) :
    HomogeneousLocalization.Away (curveGrading L) f :=
  HomogeneousLocalization.mk
    ⟨n, ⟨a, ha⟩, ⟨f ^ n, pow_mem_curveGrading L hf n⟩, pow_mem_pow f n⟩

lemma mkAway_val (f : curveRing L) (hf : f ∈ curveGrading L 1)
    (n : ℕ) (a : curveRing L) (ha : a ∈ curveGrading L n) :
    (mkAway L f hf n a ha).val =
      Localization.mk a ⟨f ^ n, pow_mem_pow f n⟩ :=
  rfl

/-! ### Affine chart `D₊(z)` -/

noncomputable def affZToAwayZ :
    affZRing L →ₐ[L] HomogeneousLocalization.Away (curveGrading L) (zHom L) :=
  liftAffZ L
    (mkAway L (zHom L) (zHom_mem L) 1 (xHom L) (xHom_mem L))
    (mkAway L (zHom L) (zHom_mem L) 1 (yHom L) (yHom_mem L))
    (by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_add, HomogeneousLocalization.val_sub,
        HomogeneousLocalization.val_pow, HomogeneousLocalization.val_pow,
        HomogeneousLocalization.val_zero, mkAway_val, mkAway_val,
        Localization.mk_pow, Localization.mk_pow,
        Localization.sub_mk, Localization.add_mk, loc_mk_eq_zero_iff]
      refine ⟨1, ?_⟩
      have h := curveEq_hom L
      simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, OneMemClass.coe_one, one_mul,
        pow_one]
      linear_combination zHom L ^ 3 * h)

noncomputable def dehomZ : curveRing L →ₐ[L] affZRing L :=
  liftCurve L (xAffZ L) (yAffZ L) 1 (by simpa using affZ_eq L)

lemma zHom_ne_zero : zHom L ≠ 0 := by
  intro h
  have := nontrivial_affZRing L
  have h1 := congrArg (dehomZ L) h
  simp [dehomZ] at h1

noncomputable def dehomZLoc : Localization.Away (zHom L) →+* affZRing L :=
  IsLocalization.Away.lift (zHom L) (g := (dehomZ L).toRingHom) (by
    change IsUnit (dehomZ L (zHom L))
    simp [dehomZ])

noncomputable def awayZToAffZ :
    HomogeneousLocalization.Away (curveGrading L) (zHom L) →ₐ[L] affZRing L where
  toRingHom := (dehomZLoc L).comp (awayValHom L (zHom L))
  commutes' c := by
    change dehomZLoc L (awayAlg L (zHom L) c).val = algebraMap L (affZRing L) c
    have hv : (awayAlg L (zHom L) c).val =
        algebraMap (curveRing L) (Localization.Away (zHom L)) (algebraMap L (curveRing L) c) :=
      away_val_algebraMap L (zHom L) c
    rw [hv, dehomZLoc, IsLocalization.Away.lift_eq]
    exact (dehomZ L).commutes c

lemma affZToAwayZ_dehomZ_homog (n : ℕ) (p : MvPolynomial (Fin 3) L) (hp : p.IsHomogeneous n) :
    affZToAwayZ L (dehomZ L (mkCurve L p)) =
      mkAway L (zHom L) (zHom_mem L) n (mkCurve L p)
        ((mem_curveGrading_iff L n _).mpr ⟨p, hp, rfl⟩) := by
  apply HomogeneousLocalization.val_injective
  have h1 : ∀ m ∈ p.support,
      (affZToAwayZ L (dehomZ L (mkCurve L (MvPolynomial.monomial m (MvPolynomial.coeff m p))))).val =
        Localization.mk (mkCurve L (MvPolynomial.monomial m (MvPolynomial.coeff m p)))
          ⟨zHom L ^ n, pow_mem_pow (zHom L) n⟩ := by
    intro m hm
    have hdeg : m.sum (fun _ e => e) = n := by
      have := hp (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply] using this
    have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m p) =
        C (MvPolynomial.coeff m p) * ∏ i : Fin 3, X i ^ m i := by
      simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
    rw [hmon, map_mul, map_mul, map_mul, map_prod, map_prod, map_prod]
    change (awayValHom L (zHom L))
      ((affZToAwayZ L (dehomZ L (mkCurve L (C (MvPolynomial.coeff m p))))) *
        ∏ i : Fin 3, affZToAwayZ L (dehomZ L (mkCurve L (X i ^ m i)))) = _
    rw [map_mul, map_prod]
    have hc : (awayValHom L (zHom L))
        (affZToAwayZ L (dehomZ L (mkCurve L (C (MvPolynomial.coeff m p))))) =
        algebraMap (curveRing L) (Localization.Away (zHom L))
          (mkCurve L (C (MvPolynomial.coeff m p))) := by
      rw [show mkCurve L (C (MvPolynomial.coeff m p)) =
          algebraMap L (curveRing L) (MvPolynomial.coeff m p) from rfl]
      rw [show dehomZ L (algebraMap L (curveRing L) (MvPolynomial.coeff m p)) =
          algebraMap L (affZRing L) (MvPolynomial.coeff m p) from
        (dehomZ L).commutes (MvPolynomial.coeff m p)]
      rw [(affZToAwayZ L).commutes]
      exact away_val_algebraMap L (zHom L) (MvPolynomial.coeff m p)
    have hprod_eq :
        ∏ i : Fin 3, (awayValHom L (zHom L)) (affZToAwayZ L (dehomZ L (mkCurve L (X i ^ m i)))) =
          Localization.mk (∏ i : Fin 3, mkCurve L (X i ^ m i))
            ⟨zHom L ^ n, pow_mem_pow (zHom L) n⟩ := by
      have hz1 : zHom L ∈ Submonoid.powers (zHom L) :=
        (Submonoid.mem_powers_iff (zHom L) (zHom L)).mpr ⟨1, pow_one _⟩
      have h0 : (awayValHom L (zHom L)) (affZToAwayZ L (dehomZ L (mkCurve L (X 0)))) =
          Localization.mk (xHom L) ⟨zHom L, hz1⟩ := by
        rw [show mkCurve L (X 0) = xHom L from rfl, dehomZ, liftCurve_x, affZToAwayZ, liftAffZ_x]
        change (mkAway L (zHom L) (zHom_mem L) 1 (xHom L) (xHom_mem L)).val = _
        rw [mkAway_val]
        exact congrArg (Localization.mk (xHom L)) (Subtype.ext (pow_one _))
      have h1' : (awayValHom L (zHom L)) (affZToAwayZ L (dehomZ L (mkCurve L (X 1)))) =
          Localization.mk (yHom L) ⟨zHom L, hz1⟩ := by
        rw [show mkCurve L (X 1) = yHom L from rfl, dehomZ, liftCurve_y, affZToAwayZ, liftAffZ_y]
        change (mkAway L (zHom L) (zHom_mem L) 1 (yHom L) (yHom_mem L)).val = _
        rw [mkAway_val]
        exact congrArg (Localization.mk (yHom L)) (Subtype.ext (pow_one _))
      have h2 : (awayValHom L (zHom L)) (affZToAwayZ L (dehomZ L (mkCurve L (X 2)))) =
          Localization.mk (zHom L) ⟨zHom L, hz1⟩ := by
        change (awayValHom L (zHom L)) (affZToAwayZ L (dehomZ L (zHom L))) = _
        simp only [dehomZ, liftCurve_z, map_one]
        exact (Localization.mk_self (⟨zHom L, hz1⟩ : Submonoid.powers (zHom L))).symm
      rw [Fin.prod_univ_three, Fin.prod_univ_three]
      simp only [map_pow]
      rw [h0, h1', h2, Localization.mk_pow, Localization.mk_pow, Localization.mk_pow,
        Localization.mk_mul, Localization.mk_mul]
      have hsum : m 0 + m 1 + m 2 = n := by
        have := hdeg; simp [Finsupp.sum_fintype, Fin.sum_univ_three] at this; exact this
      dsimp only [xHom, yHom, zHom]
      exact congrArg (Localization.mk _) (Subtype.ext (by
        change mkCurve L (X 2) ^ m 0 * mkCurve L (X 2) ^ m 1 * mkCurve L (X 2) ^ m 2 =
          mkCurve L (X 2) ^ n
        rw [← pow_add, ← pow_add, hsum]))
    rw [hc, hprod_eq, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
  change (awayValHom L (zHom L)) (affZToAwayZ L (dehomZ L (mkCurve L p))) = _
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [mkAway_val, p.as_sum]
  simp only [map_sum]
  rw [Finset.sum_congr rfl (fun m hm => by exact h1 m hm)]
  exact sum_localization_mk p.support
    (fun m => mkCurve L (MvPolynomial.monomial m (MvPolynomial.coeff m p)))
    ⟨zHom L ^ n, pow_mem_pow (zHom L) n⟩

/-- `affZRing L ≃ₐ[L] Away (curveGrading L) (zHom L)`. -/
noncomputable def affZEquivAwayZ :
    affZRing L ≃ₐ[L] HomogeneousLocalization.Away (curveGrading L) (zHom L) :=
  AlgEquiv.ofAlgHom (affZToAwayZ L) (awayZToAffZ L)
    (by
      apply AlgHom.ext; intro a
      obtain ⟨⟨n, ⟨num, hnum⟩, ⟨den, hden⟩, hm⟩, rfl⟩ := HomogeneousLocalization.mk_surjective a
      obtain ⟨m, hm_eq⟩ := (Submonoid.mem_powers_iff den (zHom L)).mp hm
      obtain ⟨p, hp, rfl⟩ := (mem_curveGrading_iff L n num).mp hnum
      have hzm_mem : zHom L ^ m ∈ curveGrading L m := pow_mem_curveGrading L (zHom_mem L) m
      have hden_mem : zHom L ^ m ∈ curveGrading L n := hm_eq.symm ▸ hden
      have hnm : n = m := curveGrading_unique_deg L hden_mem hzm_mem
        (pow_ne_zero m (zHom_ne_zero L))
      subst hnm
      have hval : (HomogeneousLocalization.mk
          (⟨n, ⟨mkCurve L p, hnum⟩, ⟨den, hden⟩, hm⟩ :
            HomogeneousLocalization.NumDenSameDeg (curveGrading L) (Submonoid.powers (zHom L)))).val =
          Localization.mk (mkCurve L p) ⟨zHom L ^ n, pow_mem_pow (zHom L) n⟩ := by
        rw [HomogeneousLocalization.val_mk (𝒜 := curveGrading L)]
        congr 1; exact Subtype.ext hm_eq.symm
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      have hdec : dehomZLoc L (Localization.mk (mkCurve L p)
          ⟨zHom L ^ n, pow_mem_pow (zHom L) n⟩) =
          dehomZ L (mkCurve L p) := by
        rw [Localization.mk_eq_mk', dehomZLoc, IsLocalization.Away.lift]
        exact (IsLocalization.lift_mk'_spec
          (M := Submonoid.powers (zHom L)) (S := Localization.Away (zHom L))
          (g := (dehomZ L).toRingHom)
          (by
            rintro ⟨y, hy⟩
            obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff y (zHom L)).mp hy
            change IsUnit (dehomZ L (zHom L ^ k))
            rw [map_pow]; simp [dehomZ])
          (mkCurve L p) (dehomZ L (mkCurve L p)) ⟨zHom L ^ n, pow_mem_pow (zHom L) n⟩).mpr
          (by
            change dehomZ L (mkCurve L p) = dehomZ L (zHom L ^ n) * dehomZ L (mkCurve L p)
            simp [dehomZ])
      change affZToAwayZ L (dehomZLoc L (HomogeneousLocalization.mk
        (⟨n, ⟨mkCurve L p, hnum⟩, ⟨den, hden⟩, hm⟩ :
          HomogeneousLocalization.NumDenSameDeg (curveGrading L) (Submonoid.powers (zHom L)))).val) = _
      rw [hval, hdec, affZToAwayZ_dehomZ_homog L n p hp]
      apply HomogeneousLocalization.val_injective (Submonoid.powers (zHom L))
      rw [mkAway_val, hval])
    (by
      have hliftZ : ∀ (a : curveRing L) (k : ℕ),
          dehomZLoc L (Localization.mk a ⟨zHom L ^ k, pow_mem_pow (zHom L) k⟩) = dehomZ L a := by
        intro a k
        rw [Localization.mk_eq_mk', dehomZLoc, IsLocalization.Away.lift]
        exact (IsLocalization.lift_mk'_spec
          (M := Submonoid.powers (zHom L)) (S := Localization.Away (zHom L))
          (g := (dehomZ L).toRingHom)
          (by
            rintro ⟨y, hy⟩
            obtain ⟨j, rfl⟩ := (Submonoid.mem_powers_iff y (zHom L)).mp hy
            change IsUnit (dehomZ L (zHom L ^ j))
            rw [map_pow]; simp [dehomZ])
          a (dehomZ L a) ⟨zHom L ^ k, pow_mem_pow (zHom L) k⟩).mpr
          (by
            change dehomZ L a = dehomZ L (zHom L ^ k) * dehomZ L a
            simp [dehomZ])
      apply affZRing_hom_ext
      · rw [AlgHom.comp_apply, AlgHom.id_apply, affZToAwayZ, liftAffZ_x]
        change dehomZLoc L (mkAway L (zHom L) (zHom_mem L) 1 (xHom L) (xHom_mem L)).val = xAffZ L
        rw [mkAway_val, hliftZ (xHom L) 1]
        simp [dehomZ]
      · rw [AlgHom.comp_apply, AlgHom.id_apply, affZToAwayZ, liftAffZ_y]
        change dehomZLoc L (mkAway L (zHom L) (zHom_mem L) 1 (yHom L) (yHom_mem L)).val = yAffZ L
        rw [mkAway_val, hliftZ (yHom L) 1]
        simp [dehomZ])

/-! ### Affine chart `D₊(y)` -/

noncomputable def affYToAwayY :
    affYRing L →ₐ[L] HomogeneousLocalization.Away (curveGrading L) (yHom L) :=
  liftAffY L
    (mkAway L (yHom L) (yHom_mem L) 1 (xHom L) (xHom_mem L))
    (mkAway L (yHom L) (yHom_mem L) 1 (zHom L) (zHom_mem L))
    (by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_add, HomogeneousLocalization.val_sub,
        HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
        HomogeneousLocalization.val_pow, HomogeneousLocalization.val_zero,
        mkAway_val, mkAway_val, Localization.mk_pow, Localization.mk_pow,
        Localization.mk_mul, Localization.sub_mk, Localization.add_mk,
        loc_mk_eq_zero_iff]
      refine ⟨1, ?_⟩
      have h := curveEq_hom L
      simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, OneMemClass.coe_one, one_mul,
        pow_one]
      linear_combination yHom L ^ 4 * h)

noncomputable def dehomY : curveRing L →ₐ[L] affYRing L :=
  liftCurve L (uAffY L) 1 (wAffY L) (by simpa using affY_eq L)

lemma yHom_ne_zero : yHom L ≠ 0 := by
  intro h
  have := nontrivial_affYRing L
  have h1 := congrArg (dehomY L) h
  simp [dehomY] at h1

noncomputable def dehomYLoc : Localization.Away (yHom L) →+* affYRing L :=
  IsLocalization.Away.lift (yHom L) (g := (dehomY L).toRingHom) (by
    change IsUnit (dehomY L (yHom L))
    simp [dehomY])

noncomputable def awayYToAffY :
    HomogeneousLocalization.Away (curveGrading L) (yHom L) →ₐ[L] affYRing L where
  toRingHom := (dehomYLoc L).comp (awayValHom L (yHom L))
  commutes' c := by
    change dehomYLoc L (awayAlg L (yHom L) c).val = algebraMap L (affYRing L) c
    have hv : (awayAlg L (yHom L) c).val =
        algebraMap (curveRing L) (Localization.Away (yHom L)) (algebraMap L (curveRing L) c) :=
      away_val_algebraMap L (yHom L) c
    rw [hv, dehomYLoc, IsLocalization.Away.lift_eq]
    exact (dehomY L).commutes c

lemma affYToAwayY_dehomY_homog (n : ℕ) (p : MvPolynomial (Fin 3) L) (hp : p.IsHomogeneous n) :
    affYToAwayY L (dehomY L (mkCurve L p)) =
      mkAway L (yHom L) (yHom_mem L) n (mkCurve L p)
        ((mem_curveGrading_iff L n _).mpr ⟨p, hp, rfl⟩) := by
  apply HomogeneousLocalization.val_injective
  have h1 : ∀ m ∈ p.support,
      (affYToAwayY L (dehomY L (mkCurve L (MvPolynomial.monomial m (MvPolynomial.coeff m p))))).val =
        Localization.mk (mkCurve L (MvPolynomial.monomial m (MvPolynomial.coeff m p)))
          ⟨yHom L ^ n, pow_mem_pow (yHom L) n⟩ := by
    intro m hm
    have hdeg : m.sum (fun _ e => e) = n := by
      have := hp (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply] using this
    have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m p) =
        C (MvPolynomial.coeff m p) * ∏ i : Fin 3, X i ^ m i := by
      simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
    rw [hmon, map_mul, map_mul, map_mul, map_prod, map_prod, map_prod]
    change (awayValHom L (yHom L))
      ((affYToAwayY L (dehomY L (mkCurve L (C (MvPolynomial.coeff m p))))) *
        ∏ i : Fin 3, affYToAwayY L (dehomY L (mkCurve L (X i ^ m i)))) = _
    rw [map_mul, map_prod]
    have hc : (awayValHom L (yHom L))
        (affYToAwayY L (dehomY L (mkCurve L (C (MvPolynomial.coeff m p))))) =
        algebraMap (curveRing L) (Localization.Away (yHom L))
          (mkCurve L (C (MvPolynomial.coeff m p))) := by
      rw [show mkCurve L (C (MvPolynomial.coeff m p)) =
          algebraMap L (curveRing L) (MvPolynomial.coeff m p) from rfl]
      rw [show dehomY L (algebraMap L (curveRing L) (MvPolynomial.coeff m p)) =
          algebraMap L (affYRing L) (MvPolynomial.coeff m p) from
        (dehomY L).commutes (MvPolynomial.coeff m p)]
      rw [(affYToAwayY L).commutes]
      exact away_val_algebraMap L (yHom L) (MvPolynomial.coeff m p)
    have hprod_eq :
        ∏ i : Fin 3, (awayValHom L (yHom L)) (affYToAwayY L (dehomY L (mkCurve L (X i ^ m i)))) =
          Localization.mk (∏ i : Fin 3, mkCurve L (X i ^ m i))
            ⟨yHom L ^ n, pow_mem_pow (yHom L) n⟩ := by
      have hy1 : yHom L ∈ Submonoid.powers (yHom L) :=
        (Submonoid.mem_powers_iff (yHom L) (yHom L)).mpr ⟨1, pow_one _⟩
      have h0 : (awayValHom L (yHom L)) (affYToAwayY L (dehomY L (mkCurve L (X 0)))) =
          Localization.mk (xHom L) ⟨yHom L, hy1⟩ := by
        rw [show mkCurve L (X 0) = xHom L from rfl, dehomY, liftCurve_x, affYToAwayY, liftAffY_u]
        change (mkAway L (yHom L) (yHom_mem L) 1 (xHom L) (xHom_mem L)).val = _
        rw [mkAway_val]
        exact congrArg (Localization.mk (xHom L)) (Subtype.ext (pow_one _))
      have h1' : (awayValHom L (yHom L)) (affYToAwayY L (dehomY L (mkCurve L (X 1)))) =
          Localization.mk (yHom L) ⟨yHom L, hy1⟩ := by
        change (awayValHom L (yHom L)) (affYToAwayY L (dehomY L (yHom L))) = _
        simp only [dehomY, liftCurve_y, map_one]
        exact (Localization.mk_self (⟨yHom L, hy1⟩ : Submonoid.powers (yHom L))).symm
      have h2 : (awayValHom L (yHom L)) (affYToAwayY L (dehomY L (mkCurve L (X 2)))) =
          Localization.mk (zHom L) ⟨yHom L, hy1⟩ := by
        rw [show mkCurve L (X 2) = zHom L from rfl, dehomY, liftCurve_z, affYToAwayY, liftAffY_w]
        change (mkAway L (yHom L) (yHom_mem L) 1 (zHom L) (zHom_mem L)).val = _
        rw [mkAway_val]
        exact congrArg (Localization.mk (zHom L)) (Subtype.ext (pow_one _))
      rw [Fin.prod_univ_three, Fin.prod_univ_three]
      simp only [map_pow]
      rw [h0, h1', h2, Localization.mk_pow, Localization.mk_pow, Localization.mk_pow,
        Localization.mk_mul, Localization.mk_mul]
      have hsum : m 0 + m 1 + m 2 = n := by
        have := hdeg; simp [Finsupp.sum_fintype, Fin.sum_univ_three] at this; exact this
      dsimp only [xHom, yHom, zHom]
      exact congrArg (Localization.mk _) (Subtype.ext (by
        change mkCurve L (X 1) ^ m 0 * mkCurve L (X 1) ^ m 1 * mkCurve L (X 1) ^ m 2 =
          mkCurve L (X 1) ^ n
        rw [← pow_add, ← pow_add, hsum]))
    rw [hc, hprod_eq, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul]
  change (awayValHom L (yHom L)) (affYToAwayY L (dehomY L (mkCurve L p))) = _
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [mkAway_val, p.as_sum]
  simp only [map_sum]
  rw [Finset.sum_congr rfl (fun m hm => by exact h1 m hm)]
  exact sum_localization_mk p.support
    (fun m => mkCurve L (MvPolynomial.monomial m (MvPolynomial.coeff m p)))
    ⟨yHom L ^ n, pow_mem_pow (yHom L) n⟩

/-- `affYRing L ≃ₐ[L] Away (curveGrading L) (yHom L)`. -/
noncomputable def affYEquivAwayY :
    affYRing L ≃ₐ[L] HomogeneousLocalization.Away (curveGrading L) (yHom L) :=
  AlgEquiv.ofAlgHom (affYToAwayY L) (awayYToAffY L)
    (by
      apply AlgHom.ext; intro a
      obtain ⟨⟨n, ⟨num, hnum⟩, ⟨den, hden⟩, hm⟩, rfl⟩ := HomogeneousLocalization.mk_surjective a
      obtain ⟨m, hm_eq⟩ := (Submonoid.mem_powers_iff den (yHom L)).mp hm
      obtain ⟨p, hp, rfl⟩ := (mem_curveGrading_iff L n num).mp hnum
      have hym_mem : yHom L ^ m ∈ curveGrading L m := pow_mem_curveGrading L (yHom_mem L) m
      have hden_mem : yHom L ^ m ∈ curveGrading L n := hm_eq.symm ▸ hden
      have hnm : n = m := curveGrading_unique_deg L hden_mem hym_mem
        (pow_ne_zero m (yHom_ne_zero L))
      subst hnm
      have hval : (HomogeneousLocalization.mk
          (⟨n, ⟨mkCurve L p, hnum⟩, ⟨den, hden⟩, hm⟩ :
            HomogeneousLocalization.NumDenSameDeg (curveGrading L) (Submonoid.powers (yHom L)))).val =
          Localization.mk (mkCurve L p) ⟨yHom L ^ n, pow_mem_pow (yHom L) n⟩ := by
        rw [HomogeneousLocalization.val_mk (𝒜 := curveGrading L)]
        congr 1; exact Subtype.ext hm_eq.symm
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      have hdec : dehomYLoc L (Localization.mk (mkCurve L p)
          ⟨yHom L ^ n, pow_mem_pow (yHom L) n⟩) =
          dehomY L (mkCurve L p) := by
        rw [Localization.mk_eq_mk', dehomYLoc, IsLocalization.Away.lift]
        exact (IsLocalization.lift_mk'_spec
          (M := Submonoid.powers (yHom L)) (S := Localization.Away (yHom L))
          (g := (dehomY L).toRingHom)
          (by
            rintro ⟨y, hy⟩
            obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff y (yHom L)).mp hy
            change IsUnit (dehomY L (yHom L ^ k))
            rw [map_pow]; simp [dehomY])
          (mkCurve L p) (dehomY L (mkCurve L p)) ⟨yHom L ^ n, pow_mem_pow (yHom L) n⟩).mpr
          (by
            change dehomY L (mkCurve L p) = dehomY L (yHom L ^ n) * dehomY L (mkCurve L p)
            simp [dehomY])
      change affYToAwayY L (dehomYLoc L (HomogeneousLocalization.mk
        (⟨n, ⟨mkCurve L p, hnum⟩, ⟨den, hden⟩, hm⟩ :
          HomogeneousLocalization.NumDenSameDeg (curveGrading L) (Submonoid.powers (yHom L)))).val) = _
      rw [hval, hdec, affYToAwayY_dehomY_homog L n p hp]
      apply HomogeneousLocalization.val_injective (Submonoid.powers (yHom L))
      rw [mkAway_val, hval])
    (by
      have hliftY : ∀ (a : curveRing L) (k : ℕ),
          dehomYLoc L (Localization.mk a ⟨yHom L ^ k, pow_mem_pow (yHom L) k⟩) = dehomY L a := by
        intro a k
        rw [Localization.mk_eq_mk', dehomYLoc, IsLocalization.Away.lift]
        exact (IsLocalization.lift_mk'_spec
          (M := Submonoid.powers (yHom L)) (S := Localization.Away (yHom L))
          (g := (dehomY L).toRingHom)
          (by
            rintro ⟨y, hy⟩
            obtain ⟨j, rfl⟩ := (Submonoid.mem_powers_iff y (yHom L)).mp hy
            change IsUnit (dehomY L (yHom L ^ j))
            rw [map_pow]; simp [dehomY])
          a (dehomY L a) ⟨yHom L ^ k, pow_mem_pow (yHom L) k⟩).mpr
          (by
            change dehomY L a = dehomY L (yHom L ^ k) * dehomY L a
            simp [dehomY])
      apply affYRing_hom_ext
      · rw [AlgHom.comp_apply, AlgHom.id_apply, affYToAwayY, liftAffY_u]
        change dehomYLoc L (mkAway L (yHom L) (yHom_mem L) 1 (xHom L) (xHom_mem L)).val = uAffY L
        rw [mkAway_val, hliftY (xHom L) 1]
        simp [dehomY]
      · rw [AlgHom.comp_apply, AlgHom.id_apply, affYToAwayY, liftAffY_w]
        change dehomYLoc L (mkAway L (yHom L) (yHom_mem L) 1 (zHom L) (zHom_mem L)).val = wAffY L
        rw [mkAway_val, hliftY (zHom L) 1]
        simp [dehomY])

/-! ### Domains and nonvanishing of `yAffZ` (over every field `L`) -/

private lemma away_isDomain (f : curveRing L) (hf : f ≠ 0) :
    IsDomain (HomogeneousLocalization.Away (curveGrading L) f) := by
  have hle : Submonoid.powers f ≤ nonZeroDivisors (curveRing L) := by
    intro x hx
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff x f).mp hx
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hf)
  haveI : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (R := curveRing L)
      (S := Localization.Away f) (M := Submonoid.powers f) hle
  exact Function.Injective.isDomain (awayValHom L f)
    (HomogeneousLocalization.val_injective (Submonoid.powers f))

instance instIsDomainAffZRing : IsDomain (affZRing L) := by
  haveI := away_isDomain L (zHom L) (zHom_ne_zero L)
  exact (affZEquivAwayZ L).toRingEquiv.isDomain_iff.mpr inferInstance

instance instIsDomainAffYRing : IsDomain (affYRing L) := by
  haveI := away_isDomain L (yHom L) (yHom_ne_zero L)
  exact (affYEquivAwayY L).toRingEquiv.isDomain_iff.mpr inferInstance

lemma yAffZ_ne_zero : yAffZ L ≠ 0 := by
  intro h
  have h1 : affZToAwayZ L (yAffZ L) = 0 := by rw [h, map_zero]
  have h2 := congrArg HomogeneousLocalization.val h1
  simp only [affZToAwayZ, liftAffZ_y, mkAway_val, pow_one, HomogeneousLocalization.val_zero,
    loc_mk_eq_zero_iff] at h2
  obtain ⟨⟨s, hs⟩, hs0⟩ := h2
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff s (zHom L)).mp hs
  exact mul_ne_zero (pow_ne_zero n (zHom_ne_zero L)) (yHom_ne_zero L) hs0

end AffineCharts

section BaseChangeGen

variable (K₀ : Type u) [Field K₀] (L : Type u) [Field L] [Algebra K₀ L]

noncomputable def affZToAffZBaseGen : affZRing K₀ →+* affZRing L :=
  Ideal.Quotient.lift (affZIdeal K₀)
    (MvPolynomial.eval₂Hom ((algebraMap L (affZRing L)).comp (algebraMap K₀ L))
      ![xAffZ L, yAffZ L])
    (by
      change affZIdeal K₀ ≤ RingHom.ker _
      rw [affZIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simpa [affZPoly] using affZ_eq L)

@[simp] lemma affZToAffZBaseGen_x : affZToAffZBaseGen K₀ L (xAffZ K₀) = xAffZ L := by
  change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (X 0)) = xAffZ L
  simp [affZToAffZBaseGen]

@[simp] lemma affZToAffZBaseGen_y : affZToAffZBaseGen K₀ L (yAffZ K₀) = yAffZ L := by
  change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (X 1)) = yAffZ L
  simp [affZToAffZBaseGen]

noncomputable def tensorToAffZLinGen : L ⊗[K₀] affZRing K₀ →ₗ[K₀] affZRing L :=
  TensorProduct.lift
    { toFun := fun b =>
        { toFun := fun a => algebraMap L (affZRing L) b * affZToAffZBaseGen K₀ L a
          map_add' := fun a₁ a₂ => by rw [map_add, mul_add]
          map_smul' := fun c a => by
            have hc : affZToAffZBaseGen K₀ L (algebraMap K₀ (affZRing K₀) c) =
                algebraMap K₀ (affZRing L) c := by
              change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (C c)) =
                Ideal.Quotient.mk _ (C (algebraMap K₀ L c))
              simp only [Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
              rfl
            rw [RingHom.id_apply, Algebra.smul_def c a, map_mul, hc]
            have hr : c • (algebraMap L (affZRing L) b * affZToAffZBaseGen K₀ L a) =
                algebraMap K₀ (affZRing L) c *
                  (algebraMap L (affZRing L) b * affZToAffZBaseGen K₀ L a) :=
              Algebra.smul_def (A := affZRing L) c _
            rw [hr]; ring }
      map_add' := fun b₁ b₂ => by
        apply LinearMap.ext; intro a
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [map_add, add_mul]
      map_smul' := fun c b => by
        apply LinearMap.ext; intro a
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [Algebra.smul_def c b, map_mul]
        have hr : c • (algebraMap L (affZRing L) b * affZToAffZBaseGen K₀ L a) =
            algebraMap K₀ (affZRing L) c *
              (algebraMap L (affZRing L) b * affZToAffZBaseGen K₀ L a) :=
          Algebra.smul_def (A := affZRing L) c _
        have hct : algebraMap L (affZRing L) (algebraMap K₀ L c) = algebraMap K₀ (affZRing L) c :=
          rfl
        rw [hr, hct]; ring }

@[simp] lemma tensorToAffZLinGen_tmul (b : L) (a : affZRing K₀) :
    tensorToAffZLinGen K₀ L (b ⊗ₜ[K₀] a) =
      algebraMap L (affZRing L) b * affZToAffZBaseGen K₀ L a :=
  rfl

noncomputable def tensorToAffZHomGen : L ⊗[K₀] affZRing K₀ →+* affZRing L where
  toFun := tensorToAffZLinGen K₀ L
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by
    change tensorToAffZLinGen K₀ L ((1 : L) ⊗ₜ[K₀] (1 : affZRing K₀)) = 1
    simp
  map_mul' := fun x y => by
    refine TensorProduct.induction_on x ?_ ?_ ?_
    · rw [Algebra.TensorProduct.instCommRing.zero_mul, map_zero, zero_mul]
    · intro b₁ a₁
      refine TensorProduct.induction_on y ?_ ?_ ?_
      · rw [Algebra.TensorProduct.instCommRing.mul_zero, map_zero, mul_zero]
      · intro b₂ a₂
        rw [Algebra.TensorProduct.tmul_mul_tmul, tensorToAffZLinGen_tmul,
          tensorToAffZLinGen_tmul, tensorToAffZLinGen_tmul, map_mul, map_mul]
        ring
      · intro y₁ y₂ h₁ h₂
        have hd : (b₁ ⊗ₜ[K₀] a₁) * (y₁ + y₂) = (b₁ ⊗ₜ[K₀] a₁) * y₁ + (b₁ ⊗ₜ[K₀] a₁) * y₂ :=
          Algebra.TensorProduct.instCommRing.left_distrib _ _ _
        rw [hd, map_add, map_add, mul_add, h₁, h₂]
    · intro x₁ x₂ h₁ h₂
      have hd : (x₁ + x₂) * y = x₁ * y + x₂ * y :=
        Algebra.TensorProduct.instCommRing.right_distrib _ _ _
      rw [hd, map_add, map_add, add_mul, h₁, h₂]

noncomputable def affZToTensorHomGen : affZRing L →+* L ⊗[K₀] affZRing K₀ :=
  (liftAffZ L ((1 : L) ⊗ₜ[K₀] xAffZ K₀) ((1 : L) ⊗ₜ[K₀] yAffZ K₀) (by
    have h := congrArg (Algebra.TensorProduct.includeRight (R := K₀) (A := L) (B := affZRing K₀))
      (affZ_eq K₀)
    simpa [map_add, map_sub, map_pow, map_zero, Algebra.TensorProduct.includeRight_apply] using h)).toRingHom

noncomputable def affZTensorEquivGen : L ⊗[K₀] affZRing K₀ ≃+* affZRing L :=
  RingEquiv.ofRingHom (tensorToAffZHomGen K₀ L) (affZToTensorHomGen K₀ L)
    (by
      have h := affZRing_hom_ext (L := L)
        (f := { toRingHom := (tensorToAffZHomGen K₀ L).comp (affZToTensorHomGen K₀ L)
                commutes' := fun b => by
                  change tensorToAffZHomGen K₀ L (affZToTensorHomGen K₀ L (algebraMap L (affZRing L) b)) = _
                  have hb : affZToTensorHomGen K₀ L (algebraMap L (affZRing L) b) =
                      b ⊗ₜ[K₀] (1 : affZRing K₀) :=
                    (liftAffZ L ((1 : L) ⊗ₜ[K₀] xAffZ K₀) ((1 : L) ⊗ₜ[K₀] yAffZ K₀) _).commutes b
                  rw [hb]
                  change tensorToAffZLinGen K₀ L (b ⊗ₜ[K₀] (1 : affZRing K₀)) = _
                  simp })
        (g := AlgHom.id L (affZRing L))
        (by
          show tensorToAffZHomGen K₀ L (affZToTensorHomGen K₀ L (xAffZ L)) = xAffZ L
          have hx : affZToTensorHomGen K₀ L (xAffZ L) = (1 : L) ⊗ₜ[K₀] xAffZ K₀ :=
            liftAffZ_x L _ _ _
          rw [hx]
          change tensorToAffZLinGen K₀ L ((1 : L) ⊗ₜ[K₀] xAffZ K₀) = xAffZ L; simp)
        (by
          show tensorToAffZHomGen K₀ L (affZToTensorHomGen K₀ L (yAffZ L)) = yAffZ L
          have hy : affZToTensorHomGen K₀ L (yAffZ L) = (1 : L) ⊗ₜ[K₀] yAffZ K₀ :=
            liftAffZ_y L _ _ _
          rw [hy]
          change tensorToAffZLinGen K₀ L ((1 : L) ⊗ₜ[K₀] yAffZ K₀) = yAffZ L; simp)
      exact congrArg AlgHom.toRingHom h)
    (by
      ext z
      refine TensorProduct.induction_on z ?_ ?_ ?_
      · simp
      · intro b a
        change affZToTensorHomGen K₀ L (tensorToAffZLinGen K₀ L (b ⊗ₜ[K₀] a)) = b ⊗ₜ[K₀] a
        rw [tensorToAffZLinGen_tmul, map_mul]
        have hb : affZToTensorHomGen K₀ L (algebraMap L (affZRing L) b) = b ⊗ₜ[K₀] (1 : affZRing K₀) :=
          (liftAffZ L ((1 : L) ⊗ₜ[K₀] xAffZ K₀) ((1 : L) ⊗ₜ[K₀] yAffZ K₀) _).commutes b
        rw [hb]
        have ha : affZToTensorHomGen K₀ L (affZToAffZBaseGen K₀ L a) = (1 : L) ⊗ₜ[K₀] a := by
          refine Submodule.Quotient.induction_on _ a ?_
          intro p
          change affZToTensorHomGen K₀ L (affZToAffZBaseGen K₀ L (mkAffZ K₀ p)) =
            (1 : L) ⊗ₜ[K₀] mkAffZ K₀ p
          induction p using MvPolynomial.induction_on with
          | C c =>
            have hc1 : affZToAffZBaseGen K₀ L (mkAffZ K₀ (C c)) =
                algebraMap L (affZRing L) (algebraMap K₀ L c) := by
              change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (C c)) = _
              simp only [Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
            have hc2 : mkAffZ K₀ (C c) = algebraMap K₀ (affZRing K₀) c := rfl
            rw [hc1, hc2]
            have hc : affZToTensorHomGen K₀ L (algebraMap L (affZRing L) (algebraMap K₀ L c)) =
                algebraMap K₀ L c ⊗ₜ[K₀] (1 : affZRing K₀) :=
              (liftAffZ L ((1 : L) ⊗ₜ[K₀] xAffZ K₀) ((1 : L) ⊗ₜ[K₀] yAffZ K₀) _).commutes
                (algebraMap K₀ L c)
            rw [hc, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
              TensorProduct.smul_tmul]
          | add p q hp hq =>
            rw [map_add, map_add, map_add, TensorProduct.tmul_add, hp, hq]
          | mul_X p i hp =>
            rw [map_mul, map_mul, map_mul, hp]
            have hxi : affZToTensorHomGen K₀ L (affZToAffZBaseGen K₀ L (mkAffZ K₀ (X i))) =
                (1 : L) ⊗ₜ[K₀] mkAffZ K₀ (X i) := by
              fin_cases i
              · change affZToTensorHomGen K₀ L (affZToAffZBaseGen K₀ L (xAffZ K₀)) = (1 : L) ⊗ₜ[K₀] xAffZ K₀
                rw [affZToAffZBaseGen_x]; simp [affZToTensorHomGen]
              · change affZToTensorHomGen K₀ L (affZToAffZBaseGen K₀ L (yAffZ K₀)) = (1 : L) ⊗ₜ[K₀] yAffZ K₀
                rw [affZToAffZBaseGen_y]; simp [affZToTensorHomGen]
            rw [hxi, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [ha, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      · intro x y hx hy
        change affZToTensorHomGen K₀ L (tensorToAffZHomGen K₀ L (x + y)) = x + y
        rw [map_add, map_add]
        exact congrArg₂ (· + ·) hx hy)

lemma affZToTensorHomGen_base (a : affZRing K₀) :
    affZToTensorHomGen K₀ L (affZToAffZBaseGen K₀ L a) = (1 : L) ⊗ₜ[K₀] a := by
  have h := (affZTensorEquivGen K₀ L).symm_apply_apply ((1 : L) ⊗ₜ[K₀] a)
  change affZToTensorHomGen K₀ L (tensorToAffZLinGen K₀ L ((1 : L) ⊗ₜ[K₀] a)) =
    (1 : L) ⊗ₜ[K₀] a at h
  simpa using h

noncomputable def affYToAffYBaseGen : affYRing K₀ →+* affYRing L :=
  Ideal.Quotient.lift (affYIdeal K₀)
    (MvPolynomial.eval₂Hom ((algebraMap L (affYRing L)).comp (algebraMap K₀ L))
      ![uAffY L, wAffY L])
    (by
      change affYIdeal K₀ ≤ RingHom.ker _
      rw [affYIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simpa [affYPoly] using affY_eq L)

@[simp] lemma affYToAffYBaseGen_u : affYToAffYBaseGen K₀ L (uAffY K₀) = uAffY L := by
  change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (X 0)) = uAffY L
  simp [affYToAffYBaseGen]

@[simp] lemma affYToAffYBaseGen_w : affYToAffYBaseGen K₀ L (wAffY K₀) = wAffY L := by
  change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (X 1)) = wAffY L
  simp [affYToAffYBaseGen]

noncomputable def tensorToAffYLinGen : L ⊗[K₀] affYRing K₀ →ₗ[K₀] affYRing L :=
  TensorProduct.lift
    { toFun := fun b =>
        { toFun := fun a => algebraMap L (affYRing L) b * affYToAffYBaseGen K₀ L a
          map_add' := fun a₁ a₂ => by rw [map_add, mul_add]
          map_smul' := fun c a => by
            have hc : affYToAffYBaseGen K₀ L (algebraMap K₀ (affYRing K₀) c) =
                algebraMap K₀ (affYRing L) c := by
              change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (C c)) =
                Ideal.Quotient.mk _ (C (algebraMap K₀ L c))
              simp only [Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
              rfl
            rw [RingHom.id_apply, Algebra.smul_def c a, map_mul, hc]
            have hr : c • (algebraMap L (affYRing L) b * affYToAffYBaseGen K₀ L a) =
                algebraMap K₀ (affYRing L) c *
                  (algebraMap L (affYRing L) b * affYToAffYBaseGen K₀ L a) :=
              Algebra.smul_def (A := affYRing L) c _
            rw [hr]; ring }
      map_add' := fun b₁ b₂ => by
        apply LinearMap.ext; intro a
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [map_add, add_mul]
      map_smul' := fun c b => by
        apply LinearMap.ext; intro a
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [Algebra.smul_def c b, map_mul]
        have hr : c • (algebraMap L (affYRing L) b * affYToAffYBaseGen K₀ L a) =
            algebraMap K₀ (affYRing L) c *
              (algebraMap L (affYRing L) b * affYToAffYBaseGen K₀ L a) :=
          Algebra.smul_def (A := affYRing L) c _
        have hct : algebraMap L (affYRing L) (algebraMap K₀ L c) = algebraMap K₀ (affYRing L) c :=
          rfl
        rw [hr, hct]; ring }

@[simp] lemma tensorToAffYLinGen_tmul (b : L) (a : affYRing K₀) :
    tensorToAffYLinGen K₀ L (b ⊗ₜ[K₀] a) =
      algebraMap L (affYRing L) b * affYToAffYBaseGen K₀ L a :=
  rfl

noncomputable def tensorToAffYHomGen : L ⊗[K₀] affYRing K₀ →+* affYRing L where
  toFun := tensorToAffYLinGen K₀ L
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by
    change tensorToAffYLinGen K₀ L ((1 : L) ⊗ₜ[K₀] (1 : affYRing K₀)) = 1
    simp
  map_mul' := fun x y => by
    refine TensorProduct.induction_on x ?_ ?_ ?_
    · rw [Algebra.TensorProduct.instCommRing.zero_mul, map_zero, zero_mul]
    · intro b₁ a₁
      refine TensorProduct.induction_on y ?_ ?_ ?_
      · rw [Algebra.TensorProduct.instCommRing.mul_zero, map_zero, mul_zero]
      · intro b₂ a₂
        rw [Algebra.TensorProduct.tmul_mul_tmul, tensorToAffYLinGen_tmul,
          tensorToAffYLinGen_tmul, tensorToAffYLinGen_tmul, map_mul, map_mul]
        ring
      · intro y₁ y₂ h₁ h₂
        have hd : (b₁ ⊗ₜ[K₀] a₁) * (y₁ + y₂) = (b₁ ⊗ₜ[K₀] a₁) * y₁ + (b₁ ⊗ₜ[K₀] a₁) * y₂ :=
          Algebra.TensorProduct.instCommRing.left_distrib _ _ _
        rw [hd, map_add, map_add, mul_add, h₁, h₂]
    · intro x₁ x₂ h₁ h₂
      have hd : (x₁ + x₂) * y = x₁ * y + x₂ * y :=
        Algebra.TensorProduct.instCommRing.right_distrib _ _ _
      rw [hd, map_add, map_add, add_mul, h₁, h₂]

noncomputable def affYToTensorHomGen : affYRing L →+* L ⊗[K₀] affYRing K₀ :=
  (liftAffY L ((1 : L) ⊗ₜ[K₀] uAffY K₀) ((1 : L) ⊗ₜ[K₀] wAffY K₀) (by
    have h := congrArg (Algebra.TensorProduct.includeRight (R := K₀) (A := L) (B := affYRing K₀))
      (affY_eq K₀)
    simpa [map_add, map_sub, map_mul, map_pow, map_zero,
      Algebra.TensorProduct.includeRight_apply] using h)).toRingHom

noncomputable def affYTensorEquivGen : L ⊗[K₀] affYRing K₀ ≃+* affYRing L :=
  RingEquiv.ofRingHom (tensorToAffYHomGen K₀ L) (affYToTensorHomGen K₀ L)
    (by
      have h := affYRing_hom_ext (L := L)
        (f := { toRingHom := (tensorToAffYHomGen K₀ L).comp (affYToTensorHomGen K₀ L)
                commutes' := fun b => by
                  change tensorToAffYHomGen K₀ L (affYToTensorHomGen K₀ L (algebraMap L (affYRing L) b)) = _
                  have hb : affYToTensorHomGen K₀ L (algebraMap L (affYRing L) b) =
                      b ⊗ₜ[K₀] (1 : affYRing K₀) :=
                    (liftAffY L ((1 : L) ⊗ₜ[K₀] uAffY K₀) ((1 : L) ⊗ₜ[K₀] wAffY K₀) _).commutes b
                  rw [hb]
                  change tensorToAffYLinGen K₀ L (b ⊗ₜ[K₀] (1 : affYRing K₀)) = _
                  simp })
        (g := AlgHom.id L (affYRing L))
        (by
          show tensorToAffYHomGen K₀ L (affYToTensorHomGen K₀ L (uAffY L)) = uAffY L
          have hu : affYToTensorHomGen K₀ L (uAffY L) = (1 : L) ⊗ₜ[K₀] uAffY K₀ :=
            liftAffY_u L _ _ _
          rw [hu]
          change tensorToAffYLinGen K₀ L ((1 : L) ⊗ₜ[K₀] uAffY K₀) = uAffY L; simp)
        (by
          show tensorToAffYHomGen K₀ L (affYToTensorHomGen K₀ L (wAffY L)) = wAffY L
          have hw : affYToTensorHomGen K₀ L (wAffY L) = (1 : L) ⊗ₜ[K₀] wAffY K₀ :=
            liftAffY_w L _ _ _
          rw [hw]
          change tensorToAffYLinGen K₀ L ((1 : L) ⊗ₜ[K₀] wAffY K₀) = wAffY L; simp)
      exact congrArg AlgHom.toRingHom h)
    (by
      ext z
      refine TensorProduct.induction_on z ?_ ?_ ?_
      · simp
      · intro b a
        change affYToTensorHomGen K₀ L (tensorToAffYLinGen K₀ L (b ⊗ₜ[K₀] a)) = b ⊗ₜ[K₀] a
        rw [tensorToAffYLinGen_tmul, map_mul]
        have hb : affYToTensorHomGen K₀ L (algebraMap L (affYRing L) b) = b ⊗ₜ[K₀] (1 : affYRing K₀) :=
          (liftAffY L ((1 : L) ⊗ₜ[K₀] uAffY K₀) ((1 : L) ⊗ₜ[K₀] wAffY K₀) _).commutes b
        rw [hb]
        have ha : affYToTensorHomGen K₀ L (affYToAffYBaseGen K₀ L a) = (1 : L) ⊗ₜ[K₀] a := by
          refine Submodule.Quotient.induction_on _ a ?_
          intro p
          change affYToTensorHomGen K₀ L (affYToAffYBaseGen K₀ L (mkAffY K₀ p)) =
            (1 : L) ⊗ₜ[K₀] mkAffY K₀ p
          induction p using MvPolynomial.induction_on with
          | C c =>
            have hc1 : affYToAffYBaseGen K₀ L (mkAffY K₀ (C c)) =
                algebraMap L (affYRing L) (algebraMap K₀ L c) := by
              change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ (C c)) = _
              simp only [Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
            have hc2 : mkAffY K₀ (C c) = algebraMap K₀ (affYRing K₀) c := rfl
            rw [hc1, hc2]
            have hc : affYToTensorHomGen K₀ L (algebraMap L (affYRing L) (algebraMap K₀ L c)) =
                algebraMap K₀ L c ⊗ₜ[K₀] (1 : affYRing K₀) :=
              (liftAffY L ((1 : L) ⊗ₜ[K₀] uAffY K₀) ((1 : L) ⊗ₜ[K₀] wAffY K₀) _).commutes
                (algebraMap K₀ L c)
            rw [hc, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
              TensorProduct.smul_tmul]
          | add p q hp hq =>
            rw [map_add, map_add, map_add, TensorProduct.tmul_add, hp, hq]
          | mul_X p i hp =>
            rw [map_mul, map_mul, map_mul, hp]
            have hxi : affYToTensorHomGen K₀ L (affYToAffYBaseGen K₀ L (mkAffY K₀ (X i))) =
                (1 : L) ⊗ₜ[K₀] mkAffY K₀ (X i) := by
              fin_cases i
              · change affYToTensorHomGen K₀ L (affYToAffYBaseGen K₀ L (uAffY K₀)) = (1 : L) ⊗ₜ[K₀] uAffY K₀
                rw [affYToAffYBaseGen_u]; simp [affYToTensorHomGen]
              · change affYToTensorHomGen K₀ L (affYToAffYBaseGen K₀ L (wAffY K₀)) = (1 : L) ⊗ₜ[K₀] wAffY K₀
                rw [affYToAffYBaseGen_w]; simp [affYToTensorHomGen]
            rw [hxi, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [ha, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      · intro x y hx hy
        change affYToTensorHomGen K₀ L (tensorToAffYHomGen K₀ L (x + y)) = x + y
        rw [map_add, map_add]
        exact congrArg₂ (· + ·) hx hy)

end BaseChangeGen

section BaseChange

variable (L : Type u) [Field L] [Algebra K L]

noncomputable def affZToAffZBase : affZRing K →+* affZRing L := affZToAffZBaseGen K L
@[simp] lemma affZToAffZBase_x : affZToAffZBase L (xAffZ K) = xAffZ L := affZToAffZBaseGen_x K L
@[simp] lemma affZToAffZBase_y : affZToAffZBase L (yAffZ K) = yAffZ L := affZToAffZBaseGen_y K L
noncomputable def affZToTensorHom : affZRing L →+* L ⊗[K] affZRing K := affZToTensorHomGen K L
noncomputable def affZTensorEquiv : L ⊗[K] affZRing K ≃+* affZRing L := affZTensorEquivGen K L
lemma affZToTensorHom_affZToAffZBase (a : affZRing K) :
    affZToTensorHom L (affZToAffZBase L a) = (1 : L) ⊗ₜ[K] a := affZToTensorHomGen_base K L a
noncomputable def affYTensorEquiv : L ⊗[K] affYRing K ≃+* affYRing L := affYTensorEquivGen K L

end BaseChange

section EllipticScheme

open MonoidalCategory

/-- The projective curve `E : y^2 z = x^3 - x z^2` over `K := ULift.{u} ℚ`. -/
noncomputable abbrev E : Scheme.{u} := Proj (curveGrading K)

/-- `Spec (curveGrading K 0) ≅ Spec K`. -/
noncomputable def zeroIso : Spec (.of (curveGrading K 0)) ≅ Spec (.of K) :=
  Scheme.Spec.mapIso (curveGradingZeroEquiv K).toCommRingCatIso.op

/-- The elliptic curve viewed in `Over (Spec K)`. -/
noncomputable def EOver : Over (Spec (.of K)) :=
  Over.mk (Proj.toSpecZero (curveGrading K) ≫ zeroIso.hom)

lemma EOver_hom_eq : EOver.hom = Proj.toSpecZero (curveGrading K) ≫ zeroIso.hom := rfl

instance instSubsingletonSpecK : Subsingleton (Spec (.of K)) := ⟨fun p q =>
  PrimeSpectrum.ext (by
    have hbot : ∀ I : Ideal K, I.IsPrime → I = ⊥ := fun I hI => by
      ext x; simp only [Ideal.mem_bot]
      refine ⟨fun hx => ?_, fun hx => hx ▸ I.zero_mem⟩
      by_contra hne
      exact hI.ne_top (I.eq_top_of_isUnit_mem hx (IsUnit.mk0 x hne))
    rw [hbot p.asIdeal p.isPrime, hbot q.asIdeal q.isPrime])⟩

instance instIsProperEOver : IsProper EOver.hom := by
  haveI : Algebra.FiniteType (curveGrading K 0) (curveRing K) :=
    curveRing_finiteType_over_zero K
  haveI : IsProper (Proj.toSpecZero (curveGrading K)) := inferInstance
  haveI : IsProper zeroIso.hom := inferInstance
  change IsProper (Proj.toSpecZero (curveGrading K) ≫ zeroIso.hom)
  infer_instance

instance instIsSeparatedEOver : IsSeparated EOver.hom := inferInstance
instance instLocallyOfFiniteTypeEOver : LocallyOfFiniteType EOver.hom := by
  haveI : Algebra.FiniteType (curveGrading K 0) (curveRing K) :=
    curveRing_finiteType_over_zero K
  change LocallyOfFiniteType (Proj.toSpecZero (curveGrading K) ≫ zeroIso.hom)
  infer_instance
instance instIsLocallyNoetherianSpecK : IsLocallyNoetherian (Spec (.of K)) := inferInstance
instance instIsLocallyNoetherianE : IsLocallyNoetherian E := by
  haveI : Algebra.FiniteType (curveGrading K 0) (curveRing K) :=
    curveRing_finiteType_over_zero K
  exact LocallyOfFiniteType.isLocallyNoetherian (Proj.toSpecZero (curveGrading K) ≫ zeroIso.hom)

instance instFlatEOver : Flat EOver.hom := inferInstance

lemma irrelevant_le_span_xyz (L : Type u) [Field L] :
    (HomogeneousIdeal.irrelevant (curveGrading L)).toIdeal ≤
      Ideal.span ({xHom L, yHom L, zHom L} : Set (curveRing L)) := by
  classical
  intro a ha
  rw [← DirectSum.sum_support_decompose (curveGrading L) a]
  refine Ideal.sum_mem _ fun n _ => ?_
  by_cases hn : n = 0
  · subst hn
    change (DirectSum.decompose (curveGrading L) a 0).1 ∈ _
    have h0 : (DirectSum.decompose (curveGrading L) a 0).1 = 0 := ha
    rw [h0]; exact Ideal.zero_mem _
  · obtain ⟨p, hp, hpa⟩ := (mem_curveGrading_iff L n _).mp (DirectSum.decompose (curveGrading L) a n).2
    rw [← hpa, p.as_sum, map_sum]
    refine Ideal.sum_mem _ fun m hm => ?_
    have hdeg : m.sum (fun _ e => e) = n := by
      have := hp (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply] using this
    have hsum : m 0 + m 1 + m 2 = n := by
      simp [Finsupp.sum_fintype, Fin.sum_univ_three] at hdeg; exact hdeg
    have hpos : 0 < m 0 ∨ 0 < m 1 ∨ 0 < m 2 := by omega
    have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m p) =
        C (MvPolynomial.coeff m p) * ∏ i : Fin 3, X i ^ m i := by
      simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
    rw [hmon, map_mul, map_prod, Fin.prod_univ_three]
    have hx_mem : xHom L ∈ Ideal.span ({xHom L, yHom L, zHom L} : Set (curveRing L)) :=
      Ideal.subset_span (by simp)
    have hy_mem : yHom L ∈ Ideal.span ({xHom L, yHom L, zHom L} : Set (curveRing L)) :=
      Ideal.subset_span (by simp)
    have hz_mem : zHom L ∈ Ideal.span ({xHom L, yHom L, zHom L} : Set (curveRing L)) :=
      Ideal.subset_span (by simp)
    rcases hpos with h0 | h1 | h2
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h0)
      rw [hk]
      simp only [map_pow, map_mul, pow_succ]
      have hfac : mkCurve L (C (MvPolynomial.coeff m p)) *
          (mkCurve L (X 0) ^ k * mkCurve L (X 0) * mkCurve L (X 1) ^ m 1 *
            mkCurve L (X 2) ^ m 2) =
          (mkCurve L (C (MvPolynomial.coeff m p)) * mkCurve L (X 0) ^ k *
            mkCurve L (X 1) ^ m 1 * mkCurve L (X 2) ^ m 2) * xHom L := by
        dsimp [xHom]; ring
      rw [hfac]
      exact Ideal.mul_mem_left _ _ hx_mem
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h1)
      rw [hk]
      simp only [map_pow, map_mul, pow_succ]
      have hfac : mkCurve L (C (MvPolynomial.coeff m p)) *
          (mkCurve L (X 0) ^ m 0 * (mkCurve L (X 1) ^ k * mkCurve L (X 1)) *
            mkCurve L (X 2) ^ m 2) =
          (mkCurve L (C (MvPolynomial.coeff m p)) * mkCurve L (X 0) ^ m 0 *
            mkCurve L (X 1) ^ k * mkCurve L (X 2) ^ m 2) * yHom L := by
        dsimp [yHom]; ring
      rw [hfac]
      exact Ideal.mul_mem_left _ _ hy_mem
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h2)
      rw [hk]
      simp only [map_pow, map_mul, pow_succ]
      have hfac : mkCurve L (C (MvPolynomial.coeff m p)) *
          (mkCurve L (X 0) ^ m 0 * mkCurve L (X 1) ^ m 1 *
            (mkCurve L (X 2) ^ k * mkCurve L (X 2))) =
          (mkCurve L (C (MvPolynomial.coeff m p)) * mkCurve L (X 0) ^ m 0 *
            mkCurve L (X 1) ^ m 1 * mkCurve L (X 2) ^ k) * zHom L := by
        dsimp [zHom]; ring
      rw [hfac]
      exact Ideal.mul_mem_left _ _ hz_mem

lemma two_chart_sup_eq_top :
    Proj.basicOpen (curveGrading K) (zHom K) ⊔ Proj.basicOpen (curveGrading K) (yHom K) = ⊤ := by
  ext x
  change x ∈ Proj.basicOpen (curveGrading K) (zHom K) ∨
    x ∈ Proj.basicOpen (curveGrading K) (yHom K) ↔ True
  simp only [iff_true]
  by_contra h
  rw [not_or] at h
  rcases h with ⟨hz, hy⟩
  have hzm : zHom K ∈ x.asHomogeneousIdeal.toIdeal := by
    change zHom K ∈ x.asHomogeneousIdeal
    by_contra hnot; exact hz hnot
  have hym : yHom K ∈ x.asHomogeneousIdeal.toIdeal := by
    change yHom K ∈ x.asHomogeneousIdeal
    by_contra hnot; exact hy hnot
  have hx3 : xHom K ^ 3 ∈ x.asHomogeneousIdeal.toIdeal := by
    have heq : xHom K ^ 3 = yHom K ^ 2 * zHom K + xHom K * zHom K ^ 2 := by
      linear_combination -(curveEq_hom K)
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hzm) (Ideal.mul_mem_left _ _ (by
      rw [sq]; exact Ideal.mul_mem_left _ _ hzm))
  have hxm : xHom K ∈ x.asHomogeneousIdeal.toIdeal :=
    x.isPrime.mem_of_pow_mem 3 hx3
  apply x.not_irrelevant_le
  refine (irrelevant_le_span_xyz K).trans ?_
  rw [Ideal.span_le]
  intro t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl
  · exact hxm
  · exact hym
  · exact hzm

/-- Open immersion `Spec (affZRing K) ⟶ E` with image `D₊(z)`. -/
noncomputable def chartZ : Spec (.of (affZRing K)) ⟶ E :=
  Spec.map (affZEquivAwayZ K).symm.toRingEquiv.toCommRingCatIso.hom ≫
    Proj.awayι (curveGrading K) (zHom K) (zHom_mem K) Nat.one_pos

/-- Open immersion `Spec (affYRing K) ⟶ E` with image `D₊(y)`. -/
noncomputable def chartY : Spec (.of (affYRing K)) ⟶ E :=
  Spec.map (affYEquivAwayY K).symm.toRingEquiv.toCommRingCatIso.hom ≫
    Proj.awayι (curveGrading K) (yHom K) (yHom_mem K) Nat.one_pos

instance : IsOpenImmersion chartZ := IsOpenImmersion.comp _ _
instance : IsOpenImmersion chartY := IsOpenImmersion.comp _ _

lemma opensRange_chartZ : chartZ.opensRange = Proj.basicOpen (curveGrading K) (zHom K) := by
  dsimp [chartZ]
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

lemma opensRange_chartY : chartY.opensRange = Proj.basicOpen (curveGrading K) (yHom K) := by
  dsimp [chartY]
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

lemma chartZ_comp_hom :
    chartZ ≫ EOver.hom = Spec.map (CommRingCat.ofHom (algebraMap K (affZRing K))) := by
  dsimp [chartZ, EOver, zeroIso]
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext c
  exact ((affZEquivAwayZ K).symm.commutes c)

lemma chartY_comp_hom :
    chartY ≫ EOver.hom = Spec.map (CommRingCat.ofHom (algebraMap K (affYRing K))) := by
  dsimp [chartY, EOver, zeroIso]
  rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext c
  exact ((affYEquivAwayY K).symm.commutes c)

lemma chartZ_preimage_basicOpen_y :
    chartZ ⁻¹ᵁ Proj.basicOpen (curveGrading K) (yHom K) =
      (PrimeSpectrum.basicOpen (yAffZ K) : TopologicalSpace.Opens (Spec (.of (affZRing K)))) := by
  have hpre : chartZ ⁻¹ᵁ Proj.basicOpen (curveGrading K) (yHom K) =
      Spec.map (affZEquivAwayZ K).symm.toRingEquiv.toCommRingCatIso.hom ⁻¹ᵁ
        (Proj.awayι (curveGrading K) (zHom K) (zHom_mem K) Nat.one_pos ⁻¹ᵁ
          Proj.basicOpen (curveGrading K) (yHom K)) := rfl
  rw [hpre, Proj.awayι_preimage_basicOpen _ (zHom_mem K) Nat.one_pos
    (yHom_mem K) Nat.one_pos]
  ext p
  simp only [TopologicalSpace.Opens.mem_map, PrimeSpectrum.mem_basicOpen]
  change HomogeneousLocalization.Away.isLocalizationElem (zHom_mem K) (yHom_mem K) ∉
      p.asIdeal.comap (affZEquivAwayZ K).symm.toRingHom ↔ yAffZ K ∉ p.asIdeal
  simp only [Ideal.mem_comap]
  have heq : (affZEquivAwayZ K).symm (HomogeneousLocalization.Away.isLocalizationElem
      (zHom_mem K) (yHom_mem K)) = yAffZ K := by
    apply (affZEquivAwayZ K).injective
    rw [AlgEquiv.apply_symm_apply]
    apply HomogeneousLocalization.val_injective (Submonoid.powers (zHom K))
    rw [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.mk,
      HomogeneousLocalization.val_mk (𝒜 := curveGrading K),
      show (affZEquivAwayZ K) (yAffZ K) = mkAway K (zHom K) (zHom_mem K) 1 (yHom K) (yHom_mem K)
        from by change affZToAwayZ K (yAffZ K) = _; rw [affZToAwayZ, liftAffZ_y],
      mkAway_val]
    congr 1 <;> simp [pow_one]
  exact not_congr (by rw [show (affZEquivAwayZ K).symm.toRingEquiv.toRingHom _ =
    (affZEquivAwayZ K).symm _ from rfl, heq])

lemma chartY_preimage_basicOpen_z :
    chartY ⁻¹ᵁ Proj.basicOpen (curveGrading K) (zHom K) =
      (PrimeSpectrum.basicOpen (wAffY K) : TopologicalSpace.Opens (Spec (.of (affYRing K)))) := by
  have hpre : chartY ⁻¹ᵁ Proj.basicOpen (curveGrading K) (zHom K) =
      Spec.map (affYEquivAwayY K).symm.toRingEquiv.toCommRingCatIso.hom ⁻¹ᵁ
        (Proj.awayι (curveGrading K) (yHom K) (yHom_mem K) Nat.one_pos ⁻¹ᵁ
          Proj.basicOpen (curveGrading K) (zHom K)) := rfl
  rw [hpre, Proj.awayι_preimage_basicOpen _ (yHom_mem K) Nat.one_pos
    (zHom_mem K) Nat.one_pos]
  ext p
  simp only [TopologicalSpace.Opens.mem_map, PrimeSpectrum.mem_basicOpen]
  change HomogeneousLocalization.Away.isLocalizationElem (yHom_mem K) (zHom_mem K) ∉
      p.asIdeal.comap (affYEquivAwayY K).symm.toRingHom ↔ wAffY K ∉ p.asIdeal
  simp only [Ideal.mem_comap]
  have heq : (affYEquivAwayY K).symm (HomogeneousLocalization.Away.isLocalizationElem
      (yHom_mem K) (zHom_mem K)) = wAffY K := by
    apply (affYEquivAwayY K).injective
    rw [AlgEquiv.apply_symm_apply]
    apply HomogeneousLocalization.val_injective (Submonoid.powers (yHom K))
    rw [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.mk,
      HomogeneousLocalization.val_mk (𝒜 := curveGrading K),
      show (affYEquivAwayY K) (wAffY K) = mkAway K (yHom K) (yHom_mem K) 1 (zHom K) (zHom_mem K)
        from by change affYToAwayY K (wAffY K) = _; rw [affYToAwayY, liftAffY_w],
      mkAway_val]
    congr 1 <;> simp [pow_one]
  exact not_congr (by rw [show (affYEquivAwayY K).symm.toRingEquiv.toRingHom _ =
    (affYEquivAwayY K).symm _ from rfl, heq])

lemma isIntegral_of_two_open_cover {X : Scheme.{u}} (U V : X.Opens)
    (hcov : U ⊔ V = ⊤) (hU : IsIntegral U.toScheme) (hV : IsIntegral V.toScheme)
    (hUV : ((U ⊓ V : X.Opens) : Set X).Nonempty) : IsIntegral X := by
  haveI := hU
  haveI := hV
  have hU_irred : IsIrreducible (U : Set X) := by
    have h : IsIrreducible ((Subtype.val : U → X) '' Set.univ) :=
      (IrreducibleSpace.isIrreducible_univ (X := U.toScheme)).image
        Subtype.val continuous_subtype_val.continuousOn
    simpa using h
  have hV_irred : IsIrreducible (V : Set X) := by
    have h : IsIrreducible ((Subtype.val : V → X) '' Set.univ) :=
      (IrreducibleSpace.isIrreducible_univ (X := V.toScheme)).image
        Subtype.val continuous_subtype_val.continuousOn
    simpa using h
  have hU_dense : Dense (U : Set X) := by
    intro x
    rw [mem_closure_iff]
    intro O hO hxO
    have hx : x ∈ U ⊔ V := hcov.symm ▸ TopologicalSpace.Opens.mem_top x
    rcases hx with hxU | hxV
    · exact ⟨x, hxO, hxU⟩
    · have h1 : ((V : Set X) ∩ O).Nonempty := ⟨x, hxV, hxO⟩
      have h2 : ((V : Set X) ∩ (U : Set X)).Nonempty := by
        obtain ⟨y, hyU, hyV⟩ := hUV; exact ⟨y, hyV, hyU⟩
      obtain ⟨z, _, hzO, hzU⟩ := hV_irred.isPreirreducible O (U : Set X) hO U.2 h1 h2
      exact ⟨z, hzO, hzU⟩
  have huniv : IsIrreducible (Set.univ : Set X) := by
    rw [← hU_dense.closure_eq]
    exact hU_irred.closure
  haveI : IrreducibleSpace X :=
    { isPreirreducible_univ := huniv.isPreirreducible
      toNonempty := Nonempty.intro hUV.choose }
  haveI : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    have hx : x ∈ U ⊔ V := hcov.symm ▸ TopologicalSpace.Opens.mem_top x
    rcases hx with hxU | hxV
    · haveI : _root_.IsReduced (U.toScheme.presheaf.stalk ⟨x, hxU⟩) :=
        isReduced_stalk_of_isReduced (X := U.toScheme) ⟨x, hxU⟩
      haveI : IsIso (U.ι.stalkMap ⟨x, hxU⟩) :=
        ((IsOpenImmersion.iff_isIso_stalkMap (f := U.ι)).mp inferInstance).2 ⟨x, hxU⟩
      exact isReduced_of_injective (U.ι.stalkMap ⟨x, hxU⟩).hom
        (asIso (U.ι.stalkMap ⟨x, hxU⟩)).commRingCatIsoToRingEquiv.injective
    · haveI : _root_.IsReduced (V.toScheme.presheaf.stalk ⟨x, hxV⟩) :=
        isReduced_stalk_of_isReduced (X := V.toScheme) ⟨x, hxV⟩
      haveI : IsIso (V.ι.stalkMap ⟨x, hxV⟩) :=
        ((IsOpenImmersion.iff_isIso_stalkMap (f := V.ι)).mp inferInstance).2 ⟨x, hxV⟩
      exact isReduced_of_injective (V.ι.stalkMap ⟨x, hxV⟩).hom
        (asIso (V.ι.stalkMap ⟨x, hxV⟩)).commRingCatIsoToRingEquiv.injective
  haveI : IsReduced X := isReduced_of_isReduced_stalk X
  exact isIntegral_of_irreducibleSpace_of_isReduced X

private lemma spec_map_symm_op_inv {A B : CommRingCat.{u}} (e : A ≅ B) :
    (Scheme.Spec.mapIso e.symm.op).inv = Spec.map e.hom := rfl

private lemma affZTensorEquiv_tmul_one {L : Type u} [Field L] [Algebra K L] (a : affZRing K) :
    affZTensorEquiv L ((1 : L) ⊗ₜ[K] a) = affZToAffZBase L a := by
  change tensorToAffZLinGen K L ((1 : L) ⊗ₜ[K] a) = affZToAffZBaseGen K L a
  rw [tensorToAffZLinGen_tmul, map_one, one_mul]

/-- Pullback of an open immersion `chart : Spec R ⟶ EOver.left` along `Spec L ⟶ Spec K` is `Spec (L ⊗[K] R)`. -/
noncomputable def pullbackChartIso (R : Type u) [CommRing R] [Algebra K R]
    (chart : Spec (.of R) ⟶ EOver.left) [himm : IsOpenImmersion chart]
    (hchart : chart ≫ EOver.hom = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (L : Type u) [Field L] [Algebra K L] :
    (Limits.pullback.fst EOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⁻¹ᵁ
      chart.opensRange).toScheme ≅ Spec (.of (L ⊗[K] R)) := by
  let g : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let hpb_left : IsPullback
      (Limits.pullback.fst (Limits.pullback.fst EOver.hom g) chart)
      (Limits.pullback.snd (Limits.pullback.fst EOver.hom g) chart)
      (Limits.pullback.fst EOver.hom g) chart :=
    IsPullback.of_hasPullback _ _
  let e_paste : Limits.pullback (Limits.pullback.fst EOver.hom g) chart ≅
      Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap K R))) g :=
    (hpb_left.flip.paste_vert (IsPullback.of_hasPullback EOver.hom g)).isoPullback.trans
      (Limits.pullback.congrHom hchart rfl)
  let i : Limits.pullback (Limits.pullback.fst EOver.hom g) chart ⟶
      Limits.pullback EOver.hom g :=
    Limits.pullback.fst (Limits.pullback.fst EOver.hom g) chart
  haveI : IsOpenImmersion i := MorphismProperty.pullback_fst _ _ himm
  have hrange : Set.range (Limits.pullback.fst EOver.hom g ⁻¹ᵁ chart.opensRange).ι =
      Set.range i := by
    rw [Scheme.Opens.range_ι]
    have h := IsOpenImmersion.range_pullbackSnd chart (Limits.pullback.fst EOver.hom g)
    have hsym : Set.range i = Set.range (Limits.pullback.snd chart (Limits.pullback.fst EOver.hom g)) := by
      have hfac : (Limits.pullbackSymmetry (Limits.pullback.fst EOver.hom g) chart).hom ≫
          Limits.pullback.snd chart (Limits.pullback.fst EOver.hom g) = i :=
        Limits.pullbackSymmetry_hom_comp_snd _ _
      rw [← hfac]
      change Set.range ((Limits.pullback.snd chart (Limits.pullback.fst EOver.hom g)) ∘
        (Limits.pullbackSymmetry (Limits.pullback.fst EOver.hom g) chart).hom) = _
      have hsurj : Function.Surjective
          (Limits.pullbackSymmetry (Limits.pullback.fst EOver.hom g) chart).hom :=
        (Limits.pullbackSymmetry (Limits.pullback.fst EOver.hom g) chart).hom.homeomorph.surjective
      ext y
      simp only [Set.mem_range, Function.comp_apply]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨x, rfl⟩; obtain ⟨z, rfl⟩ := hsurj x; exact ⟨z, rfl⟩
    rw [hsym]
    exact h.symm
  refine (IsOpenImmersion.isoOfRangeEq
    (Limits.pullback.fst EOver.hom g ⁻¹ᵁ chart.opensRange).ι i hrange).trans ?_
  refine e_paste.trans ?_
  refine (Limits.pullbackSymmetry (Spec.map (CommRingCat.ofHom (algebraMap K R))) g).trans ?_
  exact pullbackSpecIso K L R

lemma pullbackChartIso_inv_ι_fst (R : Type u) [CommRing R] [Algebra K R]
    (chart : Spec (.of R) ⟶ EOver.left) [himm : IsOpenImmersion chart]
    (hchart : chart ≫ EOver.hom = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (L : Type u) [Field L] [Algebra K L] :
    (pullbackChartIso R chart hchart L).inv ≫
      (Limits.pullback.fst EOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⁻¹ᵁ
        chart.opensRange).ι ≫
      Limits.pullback.fst EOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)).toRingHom) ≫
        chart := by
  let g : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  haveI : IsOpenImmersion (Limits.pullback.fst (Limits.pullback.fst EOver.hom g) chart) :=
    MorphismProperty.pullback_fst _ _ himm
  dsimp only [pullbackChartIso, Iso.trans_inv]
  simp only [Category.assoc]
  rw [IsOpenImmersion.isoOfRangeEq_inv_fac_assoc]
  rw [Limits.pullback.condition (f := Limits.pullback.fst EOver.hom g) (g := chart)]
  rw [IsPullback.isoPullback_inv_fst_assoc]
  have hcongr_fst :
      (Limits.pullback.congrHom (f₁ := chart ≫ EOver.hom) (g₁ := g)
        (f₂ := Spec.map (CommRingCat.ofHom (algebraMap K R))) (g₂ := g)
        hchart rfl).inv ≫
      Limits.pullback.fst (chart ≫ EOver.hom) g =
      Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K R))) g := by
    rw [Iso.inv_comp_eq]
    simp only [Limits.pullback.congrHom, Limits.pullback.map, asIso_hom, Limits.pullback.lift_fst,
      Category.comp_id]
  rw [reassoc_of% hcongr_fst]
  rw [Limits.pullbackSymmetry_inv_comp_fst_assoc, pullbackSpecIso_inv_snd_assoc]
  rfl

private lemma pullbackChartIso_comp_ringEquiv_fst (R R' : Type u)
    [CommRing R] [CommRing R'] [Algebra K R]
    (chart : Spec (.of R) ⟶ EOver.left) [himm : IsOpenImmersion chart]
    (hchart : chart ≫ EOver.hom = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (L : Type u) [Field L] [Algebra K L]
    (e : L ⊗[K] R ≃+* R') (φ : R →+* R')
    (hφ : ∀ a : R, e ((1 : L) ⊗ₜ[K] a) = φ a) :
    ((pullbackChartIso R chart (himm := himm) hchart L).trans
        (Scheme.Spec.mapIso e.toCommRingCatIso.symm.op)).inv ≫
      (Limits.pullback.fst EOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⁻¹ᵁ
        chart.opensRange).ι ≫
      Limits.pullback.fst EOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      Spec.map (CommRingCat.ofHom φ) ≫ chart := by
  have hsub := pullbackChartIso_inv_ι_fst R chart (himm := himm) hchart L
  rw [Iso.trans_inv, spec_map_symm_op_inv, Category.assoc, hsub, ← Spec.map_comp_assoc]
  have hring : CommRingCat.ofHom (Algebra.TensorProduct.includeRight
        (R := K) (A := L) (B := R)).toRingHom ≫ e.toCommRingCatIso.hom =
      CommRingCat.ofHom φ := by
    apply CommRingCat.hom_ext
    ext a
    exact hφ a
  exact congrArg (fun ψ => Spec.map ψ ≫ chart) hring

instance instGeometricallyIntegralEOver : GeometricallyIntegral EOver.hom := by
  rw [GeometricallyIntegral.eq_geometrically, geometrically_iff_of_commRing]
  intro L _ _ P fst snd hpb
  set g : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let eP : P ≅ Limits.pullback EOver.hom g := hpb.isoPullback
  set UZ : (Limits.pullback EOver.hom g).Opens :=
    Limits.pullback.fst EOver.hom g ⁻¹ᵁ chartZ.opensRange
  set UY : (Limits.pullback EOver.hom g).Opens :=
    Limits.pullback.fst EOver.hom g ⁻¹ᵁ chartY.opensRange
  have hcov : UZ ⊔ UY = ⊤ := by
    ext x
    change Limits.pullback.fst EOver.hom g x ∈ chartZ.opensRange ∨
      Limits.pullback.fst EOver.hom g x ∈ chartY.opensRange ↔ True
    simp only [iff_true]
    rw [opensRange_chartZ, opensRange_chartY]
    have ht : Limits.pullback.fst EOver.hom g x ∈
        Proj.basicOpen (curveGrading K) (zHom K) ⊔ Proj.basicOpen (curveGrading K) (yHom K) := by
      rw [two_chart_sup_eq_top]; trivial
    exact ht
  haveI himmZ : IsOpenImmersion (chartZ : Spec (.of (affZRing K)) ⟶ EOver.left) :=
    IsOpenImmersion.comp (Spec.map (affZEquivAwayZ K).symm.toRingEquiv.toCommRingCatIso.hom)
      (Proj.awayι (curveGrading K) (zHom K) (zHom_mem K) Nat.one_pos)
  haveI himmY : IsOpenImmersion (chartY : Spec (.of (affYRing K)) ⟶ EOver.left) :=
    IsOpenImmersion.comp (Spec.map (affYEquivAwayY K).symm.toRingEquiv.toCommRingCatIso.hom)
      (Proj.awayι (curveGrading K) (yHom K) (yHom_mem K) Nat.one_pos)
  let hIsoZ : UZ.toScheme ≅ Spec (.of (affZRing L)) :=
    (pullbackChartIso (affZRing K) chartZ (himm := himmZ) chartZ_comp_hom L).trans
      (Scheme.Spec.mapIso (affZTensorEquiv L).toCommRingCatIso.symm.op)
  let hIsoY : UY.toScheme ≅ Spec (.of (affYRing L)) :=
    (pullbackChartIso (affYRing K) chartY (himm := himmY) chartY_comp_hom L).trans
      (Scheme.Spec.mapIso (affYTensorEquiv L).toCommRingCatIso.symm.op)
  have hIntZ : IsIntegral UZ.toScheme := by
    haveI : IsIntegral (Spec (.of (affZRing L))) := inferInstance
    haveI : Nonempty UZ.toScheme := Nonempty.intro (hIsoZ.inv ⟨⊥, Ideal.isPrime_bot⟩)
    exact isIntegral_of_isOpenImmersion hIsoZ.hom
  have hIntY : IsIntegral UY.toScheme := by
    haveI : IsIntegral (Spec (.of (affYRing L))) := inferInstance
    haveI : Nonempty UY.toScheme := Nonempty.intro (hIsoY.inv ⟨⊥, Ideal.isPrime_bot⟩)
    exact isIntegral_of_isOpenImmersion hIsoY.hom
  have hUV : (UZ ⊓ UY).1.Nonempty := by
    let q0 : Spec (.of (affZRing L)) := ⟨⊥, Ideal.isPrime_bot⟩
    let q : UZ.toScheme := hIsoZ.inv q0
    refine ⟨q.1, q.2, ?_⟩
    show Limits.pullback.fst EOver.hom g q.1 ∈ chartY.opensRange
    rw [opensRange_chartY]
    have hcomp : hIsoZ.inv ≫ UZ.ι ≫ Limits.pullback.fst EOver.hom g =
        Spec.map (CommRingCat.ofHom (affZToAffZBase L)) ≫ chartZ :=
      pullbackChartIso_comp_ringEquiv_fst (affZRing K) (affZRing L) chartZ (himm := himmZ)
        chartZ_comp_hom L (affZTensorEquiv L) (affZToAffZBase L) (affZTensorEquiv_tmul_one)
    have hpt : Limits.pullback.fst EOver.hom g q.1 =
        chartZ (Spec.map (CommRingCat.ofHom (affZToAffZBase L)) q0) :=
      congrArg (fun φ : Spec (.of (affZRing L)) ⟶ EOver.left => φ q0) hcomp
    rw [hpt]
    change Spec.map (CommRingCat.ofHom (affZToAffZBase L)) q0 ∈
      chartZ ⁻¹ᵁ Proj.basicOpen (curveGrading K) (yHom K)
    rw [chartZ_preimage_basicOpen_y]
    change yAffZ K ∉ (Spec.map (CommRingCat.ofHom (affZToAffZBase L)) q0).asIdeal
    change affZToAffZBase L (yAffZ K) ∉ (⊥ : Ideal (affZRing L))
    rw [affZToAffZBase_y, Ideal.mem_bot]
    exact yAffZ_ne_zero L
  haveI : IsIntegral (Limits.pullback EOver.hom g) :=
    isIntegral_of_two_open_cover UZ UY hcov hIntZ hIntY hUV
  haveI : Nonempty P := Nonempty.intro (eP.inv hUV.choose)
  exact isIntegral_of_isOpenImmersion eP.hom

instance instIsIntegralEOver : IsIntegral EOver.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton EOver.hom

lemma topologicalKrullDim_spec_K : topologicalKrullDim (Spec (.of K)) ≤ 0 := by
  haveI : DiscreteTopology (PrimeSpectrum K) :=
    @Subsingleton.discreteTopology _ _ instSubsingletonSpecK
  exact topologicalKrullDim_zero_of_discreteTopology (PrimeSpectrum K)

/-- Point `O = [0 : 1 : 0]` on the `D₊(y)` chart. -/
noncomputable def evalO : affYRing K →ₐ[K] K :=
  liftAffY K 0 0 (by ring)

noncomputable def one : 𝟙_ (Over (Spec (.of K))) ⟶ EOver :=
  Over.homMk (Spec.map (CommRingCat.ofHom evalO.toRingHom) ≫ chartY) (by
    calc (Spec.map (CommRingCat.ofHom evalO.toRingHom) ≫ chartY) ≫ EOver.hom
        = Spec.map (CommRingCat.ofHom evalO.toRingHom) ≫ (chartY ≫ EOver.hom) :=
          Category.assoc _ _ _
      _ = Spec.map (CommRingCat.ofHom evalO.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap K (affYRing K))) := by rw [chartY_comp_hom]
      _ = Spec.map (CommRingCat.ofHom (algebraMap K (affYRing K)) ≫
            CommRingCat.ofHom evalO.toRingHom) := (Spec.map_comp _ _).symm
      _ = Spec.map (𝟙 (CommRingCat.of K)) := by
          congr 1; apply CommRingCat.hom_ext; ext c
          exact congrArg ULift.down (evalO.commutes c)
      _ = 𝟙 (Spec (.of K)) := Spec.map_id _)

lemma topologicalKrullDim_lt :
    topologicalKrullDim (Spec (.of K)) < topologicalKrullDim EOver.left := by
  haveI : IrreducibleSpace E := inferInstanceAs (IrreducibleSpace EOver.left)
  have hpos : (1 : WithBot ℕ∞) ≤ topologicalKrullDim EOver.left := by
    let ptO : E := one.left (IsLocalRing.closedPoint K)
    have hptO_not_Z : ptO ∉ Proj.basicOpen (curveGrading K) (zHom K) := by
      change Spec.map (CommRingCat.ofHom evalO.toRingHom) (IsLocalRing.closedPoint K) ∉
        chartY ⁻¹ᵁ Proj.basicOpen (curveGrading K) (zHom K)
      rw [chartY_preimage_basicOpen_z]
      change ¬ (wAffY K ∉ ((Spec.map (CommRingCat.ofHom evalO.toRingHom))
        (IsLocalRing.closedPoint K)).asIdeal)
      push_neg
      change evalO (wAffY K) ∈ (IsLocalRing.closedPoint K).asIdeal
      simp [evalO]
    let c0 : TopologicalSpace.IrreducibleCloseds E :=
      ⟨closure {ptO}, isIrreducible_singleton.closure, isClosed_closure⟩
    let c1 : TopologicalSpace.IrreducibleCloseds E :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ E, isClosed_univ⟩
    have hlt : c0 < c1 := by
      refine lt_of_le_of_ne (Set.subset_univ _) ?_
      intro heq
      have hsub : closure {ptO} ⊆ (Proj.basicOpen (curveGrading K) (zHom K) : Set E)ᶜ :=
        closure_minimal (Set.singleton_subset_iff.mpr hptO_not_Z)
          (Proj.basicOpen (curveGrading K) (zHom K)).2.isClosed_compl
      have hne_Z : (Proj.basicOpen (curveGrading K) (zHom K) : Set E).Nonempty := by
        rw [← opensRange_chartZ]
        exact ⟨chartZ (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (affZRing K)), ⟨_, rfl⟩⟩
      obtain ⟨q, hq⟩ := hne_Z
      have : q ∈ closure {ptO} := by
        change q ∈ c0.carrier
        rw [heq]; trivial
      exact hsub this hq
    exact le_iSup_of_le (⟨1, ![c0, c1], by intro i; fin_cases i; exact hlt⟩ : LTSeries _) le_rfl
  exact lt_of_le_of_lt topologicalKrullDim_spec_K
    (lt_of_lt_of_le (by decide : (0 : WithBot ℕ∞) < 1) hpos)

/-! ### Inversion `(x : y : z) ↦ (x : -y : z)` -/

noncomputable def invAlgHom : curveRing K →ₐ[K] curveRing K :=
  liftCurve K (xHom K) (-yHom K) (zHom K) (by
    linear_combination curveEq_hom K)

lemma invAlgHom_mem (n : ℕ) (a : curveRing K) (ha : a ∈ curveGrading K n) :
    invAlgHom a ∈ curveGrading K n := by
  obtain ⟨p, hp, rfl⟩ := (mem_curveGrading_iff K n a).mp ha
  refine ⟨MvPolynomial.aeval ![X 0, -(X 1 : MvPolynomial (Fin 3) K), X 2] p, ?_, ?_⟩
  · rw [p.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
    have hdeg : m.sum (fun _ e => e) = n := by
      have := hp (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply] using this
    have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m p) =
        C (MvPolynomial.coeff m p) * ∏ i : Fin 3, X i ^ m i := by
      simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
    rw [hmon, map_mul, map_prod, Fin.prod_univ_three]
    have hx : (X (0 : Fin 3) : MvPolynomial (Fin 3) K).IsHomogeneous 1 := isHomogeneous_X K 0
    have hy : (-(X (1 : Fin 3)) : MvPolynomial (Fin 3) K).IsHomogeneous 1 :=
      (isHomogeneous_X K 1).neg
    have hz : (X (2 : Fin 3) : MvPolynomial (Fin 3) K).IsHomogeneous 1 := isHomogeneous_X K 2
    have hsum : m 0 + m 1 + m 2 = n := by
      simp [Finsupp.sum_fintype, Fin.sum_univ_three] at hdeg; exact hdeg
    have h1 := ((isHomogeneous_C (Fin 3) (MvPolynomial.coeff m p)).mul
      ((hx.pow (m 0)).mul (hy.pow (m 1)))).mul (hz.pow (m 2))
    have hdeg1 : 0 + (1 * m 0 + 1 * m 1) + 1 * m 2 = n := by omega
    rw [hdeg1] at h1
    have heq : MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 3) K), -(X 1), X 2] (C (MvPolynomial.coeff m p)) *
        (MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 3) K), -(X 1), X 2] ((X 0 : MvPolynomial (Fin 3) K) ^ m 0) *
          MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 3) K), -(X 1), X 2] ((X 1 : MvPolynomial (Fin 3) K) ^ m 1) *
          MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 3) K), -(X 1), X 2] ((X 2 : MvPolynomial (Fin 3) K) ^ m 2)) =
        C (MvPolynomial.coeff m p) * ((X 0 ^ m 0 * (-X 1) ^ m 1) * X 2 ^ m 2) := by
      simp only [map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq]
      rw [show ![(X 0 : MvPolynomial (Fin 3) K), -(X 1), X 2] (0 : Fin 3) = X 0 from rfl,
        show ![(X 0 : MvPolynomial (Fin 3) K), -(X 1), X 2] (1 : Fin 3) = -(X 1) from rfl,
        show ![(X 0 : MvPolynomial (Fin 3) K), -(X 1), X 2] (2 : Fin 3) = X 2 from rfl]
    rw [show MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 3) K), -(X 1), X 2] (C (MvPolynomial.coeff m p)) *
        (MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 3) K), -(X 1), X 2] ((X 0 : MvPolynomial (Fin 3) K) ^ m 0) *
          MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 3) K), -(X 1), X 2] ((X 1 : MvPolynomial (Fin 3) K) ^ m 1) *
          MvPolynomial.aeval ![(X 0 : MvPolynomial (Fin 3) K), -(X 1), X 2] ((X 2 : MvPolynomial (Fin 3) K) ^ m 2)) = _ from heq]
    rw [← mul_assoc]
    exact h1
  · conv_lhs => rw [p.as_sum]
    conv_rhs => rw [p.as_sum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m p) =
        C (MvPolynomial.coeff m p) * ∏ i : Fin 3, X i ^ m i := by
      simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
    rw [hmon]
    simp only [map_mul, Fin.prod_univ_three, map_pow,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
    rw [show ![(X 0 : MvPolynomial (Fin 3) K), -(X 1), X 2] (0 : Fin 3) = X 0 from rfl,
      show ![(X 0 : MvPolynomial (Fin 3) K), -(X 1), X 2] (1 : Fin 3) = -(X 1) from rfl,
      show ![(X 0 : MvPolynomial (Fin 3) K), -(X 1), X 2] (2 : Fin 3) = X 2 from rfl]
    change mkCurve K (C (MvPolynomial.coeff m p) *
        (X 0 ^ m 0 * (-(X 1)) ^ m 1 * X 2 ^ m 2)) = _
    simp only [map_mul, map_pow, map_neg]
    have hc : invAlgHom (mkCurve K (C (MvPolynomial.coeff m p))) =
        mkCurve K (C (MvPolynomial.coeff m p)) :=
      invAlgHom.commutes (MvPolynomial.coeff m p)
    rw [hc, show mkCurve K (X 0) = xHom K from rfl, show mkCurve K (X 1) = yHom K from rfl,
      show mkCurve K (X 2) = zHom K from rfl, invAlgHom, liftCurve_x, liftCurve_y, liftCurve_z]

noncomputable def invGradedHom : curveGrading K →+*ᵍ curveGrading K where
  toRingHom := invAlgHom.toRingHom
  map_mem := fun {n} {a} ha => invAlgHom_mem n a ha

lemma invAlgHom_invAlgHom (a : curveRing K) : invAlgHom (invAlgHom a) = a := by
  refine Submodule.Quotient.induction_on _ a ?_
  intro p
  change invAlgHom (invAlgHom (mkCurve K p)) = mkCurve K p
  induction p using MvPolynomial.induction_on with
  | C c =>
    change invAlgHom (invAlgHom (algebraMap K (curveRing K) c)) = algebraMap K (curveRing K) c
    simp [invAlgHom.commutes]
  | add p q hp hq =>
    change invAlgHom (invAlgHom (mkCurve K p + mkCurve K q)) = mkCurve K p + mkCurve K q
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    change invAlgHom (invAlgHom (mkCurve K p * mkCurve K (X i))) = mkCurve K p * mkCurve K (X i)
    simp only [map_mul, hp]
    fin_cases i
    · change mkCurve K p * invAlgHom (invAlgHom (xHom K)) = mkCurve K p * xHom K
      rw [invAlgHom, liftCurve_x, liftCurve_x]
    · change mkCurve K p * invAlgHom (invAlgHom (yHom K)) = mkCurve K p * yHom K
      rw [invAlgHom, liftCurve_y, map_neg, liftCurve_y, neg_neg]
    · change mkCurve K p * invAlgHom (invAlgHom (zHom K)) = mkCurve K p * zHom K
      rw [invAlgHom, liftCurve_z, liftCurve_z]

lemma invAlgHom_irrelevant_mem {a : curveRing K}
    (ha : a ∈ HomogeneousIdeal.irrelevant (curveGrading K)) :
    invAlgHom a ∈ HomogeneousIdeal.irrelevant (curveGrading K) := by
  let φ : DirectSum ℕ (fun n => curveGrading K n) →+
      DirectSum ℕ (fun n => curveGrading K n) :=
    (DirectSum.lmap (R := K) (fun n => ({
      toFun := fun x : curveGrading K n => (⟨invAlgHom x.1, invAlgHom_mem n x.1 x.2⟩ : curveGrading K n)
      map_add' := fun x y => Subtype.ext (map_add invAlgHom x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul invAlgHom r x.1) } :
        curveGrading K n →ₗ[K] curveGrading K n))).toAddMonoidHom
  have hcoe : ∀ x : DirectSum ℕ (fun n => curveGrading K n),
      invAlgHom (DirectSum.coeAddMonoidHom (curveGrading K) x) =
        DirectSum.coeAddMonoidHom (curveGrading K) (φ x) := by
    intro x
    refine DirectSum.induction_on x ?_ ?_ ?_
    · exact map_zero invAlgHom
    · intro n ⟨y, hy⟩
      simp [φ, DirectSum.lmap_of, DirectSum.coeAddMonoidHom_of]
    · intro x y hx hy
      rw [map_add (DirectSum.coeAddMonoidHom (curveGrading K)) x y, map_add invAlgHom,
        φ.map_add x y, map_add (DirectSum.coeAddMonoidHom (curveGrading K)) (φ x) (φ y),
        hx, hy]
  have hdec : DirectSum.decompose (curveGrading K) (invAlgHom a) =
      φ (DirectSum.decompose (curveGrading K) a) := by
    apply (DirectSum.decomposeAddEquiv (curveGrading K)).symm.injective
    have h1 := (DirectSum.decomposeAddEquiv (curveGrading K)).symm_apply_apply (invAlgHom a)
    change (DirectSum.decomposeAddEquiv (curveGrading K)).symm
      ((DirectSum.decomposeAddEquiv (curveGrading K)) (invAlgHom a)) = _
    rw [h1, show (DirectSum.decomposeAddEquiv (curveGrading K)).symm
      (φ (DirectSum.decompose (curveGrading K) a)) =
      DirectSum.coeAddMonoidHom (curveGrading K) (φ (DirectSum.decompose (curveGrading K) a))
      from rfl, ← hcoe (DirectSum.decompose (curveGrading K) a)]
    congr 1
    exact ((DirectSum.decomposeAddEquiv (curveGrading K)).symm_apply_apply a).symm
  change (DirectSum.decompose (curveGrading K) (invAlgHom a) 0).1 = 0
  rw [hdec]
  have ha0 : (DirectSum.decompose (curveGrading K) a 0).1 = 0 := ha
  change invAlgHom (DirectSum.decompose (curveGrading K) a 0).1 = 0
  rw [ha0, map_zero]

lemma invGradedHom_irrelevant :
    HomogeneousIdeal.irrelevant (curveGrading K) ≤
      (HomogeneousIdeal.irrelevant (curveGrading K)).map invGradedHom := by
  intro a ha
  rw [← invAlgHom_invAlgHom a]
  exact Ideal.mem_map_of_mem invGradedHom.toRingHom (invAlgHom_irrelevant_mem ha)

private lemma awayι_congr_comp {Y : Scheme.{u}} {f g : E ⟶ Y} {a b : curveRing K}
    (h : a = b) (ha : a ∈ curveGrading K 1) (hb : b ∈ curveGrading K 1)
    (heq : Proj.awayι (curveGrading K) a ha Nat.one_pos ≫ f =
      Proj.awayι (curveGrading K) a ha Nat.one_pos ≫ g) :
    Proj.awayι (curveGrading K) b hb Nat.one_pos ≫ f =
      Proj.awayι (curveGrading K) b hb Nat.one_pos ≫ g := by
  subst h; exact heq

lemma inv_toSpecZero :
    Proj.map invGradedHom invGradedHom_irrelevant ≫ Proj.toSpecZero (curveGrading K) =
      Proj.toSpecZero (curveGrading K) := by
  have hcoord : ∀ (s : curveRing K) (hs : s ∈ curveGrading K 1),
      Proj.awayι (curveGrading K) (invGradedHom s) (invGradedHom.map_mem hs) Nat.one_pos ≫
        Proj.map invGradedHom invGradedHom_irrelevant ≫ Proj.toSpecZero (curveGrading K) =
      Proj.awayι (curveGrading K) (invGradedHom s) (invGradedHom.map_mem hs) Nat.one_pos ≫
        Proj.toSpecZero (curveGrading K) := by
    intro s hs
    rw [Proj.awayι_comp_map_assoc invGradedHom invGradedHom_irrelevant Nat.one_pos s hs,
      Proj.awayι_toSpecZero, Proj.awayι_toSpecZero, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext ⟨a, ha⟩
    obtain ⟨c, rfl⟩ := (curveGrading_zero_eq_range K a).mp ha
    change (HomogeneousLocalization.Away.map invGradedHom s
      (HomogeneousLocalization.fromZeroRingHom (curveGrading K) _ ⟨algebraMap K _ c, ha⟩)).val = _
    have hz_eq : HomogeneousLocalization.fromZeroRingHom (curveGrading K) (Submonoid.powers s)
        ⟨algebraMap K _ c, ha⟩ =
        HomogeneousLocalization.Away.mk (curveGrading K) hs 0 (algebraMap K _ c) ha := by
      apply HomogeneousLocalization.val_injective (Submonoid.powers s)
      change (HomogeneousLocalization.mk
          ⟨0, ⟨algebraMap K _ c, ha⟩, ⟨1, SetLike.one_mem_graded _⟩, Submonoid.one_mem _⟩).val = _
      rw [HomogeneousLocalization.val_mk (𝒜 := curveGrading K),
        HomogeneousLocalization.Away.mk,
        HomogeneousLocalization.val_mk (𝒜 := curveGrading K)]
      congr 1
      exact Subtype.ext (pow_zero s).symm
    rw [hz_eq, HomogeneousLocalization.Away.map_mk]
    change (HomogeneousLocalization.mk
        ⟨0 • 1, ⟨invGradedHom (algebraMap K _ c), _⟩, ⟨invGradedHom s ^ 0, _⟩, _⟩).val =
      (HomogeneousLocalization.fromZeroRingHom (curveGrading K)
        (Submonoid.powers (invGradedHom s)) ⟨algebraMap K _ c, ha⟩).val
    rw [HomogeneousLocalization.val_mk (𝒜 := curveGrading K)]
    have hr : (HomogeneousLocalization.fromZeroRingHom (curveGrading K)
        (Submonoid.powers (invGradedHom s)) ⟨algebraMap K _ c, ha⟩).val =
        Localization.mk (algebraMap K (curveRing K) c) 1 :=
      HomogeneousLocalization.val_mk (𝒜 := curveGrading K) _
    rw [hr]
    have hc_eq : invGradedHom (algebraMap K (curveRing K) c) = algebraMap K (curveRing K) c :=
      invAlgHom.commutes c
    have hd_eq : (invGradedHom s) ^ 0 = 1 := pow_zero _
    exact congrArg₂ Localization.mk hc_eq (Subtype.ext hd_eq)
  let g : Fin 3 → curveRing K := ![xHom K, yHom K, zHom K]
  have hg_mem : ∀ i : Fin 3, g i ∈ curveGrading K 1 := fun i => by
    fin_cases i
    · exact xHom_mem K
    · exact yHom_mem K
    · exact zHom_mem K
  let 𝒰 : E.AffineOpenCover :=
    Proj.affineOpenCoverOfIrrelevantLESpan (curveGrading K) (ι := Fin 3)
      g (m := fun _ => 1) hg_mem (fun _ => Nat.one_pos)
      ((irrelevant_le_span_xyz K).trans (by
        rw [Ideal.span_le]
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl
        · exact Ideal.subset_span ⟨0, rfl⟩
        · exact Ideal.subset_span ⟨1, rfl⟩
        · exact Ideal.subset_span ⟨2, rfl⟩))
  refine 𝒰.openCover.hom_ext _ _ fun (i : Fin 3) => ?_
  have h := hcoord (invGradedHom (g i)) (invGradedHom.map_mem (hg_mem i))
  have hinv : invGradedHom (invGradedHom (g i)) = g i := invAlgHom_invAlgHom (g i)
  exact awayι_congr_comp hinv (invGradedHom.map_mem (invGradedHom.map_mem (hg_mem i))) (hg_mem i) h

noncomputable def inv : EOver ⟶ EOver :=
  Over.homMk (Proj.map invGradedHom invGradedHom_irrelevant) (by
    dsimp [EOver]
    rw [← Category.assoc, inv_toSpecZero])

end EllipticScheme

end OMA.P_mo_389948.Curve

-- ===== GroupLaw.lean =====
/-!
# Group scheme structure and smoothness on the projective elliptic curve `E`

Constructs `mul : EOver ⊗ EOver ⟶ EOver` by gluing the three Bosma-Lenstra
addition laws over a 24-chart affine open cover of `E ×_K E`, proves
`GrpObj EOver` (`one_mul`, `mul_one`, `left_inv`, `right_inv`, `mul_assoc`
via `AlgebraicGeometry.ext_of_isDominant_of_isSeparated` and Mathlib's
`WeierstrassCurve.Affine.Point.instAddCommGroup`), and derives `Smooth EOver.hom`
from `AlgebraicGeometry.smooth_of_grpObj`.
-/

namespace OMA.P_mo_389948.Group

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open OMA.P_mo_389948.Laws OMA.P_mo_389948.Alg OMA.P_mo_389948.Curve
open scoped TensorProduct

universe u

/-! ### Projective points `projPt` into the two affine charts -/

def coord {R : Type*} (s : Fin 2) (_x y z : R) : R :=
  match s with
  | 0 => z
  | 1 => y

lemma coord_zero {R : Type*} (x y z : R) : coord 0 x y z = z := rfl
lemma coord_one {R : Type*} (x y z : R) : coord 1 x y z = y := rfl

lemma affZ_of_homog {R : Type*} [CommRing R] {x y z : R}
    (hc : curveEq x y z = 0) (hz : IsUnit z) :
    (y * (hz.unit⁻¹ : Rˣ)) ^ 2 - (x * (hz.unit⁻¹ : Rˣ)) ^ 3 + (x * (hz.unit⁻¹ : Rˣ)) = 0 := by
  have hmul : z * (hz.unit⁻¹ : Rˣ) = 1 := hz.mul_val_inv
  set u : R := ((hz.unit⁻¹ : Rˣ) : R)
  have h : (y ^ 2 * z - x ^ 3 + x * z ^ 2) * u ^ 3 = 0 := by rw [← curveEq, hc, zero_mul]
  calc (y * u) ^ 2 - (x * u) ^ 3 + (x * u)
      = (y * u) ^ 2 * (z * u) - (x * u) ^ 3 + (x * u) * (z * u) ^ 2 := by
          rw [hmul, one_pow, mul_one, mul_one]
    _ = (y ^ 2 * z - x ^ 3 + x * z ^ 2) * u ^ 3 := by ring
    _ = 0 := h

lemma affY_of_homog {R : Type*} [CommRing R] {x y z : R}
    (hc : curveEq x y z = 0) (hy : IsUnit y) :
    (z * (hy.unit⁻¹ : Rˣ)) - (x * (hy.unit⁻¹ : Rˣ)) ^ 3 +
      (x * (hy.unit⁻¹ : Rˣ)) * (z * (hy.unit⁻¹ : Rˣ)) ^ 2 = 0 := by
  have hmul : y * (hy.unit⁻¹ : Rˣ) = 1 := hy.mul_val_inv
  set u : R := ((hy.unit⁻¹ : Rˣ) : R)
  have h : (y ^ 2 * z - x ^ 3 + x * z ^ 2) * u ^ 3 = 0 := by rw [← curveEq, hc, zero_mul]
  calc (z * u) - (x * u) ^ 3 + (x * u) * (z * u) ^ 2
      = (y * u) ^ 2 * (z * u) - (x * u) ^ 3 + (x * u) * (z * u) ^ 2 := by
          rw [hmul, one_pow, one_mul]
    _ = (y ^ 2 * z - x ^ 3 + x * z ^ 2) * u ^ 3 := by ring
    _ = 0 := h

noncomputable def projPtZHom {S : Type u} [CommRing S] [Algebra K S]
    (x y z : S) (hc : curveEq x y z = 0) (hz : IsUnit z) : affZRing K →ₐ[K] S :=
  liftAffZ K (x * (hz.unit⁻¹ : Sˣ)) (y * (hz.unit⁻¹ : Sˣ)) (affZ_of_homog hc hz)

noncomputable def projPtYHom {S : Type u} [CommRing S] [Algebra K S]
    (x y z : S) (hc : curveEq x y z = 0) (hy : IsUnit y) : affYRing K →ₐ[K] S :=
  liftAffY K (x * (hy.unit⁻¹ : Sˣ)) (z * (hy.unit⁻¹ : Sˣ)) (affY_of_homog hc hy)

noncomputable def chartRing : Fin 2 → Type u
  | ⟨0, _⟩ => affZRing K
  | ⟨1, _⟩ => affYRing K

noncomputable instance instCommRingChartRing : ∀ s : Fin 2, CommRing (chartRing s)
  | ⟨0, _⟩ => Ideal.Quotient.commRing (affZIdeal K)
  | ⟨1, _⟩ => Ideal.Quotient.commRing (affYIdeal K)

noncomputable instance instAlgebraChartRing : ∀ s : Fin 2, Algebra K (chartRing s)
  | ⟨0, _⟩ => Ideal.instAlgebraQuotient K (affZIdeal K)
  | ⟨1, _⟩ => Ideal.instAlgebraQuotient K (affYIdeal K)

noncomputable def chart : ∀ s : Fin 2, Spec (.of (chartRing s)) ⟶ E
  | ⟨0, _⟩ => chartZ
  | ⟨1, _⟩ => chartY

instance instIsOpenImmersionChart (s : Fin 2) : IsOpenImmersion (chart s) :=
  match s with
  | ⟨0, _⟩ => inferInstanceAs (IsOpenImmersion chartZ)
  | ⟨1, _⟩ => inferInstanceAs (IsOpenImmersion chartY)

lemma chart_comp_hom (s : Fin 2) :
    chart s ≫ EOver.hom = Spec.map (CommRingCat.ofHom (algebraMap K (chartRing s))) := by
  match s with
  | ⟨0, _⟩ => exact chartZ_comp_hom
  | ⟨1, _⟩ => exact chartY_comp_hom

noncomputable def chartX : ∀ s : Fin 2, chartRing s
  | ⟨0, _⟩ => xAffZ K
  | ⟨1, _⟩ => uAffY K

noncomputable def chartYCoord : ∀ s : Fin 2, chartRing s
  | ⟨0, _⟩ => yAffZ K
  | ⟨1, _⟩ => 1

noncomputable def chartZCoord : ∀ s : Fin 2, chartRing s
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => wAffY K

lemma chart_on_curve (s : Fin 2) :
    curveEq (chartX s) (chartYCoord s) (chartZCoord s) = 0 := by
  match s with
  | ⟨0, _⟩ =>
    exact (by
      dsimp only [curveEq]
      have h := affZ_eq K; linear_combination h :
      curveEq (xAffZ K) (yAffZ K) (1 : affZRing K) = 0)
  | ⟨1, _⟩ =>
    exact (by
      dsimp only [curveEq]
      have h := affY_eq K; linear_combination h :
      curveEq (uAffY K) (1 : affYRing K) (wAffY K) = 0)

lemma chart_coord_unit (s : Fin 2) :
    IsUnit (coord s (chartX s) (chartYCoord s) (chartZCoord s)) := by
  match s with
  | ⟨0, _⟩ => exact isUnit_one
  | ⟨1, _⟩ => exact isUnit_one

noncomputable def projPtHom {S : Type u} [CommRing S] [Algebra K S]
    (s : Fin 2) (x y z : S) (hc : curveEq x y z = 0) (hu : IsUnit (coord s x y z)) :
    chartRing s →ₐ[K] S :=
  match s with
  | 0 => projPtZHom x y z hc hu
  | 1 => projPtYHom x y z hc hu

noncomputable def projPt {S : Type u} [CommRing S] [Algebra K S]
    (s : Fin 2) (x y z : S) (hc : curveEq x y z = 0) (hu : IsUnit (coord s x y z)) :
    Spec (.of S) ⟶ E :=
  Spec.map (CommRingCat.ofHom (projPtHom s x y z hc hu).toRingHom) ≫ chart s

lemma projPt_comp_hom {S : Type u} [CommRing S] [Algebra K S]
    (s : Fin 2) (x y z : S) (hc : curveEq x y z = 0) (hu : IsUnit (coord s x y z)) :
    projPt s x y z hc hu ≫ EOver.hom = Spec.map (CommRingCat.ofHom (algebraMap K S)) := by
  calc projPt s x y z hc hu ≫ EOver.hom
      = Spec.map (CommRingCat.ofHom (projPtHom s x y z hc hu).toRingHom) ≫
          (chart s ≫ EOver.hom) := Category.assoc _ _ _
    _ = Spec.map (CommRingCat.ofHom (projPtHom s x y z hc hu).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (chartRing s))) := by
          rw [chart_comp_hom]
    _ = Spec.map (CommRingCat.ofHom (algebraMap K (chartRing s)) ≫
          CommRingCat.ofHom (projPtHom s x y z hc hu).toRingHom) := (Spec.map_comp _ _).symm
    _ = Spec.map (CommRingCat.ofHom (algebraMap K S)) := by
          congr 1; apply CommRingCat.hom_ext; ext c
          exact (projPtHom s x y z hc hu).commutes c

lemma comp_projPt {S T : Type u} [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
    (φ : S →ₐ[K] T) (s : Fin 2) (x y z : S) (hc : curveEq x y z = 0)
    (hu : IsUnit (coord s x y z)) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ projPt s x y z hc hu =
      projPt s (φ x) (φ y) (φ z)
        (by
          have h := congrArg φ hc
          simpa [curveEq, map_add, map_sub, map_mul, map_pow, map_zero] using h)
        (by
          match s with
          | ⟨0, _⟩ => exact hu.map φ.toRingHom
          | ⟨1, _⟩ => exact hu.map φ.toRingHom) := by
  dsimp only [projPt]
  rw [← Spec.map_comp_assoc]
  congr 2; apply CommRingCat.hom_ext
  have hunit_inv : ∀ {a : S} (ha : IsUnit a),
      φ ((ha.unit⁻¹ : Sˣ) : S) = (((ha.map φ.toRingHom).unit⁻¹ : Tˣ) : T) := by
    intro a ha
    have h1 : φ a * φ ((ha.unit⁻¹ : Sˣ) : S) = 1 := by
      rw [← map_mul, ha.mul_val_inv, map_one]
    have h2 : φ a * (((ha.map φ.toRingHom).unit⁻¹ : Tˣ) : T) = 1 :=
      (ha.map φ.toRingHom).mul_val_inv
    calc φ ((ha.unit⁻¹ : Sˣ) : S)
        = (((ha.map φ.toRingHom).unit⁻¹ : Tˣ) : T) * (φ a * φ ((ha.unit⁻¹ : Sˣ) : S)) := by
            rw [← mul_assoc, mul_comm _ (φ a), h2, one_mul]
      _ = (((ha.map φ.toRingHom).unit⁻¹ : Tˣ) : T) := by rw [h1, mul_one]
  match s with
  | ⟨0, _⟩ =>
    have h12 : φ.comp (projPtZHom x y z hc hu) = projPtZHom (φ x) (φ y) (φ z)
        (by
          have h := congrArg φ hc
          simpa [curveEq, map_add, map_sub, map_mul, map_pow, map_zero] using h)
        (hu.map φ.toRingHom) := by
      apply affZRing_hom_ext
      · rw [AlgHom.comp_apply]; dsimp only [projPtZHom]; rw [liftAffZ_x, map_mul, liftAffZ_x]
        exact congrArg (φ x * ·) (hunit_inv hu)
      · rw [AlgHom.comp_apply]; dsimp only [projPtZHom]; rw [liftAffZ_y, map_mul, liftAffZ_y]
        exact congrArg (φ y * ·) (hunit_inv hu)
    ext a
    exact AlgHom.congr_fun h12 a
  | ⟨1, _⟩ =>
    have h12 : φ.comp (projPtYHom x y z hc hu) = projPtYHom (φ x) (φ y) (φ z)
        (by
          have h := congrArg φ hc
          simpa [curveEq, map_add, map_sub, map_mul, map_pow, map_zero] using h)
        (hu.map φ.toRingHom) := by
      apply affYRing_hom_ext
      · rw [AlgHom.comp_apply]; dsimp only [projPtYHom]; rw [liftAffY_u, map_mul, liftAffY_u]
        exact congrArg (φ x * ·) (hunit_inv hu)
      · rw [AlgHom.comp_apply]; dsimp only [projPtYHom]; rw [liftAffY_w, map_mul, liftAffY_w]
        exact congrArg (φ z * ·) (hunit_inv hu)
    ext a
    exact AlgHom.congr_fun h12 a

lemma chart_eq_projPt_zero :
    chart 0 = projPt 0 (chartX 0) (chartYCoord 0) (chartZCoord 0)
      (chart_on_curve 0) (chart_coord_unit 0) := by
  have hid : projPtZHom (S := affZRing K) (xAffZ K) (yAffZ K) (1 : affZRing K)
      (by dsimp only [curveEq]; have h := affZ_eq K; linear_combination h) isUnit_one =
      AlgHom.id K (affZRing K) := by
    apply affZRing_hom_ext
    · dsimp only [projPtZHom]; rw [liftAffZ_x, AlgHom.id_apply]; simp
    · dsimp only [projPtZHom]; rw [liftAffZ_y, AlgHom.id_apply]; simp
  dsimp only [projPt, projPtHom, chartX, chartYCoord, chartZCoord, chart]
  exact Eq.symm ((congrArg (fun f : affZRing K →ₐ[K] affZRing K =>
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ chartZ) hid).trans
    (by change Spec.map (𝟙 (CommRingCat.of (affZRing K))) ≫ chartZ = chartZ
        rw [Spec.map_id, Category.id_comp]))

lemma chart_eq_projPt_one :
    chart 1 = projPt 1 (chartX 1) (chartYCoord 1) (chartZCoord 1)
      (chart_on_curve 1) (chart_coord_unit 1) := by
  have hid : projPtYHom (S := affYRing K) (uAffY K) (1 : affYRing K) (wAffY K)
      (by dsimp only [curveEq]; have h := affY_eq K; linear_combination h) isUnit_one =
      AlgHom.id K (affYRing K) := by
    apply affYRing_hom_ext
    · dsimp only [projPtYHom]; rw [liftAffY_u, AlgHom.id_apply]; simp
    · dsimp only [projPtYHom]; rw [liftAffY_w, AlgHom.id_apply]; simp
  dsimp only [projPt, projPtHom, chartX, chartYCoord, chartZCoord, chart]
  exact Eq.symm ((congrArg (fun f : affYRing K →ₐ[K] affYRing K =>
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ chartY) hid).trans
    (by change Spec.map (𝟙 (CommRingCat.of (affYRing K))) ≫ chartY = chartY
        rw [Spec.map_id, Category.id_comp]))

lemma chart_eq_projPt (s : Fin 2) :
    chart s = projPt s (chartX s) (chartYCoord s) (chartZCoord s)
      (chart_on_curve s) (chart_coord_unit s) :=
  match s with
  | ⟨0, _⟩ => chart_eq_projPt_zero
  | ⟨1, _⟩ => chart_eq_projPt_one

private lemma pow_mem_pow {R : Type*} [CommRing R] (f : R) (n : ℕ) :
    f ^ n ∈ Submonoid.powers f :=
  (Submonoid.mem_powers_iff (f ^ n) f).mpr ⟨n, rfl⟩

private lemma val_awayMap_mkAway {f g : curveRing K} (hf : f ∈ curveGrading K 1)
    (hg : g ∈ curveGrading K 1) {x : curveRing K} (hx : x = f * g)
    (n : ℕ) (a : curveRing K) (ha : a ∈ curveGrading K n) :
    (HomogeneousLocalization.awayMap (curveGrading K) hg hx (mkAway K f hf n a ha)).val =
      Localization.mk (a * g ^ n) ⟨x ^ n, pow_mem_pow x n⟩ := by
  rw [mkAway, HomogeneousLocalization.val_awayMap_mk]

private lemma isUnit_of_mem_all_primes {S : Type u} [CommRing S] {a : S}
    (h : ∀ p : PrimeSpectrum S, a ∉ p.asIdeal) : IsUnit a := by
  by_contra hnu
  obtain ⟨m, hm, ham⟩ := Ideal.exists_le_maximal (Ideal.span {a})
    (Ideal.span_singleton_ne_top hnu)
  exact h ⟨m, hm.isPrime⟩ (ham (Ideal.subset_span (Set.mem_singleton a)))

private lemma exists_away_lift {R R' S : Type*} [CommRing R] [CommRing R'] [CommRing S]
    (m : R →+* R') (e : R)
    (hloc : letI := m.toAlgebra; IsLocalization.Away e R')
    (φ : R →+* S) (hu : IsUnit (φ e)) :
    ∃ ψ : R' →+* S, (∀ a, ψ (m a) = φ a) ∧ (∀ ψ' : R' →+* S, (∀ a, ψ' (m a) = φ a) → ψ' = ψ) := by
  letI := m.toAlgebra
  haveI := hloc
  refine ⟨IsLocalization.Away.lift e (g := φ) hu,
    fun a => IsLocalization.Away.lift_eq e hu a,
    fun ψ' hψ' => IsLocalization.ringHom_ext (M := Submonoid.powers e) (S := R') ?_⟩
  ext a
  exact (hψ' a).trans (IsLocalization.Away.lift_eq e hu a).symm

private lemma spec_comp_spec_eq {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (h : A →+* C) (hfg : g.comp f = h) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom h) :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm.trans
    (congrArg Spec.map (CommRingCat.hom_ext hfg))

private lemma exists_awayZ_mul_lift {S : Type u} [CommRing S]
    (φ : HomogeneousLocalization.Away (curveGrading K) (zHom K) →+* S)
    (hu : IsUnit (φ (HomogeneousLocalization.Away.isLocalizationElem (zHom_mem K) (yHom_mem K)))) :
    ∃ ψ : HomogeneousLocalization.Away (curveGrading K) (zHom K * yHom K) →+* S,
      (∀ a, ψ (HomogeneousLocalization.awayMap (curveGrading K) (yHom_mem K)
          (rfl : zHom K * yHom K = zHom K * yHom K) a) = φ a) ∧
      (∀ ψ' : HomogeneousLocalization.Away (curveGrading K) (zHom K * yHom K) →+* S,
        (∀ a, ψ' (HomogeneousLocalization.awayMap (curveGrading K) (yHom_mem K)
          (rfl : zHom K * yHom K = zHom K * yHom K) a) = φ a) → ψ' = ψ) := by
  let mZY := HomogeneousLocalization.awayMap (curveGrading K) (yHom_mem K)
    (rfl : zHom K * yHom K = zHom K * yHom K)
  exact exists_away_lift mZY
    (HomogeneousLocalization.Away.isLocalizationElem (zHom_mem K) (yHom_mem K))
    (letI := mZY.toAlgebra
     HomogeneousLocalization.Away.isLocalization_mul (𝒜 := curveGrading K)
       (zHom_mem K) (yHom_mem K) rfl Nat.one_ne_zero)
    φ hu

private lemma exists_awayY_mul_lift {S : Type u} [CommRing S]
    (φ : HomogeneousLocalization.Away (curveGrading K) (yHom K) →+* S)
    (hu : IsUnit (φ (HomogeneousLocalization.Away.isLocalizationElem (yHom_mem K) (zHom_mem K)))) :
    ∃ ψ : HomogeneousLocalization.Away (curveGrading K) (zHom K * yHom K) →+* S,
      (∀ a, ψ (HomogeneousLocalization.awayMap (curveGrading K) (zHom_mem K)
          (mul_comm (zHom K) (yHom K)) a) = φ a) := by
  let mYZ := HomogeneousLocalization.awayMap (curveGrading K) (zHom_mem K)
    (mul_comm (zHom K) (yHom K))
  obtain ⟨ψ, hψ, _⟩ := exists_away_lift mYZ
    (HomogeneousLocalization.Away.isLocalizationElem (yHom_mem K) (zHom_mem K))
    (letI := mYZ.toAlgebra
     HomogeneousLocalization.Away.isLocalization_mul (𝒜 := curveGrading K)
       (yHom_mem K) (zHom_mem K) (mul_comm (zHom K) (yHom K)) Nat.one_ne_zero)
    φ hu
  exact ⟨ψ, hψ⟩

private lemma projPt_zero_eq_awayMul {S : Type u} [CommRing S] [Algebra K S]
    {x₁ y₁ z₁ : S} (hc₁ : curveEq x₁ y₁ z₁ = 0) (hz₁ : IsUnit z₁)
    (ψ : HomogeneousLocalization.Away (curveGrading K) (zHom K * yHom K) →+* S)
    (hψ : ∀ a, ψ (HomogeneousLocalization.awayMap (curveGrading K) (yHom_mem K)
        (rfl : zHom K * yHom K = zHom K * yHom K) a) =
      projPtZHom x₁ y₁ z₁ hc₁ hz₁ ((affZEquivAwayZ K).symm a)) :
    projPt 0 x₁ y₁ z₁ hc₁ hz₁ =
      Spec.map (CommRingCat.ofHom (R := HomogeneousLocalization.Away (curveGrading K) (zHom K * yHom K))
          (S := S) ψ) ≫
        Proj.awayι (curveGrading K) (zHom K * yHom K)
          (SetLike.mul_mem_graded (zHom_mem K) (yHom_mem K)) (by decide) := by
  rw [← Proj.SpecMap_awayMap_awayι (curveGrading K) (zHom_mem K) Nat.one_pos (yHom_mem K)
      (rfl : zHom K * yHom K = zHom K * yHom K),
    ← Spec.map_comp_assoc]
  change Spec.map (CommRingCat.ofHom (projPtZHom x₁ y₁ z₁ hc₁ hz₁).toRingHom) ≫
    Spec.map (affZEquivAwayZ K).symm.toRingEquiv.toCommRingCatIso.hom ≫
    Proj.awayι (curveGrading K) (zHom K) (zHom_mem K) Nat.one_pos = _
  rw [← Spec.map_comp_assoc]
  refine congrArg (· ≫ Proj.awayι (curveGrading K) (zHom K) (zHom_mem K) Nat.one_pos)
    (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => (hψ a).symm)))

private lemma awayι_eq_of_eq {R : Type u} [CommRing R] [Algebra K R]
    {𝒜 : ℕ → Submodule K R} [GradedAlgebra 𝒜] {f g : R} (h : f = g)
    (hf : f ∈ 𝒜 2) (hg : g ∈ 𝒜 2) (hfg : f = g * 1)
    (φ : HomogeneousLocalization.Away 𝒜 g →+* HomogeneousLocalization.Away 𝒜 f)
    (hφ : ∀ a, φ a = HomogeneousLocalization.awayMap 𝒜 (g := 1) (SetLike.one_mem_graded 𝒜) hfg a) :
    Spec.map (CommRingCat.ofHom φ) ≫ Proj.awayι 𝒜 g hg (by decide) =
      Proj.awayι 𝒜 f hf (by decide) := by
  subst h
  have hid : φ = RingHom.id _ := RingHom.ext fun a => by
    rw [hφ a]
    obtain ⟨n, s, hs, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hg a
    apply HomogeneousLocalization.val_injective (Submonoid.powers f)
    rw [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_awayMap_mk,
      RingHom.id_apply, HomogeneousLocalization.val_mk (𝒜 := 𝒜)]
    exact congrArg₂ Localization.mk (by simp) (Subtype.ext (by simp))
  rw [hid]
  change Spec.map (𝟙 _) ≫ _ = _
  rw [Spec.map_id, Category.id_comp]

private lemma projPt_one_eq_awayMul_gen {S : Type u} [CommRing S] [Algebra K S]
    (eY : affYRing K ≃+* HomogeneousLocalization.Away (curveGrading K) (yHom K))
    {x₂ y₂ z₂ : S} (hc₂ : curveEq x₂ y₂ z₂ = 0) (hy₂ : IsUnit y₂)
    (ψ : HomogeneousLocalization.Away (curveGrading K) (zHom K * yHom K) →+* S)
    (hψ : ∀ a, ψ (HomogeneousLocalization.awayMap (curveGrading K) (zHom_mem K)
        (mul_comm (zHom K) (yHom K)) a) =
      projPtYHom x₂ y₂ z₂ hc₂ hy₂ (eY.symm a)) :
    Spec.map (CommRingCat.ofHom (projPtYHom x₂ y₂ z₂ hc₂ hy₂).toRingHom) ≫
      Spec.map (CommRingCat.ofHom eY.symm.toRingHom) ≫
      Proj.awayι (curveGrading K) (yHom K) (yHom_mem K) Nat.one_pos =
      Spec.map (CommRingCat.ofHom (R := HomogeneousLocalization.Away (curveGrading K) (zHom K * yHom K))
          (S := S) ψ) ≫
        Proj.awayι (curveGrading K) (zHom K * yHom K)
          (SetLike.mul_mem_graded (zHom_mem K) (yHom_mem K)) (by decide) := by
  let swap : HomogeneousLocalization.Away (curveGrading K) (yHom K * zHom K) →+*
      HomogeneousLocalization.Away (curveGrading K) (zHom K * yHom K) :=
    HomogeneousLocalization.awayMap (curveGrading K) (f := yHom K * zHom K) (g := 1)
      (SetLike.one_mem_graded (curveGrading K)) (by rw [mul_one, mul_comm])
  let ψ' : HomogeneousLocalization.Away (curveGrading K) (yHom K * zHom K) →+* S := ψ.comp swap
  have hι_rfl := Proj.SpecMap_awayMap_awayι (curveGrading K) (yHom_mem K) Nat.one_pos (zHom_mem K)
    (rfl : yHom K * zHom K = yHom K * zHom K)
  have hψ' : ∀ a, ψ' (HomogeneousLocalization.awayMap (curveGrading K) (zHom_mem K)
      (rfl : yHom K * zHom K = yHom K * zHom K) a) =
      projPtYHom x₂ y₂ z₂ hc₂ hy₂ (eY.symm a) := by
    intro a
    refine Eq.trans ?_ (hψ a)
    refine congrArg ψ ?_
    obtain ⟨n, s, hs, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (curveGrading K) (yHom_mem K) a
    have hinner :
        HomogeneousLocalization.awayMap (curveGrading K) (zHom_mem K)
          (rfl : yHom K * zHom K = yHom K * zHom K)
          (HomogeneousLocalization.Away.mk (curveGrading K) (yHom_mem K) n s hs) =
        HomogeneousLocalization.mk
          ⟨n • (1 + 1),
            ⟨s * zHom K ^ n, by
              have hzpow : zHom K ^ n ∈ curveGrading K n := by
                simpa using SetLike.pow_mem_graded n (zHom_mem K)
              have hdeg : n • 1 + n = n • (1 + 1) := by
                rw [smul_eq_mul, smul_eq_mul, mul_one, mul_add, mul_one]
              exact hdeg ▸ SetLike.mul_mem_graded hs hzpow⟩,
            ⟨(yHom K * zHom K) ^ n, by
              simpa [smul_add] using SetLike.pow_mem_graded n
                (SetLike.mul_mem_graded (yHom_mem K) (zHom_mem K))⟩,
            pow_mem_pow (yHom K * zHom K) n⟩ := by
      apply HomogeneousLocalization.val_injective (Submonoid.powers (yHom K * zHom K))
      rw [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_awayMap_mk,
        HomogeneousLocalization.val_mk (𝒜 := curveGrading K)]
    rw [hinner]
    apply HomogeneousLocalization.val_injective (Submonoid.powers (zHom K * yHom K))
    rw [HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.Away.mk,
      HomogeneousLocalization.val_awayMap_mk]
    exact congrArg₂ Localization.mk (by simp) (Subtype.ext (by simp [mul_comm]))
  have h1 : Spec.map (CommRingCat.ofHom (projPtYHom x₂ y₂ z₂ hc₂ hy₂).toRingHom) ≫
      Spec.map (CommRingCat.ofHom eY.symm.toRingHom) =
      Spec.map (CommRingCat.ofHom ψ') ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap (curveGrading K) (zHom_mem K)
          (rfl : yHom K * zHom K = yHom K * zHom K))) := by
    rw [spec_comp_spec_eq _ _ ((projPtYHom x₂ y₂ z₂ hc₂ hy₂).toRingHom.comp eY.symm.toRingHom)
        (RingHom.ext fun _ => rfl),
      spec_comp_spec_eq _ _ ((projPtYHom x₂ y₂ z₂ hc₂ hy₂).toRingHom.comp eY.symm.toRingHom)
        (RingHom.ext fun a => hψ' a)]
  have hswap := awayι_eq_of_eq (𝒜 := curveGrading K) (mul_comm (zHom K) (yHom K))
    (SetLike.mul_mem_graded (zHom_mem K) (yHom_mem K))
    (SetLike.mul_mem_graded (yHom_mem K) (zHom_mem K))
    (by rw [mul_one, mul_comm]) swap (fun _ => rfl)
  have htail : Spec.map (CommRingCat.ofHom ψ') ≫
      Proj.awayι (curveGrading K) (yHom K * zHom K)
        (SetLike.mul_mem_graded (yHom_mem K) (zHom_mem K)) (by decide) =
      Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι (curveGrading K) (zHom K * yHom K)
          (SetLike.mul_mem_graded (zHom_mem K) (yHom_mem K)) (by decide) := by
    refine (congrArg (· ≫ Proj.awayι _ _ _ _)
      (spec_comp_spec_eq _ _ ψ' (RingHom.ext fun _ => rfl)).symm).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (Spec.map (CommRingCat.ofHom ψ) ≫ ·) hswap)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ Proj.awayι (curveGrading K) (yHom K) (yHom_mem K) Nat.one_pos) h1).trans
      ((Category.assoc _ _ _).trans ((congrArg (Spec.map (CommRingCat.ofHom ψ') ≫ ·) hι_rfl).trans htail)))

private lemma projPt_one_eq_awayMul {S : Type u} [CommRing S] [Algebra K S]
    {x₂ y₂ z₂ : S} (hc₂ : curveEq x₂ y₂ z₂ = 0) (hy₂ : IsUnit y₂)
    (ψ : HomogeneousLocalization.Away (curveGrading K) (zHom K * yHom K) →+* S)
    (hψ : ∀ a, ψ (HomogeneousLocalization.awayMap (curveGrading K) (zHom_mem K)
        (mul_comm (zHom K) (yHom K)) a) =
      projPtYHom x₂ y₂ z₂ hc₂ hy₂ ((affYEquivAwayY K).symm a)) :
    projPt 1 x₂ y₂ z₂ hc₂ hy₂ =
      Spec.map (CommRingCat.ofHom (R := HomogeneousLocalization.Away (curveGrading K) (zHom K * yHom K))
          (S := S) ψ) ≫
        Proj.awayι (curveGrading K) (zHom K * yHom K)
          (SetLike.mul_mem_graded (zHom_mem K) (yHom_mem K)) (by decide) :=
  projPt_one_eq_awayMul_gen (affYEquivAwayY K).toRingEquiv hc₂ hy₂ ψ hψ

private lemma fromZero_eq_awayMk (s : curveRing K) (hs : s ∈ curveGrading K 1) (c : K)
    (hc : algebraMap K (curveRing K) c ∈ curveGrading K 0) :
    HomogeneousLocalization.fromZeroRingHom (curveGrading K) (Submonoid.powers s)
      ⟨algebraMap K _ c, hc⟩ =
      HomogeneousLocalization.Away.mk (curveGrading K) hs 0 (algebraMap K _ c) hc := by
  apply HomogeneousLocalization.val_injective (Submonoid.powers s)
  change (HomogeneousLocalization.mk
      ⟨0, ⟨algebraMap K _ c, hc⟩, ⟨1, SetLike.one_mem_graded _⟩, Submonoid.one_mem _⟩).val = _
  rw [HomogeneousLocalization.val_mk (𝒜 := curveGrading K),
    HomogeneousLocalization.Away.mk,
    HomogeneousLocalization.val_mk (𝒜 := curveGrading K)]
  congr 1; exact Subtype.ext (pow_zero s).symm

private lemma affZEquivAwayZ_symm_elem :
    (affZEquivAwayZ K).symm (HomogeneousLocalization.Away.isLocalizationElem (zHom_mem K) (yHom_mem K)) =
      yAffZ K := by
  apply (affZEquivAwayZ K).injective
  rw [AlgEquiv.apply_symm_apply]
  apply HomogeneousLocalization.val_injective (Submonoid.powers (zHom K))
  rw [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.mk,
    HomogeneousLocalization.val_mk (𝒜 := curveGrading K),
    show (affZEquivAwayZ K) (yAffZ K) = mkAway K (zHom K) (zHom_mem K) 1 (yHom K) (yHom_mem K)
      from by change affZToAwayZ K (yAffZ K) = _; rw [affZToAwayZ, liftAffZ_y],
    mkAway_val]
  exact congrArg₂ Localization.mk (by simp [pow_one]) (Subtype.ext (by simp [pow_one]))

private lemma affYEquivAwayY_symm_elem :
    (affYEquivAwayY K).symm (HomogeneousLocalization.Away.isLocalizationElem (yHom_mem K) (zHom_mem K)) =
      wAffY K := by
  apply (affYEquivAwayY K).injective
  rw [AlgEquiv.apply_symm_apply]
  apply HomogeneousLocalization.val_injective (Submonoid.powers (yHom K))
  rw [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.mk,
    HomogeneousLocalization.val_mk (𝒜 := curveGrading K),
    show (affYEquivAwayY K) (wAffY K) = mkAway K (yHom K) (yHom_mem K) 1 (zHom K) (zHom_mem K)
      from by change affYToAwayY K (wAffY K) = _; rw [affYToAwayY, liftAffY_w],
    mkAway_val]
  exact congrArg₂ Localization.mk (by simp [pow_one]) (Subtype.ext (by simp [pow_one]))

private lemma awayZY_rel_x :
    HomogeneousLocalization.awayMap (curveGrading K) (yHom_mem K) (rfl : zHom K * yHom K = zHom K * yHom K)
        (affZEquivAwayZ K (xAffZ K)) *
      HomogeneousLocalization.awayMap (curveGrading K) (zHom_mem K) (mul_comm (zHom K) (yHom K))
        (affYEquivAwayY K (wAffY K)) =
    HomogeneousLocalization.awayMap (curveGrading K) (zHom_mem K) (mul_comm (zHom K) (yHom K))
      (affYEquivAwayY K (uAffY K)) := by
  apply HomogeneousLocalization.val_injective (Submonoid.powers (zHom K * yHom K))
  rw [HomogeneousLocalization.val_mul]
  change (HomogeneousLocalization.awayMap (curveGrading K) (yHom_mem K) (rfl : zHom K * yHom K = zHom K * yHom K)
        (affZToAwayZ K (xAffZ K))).val *
      (HomogeneousLocalization.awayMap (curveGrading K) (zHom_mem K) (mul_comm (zHom K) (yHom K))
        (affYToAwayY K (wAffY K))).val =
    (HomogeneousLocalization.awayMap (curveGrading K) (zHom_mem K) (mul_comm (zHom K) (yHom K))
      (affYToAwayY K (uAffY K))).val
  rw [affZToAwayZ, liftAffZ_x, affYToAwayY, liftAffY_w, liftAffY_u,
    val_awayMap_mkAway (zHom_mem K) (yHom_mem K) rfl,
    val_awayMap_mkAway (yHom_mem K) (zHom_mem K) (mul_comm (zHom K) (yHom K)),
    val_awayMap_mkAway (yHom_mem K) (zHom_mem K) (mul_comm (zHom K) (yHom K)),
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, pow_one, Submonoid.coe_mul]
  ring

private lemma awayZY_rel_y :
    HomogeneousLocalization.awayMap (curveGrading K) (yHom_mem K) (rfl : zHom K * yHom K = zHom K * yHom K)
        (affZEquivAwayZ K (yAffZ K)) *
      HomogeneousLocalization.awayMap (curveGrading K) (zHom_mem K) (mul_comm (zHom K) (yHom K))
        (affYEquivAwayY K (wAffY K)) = 1 := by
  apply HomogeneousLocalization.val_injective (Submonoid.powers (zHom K * yHom K))
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one]
  change (HomogeneousLocalization.awayMap (curveGrading K) (yHom_mem K) (rfl : zHom K * yHom K = zHom K * yHom K)
        (affZToAwayZ K (yAffZ K))).val *
      (HomogeneousLocalization.awayMap (curveGrading K) (zHom_mem K) (mul_comm (zHom K) (yHom K))
        (affYToAwayY K (wAffY K))).val = 1
  rw [affZToAwayZ, liftAffZ_y, affYToAwayY, liftAffY_w,
    val_awayMap_mkAway (zHom_mem K) (yHom_mem K) rfl,
    val_awayMap_mkAway (yHom_mem K) (zHom_mem K) (mul_comm (zHom K) (yHom K)),
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, mul_one, pow_one, Submonoid.coe_mul]
  ring

private lemma awayZY_map_scalar (c : K) :
    HomogeneousLocalization.awayMap (curveGrading K) (yHom_mem K) (rfl : zHom K * yHom K = zHom K * yHom K)
        (affZEquivAwayZ K (algebraMap K (affZRing K) c)) =
      HomogeneousLocalization.awayMap (curveGrading K) (zHom_mem K) (mul_comm (zHom K) (yHom K))
        (affYEquivAwayY K (algebraMap K (affYRing K) c)) := by
  rw [(affZEquivAwayZ K).commutes, (affYEquivAwayY K).commutes]
  apply HomogeneousLocalization.val_injective (Submonoid.powers (zHom K * yHom K))
  have hc0 : algebraMap K (curveRing K) c ∈ curveGrading K 0 :=
    (curveGrading_zero_eq_range K _).mpr ⟨c, rfl⟩
  change (HomogeneousLocalization.awayMap (curveGrading K) (yHom_mem K) (rfl : zHom K * yHom K = zHom K * yHom K)
      (HomogeneousLocalization.fromZeroRingHom (curveGrading K) (Submonoid.powers (zHom K))
        ⟨algebraMap K _ c, hc0⟩)).val =
    (HomogeneousLocalization.awayMap (curveGrading K) (zHom_mem K) (mul_comm (zHom K) (yHom K))
      (HomogeneousLocalization.fromZeroRingHom (curveGrading K) (Submonoid.powers (yHom K))
        ⟨algebraMap K _ c, hc0⟩)).val
  rw [fromZero_eq_awayMk (zHom K) (zHom_mem K) c hc0,
    fromZero_eq_awayMk (yHom K) (yHom_mem K) c hc0,
    HomogeneousLocalization.Away.mk, HomogeneousLocalization.Away.mk,
    HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_awayMap_mk]
  exact congrArg₂ Localization.mk (by simp [pow_zero]) (Subtype.ext (by simp [pow_zero]))

lemma projPt_eq_of_proportional_01 {S : Type u} [CommRing S] [Algebra K S]
    {x₁ y₁ z₁ x₂ y₂ z₂ : S}
    (hc₁ : curveEq x₁ y₁ z₁ = 0) (hc₂ : curveEq x₂ y₂ z₂ = 0)
    (hz₁ : IsUnit z₁) (hy₂ : IsUnit y₂)
    (hxy : x₁ * y₂ = x₂ * y₁) (hxz : x₁ * z₂ = x₂ * z₁) (hyz : y₁ * z₂ = y₂ * z₁) :
    projPt 0 x₁ y₁ z₁ hc₁ hz₁ = projPt 1 x₂ y₂ z₂ hc₂ hy₂ := by
  have hyz_u : IsUnit (y₁ * z₂) := by rw [hyz]; exact hy₂.mul hz₁
  have hy₁ : IsUnit y₁ := isUnit_of_mul_isUnit_left hyz_u
  have hz₂ : IsUnit z₂ := isUnit_of_mul_isUnit_right hyz_u
  let zK := zHom K; let yK := yHom K
  let hzK := zHom_mem K; let hyK := yHom_mem K
  let φ₁ : HomogeneousLocalization.Away (curveGrading K) zK →+* S :=
    (projPtZHom x₁ y₁ z₁ hc₁ hz₁).toRingHom.comp (affZEquivAwayZ K).symm.toRingHom
  let φ₂ : HomogeneousLocalization.Away (curveGrading K) yK →+* S :=
    (projPtYHom x₂ y₂ z₂ hc₂ hy₂).toRingHom.comp (affYEquivAwayY K).symm.toRingHom
  have hφ₁_elem : φ₁ (HomogeneousLocalization.Away.isLocalizationElem hzK hyK) =
      y₁ * (hz₁.unit⁻¹ : Sˣ) := by
    change projPtZHom x₁ y₁ z₁ hc₁ hz₁ ((affZEquivAwayZ K).symm _) = _
    rw [affZEquivAwayZ_symm_elem, projPtZHom, liftAffZ_y]
  have hφ₂_elem : φ₂ (HomogeneousLocalization.Away.isLocalizationElem hyK hzK) =
      z₂ * (hy₂.unit⁻¹ : Sˣ) := by
    change projPtYHom x₂ y₂ z₂ hc₂ hy₂ ((affYEquivAwayY K).symm _) = _
    rw [affYEquivAwayY_symm_elem, projPtYHom, liftAffY_w]
  let mZY := HomogeneousLocalization.awayMap (curveGrading K) hyK (rfl : zK * yK = zK * yK)
  let mYZ := HomogeneousLocalization.awayMap (curveGrading K) hzK (mul_comm zK yK)
  obtain ⟨ψ₁, hψ₁_mZY, hψ₁_uniq⟩ := exists_awayZ_mul_lift φ₁
    (by rw [hφ₁_elem]; exact hy₁.mul (hz₁.unit⁻¹).isUnit)
  obtain ⟨ψ₂, hψ₂_mYZ⟩ := exists_awayY_mul_lift φ₂
    (by rw [hφ₂_elem]; exact hz₂.mul (hy₂.unit⁻¹).isUnit)
  have hψ_eq : ψ₂ = ψ₁ := by
    refine hψ₁_uniq ψ₂ fun a => ?_
    obtain ⟨b, rfl⟩ := (affZEquivAwayZ K).surjective a
    have hcomp_eq : ψ₂.comp (mZY.comp (affZEquivAwayZ K).toRingHom) =
        φ₁.comp (affZEquivAwayZ K).toRingHom := by
      have hcomm₁ : ∀ c : K, φ₁ (affZEquivAwayZ K (algebraMap K _ c)) = algebraMap K S c := by
        intro c
        change projPtZHom x₁ y₁ z₁ hc₁ hz₁ ((affZEquivAwayZ K).symm (affZEquivAwayZ K _)) = _
        rw [AlgEquiv.symm_apply_apply]
        exact (projPtZHom x₁ y₁ z₁ hc₁ hz₁).commutes c
      have hcomm₂ : ∀ c : K, ψ₂ (mZY (affZEquivAwayZ K (algebraMap K _ c))) = algebraMap K S c := by
        intro c
        rw [awayZY_map_scalar c, hψ₂_mYZ]
        change projPtYHom x₂ y₂ z₂ hc₂ hy₂ ((affYEquivAwayY K).symm (affYEquivAwayY K _)) = _
        rw [AlgEquiv.symm_apply_apply]
        exact (projPtYHom x₂ y₂ z₂ hc₂ hy₂).commutes c
      let f₁ : affZRing K →ₐ[K] S := {
        toRingHom := ψ₂.comp (mZY.comp (affZEquivAwayZ K).toRingHom)
        commutes' := hcomm₂ }
      let f₂ : affZRing K →ₐ[K] S := {
        toRingHom := φ₁.comp (affZEquivAwayZ K).toRingHom
        commutes' := hcomm₁ }
      have h12 : f₁ = f₂ := by
        apply affZRing_hom_ext
        · change ψ₂ (mZY (affZEquivAwayZ K (xAffZ K))) = φ₁ (affZEquivAwayZ K (xAffZ K))
          have hfx : φ₁ (affZEquivAwayZ K (xAffZ K)) = x₁ * (hz₁.unit⁻¹ : Sˣ) := by
            change projPtZHom x₁ y₁ z₁ hc₁ hz₁ ((affZEquivAwayZ K).symm (affZEquivAwayZ K _)) = _
            rw [AlgEquiv.symm_apply_apply, projPtZHom, liftAffZ_x]
          rw [hfx]
          have hmul_eq : ψ₂ (mZY (affZEquivAwayZ K (xAffZ K))) * (z₂ * (hy₂.unit⁻¹ : Sˣ)) =
              x₂ * (hy₂.unit⁻¹ : Sˣ) := by
            have h := congrArg ψ₂ awayZY_rel_x
            rw [map_mul, hψ₂_mYZ, hψ₂_mYZ] at h
            have hw : φ₂ (affYEquivAwayY K (wAffY K)) = z₂ * (hy₂.unit⁻¹ : Sˣ) := by
              change projPtYHom x₂ y₂ z₂ hc₂ hy₂ ((affYEquivAwayY K).symm (affYEquivAwayY K _)) = _
              rw [AlgEquiv.symm_apply_apply, projPtYHom, liftAffY_w]
            have hu : φ₂ (affYEquivAwayY K (uAffY K)) = x₂ * (hy₂.unit⁻¹ : Sˣ) := by
              change projPtYHom x₂ y₂ z₂ hc₂ hy₂ ((affYEquivAwayY K).symm (affYEquivAwayY K _)) = _
              rw [AlgEquiv.symm_apply_apply, projPtYHom, liftAffY_u]
            rw [hw, hu] at h; exact h
          have hlhs_eq : (x₁ * (hz₁.unit⁻¹ : Sˣ)) * (z₂ * (hy₂.unit⁻¹ : Sˣ)) =
              x₂ * (hy₂.unit⁻¹ : Sˣ) := by
            calc (x₁ * (hz₁.unit⁻¹ : Sˣ)) * (z₂ * (hy₂.unit⁻¹ : Sˣ))
                = (x₁ * z₂) * ((hz₁.unit⁻¹ : Sˣ) * (hy₂.unit⁻¹ : Sˣ)) := by ring
              _ = (x₂ * z₁) * ((hz₁.unit⁻¹ : Sˣ) * (hy₂.unit⁻¹ : Sˣ)) := by rw [hxz]
              _ = x₂ * (z₁ * (hz₁.unit⁻¹ : Sˣ)) * (hy₂.unit⁻¹ : Sˣ) := by ring
              _ = x₂ * (hy₂.unit⁻¹ : Sˣ) := by rw [hz₁.mul_val_inv, mul_one]
          exact (hz₂.mul (hy₂.unit⁻¹).isUnit).mul_right_cancel (hmul_eq.trans hlhs_eq.symm)
        · change ψ₂ (mZY (affZEquivAwayZ K (yAffZ K))) = φ₁ (affZEquivAwayZ K (yAffZ K))
          have hfy : φ₁ (affZEquivAwayZ K (yAffZ K)) = y₁ * (hz₁.unit⁻¹ : Sˣ) := by
            change projPtZHom x₁ y₁ z₁ hc₁ hz₁ ((affZEquivAwayZ K).symm (affZEquivAwayZ K _)) = _
            rw [AlgEquiv.symm_apply_apply, projPtZHom, liftAffZ_y]
          rw [hfy]
          have hmul_eq : ψ₂ (mZY (affZEquivAwayZ K (yAffZ K))) * (z₂ * (hy₂.unit⁻¹ : Sˣ)) = 1 := by
            have h := congrArg ψ₂ awayZY_rel_y
            rw [map_mul, map_one, hψ₂_mYZ] at h
            have hw : φ₂ (affYEquivAwayY K (wAffY K)) = z₂ * (hy₂.unit⁻¹ : Sˣ) := by
              change projPtYHom x₂ y₂ z₂ hc₂ hy₂ ((affYEquivAwayY K).symm (affYEquivAwayY K _)) = _
              rw [AlgEquiv.symm_apply_apply, projPtYHom, liftAffY_w]
            rw [hw] at h; exact h
          have hlhs_eq : (y₁ * (hz₁.unit⁻¹ : Sˣ)) * (z₂ * (hy₂.unit⁻¹ : Sˣ)) = 1 := by
            calc (y₁ * (hz₁.unit⁻¹ : Sˣ)) * (z₂ * (hy₂.unit⁻¹ : Sˣ))
                = (y₁ * z₂) * ((hz₁.unit⁻¹ : Sˣ) * (hy₂.unit⁻¹ : Sˣ)) := by ring
              _ = (y₂ * z₁) * ((hz₁.unit⁻¹ : Sˣ) * (hy₂.unit⁻¹ : Sˣ)) := by rw [hyz]
              _ = (y₂ * (hy₂.unit⁻¹ : Sˣ)) * (z₁ * (hz₁.unit⁻¹ : Sˣ)) := by ring
              _ = 1 := by rw [hy₂.mul_val_inv, hz₁.mul_val_inv, mul_one]
          exact (hz₂.mul (hy₂.unit⁻¹).isUnit).mul_right_cancel (hmul_eq.trans hlhs_eq.symm)
      exact congrArg AlgHom.toRingHom h12
    exact RingHom.congr_fun hcomp_eq b
  exact (projPt_zero_eq_awayMul hc₁ hz₁ ψ₁ hψ₁_mZY).trans
    (hψ_eq ▸ (projPt_one_eq_awayMul hc₂ hy₂ ψ₂ hψ₂_mYZ).symm)

lemma projPt_eq_of_proportional {S : Type u} [CommRing S] [Algebra K S]
    (s₁ s₂ : Fin 2) {x₁ y₁ z₁ x₂ y₂ z₂ : S}
    (hc₁ : curveEq x₁ y₁ z₁ = 0) (hc₂ : curveEq x₂ y₂ z₂ = 0)
    (hu₁ : IsUnit (coord s₁ x₁ y₁ z₁)) (hu₂ : IsUnit (coord s₂ x₂ y₂ z₂))
    (hxy : x₁ * y₂ = x₂ * y₁) (hxz : x₁ * z₂ = x₂ * z₁) (hyz : y₁ * z₂ = y₂ * z₁) :
    projPt s₁ x₁ y₁ z₁ hc₁ hu₁ = projPt s₂ x₂ y₂ z₂ hc₂ hu₂ := by
  fin_cases s₁ <;> fin_cases s₂
  · dsimp only [projPt]; congr 2; apply CommRingCat.hom_ext; apply congrArg AlgHom.toRingHom
    apply affZRing_hom_ext
    · simp only [projPtHom, projPtZHom, liftAffZ_x]
      dsimp only [coord] at hu₁ hu₂
      have h : (x₁ * (hu₁.unit⁻¹ : Sˣ)) * (z₁ * z₂) = (x₂ * (hu₂.unit⁻¹ : Sˣ)) * (z₁ * z₂) := by
        calc (x₁ * (hu₁.unit⁻¹ : Sˣ)) * (z₁ * z₂)
            = x₁ * z₂ * (z₁ * (hu₁.unit⁻¹ : Sˣ)) := by ring
          _ = x₂ * z₁ * (z₂ * (hu₂.unit⁻¹ : Sˣ)) := by rw [hxz, hu₁.mul_val_inv, hu₂.mul_val_inv]
          _ = (x₂ * (hu₂.unit⁻¹ : Sˣ)) * (z₁ * z₂) := by ring
      exact (hu₁.mul hu₂).mul_right_cancel h
    · simp only [projPtHom, projPtZHom, liftAffZ_y]
      dsimp only [coord] at hu₁ hu₂
      have h : (y₁ * (hu₁.unit⁻¹ : Sˣ)) * (z₁ * z₂) = (y₂ * (hu₂.unit⁻¹ : Sˣ)) * (z₁ * z₂) := by
        calc (y₁ * (hu₁.unit⁻¹ : Sˣ)) * (z₁ * z₂)
            = y₁ * z₂ * (z₁ * (hu₁.unit⁻¹ : Sˣ)) := by ring
          _ = y₂ * z₁ * (z₂ * (hu₂.unit⁻¹ : Sˣ)) := by rw [hyz, hu₁.mul_val_inv, hu₂.mul_val_inv]
          _ = (y₂ * (hu₂.unit⁻¹ : Sˣ)) * (z₁ * z₂) := by ring
      exact (hu₁.mul hu₂).mul_right_cancel h
  · exact projPt_eq_of_proportional_01 hc₁ hc₂ hu₁ hu₂ hxy hxz hyz
  · exact (projPt_eq_of_proportional_01 hc₂ hc₁ hu₂ hu₁ hxy.symm hxz.symm hyz.symm).symm
  · dsimp only [projPt]; congr 2; apply CommRingCat.hom_ext; apply congrArg AlgHom.toRingHom
    apply affYRing_hom_ext
    · simp only [projPtHom, projPtYHom, liftAffY_u]
      dsimp only [coord] at hu₁ hu₂
      have h : (x₁ * (hu₁.unit⁻¹ : Sˣ)) * (y₁ * y₂) = (x₂ * (hu₂.unit⁻¹ : Sˣ)) * (y₁ * y₂) := by
        calc (x₁ * (hu₁.unit⁻¹ : Sˣ)) * (y₁ * y₂)
            = x₁ * y₂ * (y₁ * (hu₁.unit⁻¹ : Sˣ)) := by ring
          _ = x₂ * y₁ * (y₂ * (hu₂.unit⁻¹ : Sˣ)) := by rw [hxy, hu₁.mul_val_inv, hu₂.mul_val_inv]
          _ = (x₂ * (hu₂.unit⁻¹ : Sˣ)) * (y₁ * y₂) := by ring
      exact (hu₁.mul hu₂).mul_right_cancel h
    · simp only [projPtHom, projPtYHom, liftAffY_w]
      dsimp only [coord] at hu₁ hu₂
      have h : (z₁ * (hu₁.unit⁻¹ : Sˣ)) * (y₁ * y₂) = (z₂ * (hu₂.unit⁻¹ : Sˣ)) * (y₁ * y₂) := by
        calc (z₁ * (hu₁.unit⁻¹ : Sˣ)) * (y₁ * y₂)
            = y₂ * z₁ * (y₁ * (hu₁.unit⁻¹ : Sˣ)) := by ring
          _ = y₁ * z₂ * (y₂ * (hu₂.unit⁻¹ : Sˣ)) := by rw [hyz, hu₁.mul_val_inv, hu₂.mul_val_inv]
          _ = (z₂ * (hu₂.unit⁻¹ : Sˣ)) * (y₁ * y₂) := by ring
      exact (hu₁.mul hu₂).mul_right_cancel h

lemma exists_unit_of_projPt_eq {S : Type u} [CommRing S] [Algebra K S]
    (s₁ s₂ : Fin 2) {x₁ y₁ z₁ x₂ y₂ z₂ : S}
    (hc₁ : curveEq x₁ y₁ z₁ = 0) (hc₂ : curveEq x₂ y₂ z₂ = 0)
    (hu₁ : IsUnit (coord s₁ x₁ y₁ z₁)) (hu₂ : IsUnit (coord s₂ x₂ y₂ z₂))
    (heq : projPt s₁ x₁ y₁ z₁ hc₁ hu₁ = projPt s₂ x₂ y₂ z₂ hc₂ hu₂) :
    ∃ u : Sˣ, x₂ = u * x₁ ∧ y₂ = u * y₁ ∧ z₂ = u * z₁ := by
  have h00 : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : S}
      (ha₁ : curveEq a₁ b₁ c₁ = 0) (ha₂ : curveEq a₂ b₂ c₂ = 0)
      (hz₁ : IsUnit c₁) (hz₂ : IsUnit c₂)
      (h : projPt 0 a₁ b₁ c₁ ha₁ hz₁ = projPt 0 a₂ b₂ c₂ ha₂ hz₂),
      ∃ u : Sˣ, a₂ = u * a₁ ∧ b₂ = u * b₁ ∧ c₂ = u * c₁ := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ ha₁ ha₂ hz₁ hz₂ h
    dsimp only [projPt, chart] at h
    have hm := (cancel_mono chartZ).mp h
    have hring : (projPtZHom a₁ b₁ c₁ ha₁ hz₁).toRingHom =
        (projPtZHom a₂ b₂ c₂ ha₂ hz₂).toRingHom :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective hm)
    have hx : a₁ * (hz₁.unit⁻¹ : Sˣ) = a₂ * (hz₂.unit⁻¹ : Sˣ) := by
      have := RingHom.congr_fun hring (xAffZ K); simpa [projPtZHom] using this
    have hy : b₁ * (hz₁.unit⁻¹ : Sˣ) = b₂ * (hz₂.unit⁻¹ : Sˣ) := by
      have := RingHom.congr_fun hring (yAffZ K); simpa [projPtZHom] using this
    refine ⟨hz₂.unit * hz₁.unit⁻¹, ?_, ?_, ?_⟩
    · calc a₂ = a₂ * (hz₂.unit⁻¹ : Sˣ) * c₂ := by rw [mul_assoc, mul_comm _ c₂, hz₂.mul_val_inv, mul_one]
        _ = (a₁ * (hz₁.unit⁻¹ : Sˣ)) * c₂ := by rw [hx]
        _ = ((hz₂.unit * hz₁.unit⁻¹ : Sˣ) : S) * a₁ := by simp only [Units.val_mul, IsUnit.unit_spec]; ring
    · calc b₂ = b₂ * (hz₂.unit⁻¹ : Sˣ) * c₂ := by rw [mul_assoc, mul_comm _ c₂, hz₂.mul_val_inv, mul_one]
        _ = (b₁ * (hz₁.unit⁻¹ : Sˣ)) * c₂ := by rw [hy]
        _ = ((hz₂.unit * hz₁.unit⁻¹ : Sˣ) : S) * b₁ := by simp only [Units.val_mul, IsUnit.unit_spec]; ring
    · calc c₂ = c₂ * ((hz₁.unit⁻¹ : Sˣ) * c₁) := by rw [mul_comm _ c₁, hz₁.mul_val_inv, mul_one]
        _ = ((hz₂.unit * hz₁.unit⁻¹ : Sˣ) : S) * c₁ := by simp only [Units.val_mul, IsUnit.unit_spec]; ring
  have h11 : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : S}
      (ha₁ : curveEq a₁ b₁ c₁ = 0) (ha₂ : curveEq a₂ b₂ c₂ = 0)
      (hy₁ : IsUnit b₁) (hy₂ : IsUnit b₂)
      (h : projPt 1 a₁ b₁ c₁ ha₁ hy₁ = projPt 1 a₂ b₂ c₂ ha₂ hy₂),
      ∃ u : Sˣ, a₂ = u * a₁ ∧ b₂ = u * b₁ ∧ c₂ = u * c₁ := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ ha₁ ha₂ hy₁ hy₂ h
    dsimp only [projPt, chart] at h
    have hm := (cancel_mono chartY).mp h
    have hring : (projPtYHom a₁ b₁ c₁ ha₁ hy₁).toRingHom =
        (projPtYHom a₂ b₂ c₂ ha₂ hy₂).toRingHom :=
      congrArg CommRingCat.Hom.hom (Spec.map_injective hm)
    have hx : a₁ * (hy₁.unit⁻¹ : Sˣ) = a₂ * (hy₂.unit⁻¹ : Sˣ) := by
      have := RingHom.congr_fun hring (uAffY K); simpa [projPtYHom] using this
    have hz : c₁ * (hy₁.unit⁻¹ : Sˣ) = c₂ * (hy₂.unit⁻¹ : Sˣ) := by
      have := RingHom.congr_fun hring (wAffY K); simpa [projPtYHom] using this
    refine ⟨hy₂.unit * hy₁.unit⁻¹, ?_, ?_, ?_⟩
    · calc a₂ = a₂ * (hy₂.unit⁻¹ : Sˣ) * b₂ := by rw [mul_assoc, mul_comm _ b₂, hy₂.mul_val_inv, mul_one]
        _ = (a₁ * (hy₁.unit⁻¹ : Sˣ)) * b₂ := by rw [hx]
        _ = ((hy₂.unit * hy₁.unit⁻¹ : Sˣ) : S) * a₁ := by simp only [Units.val_mul, IsUnit.unit_spec]; ring
    · calc b₂ = b₂ * ((hy₁.unit⁻¹ : Sˣ) * b₁) := by rw [mul_comm _ b₁, hy₁.mul_val_inv, mul_one]
        _ = ((hy₂.unit * hy₁.unit⁻¹ : Sˣ) : S) * b₁ := by simp only [Units.val_mul, IsUnit.unit_spec]; ring
    · calc c₂ = c₂ * (hy₂.unit⁻¹ : Sˣ) * b₂ := by rw [mul_assoc, mul_comm _ b₂, hy₂.mul_val_inv, mul_one]
        _ = (c₁ * (hy₁.unit⁻¹ : Sˣ)) * b₂ := by rw [hz]
        _ = ((hy₂.unit * hy₁.unit⁻¹ : Sˣ) : S) * c₁ := by simp only [Units.val_mul, IsUnit.unit_spec]; ring
  have h01_yunit : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : S}
      (ha₁ : curveEq a₁ b₁ c₁ = 0) (ha₂ : curveEq a₂ b₂ c₂ = 0)
      (hz₁ : IsUnit c₁) (hy₂ : IsUnit b₂)
      (h : projPt 0 a₁ b₁ c₁ ha₁ hz₁ = projPt 1 a₂ b₂ c₂ ha₂ hy₂), IsUnit b₁ := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ ha₁ ha₂ hz₁ hy₂ h
    have hyinv : IsUnit (b₁ * (hz₁.unit⁻¹ : Sˣ)) := isUnit_of_mem_all_primes fun p => by
      have hmem : projPt 1 a₂ b₂ c₂ ha₂ hy₂ p ∈ Proj.basicOpen (curveGrading K) (yHom K) := by
        rw [← opensRange_chartY]; exact ⟨_, rfl⟩
      rw [← h] at hmem
      have hpre : Spec.map (CommRingCat.ofHom (projPtZHom a₁ b₁ c₁ ha₁ hz₁).toRingHom) p ∈
          chartZ ⁻¹ᵁ Proj.basicOpen (curveGrading K) (yHom K) := hmem
      rw [chartZ_preimage_basicOpen_y] at hpre
      change yAffZ K ∉ (Spec.map (CommRingCat.ofHom (projPtZHom a₁ b₁ c₁ ha₁ hz₁).toRingHom) p).asIdeal at hpre
      change projPtZHom a₁ b₁ c₁ ha₁ hz₁ (yAffZ K) ∉ p.asIdeal at hpre
      rwa [projPtZHom, liftAffZ_y] at hpre
    have : b₁ = (b₁ * (hz₁.unit⁻¹ : Sˣ)) * c₁ := by
      rw [mul_assoc, mul_comm _ c₁, hz₁.mul_val_inv, mul_one]
    rw [this]; exact hyinv.mul hz₁
  fin_cases s₁ <;> fin_cases s₂
  · exact h00 hc₁ hc₂ hu₁ hu₂ heq
  · have hy₁ : IsUnit y₁ := h01_yunit hc₁ hc₂ hu₁ hu₂ heq
    have hsw : projPt 1 x₁ y₁ z₁ hc₁ hy₁ = projPt 1 x₂ y₂ z₂ hc₂ hu₂ :=
      (projPt_eq_of_proportional 1 0 hc₁ hc₁ hy₁ hu₁ (by ring) (by ring) (by ring)).trans heq
    exact h11 hc₁ hc₂ hy₁ hu₂ hsw
  · have hy₂ : IsUnit y₂ := h01_yunit hc₂ hc₁ hu₂ hu₁ heq.symm
    have hsw : projPt 1 x₁ y₁ z₁ hc₁ hu₁ = projPt 1 x₂ y₂ z₂ hc₂ hy₂ :=
      heq.trans (projPt_eq_of_proportional 0 1 hc₂ hc₂ hu₂ hy₂ (by ring) (by ring) (by ring))
    exact h11 hc₁ hc₂ hu₁ hy₂ hsw
  · exact h11 hc₁ hc₂ hu₁ hu₂ heq

private lemma spec_three_comp_eq {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] (f₁ : A →+* B) (f₂ : B →+* C) (f₃ : C →+* D) (g₁ : A →+* C) (g₂ : C →+* D)
    (h : f₃.comp (f₂.comp f₁) = g₂.comp g₁) (X : Scheme.{u}) (ι : Spec (.of A) ⟶ X) :
    Spec.map (CommRingCat.ofHom f₃) ≫ Spec.map (CommRingCat.ofHom f₂) ≫
      Spec.map (CommRingCat.ofHom f₁) ≫ ι =
    Spec.map (CommRingCat.ofHom g₂) ≫ Spec.map (CommRingCat.ofHom g₁) ≫ ι := by
  have hl := (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ι)
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Spec.map (CommRingCat.ofHom f₁))
          (spec_comp_spec_eq f₂ f₃ (f₃.comp f₂) rfl)).trans
          (spec_comp_spec_eq f₁ (f₃.comp f₂) (f₃.comp (f₂.comp f₁)) (RingHom.ext fun _ => rfl)))))
  have hr := (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ι) (spec_comp_spec_eq g₁ g₂ (g₂.comp g₁) rfl))
  exact hl.trans ((congrArg (fun k => Spec.map (CommRingCat.ofHom k) ≫ ι) h).trans hr.symm)

set_option maxHeartbeats 800000 in
lemma projPt_comp_inv {S : Type u} [CommRing S] [Algebra K S]
    (s : Fin 2) (x y z : S) (hc : curveEq x y z = 0) (hu : IsUnit (coord s x y z)) :
    projPt s x y z hc hu ≫ inv.left =
      projPt s x (-y) z
        (by dsimp only [curveEq] at hc ⊢; linear_combination hc)
        (by match s with | ⟨0, _⟩ => exact hu | ⟨1, _⟩ => exact hu.neg) := by
  have hzK := zHom_mem K; have hyK := yHom_mem K
  let hc_neg : curveEq x (-y) z = 0 := by dsimp only [curveEq] at hc ⊢; linear_combination hc
  change _ = projPt s x (-y) z hc_neg (by match s with | ⟨0, _⟩ => exact hu | ⟨1, _⟩ => exact hu.neg)
  match s with
  | ⟨0, _⟩ =>
    dsimp only [projPt, chart, Curve.inv]
    change Spec.map (CommRingCat.ofHom (projPtZHom x y z hc hu).toRingHom) ≫
        Spec.map (affZEquivAwayZ K).symm.toRingEquiv.toCommRingCatIso.hom ≫
        Proj.awayι (curveGrading K) (zHom K) hzK Nat.one_pos ≫
        Proj.map invGradedHom invGradedHom_irrelevant = _
    have hinv_z : invGradedHom (zHom K) = zHom K :=
      liftCurve_z K (xHom K) (-yHom K) (zHom K) (by linear_combination curveEq_hom K)
    have hmul_z : zHom K = invGradedHom (zHom K) * 1 := by
      rw [hinv_z, mul_one]
    let mId := HomogeneousLocalization.awayMap (curveGrading K) (f := invGradedHom (zHom K))
      (g := 1) (SetLike.one_mem_graded _) hmul_z
    have hmId_ι : Spec.map (CommRingCat.ofHom mId) ≫
        Proj.awayι (curveGrading K) (invGradedHom (zHom K)) (invGradedHom.map_mem hzK) Nat.one_pos =
        Proj.awayι (curveGrading K) (zHom K) hzK Nat.one_pos :=
      Proj.SpecMap_awayMap_awayι (curveGrading K) (invGradedHom.map_mem hzK) Nat.one_pos
        (SetLike.one_mem_graded _) hmul_z
    have hz_map : Proj.awayι (curveGrading K) (zHom K) hzK Nat.one_pos ≫
        Proj.map invGradedHom invGradedHom_irrelevant =
        Spec.map (CommRingCat.ofHom (mId.comp
          (HomogeneousLocalization.Away.map invGradedHom (zHom K)))) ≫
          Proj.awayι (curveGrading K) (zHom K) hzK Nat.one_pos := by
      calc Proj.awayι (curveGrading K) (zHom K) hzK Nat.one_pos ≫
            Proj.map invGradedHom invGradedHom_irrelevant
          = (Spec.map (CommRingCat.ofHom mId) ≫
              Proj.awayι (curveGrading K) (invGradedHom (zHom K))
                (invGradedHom.map_mem hzK) Nat.one_pos) ≫
              Proj.map invGradedHom invGradedHom_irrelevant := by rw [hmId_ι]
        _ = Spec.map (CommRingCat.ofHom mId) ≫
              (Proj.awayι (curveGrading K) (invGradedHom (zHom K))
                (invGradedHom.map_mem hzK) Nat.one_pos ≫
                Proj.map invGradedHom invGradedHom_irrelevant) := Category.assoc _ _ _
        _ = Spec.map (CommRingCat.ofHom mId) ≫
              (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map invGradedHom (zHom K))) ≫
                Proj.awayι (curveGrading K) (zHom K) hzK Nat.one_pos) := by
              rw [Proj.awayι_comp_map invGradedHom invGradedHom_irrelevant Nat.one_pos (zHom K) hzK]
        _ = (Spec.map (CommRingCat.ofHom mId) ≫
              Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map invGradedHom (zHom K)))) ≫
              Proj.awayι (curveGrading K) (zHom K) hzK Nat.one_pos := (Category.assoc _ _ _).symm
        _ = _ := by rw [← Spec.map_comp]; rfl
    rw [hz_map, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    change Spec.map _ ≫ Proj.awayι (curveGrading K) (zHom K) hzK Nat.one_pos =
      Spec.map (CommRingCat.ofHom (projPtZHom x (-y) z hc_neg hu).toRingHom) ≫
        Spec.map (affZEquivAwayZ K).symm.toRingEquiv.toCommRingCatIso.hom ≫
        Proj.awayι (curveGrading K) (zHom K) hzK Nat.one_pos
    rw [← Spec.map_comp_assoc]
    congr 2; apply CommRingCat.hom_ext
    ext b
    obtain ⟨a, rfl⟩ := (affZEquivAwayZ K).surjective b
    have hf : ∀ (t : affZRing K),
        (projPtZHom x y z hc hu) ((affZEquivAwayZ K).symm
          (mId (HomogeneousLocalization.Away.map invGradedHom (zHom K) (affZEquivAwayZ K t)))) =
        (projPtZHom x (-y) z hc_neg hu) ((affZEquivAwayZ K).symm (affZEquivAwayZ K t)) := by
      let f1 : affZRing K →ₐ[K] S := {
        toRingHom := (projPtZHom x y z hc hu).toRingHom.comp
          ((affZEquivAwayZ K).symm.toRingHom.comp
            ((mId.comp (HomogeneousLocalization.Away.map invGradedHom (zHom K))).comp
              (affZEquivAwayZ K).toRingHom))
        commutes' := fun c => by
          have hc0 : algebraMap K (curveRing K) c ∈ curveGrading K 0 :=
            (curveGrading_zero_eq_range K _).mpr ⟨c, rfl⟩
          have hz_eq : mId (HomogeneousLocalization.Away.map invGradedHom (zHom K)
              (affZEquivAwayZ K (algebraMap K _ c))) = affZEquivAwayZ K (algebraMap K _ c) := by
            rw [(affZEquivAwayZ K).commutes]
            apply HomogeneousLocalization.val_injective (Submonoid.powers (zHom K))
            have he : HomogeneousLocalization.fromZeroRingHom (curveGrading K)
                (Submonoid.powers (zHom K)) ⟨algebraMap K _ c, hc0⟩ =
                HomogeneousLocalization.Away.mk (curveGrading K) hzK 0 (algebraMap K _ c) hc0 := by
              apply HomogeneousLocalization.val_injective (Submonoid.powers (zHom K))
              change (HomogeneousLocalization.mk
                  ⟨0, ⟨algebraMap K _ c, hc0⟩, ⟨1, SetLike.one_mem_graded _⟩, Submonoid.one_mem _⟩).val = _
              rw [HomogeneousLocalization.val_mk (𝒜 := curveGrading K),
                HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk (𝒜 := curveGrading K)]
              congr 1
            change (mId (HomogeneousLocalization.Away.map invGradedHom (zHom K)
              (HomogeneousLocalization.fromZeroRingHom _ _ ⟨algebraMap K _ c, hc0⟩))).val = _
            rw [he, HomogeneousLocalization.Away.map_mk]
            change (mId (HomogeneousLocalization.mk
                ⟨0 • 1, ⟨invGradedHom (algebraMap K _ c), _⟩, ⟨invGradedHom (zHom K) ^ 0, _⟩, _⟩)).val =
              (HomogeneousLocalization.Away.mk (curveGrading K) hzK 0 (algebraMap K _ c) hc0).val
            rw [HomogeneousLocalization.val_awayMap_mk,
              HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk (𝒜 := curveGrading K)]
            exact congrArg₂ Localization.mk
              (by simp [show invGradedHom (algebraMap K (curveRing K) c) =
                  algebraMap K (curveRing K) c from invAlgHom.commutes c])
              (Subtype.ext (by simp [pow_zero]))
          change projPtZHom x y z hc hu ((affZEquivAwayZ K).symm
            (mId (HomogeneousLocalization.Away.map invGradedHom (zHom K)
              (affZEquivAwayZ K (algebraMap K _ c))))) = algebraMap K S c
          rw [hz_eq, AlgEquiv.symm_apply_apply]
          exact (projPtZHom x y z hc hu).commutes c }
      have h12 : f1 = projPtZHom x (-y) z hc_neg hu := by
        apply affZRing_hom_ext
        · change projPtZHom x y z hc hu ((affZEquivAwayZ K).symm
            (mId (HomogeneousLocalization.Away.map invGradedHom (zHom K) (affZToAwayZ K (xAffZ K))))) = _
          rw [affZToAwayZ, liftAffZ_x,
            show mkAway K (zHom K) hzK 1 (xHom K) (xHom_mem K) =
              HomogeneousLocalization.Away.mk (curveGrading K) hzK 1 (xHom K) (xHom_mem K) from rfl,
            HomogeneousLocalization.Away.map_mk]
          have heq : mId (HomogeneousLocalization.Away.mk (curveGrading K) (by rw [hinv_z]; exact hzK)
              1 (invGradedHom (xHom K)) (by simpa using invGradedHom.map_mem (xHom_mem K))) =
              affZToAwayZ K (xAffZ K) := by
            apply HomogeneousLocalization.val_injective (Submonoid.powers (zHom K))
            rw [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_awayMap_mk,
              affZToAwayZ, liftAffZ_x, mkAway_val]
            exact congrArg₂ Localization.mk
              (by simp [show invGradedHom (xHom K) = xHom K from liftCurve_x K (xHom K) (-yHom K) (zHom K) (by linear_combination curveEq_hom K)])
              (Subtype.ext (by simp))
          change projPtZHom x y z hc hu ((affZEquivAwayZ K).symm (mId _)) = _
          rw [heq, show affZToAwayZ K (xAffZ K) = affZEquivAwayZ K (xAffZ K) from rfl,
            AlgEquiv.symm_apply_apply]
          change liftAffZ K _ _ _ (xAffZ K) = liftAffZ K _ _ _ (xAffZ K)
          rw [liftAffZ_x, liftAffZ_x]
        · change projPtZHom x y z hc hu ((affZEquivAwayZ K).symm
            (mId (HomogeneousLocalization.Away.map invGradedHom (zHom K) (affZToAwayZ K (yAffZ K))))) = _
          rw [affZToAwayZ, liftAffZ_y,
            show mkAway K (zHom K) hzK 1 (yHom K) (yHom_mem K) =
              HomogeneousLocalization.Away.mk (curveGrading K) hzK 1 (yHom K) (yHom_mem K) from rfl,
            HomogeneousLocalization.Away.map_mk]
          have heq : mId (HomogeneousLocalization.Away.mk (curveGrading K) (by rw [hinv_z]; exact hzK)
              1 (invGradedHom (yHom K)) (by simpa using invGradedHom.map_mem (yHom_mem K))) =
              affZToAwayZ K (-yAffZ K) := by
            apply HomogeneousLocalization.val_injective (Submonoid.powers (zHom K))
            rw [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_awayMap_mk,
              map_neg, HomogeneousLocalization.val_neg, affZToAwayZ, liftAffZ_y, mkAway_val,
              Localization.neg_mk]
            exact congrArg₂ Localization.mk
              (by simp [show invGradedHom (yHom K) = -yHom K from liftCurve_y K (xHom K) (-yHom K) (zHom K) (by linear_combination curveEq_hom K)])
              (Subtype.ext (by simp))
          change projPtZHom x y z hc hu ((affZEquivAwayZ K).symm (mId _)) = _
          rw [heq, show affZToAwayZ K (-yAffZ K) = affZEquivAwayZ K (-yAffZ K) from rfl,
            AlgEquiv.symm_apply_apply, map_neg]
          change -(liftAffZ K _ _ _ (yAffZ K)) = liftAffZ K _ _ _ (yAffZ K)
          rw [liftAffZ_y, liftAffZ_y, neg_mul]
      exact fun t => by rw [AlgEquiv.symm_apply_apply]; exact AlgHom.congr_fun h12 t
    exact hf a
  | ⟨1, _⟩ =>
    dsimp only [projPt, chart, Curve.inv]
    have hinv_y : invGradedHom (yHom K) = -yHom K :=
      liftCurve_y K (xHom K) (-yHom K) (zHom K) (by linear_combination curveEq_hom K)
    have hny_mem : -yHom K ∈ curveGrading K 1 := Submodule.neg_mem _ hyK
    have hneg1_mem : (-1 : curveRing K) ∈ curveGrading K 0 :=
      Submodule.neg_mem _ (SetLike.one_mem_graded _)
    let mNeg := HomogeneousLocalization.awayMap (curveGrading K) (f := invGradedHom (yHom K))
      (g := -1) hneg1_mem (by rw [hinv_y]; ring : yHom K = invGradedHom (yHom K) * (-1))
    have hneg_ι : Spec.map (CommRingCat.ofHom mNeg) ≫
        Proj.awayι (curveGrading K) (invGradedHom (yHom K)) (invGradedHom.map_mem hyK) Nat.one_pos =
        Proj.awayι (curveGrading K) (yHom K) hyK Nat.one_pos :=
      Proj.SpecMap_awayMap_awayι (curveGrading K) (invGradedHom.map_mem hyK) Nat.one_pos hneg1_mem
        (by rw [hinv_y]; ring : yHom K = invGradedHom (yHom K) * (-1))
    have hstep := Proj.awayι_comp_map invGradedHom invGradedHom_irrelevant Nat.one_pos (yHom K) hyK
    have hy_map : Proj.awayι (curveGrading K) (yHom K) hyK Nat.one_pos ≫
        Proj.map invGradedHom invGradedHom_irrelevant =
        Spec.map (CommRingCat.ofHom (mNeg.comp
          (HomogeneousLocalization.Away.map invGradedHom (yHom K)))) ≫
          Proj.awayι (curveGrading K) (yHom K) hyK Nat.one_pos :=
      (congrArg (· ≫ Proj.map invGradedHom invGradedHom_irrelevant) hneg_ι.symm).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (Spec.map (CommRingCat.ofHom mNeg) ≫ ·) hstep).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ Proj.awayι (curveGrading K) (yHom K) hyK Nat.one_pos)
                (spec_comp_spec_eq _ _ _ (RingHom.ext fun _ => rfl))))))
    change Spec.map (CommRingCat.ofHom (projPtYHom x y z hc hu).toRingHom) ≫
        Spec.map (affYEquivAwayY K).symm.toRingEquiv.toCommRingCatIso.hom ≫
        Proj.awayι (curveGrading K) (yHom K) hyK Nat.one_pos ≫
        Proj.map invGradedHom invGradedHom_irrelevant =
      Spec.map (CommRingCat.ofHom (projPtYHom x (-y) z hc_neg hu.neg).toRingHom) ≫
        Spec.map (affYEquivAwayY K).symm.toRingEquiv.toCommRingCatIso.hom ≫
        Proj.awayι (curveGrading K) (yHom K) hyK Nat.one_pos
    have hneg_inv : (((hu.neg).unit⁻¹ : Sˣ) : S) = -((hu.unit⁻¹ : Sˣ) : S) := by
      have h1 : (-y) * (-((hu.unit⁻¹ : Sˣ) : S)) = 1 := by
        rw [neg_mul_neg]; exact hu.mul_val_inv
      have hmul : -y * (((hu.neg).unit⁻¹ : Sˣ) : S) = 1 := hu.neg.mul_val_inv
      calc (((hu.neg).unit⁻¹ : Sˣ) : S)
          = (((hu.neg).unit⁻¹ : Sˣ) : S) * ((-y) * (-((hu.unit⁻¹ : Sˣ) : S))) := by
              rw [h1, mul_one]
        _ = (-y * (((hu.neg).unit⁻¹ : Sˣ) : S)) * (-((hu.unit⁻¹ : Sˣ) : S)) := by ring
        _ = -((hu.unit⁻¹ : Sˣ) : S) := by rw [hmul, one_mul]
    have haux : ∀ (eY : affYRing K ≃ₐ[K] HomogeneousLocalization.Away (curveGrading K) (yHom K)),
        eY (uAffY K) = mkAway K (yHom K) hyK 1 (xHom K) (xHom_mem K) →
        eY (wAffY K) = mkAway K (yHom K) hyK 1 (zHom K) (zHom_mem K) →
        Spec.map (CommRingCat.ofHom (projPtYHom x y z hc hu).toRingHom) ≫
          Spec.map eY.symm.toRingEquiv.toCommRingCatIso.hom ≫
          Proj.awayι (curveGrading K) (yHom K) hyK Nat.one_pos ≫
          Proj.map invGradedHom invGradedHom_irrelevant =
        Spec.map (CommRingCat.ofHom (projPtYHom x (-y) z hc_neg hu.neg).toRingHom) ≫
          Spec.map eY.symm.toRingEquiv.toCommRingCatIso.hom ≫
          Proj.awayι (curveGrading K) (yHom K) hyK Nat.one_pos := by
      intro eY heY_u heY_w
      have htoHom : ∀ {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B),
          e.toCommRingCatIso.hom = CommRingCat.ofHom e.toRingHom :=
        fun _ => CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
      let m := mNeg.comp (HomogeneousLocalization.Away.map invGradedHom (yHom K))
      refine (congrArg (Spec.map (CommRingCat.ofHom (projPtYHom x y z hc hu).toRingHom) ≫ ·)
        (congrArg (Spec.map eY.symm.toRingEquiv.toCommRingCatIso.hom ≫ ·) hy_map)).trans ?_
      rw [htoHom eY.symm.toRingEquiv]
      refine spec_three_comp_eq m eY.symm.toRingHom (projPtYHom x y z hc hu).toRingHom
        eY.symm.toRingHom (projPtYHom x (-y) z hc_neg hu.neg).toRingHom
        (RingHom.ext fun b => ?_)
        E (Proj.awayι (curveGrading K) (yHom K) hyK Nat.one_pos)
      obtain ⟨a, rfl⟩ := eY.surjective b
      let f1 : affYRing K →ₐ[K] S := {
        toRingHom := (projPtYHom x y z hc hu).toRingHom.comp
          (eY.symm.toRingHom.comp (m.comp eY.toRingHom))
        commutes' := fun c => by
          have hz_eq : m (eY (algebraMap K _ c)) = eY (algebraMap K _ c) := by
            rw [eY.commutes]
            apply HomogeneousLocalization.val_injective (Submonoid.powers (yHom K))
            have hc0 : algebraMap K (curveRing K) c ∈ curveGrading K 0 :=
              (curveGrading_zero_eq_range K _).mpr ⟨c, rfl⟩
            have he : HomogeneousLocalization.fromZeroRingHom (curveGrading K)
                (Submonoid.powers (yHom K)) ⟨algebraMap K _ c, hc0⟩ =
                HomogeneousLocalization.Away.mk (curveGrading K) hyK 0 (algebraMap K _ c) hc0 := by
              apply HomogeneousLocalization.val_injective (Submonoid.powers (yHom K))
              change (HomogeneousLocalization.mk
                  ⟨0, ⟨algebraMap K _ c, hc0⟩, ⟨1, SetLike.one_mem_graded _⟩, Submonoid.one_mem _⟩).val = _
              rw [HomogeneousLocalization.val_mk (𝒜 := curveGrading K),
                HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk (𝒜 := curveGrading K)]
              congr 1
            change (mNeg (HomogeneousLocalization.Away.map invGradedHom (yHom K)
              (HomogeneousLocalization.fromZeroRingHom _ _ ⟨algebraMap K _ c, hc0⟩))).val = _
            rw [he, HomogeneousLocalization.Away.map_mk]
            change (mNeg (HomogeneousLocalization.mk
                ⟨0 • 1, ⟨invGradedHom (algebraMap K _ c), _⟩, ⟨invGradedHom (yHom K) ^ 0, _⟩, _⟩)).val =
              (HomogeneousLocalization.Away.mk (curveGrading K) hyK 0 (algebraMap K _ c) hc0).val
            rw [HomogeneousLocalization.val_awayMap_mk,
              HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk (𝒜 := curveGrading K)]
            refine congrArg₂ Localization.mk ?_ (Subtype.ext ?_)
            · simp [show invGradedHom (algebraMap K (curveRing K) c) =
                algebraMap K (curveRing K) c from invAlgHom.commutes c]
            · simp [pow_zero]
          change projPtYHom x y z hc hu (eY.symm (m (eY (algebraMap K _ c)))) = _
          rw [hz_eq, AlgEquiv.symm_apply_apply]
          exact (projPtYHom x y z hc hu).commutes c }
      have h12 : f1 = projPtYHom x (-y) z hc_neg hu.neg := by
        apply affYRing_hom_ext
        · change projPtYHom x y z hc hu (eY.symm (m (eY (uAffY K)))) = _
          rw [heY_u,
            show mkAway K (yHom K) hyK 1 (xHom K) (xHom_mem K) =
              HomogeneousLocalization.Away.mk (curveGrading K) hyK 1 (xHom K) (xHom_mem K) from rfl,
            show m _ = mNeg (HomogeneousLocalization.Away.map invGradedHom (yHom K) _) from rfl,
            HomogeneousLocalization.Away.map_mk]
          have heq : mNeg (HomogeneousLocalization.Away.mk (curveGrading K) (by rw [hinv_y]; exact hny_mem)
              1 (invGradedHom (xHom K)) (by simpa using invGradedHom.map_mem (xHom_mem K))) =
              eY (-uAffY K) := by
            rw [map_neg, heY_u]
            apply HomogeneousLocalization.val_injective (Submonoid.powers (yHom K))
            rw [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_awayMap_mk,
              HomogeneousLocalization.val_neg, mkAway_val, Localization.neg_mk]
            refine congrArg₂ Localization.mk ?_ (Subtype.ext ?_)
            · have hx : invGradedHom (xHom K) = xHom K :=
                liftCurve_x K (xHom K) (-yHom K) (zHom K) (by linear_combination curveEq_hom K)
              exact (congrArg (· * (-1) ^ 1) hx).trans (by ring)
            · simp [hinv_y]
          rw [heq, AlgEquiv.symm_apply_apply, map_neg]
          change -(liftAffY K _ _ _ (uAffY K)) = liftAffY K _ _ _ (uAffY K)
          rw [liftAffY_u, liftAffY_u]
          have hinv_eq : ∀ (hn : IsUnit (coord ⟨1, by decide⟩ x (-y) z)),
              ((hn.unit⁻¹ : Sˣ) : S) = -((hu.unit⁻¹ : Sˣ) : S) := fun hn => by
            have h1 : (-y) * (-((hu.unit⁻¹ : Sˣ) : S)) = 1 := by
              rw [neg_mul_neg]; exact hu.mul_val_inv
            have hmul : -y * ((hn.unit⁻¹ : Sˣ) : S) = 1 := hn.mul_val_inv
            calc ((hn.unit⁻¹ : Sˣ) : S)
                = ((hn.unit⁻¹ : Sˣ) : S) * ((-y) * (-((hu.unit⁻¹ : Sˣ) : S))) := by rw [h1, mul_one]
              _ = (-y * ((hn.unit⁻¹ : Sˣ) : S)) * (-((hu.unit⁻¹ : Sˣ) : S)) := by ring
              _ = -((hu.unit⁻¹ : Sˣ) : S) := by rw [hmul, one_mul]
          refine (by ring : -(x * ((hu.unit⁻¹ : Sˣ) : S)) = x * -((hu.unit⁻¹ : Sˣ) : S)).trans ?_
          exact congrArg (x * ·) (hinv_eq _).symm
        · change projPtYHom x y z hc hu (eY.symm (m (eY (wAffY K)))) = _
          rw [heY_w,
            show mkAway K (yHom K) hyK 1 (zHom K) (zHom_mem K) =
              HomogeneousLocalization.Away.mk (curveGrading K) hyK 1 (zHom K) (zHom_mem K) from rfl,
            show m _ = mNeg (HomogeneousLocalization.Away.map invGradedHom (yHom K) _) from rfl,
            HomogeneousLocalization.Away.map_mk]
          have heq : mNeg (HomogeneousLocalization.Away.mk (curveGrading K) (by rw [hinv_y]; exact hny_mem)
              1 (invGradedHom (zHom K)) (by simpa using invGradedHom.map_mem (zHom_mem K))) =
              eY (-wAffY K) := by
            rw [map_neg, heY_w]
            apply HomogeneousLocalization.val_injective (Submonoid.powers (yHom K))
            rw [HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_awayMap_mk,
              HomogeneousLocalization.val_neg, mkAway_val, Localization.neg_mk]
            refine congrArg₂ Localization.mk ?_ (Subtype.ext ?_)
            · have hz : invGradedHom (zHom K) = zHom K :=
                liftCurve_z K (xHom K) (-yHom K) (zHom K) (by linear_combination curveEq_hom K)
              exact (congrArg (· * (-1) ^ 1) hz).trans (by ring)
            · simp [hinv_y]
          rw [heq, AlgEquiv.symm_apply_apply, map_neg]
          change -(liftAffY K _ _ _ (wAffY K)) = liftAffY K _ _ _ (wAffY K)
          rw [liftAffY_w, liftAffY_w]
          have hinv_eq : ∀ (hn : IsUnit (coord ⟨1, by decide⟩ x (-y) z)),
              ((hn.unit⁻¹ : Sˣ) : S) = -((hu.unit⁻¹ : Sˣ) : S) := fun hn => by
            have h1 : (-y) * (-((hu.unit⁻¹ : Sˣ) : S)) = 1 := by
              rw [neg_mul_neg]; exact hu.mul_val_inv
            have hmul : -y * ((hn.unit⁻¹ : Sˣ) : S) = 1 := hn.mul_val_inv
            calc ((hn.unit⁻¹ : Sˣ) : S)
                = ((hn.unit⁻¹ : Sˣ) : S) * ((-y) * (-((hu.unit⁻¹ : Sˣ) : S))) := by rw [h1, mul_one]
              _ = (-y * ((hn.unit⁻¹ : Sˣ) : S)) * (-((hu.unit⁻¹ : Sˣ) : S)) := by ring
              _ = -((hu.unit⁻¹ : Sˣ) : S) := by rw [hmul, one_mul]
          refine (by ring : -(z * ((hu.unit⁻¹ : Sˣ) : S)) = z * -((hu.unit⁻¹ : Sˣ) : S)).trans ?_
          exact congrArg (z * ·) (hinv_eq _).symm
      change f1 a = projPtYHom x (-y) z hc_neg hu.neg (eY.symm (eY a))
      rw [AlgEquiv.symm_apply_apply]
      exact AlgHom.congr_fun h12 a
    exact haux (affYEquivAwayY K)
      (by rw [show affYEquivAwayY K (uAffY K) = affYToAwayY K (uAffY K) from rfl,
        affYToAwayY, liftAffY_u])
      (by rw [show affYEquivAwayY K (wAffY K) = affYToAwayY K (wAffY K) from rfl,
        affYToAwayY, liftAffY_w])

/-! ### 24-chart open cover of `E ×_K E` and Bosma-Lenstra multiplication -/

noncomputable abbrev E2 : Scheme.{u} := Limits.pullback EOver.hom EOver.hom

noncomputable def prodChart (a b : Fin 2) :
    Spec (.of (chartRing a ⊗[K] chartRing b)) ⟶ E2 :=
  (pullbackSpecIso K (chartRing a) (chartRing b)).inv ≫
    Limits.pullback.map _ _ EOver.hom EOver.hom (chart a) (chart b) (𝟙 _)
      (by rw [Category.comp_id, ← chart_comp_hom]; rfl)
      (by rw [Category.comp_id, ← chart_comp_hom]; rfl)

instance instIsOpenImmersionChartOver (s : Fin 2) :
    IsOpenImmersion (chart s : Spec (.of (chartRing s)) ⟶ EOver.left) :=
  match s with
  | ⟨0, _⟩ => IsOpenImmersion.comp (Spec.map (affZEquivAwayZ K).symm.toRingEquiv.toCommRingCatIso.hom)
      (Proj.awayι (curveGrading K) (zHom K) (zHom_mem K) Nat.one_pos)
  | ⟨1, _⟩ => IsOpenImmersion.comp (Spec.map (affYEquivAwayY K).symm.toRingEquiv.toCommRingCatIso.hom)
      (Proj.awayι (curveGrading K) (yHom K) (yHom_mem K) Nat.one_pos)

instance instIsOpenImmersionProdChart (a b : Fin 2) : IsOpenImmersion (prodChart a b) := by
  haveI : IsOpenImmersion
      (Limits.pullback.map (Spec.map (CommRingCat.ofHom (algebraMap K (chartRing a))))
        (Spec.map (CommRingCat.ofHom (algebraMap K (chartRing b))))
        EOver.hom EOver.hom (chart a) (chart b) (𝟙 _)
        (by rw [Category.comp_id, ← chart_comp_hom]; rfl)
        (by rw [Category.comp_id, ← chart_comp_hom]; rfl)) :=
    @Scheme.pullback_map_isOpenImmersion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (instIsOpenImmersionChartOver a) (instIsOpenImmersionChartOver b) inferInstance
  exact IsOpenImmersion.comp _ _

lemma prodChart_fst (a b : Fin 2) :
    prodChart a b ≫ Limits.pullback.fst EOver.hom EOver.hom =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := K) (A := chartRing a) (B := chartRing b))) ≫ chart a := by
  dsimp only [prodChart]
  refine (Category.assoc _ _ _).trans ?_
  rw [Limits.pullback.lift_fst]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [pullbackSpecIso_inv_fst]; rfl

lemma prodChart_snd (a b : Fin 2) :
    prodChart a b ≫ Limits.pullback.snd EOver.hom EOver.hom =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
        (R := K) (A := chartRing a) (B := chartRing b)).toRingHom) ≫ chart b := by
  dsimp only [prodChart]
  refine (Category.assoc _ _ _).trans ?_
  rw [Limits.pullback.lift_snd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [pullbackSpecIso_inv_snd]; rfl

lemma prodChart_comp_hom (a b : Fin 2) :
    prodChart a b ≫ Limits.pullback.fst EOver.hom EOver.hom ≫ EOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K (chartRing a ⊗[K] chartRing b))) := by
  rw [← Category.assoc, prodChart_fst]
  calc (Spec.map _ ≫ chart a) ≫ EOver.hom
      = Spec.map _ ≫ (chart a ≫ EOver.hom) := Category.assoc _ _ _
    _ = Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K (chartRing a))) := by
          rw [chart_comp_hom]
    _ = Spec.map (CommRingCat.ofHom (algebraMap K (chartRing a)) ≫
          CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
            (R := K) (A := chartRing a) (B := chartRing b))) := (Spec.map_comp _ _).symm
    _ = Spec.map (CommRingCat.ofHom (algebraMap K (chartRing a ⊗[K] chartRing b))) := by
          congr 1

lemma mem_range_prodChart {a b : Fin 2} {p : E2}
    (h₁ : Limits.pullback.fst EOver.hom EOver.hom p ∈ (chart a).opensRange)
    (h₂ : Limits.pullback.snd EOver.hom EOver.hom p ∈ (chart b).opensRange) :
    p ∈ Set.range (prodChart a b) := by
  let g_pt : Spec (E2.residueField p) ⟶ E2 := E2.fromSpecResidueField p
  have hr₁ : Set.range (g_pt ≫ Limits.pullback.fst EOver.hom EOver.hom) ⊆ Set.range (chart a) := by
    rintro _ ⟨x, rfl⟩
    have hx : g_pt x = p := by
      haveI : Subsingleton (PrimeSpectrum (E2.residueField p)) := inferInstance
      rw [Subsingleton.elim x (IsLocalRing.closedPoint _)]
      exact Scheme.fromSpecResidueField_apply p _
    change Limits.pullback.fst EOver.hom EOver.hom (g_pt x) ∈ Set.range (chart a)
    rw [hx]; exact h₁
  have hr₂ : Set.range (g_pt ≫ Limits.pullback.snd EOver.hom EOver.hom) ⊆ Set.range (chart b) := by
    rintro _ ⟨x, rfl⟩
    have hx : g_pt x = p := by
      haveI : Subsingleton (PrimeSpectrum (E2.residueField p)) := inferInstance
      rw [Subsingleton.elim x (IsLocalRing.closedPoint _)]
      exact Scheme.fromSpecResidueField_apply p _
    change Limits.pullback.snd EOver.hom EOver.hom (g_pt x) ∈ Set.range (chart b)
    rw [hx]; exact h₂
  let l₁ := IsOpenImmersion.lift (chart a) (g_pt ≫ Limits.pullback.fst EOver.hom EOver.hom) hr₁
  let l₂ := IsOpenImmersion.lift (chart b) (g_pt ≫ Limits.pullback.snd EOver.hom EOver.hom) hr₂
  let φ : Spec (E2.residueField p) ⟶
      Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap K (chartRing a))))
        (Spec.map (CommRingCat.ofHom (algebraMap K (chartRing b)))) :=
    Limits.pullback.lift l₁ l₂ (by
      have hf₁ : l₁ ≫ chart a = g_pt ≫ Limits.pullback.fst EOver.hom EOver.hom :=
        IsOpenImmersion.lift_fac (chart a) (g_pt ≫ Limits.pullback.fst EOver.hom EOver.hom) hr₁
      have hf₂ : l₂ ≫ chart b = g_pt ≫ Limits.pullback.snd EOver.hom EOver.hom :=
        IsOpenImmersion.lift_fac (chart b) (g_pt ≫ Limits.pullback.snd EOver.hom EOver.hom) hr₂
      calc l₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap K (chartRing a)))
          = l₁ ≫ (chart a ≫ EOver.hom) := by rw [chart_comp_hom]
        _ = (l₁ ≫ chart a) ≫ EOver.hom := (Category.assoc _ _ _).symm
        _ = (g_pt ≫ Limits.pullback.fst EOver.hom EOver.hom) ≫ EOver.hom :=
              congrArg (· ≫ EOver.hom) hf₁
        _ = g_pt ≫ (Limits.pullback.fst EOver.hom EOver.hom ≫ EOver.hom) := Category.assoc _ _ _
        _ = g_pt ≫ (Limits.pullback.snd EOver.hom EOver.hom ≫ EOver.hom) := by
              rw [Limits.pullback.condition]
        _ = (g_pt ≫ Limits.pullback.snd EOver.hom EOver.hom) ≫ EOver.hom :=
              (Category.assoc _ _ _).symm
        _ = (l₂ ≫ chart b) ≫ EOver.hom := congrArg (· ≫ EOver.hom) hf₂.symm
        _ = l₂ ≫ (chart b ≫ EOver.hom) := Category.assoc _ _ _
        _ = l₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap K (chartRing b))) := by
              rw [chart_comp_hom])
  let m := Limits.pullback.map
    (Spec.map (CommRingCat.ofHom (algebraMap K (chartRing a))))
    (Spec.map (CommRingCat.ofHom (algebraMap K (chartRing b))))
    EOver.hom EOver.hom (chart a) (chart b) (𝟙 _)
    (by rw [Category.comp_id, ← chart_comp_hom]; rfl)
    (by rw [Category.comp_id, ← chart_comp_hom]; rfl)
  have hcomp : φ ≫ m = g_pt := by
    apply Limits.pullback.hom_ext
    · exact (Category.assoc _ _ _).trans
        ((congrArg (φ ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ chart a) (Limits.pullback.lift_fst _ _ _)).trans
              (IsOpenImmersion.lift_fac _ _ _))))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (φ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ chart b) (Limits.pullback.lift_snd _ _ _)).trans
              (IsOpenImmersion.lift_fac _ _ _))))
  let pt := (pullbackSpecIso K (chartRing a) (chartRing b)).hom (φ (IsLocalRing.closedPoint _))
  refine ⟨pt, ?_⟩
  have h1 : prodChart a b pt = m (φ (IsLocalRing.closedPoint _)) := by
    change ((pullbackSpecIso K (chartRing a) (chartRing b)).hom ≫
      (pullbackSpecIso K (chartRing a) (chartRing b)).inv ≫ m) _ = _
    rw [Iso.hom_inv_id_assoc]
  rw [h1]
  have h2 : m (φ (IsLocalRing.closedPoint _)) = g_pt (IsLocalRing.closedPoint _) :=
    congrArg (fun ψ => ψ (IsLocalRing.closedPoint _)) hcomp
  rw [h2]
  exact Scheme.fromSpecResidueField_apply p _

abbrev CovIdx := Fin 2 × Fin 2 × Fin 3 × Fin 2

noncomputable def px₁ (a b : Fin 2) : chartRing a ⊗[K] chartRing b :=
  Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := chartRing a) (B := chartRing b)
    (chartX a)

noncomputable def py₁ (a b : Fin 2) : chartRing a ⊗[K] chartRing b :=
  Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := chartRing a) (B := chartRing b)
    (chartYCoord a)

noncomputable def pz₁ (a b : Fin 2) : chartRing a ⊗[K] chartRing b :=
  Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := chartRing a) (B := chartRing b)
    (chartZCoord a)

noncomputable def px₂ (a b : Fin 2) : chartRing a ⊗[K] chartRing b :=
  Algebra.TensorProduct.includeRight (R := K) (A := chartRing a) (B := chartRing b) (chartX b)

noncomputable def py₂ (a b : Fin 2) : chartRing a ⊗[K] chartRing b :=
  Algebra.TensorProduct.includeRight (R := K) (A := chartRing a) (B := chartRing b)
    (chartYCoord b)

noncomputable def pz₂ (a b : Fin 2) : chartRing a ⊗[K] chartRing b :=
  Algebra.TensorProduct.includeRight (R := K) (A := chartRing a) (B := chartRing b)
    (chartZCoord b)

lemma p1_on_curve (a b : Fin 2) : curveEq (px₁ a b) (py₁ a b) (pz₁ a b) = 0 := by
  have h := congrArg (Algebra.TensorProduct.includeLeft (R := K) (S := K)
    (A := chartRing a) (B := chartRing b)) (chart_on_curve a)
  simpa [px₁, py₁, pz₁, curveEq, map_add, map_sub, map_mul, map_pow, map_zero] using h

lemma p2_on_curve (a b : Fin 2) : curveEq (px₂ a b) (py₂ a b) (pz₂ a b) = 0 := by
  have h := congrArg (Algebra.TensorProduct.includeRight (R := K)
    (A := chartRing a) (B := chartRing b)) (chart_on_curve b)
  simpa [px₂, py₂, pz₂, curveEq, map_add, map_sub, map_mul, map_pow, map_zero] using h

noncomputable def lawCoord (i : CovIdx) : chartRing i.1 ⊗[K] chartRing i.2.1 :=
  coord i.2.2.2
    (lawX i.2.2.1 (px₁ i.1 i.2.1) (py₁ i.1 i.2.1) (pz₁ i.1 i.2.1)
      (px₂ i.1 i.2.1) (py₂ i.1 i.2.1) (pz₂ i.1 i.2.1))
    (lawY i.2.2.1 (px₁ i.1 i.2.1) (py₁ i.1 i.2.1) (pz₁ i.1 i.2.1)
      (px₂ i.1 i.2.1) (py₂ i.1 i.2.1) (pz₂ i.1 i.2.1))
    (lawZ i.2.2.1 (px₁ i.1 i.2.1) (py₁ i.1 i.2.1) (pz₁ i.1 i.2.1)
      (px₂ i.1 i.2.1) (py₂ i.1 i.2.1) (pz₂ i.1 i.2.1))

noncomputable abbrev covRing (i : CovIdx) : Type u := Localization.Away (lawCoord i)

noncomputable def covHom (i : CovIdx) : Spec (.of (covRing i)) ⟶ E2 :=
  Spec.map (CommRingCat.ofHom (algebraMap (chartRing i.1 ⊗[K] chartRing i.2.1) (covRing i))) ≫
    prodChart i.1 i.2.1

instance instIsOpenImmersionCovHom (i : CovIdx) : IsOpenImmersion (covHom i) := by
  haveI : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom
        (algebraMap (chartRing i.1 ⊗[K] chartRing i.2.1) (covRing i)))) :=
    IsOpenImmersion.of_isLocalization (lawCoord i)
  exact IsOpenImmersion.comp _ _

lemma exists_chart_mem (p : E) : ∃ a : Fin 2, p ∈ (chart a).opensRange := by
  have h : p ∈ Proj.basicOpen (curveGrading K) (zHom K) ⊔
      Proj.basicOpen (curveGrading K) (yHom K) := by rw [two_chart_sup_eq_top]; trivial
  rcases h with hz | hy
  · exact ⟨0, by change p ∈ chartZ.opensRange; rw [opensRange_chartZ]; exact hz⟩
  · exact ⟨1, by change p ∈ chartY.opensRange; rw [opensRange_chartY]; exact hy⟩

lemma lawX_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : Fin 3)
    (x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    φ (lawX k x₁ y₁ z₁ x₂ y₂ z₂) =
      lawX k (φ x₁) (φ y₁) (φ z₁) (φ x₂) (φ y₂) (φ z₂) := by
  fin_cases k <;> simp only [lawX, l0X, l1X, l2X, map_add, map_sub, map_mul, map_neg, map_pow,
    map_ofNat]

lemma lawY_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : Fin 3)
    (x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    φ (lawY k x₁ y₁ z₁ x₂ y₂ z₂) =
      lawY k (φ x₁) (φ y₁) (φ z₁) (φ x₂) (φ y₂) (φ z₂) := by
  fin_cases k <;> simp only [lawY, l0Y, l1Y, l2Y, map_add, map_sub, map_mul, map_neg, map_pow,
    map_ofNat]

lemma lawZ_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : Fin 3)
    (x₁ y₁ z₁ x₂ y₂ z₂ : R) :
    φ (lawZ k x₁ y₁ z₁ x₂ y₂ z₂) =
      lawZ k (φ x₁) (φ y₁) (φ z₁) (φ x₂) (φ y₂) (φ z₂) := by
  fin_cases k <;> simp only [lawZ, l0Z, l1Z, l2Z, map_add, map_sub, map_mul, map_neg, map_pow,
    map_ofNat]

noncomputable def E2Cover : E2.OpenCover where
  I₀ := CovIdx
  X i := Spec (.of (covRing i))
  f i := covHom i
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, inferInstance⟩
    intro p
    obtain ⟨a, ha⟩ := exists_chart_mem (Limits.pullback.fst EOver.hom EOver.hom p)
    obtain ⟨b, hb⟩ := exists_chart_mem (Limits.pullback.snd EOver.hom EOver.hom p)
    obtain ⟨q, hq⟩ := mem_range_prodChart ha hb
    let R := chartRing a ⊗[K] chartRing b
    haveI : q.asIdeal.IsPrime := q.isPrime
    haveI : IsDomain (R ⧸ q.asIdeal) := Ideal.Quotient.isDomain q.asIdeal
    let F := FractionRing (R ⧸ q.asIdeal)
    let ev : R →+* F := (algebraMap (R ⧸ q.asIdeal) F).comp (Ideal.Quotient.mk q.asIdeal)
    have hev_zero : ∀ r : R, ev r = 0 ↔ r ∈ q.asIdeal := fun r => by
      change algebraMap (R ⧸ q.asIdeal) F (Ideal.Quotient.mk q.asIdeal r) = 0 ↔ _
      rw [map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ q.asIdeal) F),
        Ideal.Quotient.eq_zero_iff_mem]
    have h2F : (2 : F) ≠ 0 := by
      intro h
      exact two_ne_zero_K ((RingHom.injective (ev.comp (algebraMap K R)))
        (by rw [RingHom.comp_apply, map_ofNat, map_ofNat, h, map_zero]))
    have hc1 : curveEq (ev (px₁ a b)) (ev (py₁ a b)) (ev (pz₁ a b)) = 0 := by
      have h := congrArg ev (p1_on_curve a b)
      dsimp only [curveEq] at h ⊢
      rw [ev.map_add, ev.map_sub, ev.map_mul, ev.map_mul, ev.map_pow, ev.map_pow, ev.map_pow,
        ev.map_zero] at h
      exact h
    have hc2 : curveEq (ev (px₂ a b)) (ev (py₂ a b)) (ev (pz₂ a b)) = 0 := by
      have h := congrArg ev (p2_on_curve a b)
      dsimp only [curveEq] at h ⊢
      rw [ev.map_add, ev.map_sub, ev.map_mul, ev.map_mul, ev.map_pow, ev.map_pow, ev.map_pow,
        ev.map_zero] at h
      exact h
    have h1F : ev (1 : R) ≠ 0 := fun h => q.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem q.asIdeal ((hev_zero 1).mp h) isUnit_one)
    have hn1 : ev (px₁ a b) ≠ 0 ∨ ev (py₁ a b) ≠ 0 ∨ ev (pz₁ a b) ≠ 0 := by
      fin_cases a
      · exact Or.inr (Or.inr h1F)
      · exact Or.inr (Or.inl h1F)
    have hn2 : ev (px₂ a b) ≠ 0 ∨ ev (py₂ a b) ≠ 0 ∨ ev (pz₂ a b) ≠ 0 := by
      fin_cases b
      · exact Or.inr (Or.inr h1F)
      · exact Or.inr (Or.inl h1F)
    obtain ⟨k, hk⟩ := laws_cover h2F hc1 hc2 hn1 hn2
    have ⟨s, hs⟩ : ∃ s : Fin 2, ev (lawCoord (a, b, k, s)) ≠ 0 := by
      rcases hk with hY | hZ
      · refine ⟨⟨1, by decide⟩, ?_⟩
        change ev (lawY k _ _ _ _ _ _) ≠ 0
        rw [lawY_map ev k]; exact hY
      · refine ⟨⟨0, by decide⟩, ?_⟩
        change ev (lawZ k _ _ _ _ _ _) ≠ 0
        rw [lawZ_map ev k]; exact hZ
    have hnotmem : lawCoord (a, b, k, s) ∉ q.asIdeal := fun h => hs ((hev_zero _).mpr h)
    have hrange := PrimeSpectrum.localization_away_comap_range
      (Localization.Away (lawCoord (a, b, k, s))) (lawCoord (a, b, k, s))
    have hqin : q ∈ Set.range (Spec.map (CommRingCat.ofHom
        (algebraMap R (covRing (a, b, k, s))))) := by
      change q ∈ Set.range (PrimeSpectrum.comap (algebraMap R (covRing (a, b, k, s))))
      rw [hrange]
      exact hnotmem
    obtain ⟨r, hr⟩ := hqin
    refine ⟨(a, b, k, s), r, ?_⟩
    change prodChart a b (Spec.map (CommRingCat.ofHom (algebraMap R (covRing (a, b, k, s)))) r) = p
    rw [hr, hq]

noncomputable def covAlgMap (i : CovIdx) : chartRing i.1 ⊗[K] chartRing i.2.1 →ₐ[K] covRing i :=
  IsScalarTower.toAlgHom K _ _

noncomputable def mulChart (i : CovIdx) : Spec (.of (covRing i)) ⟶ E :=
  let φ := covAlgMap i
  projPt i.2.2.2
    (φ (lawX i.2.2.1 (px₁ i.1 i.2.1) (py₁ i.1 i.2.1) (pz₁ i.1 i.2.1)
      (px₂ i.1 i.2.1) (py₂ i.1 i.2.1) (pz₂ i.1 i.2.1)))
    (φ (lawY i.2.2.1 (px₁ i.1 i.2.1) (py₁ i.1 i.2.1) (pz₁ i.1 i.2.1)
      (px₂ i.1 i.2.1) (py₂ i.1 i.2.1) (pz₂ i.1 i.2.1)))
    (φ (lawZ i.2.2.1 (px₁ i.1 i.2.1) (py₁ i.1 i.2.1) (pz₁ i.1 i.2.1)
      (px₂ i.1 i.2.1) (py₂ i.1 i.2.1) (pz₂ i.1 i.2.1)))
    (by
      have h := congrArg φ (law_on_curve i.2.2.1 (p1_on_curve i.1 i.2.1) (p2_on_curve i.1 i.2.1))
      simpa [curveEq, map_add, map_sub, map_mul, map_pow, map_zero] using h)
    (by
      have hu : IsUnit (φ (lawCoord i)) := IsLocalization.Away.algebraMap_isUnit (lawCoord i)
      match h : i.2.2.2 with
      | ⟨0, _⟩ => simpa [lawCoord, h, coord] using hu
      | ⟨1, _⟩ => simpa [lawCoord, h, coord] using hu)

private lemma prodChart_fst_comp_projPt {S : Type u} [CommRing S] [Algebra K S]
    (a b : Fin 2) (φ : chartRing a ⊗[K] chartRing b →ₐ[K] S)
    (hc : curveEq (φ (px₁ a b)) (φ (py₁ a b)) (φ (pz₁ a b)) = 0)
    (hu : IsUnit (coord a (φ (px₁ a b)) (φ (py₁ a b)) (φ (pz₁ a b)))) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ prodChart a b ≫
        Limits.pullback.fst EOver.hom EOver.hom =
      projPt a (φ (px₁ a b)) (φ (py₁ a b)) (φ (pz₁ a b)) hc hu := by
  rw [prodChart_fst]
  refine (Category.assoc _ _ _).symm.trans ?_
  let fL : chartRing a →ₐ[K] S :=
    φ.comp (Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := chartRing a) (B := chartRing b))
  have hspec := spec_comp_spec_eq
    (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := chartRing a) (B := chartRing b))
    φ.toRingHom fL.toRingHom (RingHom.ext fun x => rfl)
  refine (congrArg (· ≫ chart a) hspec).trans ?_
  refine (congrArg (Spec.map (CommRingCat.ofHom fL.toRingHom) ≫ ·) (chart_eq_projPt a)).trans ?_
  exact comp_projPt fL a (chartX a) (chartYCoord a) (chartZCoord a)
    (chart_on_curve a) (chart_coord_unit a)

private lemma prodChart_snd_comp_projPt {S : Type u} [CommRing S] [Algebra K S]
    (a b : Fin 2) (φ : chartRing a ⊗[K] chartRing b →ₐ[K] S)
    (hc : curveEq (φ (px₂ a b)) (φ (py₂ a b)) (φ (pz₂ a b)) = 0)
    (hu : IsUnit (coord b (φ (px₂ a b)) (φ (py₂ a b)) (φ (pz₂ a b)))) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ prodChart a b ≫
        Limits.pullback.snd EOver.hom EOver.hom =
      projPt b (φ (px₂ a b)) (φ (py₂ a b)) (φ (pz₂ a b)) hc hu := by
  rw [prodChart_snd]
  refine (Category.assoc _ _ _).symm.trans ?_
  let fR : chartRing b →ₐ[K] S :=
    φ.comp (Algebra.TensorProduct.includeRight (R := K) (A := chartRing a) (B := chartRing b))
  have hspec := spec_comp_spec_eq
    (Algebra.TensorProduct.includeRight (R := K) (A := chartRing a) (B := chartRing b)).toRingHom
    φ.toRingHom fR.toRingHom (RingHom.ext fun x => rfl)
  refine (congrArg (· ≫ chart b) hspec).trans ?_
  refine (congrArg (Spec.map (CommRingCat.ofHom fR.toRingHom) ≫ ·) (chart_eq_projPt b)).trans ?_
  exact comp_projPt fR b (chartX b) (chartYCoord b) (chartZCoord b)
    (chart_on_curve b) (chart_coord_unit b)

lemma covHom_fst_eq_projPt (i : CovIdx) :
    covHom i ≫ Limits.pullback.fst EOver.hom EOver.hom =
      projPt i.1 (covAlgMap i (px₁ i.1 i.2.1)) (covAlgMap i (py₁ i.1 i.2.1))
        (covAlgMap i (pz₁ i.1 i.2.1))
        (by
          have h := congrArg (covAlgMap i) (p1_on_curve i.1 i.2.1)
          simpa [curveEq, map_add, map_sub, map_mul, map_pow, map_zero] using h)
        (by
          rcases i with ⟨a, b, k, s⟩
          match a with
          | ⟨0, _⟩ => change IsUnit (covAlgMap _ 1); rw [map_one]; exact isUnit_one
          | ⟨1, _⟩ => change IsUnit (covAlgMap _ 1); rw [map_one]; exact isUnit_one) :=
  (Category.assoc _ _ _).trans (prodChart_fst_comp_projPt i.1 i.2.1 (covAlgMap i) _ _)

lemma covHom_snd_eq_projPt (i : CovIdx) :
    covHom i ≫ Limits.pullback.snd EOver.hom EOver.hom =
      projPt i.2.1 (covAlgMap i (px₂ i.1 i.2.1)) (covAlgMap i (py₂ i.1 i.2.1))
        (covAlgMap i (pz₂ i.1 i.2.1))
        (by
          have h := congrArg (covAlgMap i) (p2_on_curve i.1 i.2.1)
          simpa [curveEq, map_add, map_sub, map_mul, map_pow, map_zero] using h)
        (by
          rcases i with ⟨a, b, k, s⟩
          match b with
          | ⟨0, _⟩ => change IsUnit (covAlgMap _ 1); rw [map_one]; exact isUnit_one
          | ⟨1, _⟩ => change IsUnit (covAlgMap _ 1); rw [map_one]; exact isUnit_one) :=
  (Category.assoc _ _ _).trans (prodChart_snd_comp_projPt i.1 i.2.1 (covAlgMap i) _ _)

lemma prodChart_comp_projPt {S : Type u} [CommRing S] [Algebra K S]
    (a b : Fin 2) {x₁ y₁ z₁ x₂ y₂ z₂ : S}
    (hc₁ : curveEq x₁ y₁ z₁ = 0) (hc₂ : curveEq x₂ y₂ z₂ = 0)
    (hu₁ : IsUnit (coord a x₁ y₁ z₁)) (hu₂ : IsUnit (coord b x₂ y₂ z₂)) :
    let ψ := Algebra.TensorProduct.lift (projPtHom a x₁ y₁ z₁ hc₁ hu₁)
      (projPtHom b x₂ y₂ z₂ hc₂ hu₂) (fun _ _ => Commute.all _ _)
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ prodChart a b =
      Limits.pullback.lift (projPt a x₁ y₁ z₁ hc₁ hu₁) (projPt b x₂ y₂ z₂ hc₂ hu₂)
        (by rw [projPt_comp_hom, projPt_comp_hom]) := by
  intro ψ
  apply Limits.pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ?_
    rw [prodChart_fst]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [← Spec.map_comp]
    have hcomp : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
          (R := K) (A := chartRing a) (B := chartRing b)) ≫
        CommRingCat.ofHom ψ.toRingHom) ≫ chart a = projPt a x₁ y₁ z₁ hc₁ hu₁ := by
      dsimp only [projPt]; congr 2; apply CommRingCat.hom_ext; ext t
      change ψ (t ⊗ₜ[K] 1) = projPtHom a x₁ y₁ z₁ hc₁ hu₁ t
      simp [ψ]
    exact hcomp.trans (Limits.pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ?_
    rw [prodChart_snd]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [← Spec.map_comp]
    have hcomp : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
          (R := K) (A := chartRing a) (B := chartRing b)).toRingHom ≫
        CommRingCat.ofHom ψ.toRingHom) ≫ chart b = projPt b x₂ y₂ z₂ hc₂ hu₂ := by
      dsimp only [projPt]; congr 2; apply CommRingCat.hom_ext; ext t
      change ψ (1 ⊗ₜ[K] t) = projPtHom b x₂ y₂ z₂ hc₂ hu₂ t
      simp [ψ]
    exact hcomp.trans (Limits.pullback.lift_snd _ _ _).symm

instance instIsIntegralE2 : IsIntegral E2 := by
  haveI : Subsingleton (Spec (.of K)) := instSubsingletonSpecK
  haveI : IsIntegral (Spec (.of K)) := inferInstance
  haveI : UniversallyOpen EOver.hom := inferInstance
  haveI : IsIntegral EOver.left := instIsIntegralEOver
  haveI : IsLocallyNoetherian EOver.left := instIsLocallyNoetherianE
  exact inferInstance

instance instIsLocallyNoetherianE2 : IsLocallyNoetherian E2 := by
  haveI : IsLocallyNoetherian EOver.left := instIsLocallyNoetherianE
  exact LocallyOfFiniteType.isLocallyNoetherian (Limits.pullback.fst EOver.hom EOver.hom)

private lemma law_prop_of_scale {R₁ R₂ F : Type u} [CommRing R₁] [CommRing R₂] [CommRing F]
    (g₁ : R₁ →+* F) (g₂ : R₂ →+* F) (k₁ k₂ : Fin 3)
    (ax₁ ay₁ az₁ bx₁ by₁ bz₁ : R₁) (ax₂ ay₂ az₂ bx₂ by₂ bz₂ : R₂) (u₁ u₂ : F)
    (hc₁ : curveEq (g₁ ax₁) (g₁ ay₁) (g₁ az₁) = 0)
    (hc₂ : curveEq (g₁ bx₁) (g₁ by₁) (g₁ bz₁) = 0)
    (hax : g₂ ax₂ = u₁ * g₁ ax₁) (hay : g₂ ay₂ = u₁ * g₁ ay₁) (haz : g₂ az₂ = u₁ * g₁ az₁)
    (hbx : g₂ bx₂ = u₂ * g₁ bx₁) (hby : g₂ by₂ = u₂ * g₁ by₁) (hbz : g₂ bz₂ = u₂ * g₁ bz₁) :
    g₁ (lawX k₁ ax₁ ay₁ az₁ bx₁ by₁ bz₁) * g₂ (lawY k₂ ax₂ ay₂ az₂ bx₂ by₂ bz₂) =
        g₂ (lawX k₂ ax₂ ay₂ az₂ bx₂ by₂ bz₂) * g₁ (lawY k₁ ax₁ ay₁ az₁ bx₁ by₁ bz₁) ∧
    g₁ (lawX k₁ ax₁ ay₁ az₁ bx₁ by₁ bz₁) * g₂ (lawZ k₂ ax₂ ay₂ az₂ bx₂ by₂ bz₂) =
        g₂ (lawX k₂ ax₂ ay₂ az₂ bx₂ by₂ bz₂) * g₁ (lawZ k₁ ax₁ ay₁ az₁ bx₁ by₁ bz₁) ∧
    g₁ (lawY k₁ ax₁ ay₁ az₁ bx₁ by₁ bz₁) * g₂ (lawZ k₂ ax₂ ay₂ az₂ bx₂ by₂ bz₂) =
        g₂ (lawY k₂ ax₂ ay₂ az₂ bx₂ by₂ bz₂) * g₁ (lawZ k₁ ax₁ ay₁ az₁ bx₁ by₁ bz₁) := by
  rw [lawX_map g₁, lawY_map g₁, lawZ_map g₁, lawX_map g₂, lawY_map g₂, lawZ_map g₂,
    hax, hay, haz, hbx, hby, hbz,
    lawX_scale₁, lawX_scale₂, lawY_scale₁, lawY_scale₂, lawZ_scale₁, lawZ_scale₂]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination u₁ ^ 2 * u₂ ^ 2 * law_compat_XY k₁ k₂ hc₁ hc₂
  · linear_combination u₁ ^ 2 * u₂ ^ 2 * law_compat_XZ k₁ k₂ hc₁ hc₂
  · linear_combination u₁ ^ 2 * u₂ ^ 2 * law_compat_YZ k₁ k₂ hc₁ hc₂

private lemma mulChart_compat_point (i j : CovIdx) {F : Type u} [Field F]
    (r₁ : covRing i →+* F) (r₂ : covRing j →+* F)
    (hK₁ : r₁.comp (algebraMap K (covRing i)) = r₂.comp (algebraMap K (covRing j)))
    (hfst_eq : Spec.map (CommRingCat.ofHom r₁) ≫ covHom i ≫ Limits.pullback.fst EOver.hom EOver.hom =
      Spec.map (CommRingCat.ofHom r₂) ≫ covHom j ≫ Limits.pullback.fst EOver.hom EOver.hom)
    (hsnd_eq : Spec.map (CommRingCat.ofHom r₁) ≫ covHom i ≫ Limits.pullback.snd EOver.hom EOver.hom =
      Spec.map (CommRingCat.ofHom r₂) ≫ covHom j ≫ Limits.pullback.snd EOver.hom EOver.hom) :
    Spec.map (CommRingCat.ofHom r₁) ≫ mulChart i =
      Spec.map (CommRingCat.ofHom r₂) ≫ mulChart j := by
  letI : Algebra K F := (r₁.comp (algebraMap K (covRing i))).toAlgebra
  let f₁ : covRing i →ₐ[K] F := { toRingHom := r₁, commutes' := fun _ => rfl }
  let f₂ : covRing j →ₐ[K] F := { toRingHom := r₂, commutes' := fun c => (RingHom.congr_fun hK₁ c).symm }
  let g₁ := f₁.comp (covAlgMap i)
  let g₂ := f₂.comp (covAlgMap j)
  rw [covHom_fst_eq_projPt i, covHom_fst_eq_projPt j] at hfst_eq
  rw [covHom_snd_eq_projPt i, covHom_snd_eq_projPt j] at hsnd_eq
  have hfst_p := (comp_projPt f₁ i.1 _ _ _ _ _).symm.trans (hfst_eq.trans (comp_projPt f₂ j.1 _ _ _ _ _))
  have hsnd_p := (comp_projPt f₁ i.2.1 _ _ _ _ _).symm.trans (hsnd_eq.trans (comp_projPt f₂ j.2.1 _ _ _ _ _))
  obtain ⟨u₁, hx₁, hy₁, hz₁⟩ := exists_unit_of_projPt_eq i.1 j.1 _ _ _ _ hfst_p
  obtain ⟨u₂, hx₂, hy₂, hz₂⟩ := exists_unit_of_projPt_eq i.2.1 j.2.1 _ _ _ _ hsnd_p
  have hc1i : curveEq (g₁.toRingHom (px₁ i.1 i.2.1)) (g₁.toRingHom (py₁ i.1 i.2.1))
      (g₁.toRingHom (pz₁ i.1 i.2.1)) = 0 := by
    have h := congrArg g₁.toRingHom (p1_on_curve i.1 i.2.1)
    dsimp only [curveEq] at h ⊢
    rw [map_add, map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, map_zero] at h
    exact h
  have hc2i : curveEq (g₁.toRingHom (px₂ i.1 i.2.1)) (g₁.toRingHom (py₂ i.1 i.2.1))
      (g₁.toRingHom (pz₂ i.1 i.2.1)) = 0 := by
    have h := congrArg g₁.toRingHom (p2_on_curve i.1 i.2.1)
    dsimp only [curveEq] at h ⊢
    rw [map_add, map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, map_zero] at h
    exact h
  have ⟨hxy, hxz, hyz⟩ := law_prop_of_scale g₁.toRingHom g₂.toRingHom i.2.2.1 j.2.2.1
    (px₁ i.1 i.2.1) (py₁ i.1 i.2.1) (pz₁ i.1 i.2.1)
    (px₂ i.1 i.2.1) (py₂ i.1 i.2.1) (pz₂ i.1 i.2.1)
    (px₁ j.1 j.2.1) (py₁ j.1 j.2.1) (pz₁ j.1 j.2.1)
    (px₂ j.1 j.2.1) (py₂ j.1 j.2.1) (pz₂ j.1 j.2.1)
    (u₁ : F) (u₂ : F) hc1i hc2i hx₁ hy₁ hz₁ hx₂ hy₂ hz₂
  dsimp only [mulChart]
  refine (comp_projPt f₁ _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (comp_projPt f₂ _ _ _ _ _ _).symm
  exact projPt_eq_of_proportional i.2.2.2 j.2.2.2 _ _ _ _ hxy hxz hyz

lemma mulChart_compat (i j : CovIdx) :
    Limits.pullback.fst (covHom i) (covHom j) ≫ mulChart i =
      Limits.pullback.snd (covHom i) (covHom j) ≫ mulChart j := by
  let P := Limits.pullback (covHom i) (covHom j)
  haveI : IsIntegral E2 := instIsIntegralE2
  haveI : IsReduced E2 :=
    ((AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced E2).mp instIsIntegralE2).2
  haveI : IsOpenImmersion (Limits.pullback.fst (covHom i) (covHom j) ≫ covHom i) :=
    IsOpenImmersion.comp _ _
  haveI : IsReduced P :=
    isReduced_of_isOpenImmersion (Limits.pullback.fst (covHom i) (covHom j) ≫ covHom i)
  haveI : IsSeparated EOver.hom := instIsSeparatedEOver
  have hover : (Limits.pullback.fst (covHom i) (covHom j) ≫ mulChart i) ≫ EOver.hom =
      (Limits.pullback.snd (covHom i) (covHom j) ≫ mulChart j) ≫ EOver.hom := by
    have hm_over : ∀ idx : CovIdx,
        mulChart idx ≫ EOver.hom = covHom idx ≫ Limits.pullback.fst EOver.hom EOver.hom ≫ EOver.hom := by
      intro idx
      dsimp only [mulChart, covHom]
      rw [projPt_comp_hom, Category.assoc, prodChart_comp_hom, ← Spec.map_comp]
      congr 1
    calc (Limits.pullback.fst (covHom i) (covHom j) ≫ mulChart i) ≫ EOver.hom
        = Limits.pullback.fst (covHom i) (covHom j) ≫ (mulChart i ≫ EOver.hom) :=
            Category.assoc _ _ _
      _ = (Limits.pullback.fst (covHom i) (covHom j) ≫ covHom i) ≫
            (Limits.pullback.fst EOver.hom EOver.hom ≫ EOver.hom) := by
            rw [hm_over i, Category.assoc]
      _ = (Limits.pullback.snd (covHom i) (covHom j) ≫ covHom j) ≫
            (Limits.pullback.fst EOver.hom EOver.hom ≫ EOver.hom) := by
            rw [Limits.pullback.condition]
      _ = Limits.pullback.snd (covHom i) (covHom j) ≫ (mulChart j ≫ EOver.hom) := by
            rw [hm_over j, Category.assoc]
      _ = (Limits.pullback.snd (covHom i) (covHom j) ≫ mulChart j) ≫ EOver.hom :=
            (Category.assoc _ _ _).symm
  refine @AlgebraicGeometry.ext_of_fromSpecResidueField_eq _ _ _ _ _ EOver.hom instIsSeparatedEOver _ Set.univ dense_univ ?_ hover
  intro p _
  let F := P.residueField p
  let pt : Spec F ⟶ P := P.fromSpecResidueField p
  let φ₁ : Spec F ⟶ Spec (.of (covRing i)) := pt ≫ Limits.pullback.fst (covHom i) (covHom j)
  let φ₂ : Spec F ⟶ Spec (.of (covRing j)) := pt ≫ Limits.pullback.snd (covHom i) (covHom j)
  let r₁ : covRing i →+* F := (Scheme.Spec.preimage φ₁).unop.hom
  let r₂ : covRing j →+* F := (Scheme.Spec.preimage φ₂).unop.hom
  have hφ₁ : Spec.map (CommRingCat.ofHom r₁) = φ₁ := by
    change Scheme.Spec.map (Scheme.Spec.preimage φ₁) = φ₁
    exact Scheme.Spec.map_preimage φ₁
  have hφ₂ : Spec.map (CommRingCat.ofHom r₂) = φ₂ := by
    change Scheme.Spec.map (Scheme.Spec.preimage φ₂) = φ₂
    exact Scheme.Spec.map_preimage φ₂
  have hK₁ : r₁.comp (algebraMap K (covRing i)) = r₂.comp (algebraMap K (covRing j)) := by
    have h1 : Spec.map (CommRingCat.ofHom (r₁.comp (algebraMap K (covRing i)))) =
        φ₁ ≫ covHom i ≫ Limits.pullback.fst EOver.hom EOver.hom ≫ EOver.hom := by
      have hf : CommRingCat.ofHom (r₁.comp (algebraMap K (covRing i))) =
          CommRingCat.ofHom (algebraMap K (covRing i)) ≫ CommRingCat.ofHom r₁ := rfl
      rw [hf, Spec.map_comp, hφ₁]
      congr 1
      dsimp only [covHom]
      rw [Category.assoc, prodChart_comp_hom, ← Spec.map_comp]
      rfl
    have h2 : Spec.map (CommRingCat.ofHom (r₂.comp (algebraMap K (covRing j)))) =
        φ₂ ≫ covHom j ≫ Limits.pullback.fst EOver.hom EOver.hom ≫ EOver.hom := by
      have hf : CommRingCat.ofHom (r₂.comp (algebraMap K (covRing j))) =
          CommRingCat.ofHom (algebraMap K (covRing j)) ≫ CommRingCat.ofHom r₂ := rfl
      rw [hf, Spec.map_comp, hφ₂]
      congr 1
      dsimp only [covHom]
      rw [Category.assoc, prodChart_comp_hom, ← Spec.map_comp]
      rfl
    have heq : Spec.map (CommRingCat.ofHom (r₁.comp (algebraMap K (covRing i)))) =
        Spec.map (CommRingCat.ofHom (r₂.comp (algebraMap K (covRing j)))) := by
      rw [h1, h2]
      dsimp only [φ₁, φ₂]
      rw [Category.assoc, Category.assoc, Limits.pullback.condition_assoc]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective heq)
  have hfst_eq : Spec.map (CommRingCat.ofHom r₁) ≫ covHom i ≫ Limits.pullback.fst EOver.hom EOver.hom =
      Spec.map (CommRingCat.ofHom r₂) ≫ covHom j ≫ Limits.pullback.fst EOver.hom EOver.hom := by
    rw [hφ₁, hφ₂]; dsimp only [φ₁, φ₂]; rw [Category.assoc, Category.assoc, Limits.pullback.condition_assoc]
  have hsnd_eq : Spec.map (CommRingCat.ofHom r₁) ≫ covHom i ≫ Limits.pullback.snd EOver.hom EOver.hom =
      Spec.map (CommRingCat.ofHom r₂) ≫ covHom j ≫ Limits.pullback.snd EOver.hom EOver.hom := by
    rw [hφ₁, hφ₂]; dsimp only [φ₁, φ₂]; rw [Category.assoc, Category.assoc, Limits.pullback.condition_assoc]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ mulChart i) hφ₁.symm).trans
      ((mulChart_compat_point i j r₁ r₂ hK₁ hfst_eq hsnd_eq).trans
        ((congrArg (· ≫ mulChart j) hφ₂).trans (Category.assoc _ _ _))))

noncomputable def mulScheme : E2 ⟶ E :=
  E2Cover.glueMorphisms mulChart mulChart_compat

lemma mulScheme_comp_hom :
    mulScheme ≫ EOver.hom = Limits.pullback.fst EOver.hom EOver.hom ≫ EOver.hom := by
  refine E2Cover.hom_ext _ _ fun i => ?_
  have hι : E2Cover.f i ≫ mulScheme = mulChart i := E2Cover.ι_glueMorphisms mulChart mulChart_compat i
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [hι]
  dsimp only [E2Cover, mulChart, covHom]
  rw [projPt_comp_hom, Category.assoc, prodChart_comp_hom, ← Spec.map_comp]
  rfl

noncomputable def mulOver : EOver ⊗ EOver ⟶ EOver :=
  Over.homMk (U := EOver ⊗ EOver) (V := EOver) mulScheme mulScheme_comp_hom

private lemma projPtZHom_coords {S : Type u} [CommRing S] [Algebra K S]
    {x y z : S} (hc : curveEq x y z = 0) (hu : IsUnit z) :
    projPtZHom x y z hc hu (xAffZ K) = ((hu.unit⁻¹ : Sˣ) : S) * x ∧
    projPtZHom x y z hc hu (yAffZ K) = ((hu.unit⁻¹ : Sˣ) : S) * y ∧
    projPtZHom x y z hc hu (1 : affZRing K) = ((hu.unit⁻¹ : Sˣ) : S) * z := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [projPtZHom]; rw [liftAffZ_x, mul_comm]
  · dsimp only [projPtZHom]; rw [liftAffZ_y, mul_comm]
  · rw [map_one]; exact ((mul_comm _ z).trans hu.mul_val_inv).symm

private lemma projPtYHom_coords {S : Type u} [CommRing S] [Algebra K S]
    {x y z : S} (hc : curveEq x y z = 0) (hu : IsUnit y) :
    projPtYHom x y z hc hu (uAffY K) = ((hu.unit⁻¹ : Sˣ) : S) * x ∧
    projPtYHom x y z hc hu (1 : affYRing K) = ((hu.unit⁻¹ : Sˣ) : S) * y ∧
    projPtYHom x y z hc hu (wAffY K) = ((hu.unit⁻¹ : Sˣ) : S) * z := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [projPtYHom]; rw [liftAffY_u, mul_comm]
  · rw [map_one]; exact ((mul_comm _ y).trans hu.mul_val_inv).symm
  · dsimp only [projPtYHom]; rw [liftAffY_w, mul_comm]

private lemma projPtHom_coords {S : Type u} [CommRing S] [Algebra K S]
    (s : Fin 2) {x y z : S} (hc : curveEq x y z = 0) (hu : IsUnit (coord s x y z)) :
    projPtHom s x y z hc hu (chartX s) = ((hu.unit⁻¹ : Sˣ) : S) * x ∧
    projPtHom s x y z hc hu (chartYCoord s) = ((hu.unit⁻¹ : Sˣ) : S) * y ∧
    projPtHom s x y z hc hu (chartZCoord s) = ((hu.unit⁻¹ : Sˣ) : S) * z :=
  match s with
  | ⟨0, _⟩ => projPtZHom_coords hc hu
  | ⟨1, _⟩ => projPtYHom_coords hc hu

lemma mulScheme_comp_projPt {S : Type u} [CommRing S] [Algebra K S]
    (s₁ s₂ : Fin 2) (k : Fin 3) (s : Fin 2)
    {x₁ y₁ z₁ x₂ y₂ z₂ : S}
    (hc₁ : curveEq x₁ y₁ z₁ = 0) (hc₂ : curveEq x₂ y₂ z₂ = 0)
    (hu₁ : IsUnit (coord s₁ x₁ y₁ z₁)) (hu₂ : IsUnit (coord s₂ x₂ y₂ z₂))
    (hu : IsUnit (coord s (lawX k x₁ y₁ z₁ x₂ y₂ z₂) (lawY k x₁ y₁ z₁ x₂ y₂ z₂)
      (lawZ k x₁ y₁ z₁ x₂ y₂ z₂))) :
    Limits.pullback.lift (projPt s₁ x₁ y₁ z₁ hc₁ hu₁) (projPt s₂ x₂ y₂ z₂ hc₂ hu₂)
      (by rw [projPt_comp_hom, projPt_comp_hom]) ≫ mulScheme =
      projPt s (lawX k x₁ y₁ z₁ x₂ y₂ z₂) (lawY k x₁ y₁ z₁ x₂ y₂ z₂)
        (lawZ k x₁ y₁ z₁ x₂ y₂ z₂) (law_on_curve k hc₁ hc₂) hu := by
  let i : CovIdx := (s₁, s₂, k, s)
  let ψ₀ : chartRing s₁ ⊗[K] chartRing s₂ →ₐ[K] S :=
    Algebra.TensorProduct.lift (projPtHom s₁ x₁ y₁ z₁ hc₁ hu₁)
      (projPtHom s₂ x₂ y₂ z₂ hc₂ hu₂) (fun _ _ => Commute.all _ _)
  let c₁ : S := ((hu₁.unit⁻¹ : Sˣ) : S)
  let c₂ : S := ((hu₂.unit⁻¹ : Sˣ) : S)
  obtain ⟨h1x₀, h1y₀, h1z₀⟩ := projPtHom_coords s₁ hc₁ hu₁
  obtain ⟨h2x₀, h2y₀, h2z₀⟩ := projPtHom_coords s₂ hc₂ hu₂
  have h1x : ψ₀ (px₁ s₁ s₂) = c₁ * x₁ := by
    dsimp only [ψ₀, px₁]
    rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact h1x₀
  have h1y : ψ₀ (py₁ s₁ s₂) = c₁ * y₁ := by
    dsimp only [ψ₀, py₁]
    rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact h1y₀
  have h1z : ψ₀ (pz₁ s₁ s₂) = c₁ * z₁ := by
    dsimp only [ψ₀, pz₁]
    rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    exact h1z₀
  have h2x : ψ₀ (px₂ s₁ s₂) = c₂ * x₂ := by
    dsimp only [ψ₀, px₂]
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact h2x₀
  have h2y : ψ₀ (py₂ s₁ s₂) = c₂ * y₂ := by
    dsimp only [ψ₀, py₂]
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact h2y₀
  have h2z : ψ₀ (pz₂ s₁ s₂) = c₂ * z₂ := by
    dsimp only [ψ₀, pz₂]
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact h2z₀
  have hX : ψ₀ (lawX k (px₁ s₁ s₂) (py₁ s₁ s₂) (pz₁ s₁ s₂) (px₂ s₁ s₂) (py₂ s₁ s₂) (pz₂ s₁ s₂)) =
      (c₁ ^ 2 * c₂ ^ 2) * lawX k x₁ y₁ z₁ x₂ y₂ z₂ := by
    rw [show ψ₀ (lawX k (px₁ s₁ s₂) (py₁ s₁ s₂) (pz₁ s₁ s₂) (px₂ s₁ s₂) (py₂ s₁ s₂) (pz₂ s₁ s₂)) =
        ψ₀.toRingHom _ from rfl, lawX_map ψ₀.toRingHom]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1x, h1y, h1z, h2x, h2y, h2z]
    rw [lawX_scale₁, lawX_scale₂]; ring
  have hY : ψ₀ (lawY k (px₁ s₁ s₂) (py₁ s₁ s₂) (pz₁ s₁ s₂) (px₂ s₁ s₂) (py₂ s₁ s₂) (pz₂ s₁ s₂)) =
      (c₁ ^ 2 * c₂ ^ 2) * lawY k x₁ y₁ z₁ x₂ y₂ z₂ := by
    rw [show ψ₀ (lawY k (px₁ s₁ s₂) (py₁ s₁ s₂) (pz₁ s₁ s₂) (px₂ s₁ s₂) (py₂ s₁ s₂) (pz₂ s₁ s₂)) =
        ψ₀.toRingHom _ from rfl, lawY_map ψ₀.toRingHom]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1x, h1y, h1z, h2x, h2y, h2z]
    rw [lawY_scale₁, lawY_scale₂]; ring
  have hZ : ψ₀ (lawZ k (px₁ s₁ s₂) (py₁ s₁ s₂) (pz₁ s₁ s₂) (px₂ s₁ s₂) (py₂ s₁ s₂) (pz₂ s₁ s₂)) =
      (c₁ ^ 2 * c₂ ^ 2) * lawZ k x₁ y₁ z₁ x₂ y₂ z₂ := by
    rw [show ψ₀ (lawZ k (px₁ s₁ s₂) (py₁ s₁ s₂) (pz₁ s₁ s₂) (px₂ s₁ s₂) (py₂ s₁ s₂) (pz₂ s₁ s₂)) =
        ψ₀.toRingHom _ from rfl, lawZ_map ψ₀.toRingHom]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1x, h1y, h1z, h2x, h2y, h2z]
    rw [lawZ_scale₁, lawZ_scale₂]; ring
  have hc_unit : IsUnit (c₁ ^ 2 * c₂ ^ 2) :=
    ((hu₁.unit⁻¹).isUnit.pow 2).mul ((hu₂.unit⁻¹).isUnit.pow 2)
  have hloc_unit : IsUnit (ψ₀ (lawCoord i)) := by
    fin_cases s
    · change IsUnit (ψ₀ (lawZ k _ _ _ _ _ _)); rw [hZ]; exact hc_unit.mul hu
    · change IsUnit (ψ₀ (lawY k _ _ _ _ _ _)); rw [hY]; exact hc_unit.mul hu
  let ψ : covRing i →+* S := IsLocalization.Away.lift (lawCoord i) (g := ψ₀.toRingHom) hloc_unit
  let ψa : covRing i →ₐ[K] S := {
    toRingHom := ψ
    commutes' := fun c => by
      change ψ (algebraMap (chartRing s₁ ⊗[K] chartRing s₂) (covRing i) (algebraMap K _ c)) =
        algebraMap K S c
      rw [IsLocalization.Away.lift_eq (lawCoord i) hloc_unit (algebraMap K _ c)]
      exact ψ₀.commutes c }
  have hfac : Spec.map (CommRingCat.ofHom ψa.toRingHom) ≫ covHom i =
      Limits.pullback.lift (projPt s₁ x₁ y₁ z₁ hc₁ hu₁) (projPt s₂ x₂ y₂ z₂ hc₂ hu₂)
        (by rw [projPt_comp_hom, projPt_comp_hom]) := by
    dsimp only [covHom]
    rw [← Spec.map_comp_assoc]
    have hcomp : Spec.map (CommRingCat.ofHom ψ₀.toRingHom) =
        Spec.map (CommRingCat.ofHom (algebraMap (chartRing s₁ ⊗[K] chartRing s₂) (covRing i)) ≫
          CommRingCat.ofHom ψa.toRingHom) := by
      congr 1; apply CommRingCat.hom_ext
      exact RingHom.ext fun a => (IsLocalization.Away.lift_eq (lawCoord i) hloc_unit a).symm
    rw [show Spec.map (CommRingCat.ofHom (algebraMap (chartRing s₁ ⊗[K] chartRing s₂) (covRing i)) ≫
        CommRingCat.ofHom ψa.toRingHom) = Spec.map (CommRingCat.ofHom ψ₀.toRingHom) from hcomp.symm]
    exact prodChart_comp_projPt s₁ s₂ hc₁ hc₂ hu₁ hu₂
  refine (congrArg (· ≫ mulScheme) hfac.symm).trans ?_
  have hi : E2Cover.f i ≫ mulScheme = mulChart i := E2Cover.ι_glueMorphisms mulChart mulChart_compat i
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (Spec.map (CommRingCat.ofHom ψa.toRingHom) ≫ ·) hi).trans ?_
  dsimp only [mulChart]
  rw [comp_projPt ψa]
  have hψa_comp : ψa.comp (covAlgMap i) = ψ₀ :=
    AlgHom.ext fun a => IsLocalization.Away.lift_eq (lawCoord i) hloc_unit a
  have hlaw : ∀ t, ψa (covAlgMap i t) = ψ₀ t := fun t => AlgHom.congr_fun hψa_comp t
  refine projPt_eq_of_proportional s s _ _ _ _ ?_ ?_ ?_
  · rw [hlaw, hlaw, hX, hY]; ring
  · rw [hlaw, hlaw, hX, hZ]; ring
  · rw [hlaw, hlaw, hY, hZ]; ring

/-! ### Group scheme axioms (`GrpObj EOver`) and smoothness -/

lemma one_eq_projPt :
    one.left = projPt 1 (0 : K) 1 0 (by simp [curveEq]) (by simp [coord]) := by
  have h1 : one.left = Spec.map (CommRingCat.ofHom evalO.toRingHom) ≫ chartY := rfl
  rw [h1]
  dsimp only [projPt, chart]
  refine congrArg (· ≫ chartY) (congrArg Spec.map ?_)
  apply CommRingCat.hom_ext
  refine congrArg AlgHom.toRingHom (affYRing_hom_ext K
    (by dsimp only [evalO, projPtHom, projPtYHom]; rw [liftAffY_u, liftAffY_u]; simp)
    (by dsimp only [evalO, projPtHom, projPtYHom]; rw [liftAffY_w, liftAffY_w]; simp))

private lemma dense_of_isOpen_nonempty {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) : Dense U := by
  intro x
  rw [mem_closure_iff]
  intro O hO hxO
  obtain ⟨y, _, hyO, hyU⟩ := (IrreducibleSpace.isIrreducible_univ X).isPreirreducible O U hO hU
    ⟨x, trivial, hxO⟩ (hne.mono fun z hz => ⟨trivial, hz⟩)
  exact ⟨y, hyO, hyU⟩

lemma isDominant_chartZ : IsDominant chartZ := by
  refine ⟨?_⟩
  change Dense (Set.range chartZ)
  have hmem : chartZ ⟨⊥, Ideal.isPrime_bot⟩ ∈ chartZ.opensRange := ⟨⟨⊥, Ideal.isPrime_bot⟩, rfl⟩
  rw [show Set.range chartZ = (chartZ.opensRange : Set E) from rfl, opensRange_chartZ]
  rw [opensRange_chartZ] at hmem
  haveI : IrreducibleSpace E := inferInstanceAs (IrreducibleSpace EOver.left)
  exact dense_of_isOpen_nonempty (Proj.basicOpen (curveGrading K) (zHom K)).2 ⟨_, hmem⟩

lemma isDominant_spec_away {R : Type u} [CommRing R] [IsDomain R] {d : R} (hd : d ≠ 0) :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away d)))) := by
  refine ⟨?_⟩
  change Dense (Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away d))))
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away d) d]
  haveI : IrreducibleSpace (PrimeSpectrum R) := inferInstance
  exact dense_of_isOpen_nonempty PrimeSpectrum.isOpen_basicOpen
    ⟨⟨⊥, Ideal.isPrime_bot⟩, by simp [PrimeSpectrum.mem_basicOpen, hd]⟩

lemma isDominant_spec_fractionRing {R : Type u} [CommRing R] [IsDomain R] :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))) := by
  refine ⟨?_⟩
  change Dense (Set.range (PrimeSpectrum.comap (algebraMap R (FractionRing R))))
  have hmem : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈
      Set.range (PrimeSpectrum.comap (algebraMap R (FractionRing R))) := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
    ext r
    simp [Ideal.mem_comap, Ideal.mem_bot,
      map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))]
  have hcl : closure ({⟨⊥, Ideal.isPrime_bot⟩} : Set (PrimeSpectrum R)) = Set.univ := by
    ext p
    simp only [Set.mem_univ, iff_true]
    exact (PrimeSpectrum.le_iff_mem_closure (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) p).mp
      (bot_le : (⊥ : Ideal R) ≤ p.asIdeal)
  exact fun p => closure_mono (Set.singleton_subset_iff.mpr hmem) (by rw [hcl]; trivial)

lemma one_mul_EOver : one ▷ EOver ≫ mulOver = (λ_ EOver).hom := by
  apply Over.OverMorphism.ext
  let cZ : Spec (.of (affZRing K)) ⟶ EOver.left := chartZ
  haveI : IsIso (λ_ EOver).hom.left := (Over.forget _).map_isIso (λ_ EOver).hom
  haveI : IsIso (λ_ EOver).inv.left := (Over.forget _).map_isIso (λ_ EOver).inv
  haveI : IsReduced (𝟙_ (Over (Spec (.of K))) ⊗ EOver).left :=
    isReduced_of_isOpenImmersion (λ_ EOver).hom.left
  haveI : IsDominant cZ := isDominant_chartZ
  haveI : IsDominant (cZ ≫ (λ_ EOver).inv.left) :=
    ⟨((λ_ EOver).inv.left.surjective.denseRange).comp cZ.denseRange (λ_ EOver).inv.left.continuous⟩
  refine AlgebraicGeometry.ext_of_isDominant_of_isSeparated EOver.hom
    (by
      change (one ▷ EOver ≫ mulOver).left ≫ EOver.hom = (λ_ EOver).hom.left ≫ EOver.hom
      rw [(one ▷ EOver ≫ mulOver).w, (λ_ EOver).hom.w])
    (cZ ≫ (λ_ EOver).inv.left) ?_
  have hleft : (cZ ≫ (λ_ EOver).inv.left) ≫ (λ_ EOver).hom.left = cZ := by
    rw [Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.comp_id]
  rw [hleft]
  have hlhs : (cZ ≫ (λ_ EOver).inv.left) ≫ (one ▷ EOver).left ≫ mulScheme =
      Limits.pullback.lift
        (projPt 1 (0 : affZRing K) 1 0 (by dsimp only [curveEq]; ring) (by simp [coord]))
        (projPt 0 (xAffZ K) (yAffZ K) 1 (by
            have h := affZ_eq K; dsimp only [curveEq]; linear_combination h) (by dsimp only [coord]; exact isUnit_one))
        ((projPt_comp_hom _ _ _ _ _ _).trans (projPt_comp_hom _ _ _ _ _ _).symm) ≫ mulScheme := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ mulScheme) ?_)
    apply Limits.pullback.hom_ext
    · have hfst : (one ▷ EOver).left ≫ Limits.pullback.fst EOver.hom EOver.hom =
          (fst (𝟙_ (Over (Spec (.of K)))) EOver).left ≫ one.left :=
        congrArg Over.Hom.left (whiskerRight_fst one EOver)
      have hcomp : cZ ≫ (λ_ EOver).inv.left ≫ (fst (𝟙_ (Over (Spec (.of K)))) EOver).left =
          Spec.map (CommRingCat.ofHom (algebraMap K (affZRing K))) := by
        rw [← Over.comp_left, show (λ_ EOver).inv ≫ fst _ EOver = toUnit EOver by simp]
        exact chartZ_comp_hom
      have hgoal : (cZ ≫ (λ_ EOver).inv.left) ≫ (one ▷ EOver).left ≫
          Limits.pullback.fst EOver.hom EOver.hom =
          projPt 1 (0 : affZRing K) 1 0 (by dsimp only [curveEq]; ring) (by simp [coord]) := by
        refine (congrArg (_ ≫ ·) hfst).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ one.left)
          ((Category.assoc _ _ _).trans hcomp)).trans ?_
        refine (congrArg (Spec.map _ ≫ ·) one_eq_projPt).trans ?_
        exact (comp_projPt (Algebra.ofId K (affZRing K)) 1 (0 : K) 1 0 _ _).trans
          (by congr 1 <;> simp)
      exact (Category.assoc _ _ _).trans (hgoal.trans (Limits.pullback.lift_fst _ _ _).symm)
    · have hsnd : (one ▷ EOver).left ≫ Limits.pullback.snd EOver.hom EOver.hom =
          (snd (𝟙_ (Over (Spec (.of K)))) EOver).left :=
        congrArg Over.Hom.left (whiskerRight_snd one EOver)
      have hgoal : (cZ ≫ (λ_ EOver).inv.left) ≫ (one ▷ EOver).left ≫
          Limits.pullback.snd EOver.hom EOver.hom =
          projPt 0 (xAffZ K) (yAffZ K) 1 (by
            have h := affZ_eq K; dsimp only [curveEq]; linear_combination h)
            (by dsimp only [coord]; exact isUnit_one) := by
        rw [hsnd, Category.assoc,
          show (λ_ EOver).inv.left ≫ (snd _ EOver).left = 𝟙 EOver.left from
            congrArg Over.Hom.left (CartesianMonoidalCategory.leftUnitor_inv_snd EOver),
          Category.comp_id, show cZ = chart 0 from rfl, chart_eq_projPt 0]; rfl
      exact (Category.assoc _ _ _).trans (hgoal.trans (Limits.pullback.lift_snd _ _ _).symm)
  change (cZ ≫ (λ_ EOver).inv.left) ≫ (one ▷ EOver).left ≫ mulScheme = cZ
  refine hlhs.trans ?_
  refine (mulScheme_comp_projPt 1 0 2 0
    (by dsimp only [curveEq]; ring)
    (by have h := affZ_eq K; dsimp only [curveEq]; linear_combination h)
    (by dsimp only [coord]; exact isUnit_one)
    (by dsimp only [coord]; exact isUnit_one)
    (by dsimp only [coord, lawZ, l2Z]; ring_nf; exact (isUnit_one (M := affZRing K)).neg)).trans ?_
  rw [show cZ = chart 0 from rfl, chart_eq_projPt 0]
  refine projPt_eq_of_proportional 0 0 _ _ _ _ ?_ ?_ ?_
  · simp [lawX, lawY, l2X, l2Y, chartX, chartYCoord]; ring
  · dsimp only [lawX, lawZ, l2X, l2Z, chartX, chartZCoord]
    simp only [mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
      one_pow, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), neg_mul, mul_neg,
      neg_neg, neg_zero]
    exact (mul_one _).trans (mul_neg_one (xAffZ K)).symm
  · dsimp only [lawY, lawZ, l2Y, l2Z, chartYCoord, chartZCoord]
    simp only [mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
      one_pow, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), neg_mul, mul_neg,
      neg_neg, neg_zero]
    exact (mul_one _).trans (mul_neg_one (yAffZ K)).symm

lemma mul_one_EOver : EOver ◁ one ≫ mulOver = (ρ_ EOver).hom := by
  apply Over.OverMorphism.ext
  let cZ : Spec (.of (affZRing K)) ⟶ EOver.left := chartZ
  haveI : IsIso (ρ_ EOver).hom.left := (Over.forget _).map_isIso (ρ_ EOver).hom
  haveI : IsIso (ρ_ EOver).inv.left := (Over.forget _).map_isIso (ρ_ EOver).inv
  haveI : IsReduced (EOver ⊗ 𝟙_ (Over (Spec (.of K)))).left :=
    isReduced_of_isOpenImmersion (ρ_ EOver).hom.left
  haveI : IsDominant cZ := isDominant_chartZ
  haveI : IsDominant (cZ ≫ (ρ_ EOver).inv.left) :=
    ⟨((ρ_ EOver).inv.left.surjective.denseRange).comp cZ.denseRange (ρ_ EOver).inv.left.continuous⟩
  refine AlgebraicGeometry.ext_of_isDominant_of_isSeparated EOver.hom
    (by
      rw [(EOver ◁ one ≫ mulOver).w, (ρ_ EOver).hom.w])
    (cZ ≫ (ρ_ EOver).inv.left) ?_
  have hleft : (cZ ≫ (ρ_ EOver).inv.left) ≫ (ρ_ EOver).hom.left = cZ := by
    rw [Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.comp_id]
  rw [hleft]
  have hlhs : (cZ ≫ (ρ_ EOver).inv.left) ≫ (EOver ◁ one).left ≫ mulScheme =
      Limits.pullback.lift
        (projPt 0 (xAffZ K) (yAffZ K) 1 (by
            have h := affZ_eq K; dsimp only [curveEq]; linear_combination h) (by dsimp only [coord]; exact isUnit_one))
        (projPt 1 (0 : affZRing K) 1 0 (by dsimp only [curveEq]; ring) (by simp [coord]))
        ((projPt_comp_hom _ _ _ _ _ _).trans (projPt_comp_hom _ _ _ _ _ _).symm) ≫ mulScheme := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ mulScheme) ?_)
    apply Limits.pullback.hom_ext
    · have hfst : (EOver ◁ one).left ≫ Limits.pullback.fst EOver.hom EOver.hom =
          (fst EOver (𝟙_ (Over (Spec (.of K))))).left :=
        congrArg Over.Hom.left (whiskerLeft_fst EOver one)
      have hgoal : (cZ ≫ (ρ_ EOver).inv.left) ≫ (EOver ◁ one).left ≫
          Limits.pullback.fst EOver.hom EOver.hom =
          projPt 0 (xAffZ K) (yAffZ K) 1 (by
            have h := affZ_eq K; dsimp only [curveEq]; linear_combination h)
            (by dsimp only [coord]; exact isUnit_one) := by
        rw [hfst, Category.assoc,
          show (ρ_ EOver).inv.left ≫ (fst EOver _).left = 𝟙 EOver.left from
            congrArg Over.Hom.left (CartesianMonoidalCategory.rightUnitor_inv_fst EOver),
          Category.comp_id, show cZ = chart 0 from rfl, chart_eq_projPt 0]; rfl
      exact (Category.assoc _ _ _).trans (hgoal.trans (Limits.pullback.lift_fst _ _ _).symm)
    · have hsnd : (EOver ◁ one).left ≫ Limits.pullback.snd EOver.hom EOver.hom =
          (snd EOver (𝟙_ (Over (Spec (.of K))))).left ≫ one.left :=
        congrArg Over.Hom.left (whiskerLeft_snd EOver one)
      have hcomp : cZ ≫ (ρ_ EOver).inv.left ≫ (snd EOver _).left =
          Spec.map (CommRingCat.ofHom (algebraMap K (affZRing K))) := by
        rw [← Over.comp_left, show (ρ_ EOver).inv ≫ snd EOver _ = toUnit EOver by simp]
        exact chartZ_comp_hom
      have hgoal : (cZ ≫ (ρ_ EOver).inv.left) ≫ (EOver ◁ one).left ≫
          Limits.pullback.snd EOver.hom EOver.hom =
          projPt 1 (0 : affZRing K) 1 0 (by dsimp only [curveEq]; ring) (by simp [coord]) := by
        refine (congrArg (_ ≫ ·) hsnd).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ one.left)
          ((Category.assoc _ _ _).trans hcomp)).trans ?_
        refine (congrArg (Spec.map _ ≫ ·) one_eq_projPt).trans ?_
        exact (comp_projPt (Algebra.ofId K (affZRing K)) 1 (0 : K) 1 0 _ _).trans
          (by congr 1 <;> simp)
      exact (Category.assoc _ _ _).trans (hgoal.trans (Limits.pullback.lift_snd _ _ _).symm)
  change (cZ ≫ (ρ_ EOver).inv.left) ≫ (EOver ◁ one).left ≫ mulScheme = cZ
  refine hlhs.trans ?_
  refine (mulScheme_comp_projPt 0 1 2 0
    (by have h := affZ_eq K; dsimp only [curveEq]; linear_combination h)
    (by dsimp only [curveEq]; ring)
    (by dsimp only [coord]; exact isUnit_one)
    (by dsimp only [coord]; exact isUnit_one)
    (by dsimp only [coord, lawZ, l2Z]; ring_nf; exact isUnit_one)).trans ?_
  rw [show cZ = chart 0 from rfl, chart_eq_projPt 0]
  refine projPt_eq_of_proportional 0 0 _ _ _ _ ?_ ?_ ?_
  · dsimp only [lawX, lawY, l2X, l2Y, chartX, chartYCoord]; ring
  · dsimp only [lawX, lawZ, l2X, l2Z, chartX, chartZCoord]
    simp only [mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
      one_pow, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), neg_mul, mul_neg,
      neg_neg, neg_zero]
    exact mul_one _
  · dsimp only [lawY, lawZ, l2Y, l2Z, chartYCoord, chartZCoord]
    simp only [mul_one, one_mul, zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
      one_pow, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), neg_mul, mul_neg,
      neg_neg, neg_zero]
    exact mul_one _

noncomputable def l1YDiag : affZRing K :=
  l1Y (xAffZ K) (yAffZ K) 1 (xAffZ K) (-yAffZ K) 1

lemma l1YDiag_ne_zero : l1YDiag ≠ 0 := by
  intro h
  have := congrArg (liftAffZ K (0 : K) (0 : K) (by ring)) h
  simp [l1YDiag, l1Y] at this

lemma left_inv_EOver :
    lift inv (𝟙 EOver) ≫ mulOver = toUnit EOver ≫ one := by
  apply Over.OverMorphism.ext
  let cZ : Spec (.of (affZRing K)) ⟶ EOver.left := chartZ
  let loc : Spec (.of (Localization.Away l1YDiag)) ⟶ Spec (.of (affZRing K)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (affZRing K) (Localization.Away l1YDiag)))
  haveI : IsDominant cZ := isDominant_chartZ
  haveI : IsDominant loc := isDominant_spec_away l1YDiag_ne_zero
  let ι : Spec (.of (Localization.Away l1YDiag)) ⟶ EOver.left := loc ≫ cZ
  haveI : IsDominant ι := ⟨cZ.denseRange.comp loc.denseRange cZ.continuous⟩
  refine AlgebraicGeometry.ext_of_isDominant_of_isSeparated EOver.hom
    (by
      rw [(lift inv (𝟙 EOver) ≫ mulOver).w, (toUnit EOver ≫ one).w])
    ι ?_
  let al : affZRing K →+* Localization.Away l1YDiag := algebraMap _ _
  let φ : affZRing K →ₐ[K] Localization.Away l1YDiag :=
    { toRingHom := al
      commutes' := fun c => (IsScalarTower.algebraMap_apply K (affZRing K) (Localization.Away l1YDiag) c).symm }
  let x := al (xAffZ K); let y := al (yAffZ K)
  have hc : curveEq x y 1 = 0 := by
    have h := congrArg al (affZ_eq K)
    rw [al.map_add, al.map_sub, al.map_pow, al.map_pow, al.map_zero] at h
    dsimp only [curveEq, x, y]; linear_combination h
  have hc_neg : curveEq x (-y) 1 = 0 := by dsimp only [curveEq] at hc ⊢; linear_combination hc
  have hι : ι = projPt 0 x y 1 hc (by dsimp only [coord]; exact isUnit_one) := by
    refine (congrArg (loc ≫ ·) (chart_eq_projPt 0)).trans ?_
    refine (comp_projPt φ 0 (chartX 0) (chartYCoord 0) (chartZCoord 0)
      (chart_on_curve 0) (chart_coord_unit 0)).trans ?_
    congr 1
    exact al.map_one
  have hlhs : ι ≫ (lift inv (𝟙 EOver)).left ≫ mulScheme =
      Limits.pullback.lift (projPt 0 x (-y) 1 hc_neg (by dsimp only [coord]; exact isUnit_one))
        (projPt 0 x y 1 hc (by dsimp only [coord]; exact isUnit_one))
        ((projPt_comp_hom _ _ _ _ _ _).trans (projPt_comp_hom _ _ _ _ _ _).symm) ≫ mulScheme := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ mulScheme) ?_)
    apply Limits.pullback.hom_ext
    · have hf : (lift inv (𝟙 EOver)).left ≫ Limits.pullback.fst EOver.hom EOver.hom = inv.left :=
        congrArg Over.Hom.left (lift_fst inv (𝟙 EOver))
      exact ((Category.assoc _ _ _).trans
        ((congrArg (ι ≫ ·) hf).trans
          ((congrArg (· ≫ inv.left) hι).trans (projPt_comp_inv 0 x y 1 hc _)))).trans
        (Limits.pullback.lift_fst _ _ _).symm
    · have hs : (lift inv (𝟙 EOver)).left ≫ Limits.pullback.snd EOver.hom EOver.hom = 𝟙 EOver.left :=
        congrArg Over.Hom.left (lift_snd inv (𝟙 EOver))
      exact ((Category.assoc _ _ _).trans
        ((congrArg (ι ≫ ·) hs).trans ((Category.comp_id ι).trans hι))).trans
        (Limits.pullback.lift_snd _ _ _).symm
  have hrhs : ι ≫ (toUnit EOver ≫ one).left =
      projPt 1 (0 : Localization.Away l1YDiag) 1 0 (by dsimp only [curveEq]; ring) (by simp [coord]) := by
    have hto : ι ≫ (toUnit EOver).left = Spec.map (CommRingCat.ofHom (algebraMap K _)) := by
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (loc ≫ ·) chartZ_comp_hom).trans ?_
      exact spec_comp_spec_eq _ _ _ (RingHom.ext fun c => φ.commutes c)
    rw [Over.comp_left, ← Category.assoc, hto, one_eq_projPt]
    exact (comp_projPt (Algebra.ofId K _) 1 (0 : K) 1 0 _ _).trans (by congr 1 <;> simp)
  have hunit : IsUnit (coord 1 (lawX 1 x (-y) 1 x y 1) (lawY 1 x (-y) 1 x y 1)
      (lawZ 1 x (-y) 1 x y 1)) := by
    have heq : lawY 1 x (-y) 1 x y 1 = φ l1YDiag := by
      change lawY 1 x (-y) 1 x y 1 = al (lawY 1 (xAffZ K) (yAffZ K) 1 (xAffZ K) (-yAffZ K) 1)
      rw [lawY_map al]; dsimp only [lawY, l1Y, x, y]; simp only [al.map_neg, al.map_one]; ring
    dsimp only [coord]; rw [heq]; exact IsLocalization.Away.algebraMap_isUnit l1YDiag
  change ι ≫ (lift inv (𝟙 EOver)).left ≫ mulScheme = ι ≫ (toUnit EOver ≫ one).left
  refine (hlhs.trans ((mulScheme_comp_projPt 0 0 1 1 _ _ _ _ hunit).trans ?_)).trans hrhs.symm
  refine projPt_eq_of_proportional 1 1 _ _ _ _ ?_ ?_ ?_
  · dsimp only [lawX, l1X]; ring
  · dsimp only [lawX, lawZ, l1X, l1Z]; ring
  · dsimp only [lawZ, l1Z]; ring

lemma right_inv_EOver :
    lift (𝟙 EOver) inv ≫ mulOver = toUnit EOver ≫ one := by
  apply Over.OverMorphism.ext
  let cZ : Spec (.of (affZRing K)) ⟶ EOver.left := chartZ
  let loc : Spec (.of (Localization.Away l1YDiag)) ⟶ Spec (.of (affZRing K)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (affZRing K) (Localization.Away l1YDiag)))
  haveI : IsDominant cZ := isDominant_chartZ
  haveI : IsDominant loc := isDominant_spec_away l1YDiag_ne_zero
  let ι : Spec (.of (Localization.Away l1YDiag)) ⟶ EOver.left := loc ≫ cZ
  haveI : IsDominant ι := ⟨cZ.denseRange.comp loc.denseRange cZ.continuous⟩
  refine AlgebraicGeometry.ext_of_isDominant_of_isSeparated EOver.hom
    (by
      rw [(lift (𝟙 EOver) inv ≫ mulOver).w, (toUnit EOver ≫ one).w])
    ι ?_
  let al : affZRing K →+* Localization.Away l1YDiag := algebraMap _ _
  let φ : affZRing K →ₐ[K] Localization.Away l1YDiag :=
    { toRingHom := al
      commutes' := fun c => (IsScalarTower.algebraMap_apply K (affZRing K) (Localization.Away l1YDiag) c).symm }
  let x := al (xAffZ K); let y := al (yAffZ K)
  have hc : curveEq x y 1 = 0 := by
    have h := congrArg al (affZ_eq K)
    rw [al.map_add, al.map_sub, al.map_pow, al.map_pow, al.map_zero] at h
    dsimp only [curveEq, x, y]; linear_combination h
  have hc_neg : curveEq x (-y) 1 = 0 := by dsimp only [curveEq] at hc ⊢; linear_combination hc
  have hι : ι = projPt 0 x y 1 hc (by dsimp only [coord]; exact isUnit_one) := by
    refine (congrArg (loc ≫ ·) (chart_eq_projPt 0)).trans ?_
    refine (comp_projPt φ 0 (chartX 0) (chartYCoord 0) (chartZCoord 0)
      (chart_on_curve 0) (chart_coord_unit 0)).trans ?_
    congr 1
    exact al.map_one
  have hlhs : ι ≫ (lift (𝟙 EOver) inv).left ≫ mulScheme =
      Limits.pullback.lift (projPt 0 x y 1 hc (by dsimp only [coord]; exact isUnit_one))
        (projPt 0 x (-y) 1 hc_neg (by dsimp only [coord]; exact isUnit_one))
        ((projPt_comp_hom _ _ _ _ _ _).trans (projPt_comp_hom _ _ _ _ _ _).symm) ≫ mulScheme := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ mulScheme) ?_)
    apply Limits.pullback.hom_ext
    · have hf : (lift (𝟙 EOver) inv).left ≫ Limits.pullback.fst EOver.hom EOver.hom = 𝟙 EOver.left :=
        congrArg Over.Hom.left (lift_fst (𝟙 EOver) inv)
      exact ((Category.assoc _ _ _).trans
        ((congrArg (ι ≫ ·) hf).trans ((Category.comp_id ι).trans hι))).trans
        (Limits.pullback.lift_fst _ _ _).symm
    · have hs : (lift (𝟙 EOver) inv).left ≫ Limits.pullback.snd EOver.hom EOver.hom = inv.left :=
        congrArg Over.Hom.left (lift_snd (𝟙 EOver) inv)
      exact ((Category.assoc _ _ _).trans
        ((congrArg (ι ≫ ·) hs).trans
          ((congrArg (· ≫ inv.left) hι).trans (projPt_comp_inv 0 x y 1 hc _)))).trans
        (Limits.pullback.lift_snd _ _ _).symm
  have hrhs : ι ≫ (toUnit EOver ≫ one).left =
      projPt 1 (0 : Localization.Away l1YDiag) 1 0 (by dsimp only [curveEq]; ring) (by simp [coord]) := by
    have hto : ι ≫ (toUnit EOver).left = Spec.map (CommRingCat.ofHom (algebraMap K _)) := by
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (loc ≫ ·) chartZ_comp_hom).trans ?_
      exact spec_comp_spec_eq _ _ _ (RingHom.ext fun c => φ.commutes c)
    rw [Over.comp_left, ← Category.assoc, hto, one_eq_projPt]
    exact (comp_projPt (Algebra.ofId K _) 1 (0 : K) 1 0 _ _).trans (by congr 1 <;> simp)
  have hunit : IsUnit (coord 1 (lawX 1 x y 1 x (-y) 1) (lawY 1 x y 1 x (-y) 1)
      (lawZ 1 x y 1 x (-y) 1)) := by
    have heq : lawY 1 x y 1 x (-y) 1 = φ l1YDiag := by
      change lawY 1 x y 1 x (-y) 1 = al (lawY 1 (xAffZ K) (yAffZ K) 1 (xAffZ K) (-yAffZ K) 1)
      rw [lawY_map al]; dsimp only [lawY, l1Y, x, y]; simp only [al.map_neg, al.map_one]
    dsimp only [coord]; rw [heq]; exact IsLocalization.Away.algebraMap_isUnit l1YDiag
  change ι ≫ (lift (𝟙 EOver) inv).left ≫ mulScheme = ι ≫ (toUnit EOver ≫ one).left
  refine (hlhs.trans ((mulScheme_comp_projPt 0 0 1 1 _ _ _ _ hunit).trans ?_)).trans hrhs.symm
  refine projPt_eq_of_proportional 1 1 _ _ _ _ ?_ ?_ ?_
  · dsimp only [lawX, l1X]; ring
  · dsimp only [lawX, lawZ, l1X, l1Z]; ring
  · dsimp only [lawZ, l1Z]; ring

/-! ### Associativity via the generic point of `U_Z ×_K U_Z ×_K U_Z` and Mathlib's `WeierstrassCurve` -/

private lemma char_zero_of_K_alg {F : Type u} [Field F] [Algebra K F] :
    (2 : F) ≠ 0 ∧ (3 : F) ≠ 0 := by
  constructor
  · intro h
    have : algebraMap K F (2 : K) = 0 := by simpa [map_ofNat] using h
    exact two_ne_zero_K ((RingHom.injective (algebraMap K F)) (by simpa using this))
  · intro h
    have : algebraMap K F (3 : K) = 0 := by simpa [map_ofNat] using h
    have h3 : (3 : K) = 0 := (RingHom.injective (algebraMap K F)) (by simpa using this)
    have : (3 : ℚ) = 0 := congrArg ULift.down h3
    norm_num at this

private lemma nonsingular_of_eq {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {x y : F} (heq : y ^ 2 = x ^ 3 - x) :
    WeierstrassCurve.Affine.Nonsingular (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve.Affine F) x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨by rw [WeierstrassCurve.Affine.equation_iff]; simp only [zero_mul, add_zero]; linear_combination heq, ?_⟩
  by_cases hy : y = 0
  · left
    simp only [hy, mul_zero, zero_sub, neg_ne_zero]
    have hfac : x * (x - 1) * (x + 1) = 0 := by
      have : x ^ 3 - x = 0 := by rw [← heq, hy]; ring
      linear_combination this
    have hrt : x = 0 ∨ x = 1 ∨ x = -1 := by
      rcases mul_eq_zero.mp hfac with h | h
      · rcases mul_eq_zero.mp h with h | h
        · left; exact h
        · right; left; linear_combination h
      · right; right; linear_combination h
    rcases hrt with rfl | rfl | rfl
    · norm_num
    · rw [show (3 : F) * 1 ^ 2 + 0 * 1 + -1 = 2 by ring]; exact h2
    · rw [show (3 : F) * (-1) ^ 2 + 0 * (-1) + -1 = 2 by ring]; exact h2
  · right
    simpa using mul_ne_zero h2 hy

private lemma add_some_eq_l2 {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {x₁ y₁ x₂ y₂ : F} (h₁ : y₁ ^ 2 = x₁ ^ 3 - x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 - x₂)
    (hx : x₁ ≠ x₂) :
    letI : DecidableEq F := Classical.decEq F
    have hd : l2Z x₁ y₁ 1 x₂ y₂ 1 ≠ 0 := by
      rw [l2Z_affine h₁ h₂]; exact pow_ne_zero 3 (sub_ne_zero.mpr (Ne.symm hx))
    have hc12 : curveEq (l2X x₁ y₁ 1 x₂ y₂ 1) (l2Y x₁ y₁ 1 x₂ y₂ 1) (l2Z x₁ y₁ 1 x₂ y₂ 1) = 0 :=
      l2_on_curve (by dsimp only [curveEq]; linear_combination h₁)
        (by dsimp only [curveEq]; linear_combination h₂)
    have h₁₂ : (l2Y x₁ y₁ 1 x₂ y₂ 1 / l2Z x₁ y₁ 1 x₂ y₂ 1) ^ 2 =
        (l2X x₁ y₁ 1 x₂ y₂ 1 / l2Z x₁ y₁ 1 x₂ y₂ 1) ^ 3 -
          (l2X x₁ y₁ 1 x₂ y₂ 1 / l2Z x₁ y₁ 1 x₂ y₂ 1) := by
      field_simp [hd]
      dsimp only [curveEq] at hc12
      linear_combination hc12
    @HAdd.hAdd (WeierstrassCurve.Affine.Point (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve.Affine F))
        (WeierstrassCurve.Affine.Point (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve.Affine F))
        (WeierstrassCurve.Affine.Point (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve.Affine F)) _
      (@WeierstrassCurve.Affine.Point.some F _ (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve.Affine F) x₁ y₁
        (nonsingular_of_eq h2 h3 h₁))
      (@WeierstrassCurve.Affine.Point.some F _ (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve.Affine F) x₂ y₂
        (nonsingular_of_eq h2 h3 h₂)) =
      @WeierstrassCurve.Affine.Point.some F _ (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve.Affine F)
        (l2X x₁ y₁ 1 x₂ y₂ 1 / l2Z x₁ y₁ 1 x₂ y₂ 1)
        (l2Y x₁ y₁ 1 x₂ y₂ 1 / l2Z x₁ y₁ 1 x₂ y₂ 1)
        (nonsingular_of_eq h2 h3 h₁₂) := by
  intro hd hc12 h₁₂
  letI : DecidableEq F := Classical.decEq F
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  congr 1
  · simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hx]
    rw [l2_match_chord_x h₁ h₂, l2Z_affine h₁ h₂]
    have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hne' : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    field_simp [hne, hne']
    ring
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope_of_X_ne hx]
    rw [l2_match_chord_y h₁ h₂, l2Z_affine h₁ h₂]
    have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hne' : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    field_simp [hne, hne']
    ring

private lemma isOpenImmersion_pullbackSpec_comp
    {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    (u : Spec (.of A) ⟶ X) (v : Spec (.of B) ⟶ Y)
    [IsOpenImmersion u] [IsOpenImmersion v]
    (hu : Spec.map (CommRingCat.ofHom (algebraMap K A)) = u ≫ f)
    (hv : Spec.map (CommRingCat.ofHom (algebraMap K B)) = v ≫ g) :
    IsOpenImmersion ((pullbackSpecIso K A B).inv ≫
      Limits.pullback.map
        (Spec.map (CommRingCat.ofHom (algebraMap K A)))
        (Spec.map (CommRingCat.ofHom (algebraMap K B)))
        f g u v (𝟙 _) ((Category.comp_id _).trans hu) ((Category.comp_id _).trans hv)) := by
  haveI : IsOpenImmersion
      (Limits.pullback.map
        (Spec.map (CommRingCat.ofHom (algebraMap K A)))
        (Spec.map (CommRingCat.ofHom (algebraMap K B)))
        f g u v (𝟙 _) ((Category.comp_id _).trans hu) ((Category.comp_id _).trans hv)) :=
    @Scheme.pullback_map_isOpenImmersion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      inferInstance inferInstance inferInstance
  exact IsOpenImmersion.comp _ _

private lemma curveEq_one_of_eq {F : Type u} [CommRing F] {x y : F} (h : y ^ 2 = x ^ 3 - x) :
    curveEq x y 1 = 0 := by
  dsimp only [curveEq]; linear_combination h

private lemma map_affZ_eq {S : Type u} [CommRing S] [Algebra K S] (φ : affZRing K →ₐ[K] S) :
    φ (yAffZ K) ^ 2 = φ (xAffZ K) ^ 3 - φ (xAffZ K) := by
  have h := congrArg φ (affZ_eq K)
  rw [map_add, map_sub, map_pow, map_pow, map_zero] at h
  exact eq_of_sub_eq_zero (by rw [← h]; ring)

private lemma l2_assoc_of_ne {F : Type u} [Field F] (h2F : (2 : F) ≠ 0) (h3F : (3 : F) ≠ 0)
    {x₁ y₁ x₂ y₂ x₃ y₃ : F}
    (h1 : y₁ ^ 2 = x₁ ^ 3 - x₁) (h2 : y₂ ^ 2 = x₂ ^ 3 - x₂) (h3 : y₃ ^ 2 = x₃ ^ 3 - x₃)
    (hx12 : x₁ ≠ x₂) (hx23 : x₂ ≠ x₃)
    (hx12_3 : l2X x₁ y₁ 1 x₂ y₂ 1 / l2Z x₁ y₁ 1 x₂ y₂ 1 ≠ x₃)
    (hx1_23 : x₁ ≠ l2X x₂ y₂ 1 x₃ y₃ 1 / l2Z x₂ y₂ 1 x₃ y₃ 1) :
    let x₁₂ := l2X x₁ y₁ 1 x₂ y₂ 1 / l2Z x₁ y₁ 1 x₂ y₂ 1
    let y₁₂ := l2Y x₁ y₁ 1 x₂ y₂ 1 / l2Z x₁ y₁ 1 x₂ y₂ 1
    let x₂₃ := l2X x₂ y₂ 1 x₃ y₃ 1 / l2Z x₂ y₂ 1 x₃ y₃ 1
    let y₂₃ := l2Y x₂ y₂ 1 x₃ y₃ 1 / l2Z x₂ y₂ 1 x₃ y₃ 1
    l2Z x₁ y₁ 1 x₂ y₂ 1 ≠ 0 ∧ l2Z x₂ y₂ 1 x₃ y₃ 1 ≠ 0 ∧
    curveEq x₁₂ y₁₂ 1 = 0 ∧ curveEq x₂₃ y₂₃ 1 = 0 ∧
    l2Z x₁₂ y₁₂ 1 x₃ y₃ 1 ≠ 0 ∧ l2Z x₁ y₁ 1 x₂₃ y₂₃ 1 ≠ 0 ∧
    l2X x₁₂ y₁₂ 1 x₃ y₃ 1 / l2Z x₁₂ y₁₂ 1 x₃ y₃ 1 =
      l2X x₁ y₁ 1 x₂₃ y₂₃ 1 / l2Z x₁ y₁ 1 x₂₃ y₂₃ 1 ∧
    l2Y x₁₂ y₁₂ 1 x₃ y₃ 1 / l2Z x₁₂ y₁₂ 1 x₃ y₃ 1 =
      l2Y x₁ y₁ 1 x₂₃ y₂₃ 1 / l2Z x₁ y₁ 1 x₂₃ y₂₃ 1 := by
  have hc1 : curveEq x₁ y₁ 1 = 0 := curveEq_one_of_eq h1
  have hc2 : curveEq x₂ y₂ 1 = 0 := curveEq_one_of_eq h2
  have hc3 : curveEq x₃ y₃ 1 = 0 := curveEq_one_of_eq h3
  letI : DecidableEq F := Classical.decEq F
  let p₁ : WeierstrassCurve.Affine.Point (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve.Affine F) :=
    .some x₁ y₁ (nonsingular_of_eq h2F h3F h1)
  let p₂ : WeierstrassCurve.Affine.Point (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve.Affine F) :=
    .some x₂ y₂ (nonsingular_of_eq h2F h3F h2)
  let p₃ : WeierstrassCurve.Affine.Point (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve.Affine F) :=
    .some x₃ y₃ (nonsingular_of_eq h2F h3F h3)
  let x₁₂ := l2X x₁ y₁ 1 x₂ y₂ 1 / l2Z x₁ y₁ 1 x₂ y₂ 1
  let y₁₂ := l2Y x₁ y₁ 1 x₂ y₂ 1 / l2Z x₁ y₁ 1 x₂ y₂ 1
  let x₂₃ := l2X x₂ y₂ 1 x₃ y₃ 1 / l2Z x₂ y₂ 1 x₃ y₃ 1
  let y₂₃ := l2Y x₂ y₂ 1 x₃ y₃ 1 / l2Z x₂ y₂ 1 x₃ y₃ 1
  have hd₁₂ : l2Z x₁ y₁ 1 x₂ y₂ 1 ≠ 0 := by
    rw [l2Z_affine h1 h2]; exact pow_ne_zero 3 (sub_ne_zero.mpr (Ne.symm hx12))
  have hd₂₃ : l2Z x₂ y₂ 1 x₃ y₃ 1 ≠ 0 := by
    rw [l2Z_affine h2 h3]; exact pow_ne_zero 3 (sub_ne_zero.mpr (Ne.symm hx23))
  have h12 : y₁₂ ^ 2 = x₁₂ ^ 3 - x₁₂ := by
    have hc := l2_on_curve hc1 hc2; dsimp only [curveEq] at hc
    dsimp only [x₁₂, y₁₂]; field_simp [hd₁₂]; linear_combination hc
  have h23 : y₂₃ ^ 2 = x₂₃ ^ 3 - x₂₃ := by
    have hc := l2_on_curve hc2 hc3; dsimp only [curveEq] at hc
    dsimp only [x₂₃, y₂₃]; field_simp [hd₂₃]; linear_combination hc
  have hc12 : curveEq x₁₂ y₁₂ 1 = 0 := curveEq_one_of_eq h12
  have hc23 : curveEq x₂₃ y₂₃ 1 = 0 := curveEq_one_of_eq h23
  have hd₁₂_3 : l2Z x₁₂ y₁₂ 1 x₃ y₃ 1 ≠ 0 := by
    rw [l2Z_affine h12 h3]; exact pow_ne_zero 3 (sub_ne_zero.mpr (Ne.symm hx12_3))
  have hd₁_23 : l2Z x₁ y₁ 1 x₂₃ y₂₃ 1 ≠ 0 := by
    rw [l2Z_affine h1 h23]; exact pow_ne_zero 3 (sub_ne_zero.mpr (Ne.symm hx1_23))
  have hpt_assoc :
      l2X x₁₂ y₁₂ 1 x₃ y₃ 1 / l2Z x₁₂ y₁₂ 1 x₃ y₃ 1 =
        l2X x₁ y₁ 1 x₂₃ y₂₃ 1 / l2Z x₁ y₁ 1 x₂₃ y₂₃ 1 ∧
      l2Y x₁₂ y₁₂ 1 x₃ y₃ 1 / l2Z x₁₂ y₁₂ 1 x₃ y₃ 1 =
        l2Y x₁ y₁ 1 x₂₃ y₂₃ 1 / l2Z x₁ y₁ 1 x₂₃ y₂₃ 1 := by
    have h := add_assoc p₁ p₂ p₃
    rw [add_some_eq_l2 h2F h3F h1 h2 hx12, add_some_eq_l2 h2F h3F h12 h3 hx12_3,
      add_some_eq_l2 h2F h3F h2 h3 hx23, add_some_eq_l2 h2F h3F h1 h23 hx1_23] at h
    injection h with hx hy
    exact ⟨hx, hy⟩
  exact ⟨hd₁₂, hd₂₃, hc12, hc23, hd₁₂_3, hd₁_23, hpt_assoc.1, hpt_assoc.2⟩

private lemma isUnit_coord0_one {R : Type u} [CommRing R] (x y : R) :
    IsUnit (coord 0 x y (1 : R)) :=
  isUnit_one

private lemma mul_assoc_on_generic {F : Type u} [Field F] [Algebra K F]
    (ιF : Spec (.of F) ⟶ ((EOver ⊗ EOver) ⊗ EOver).left)
    {x₁ y₁ x₂ y₂ x₃ y₃ : F}
    (h1 : y₁ ^ 2 = x₁ ^ 3 - x₁) (h2 : y₂ ^ 2 = x₂ ^ 3 - x₂) (h3 : y₃ ^ 2 = x₃ ^ 3 - x₃)
    (hx12 : x₁ ≠ x₂) (hx23 : x₂ ≠ x₃)
    (hx12_3 : l2X x₁ y₁ 1 x₂ y₂ 1 / l2Z x₁ y₁ 1 x₂ y₂ 1 ≠ x₃)
    (hx1_23 : x₁ ≠ l2X x₂ y₂ 1 x₃ y₃ 1 / l2Z x₂ y₂ 1 x₃ y₃ 1)
    (hp1 : ιF ≫ (fst (EOver ⊗ EOver) EOver).left ≫ Limits.pullback.fst EOver.hom EOver.hom =
      projPt 0 x₁ y₁ 1 (curveEq_one_of_eq h1) (isUnit_coord0_one x₁ y₁))
    (hp2 : ιF ≫ (fst (EOver ⊗ EOver) EOver).left ≫ Limits.pullback.snd EOver.hom EOver.hom =
      projPt 0 x₂ y₂ 1 (curveEq_one_of_eq h2) (isUnit_coord0_one x₂ y₂))
    (hp3 : ιF ≫ (snd (EOver ⊗ EOver) EOver).left =
      projPt 0 x₃ y₃ 1 (curveEq_one_of_eq h3) (isUnit_coord0_one x₃ y₃)) :
    ιF ≫ ((mulOver ▷ EOver) ≫ mulOver).left =
      ιF ≫ ((α_ EOver EOver EOver).hom ≫ (EOver ◁ mulOver) ≫ mulOver).left := by
  have ⟨h2F, h3F⟩ := char_zero_of_K_alg (F := F)
  have ⟨hd₁₂, hd₂₃, hc12, hc23, hd₁₂_3, hd₁_23, hx_div, hy_div⟩ :=
    l2_assoc_of_ne h2F h3F h1 h2 h3 hx12 hx23 hx12_3 hx1_23
  let x₁₂ := l2X x₁ y₁ 1 x₂ y₂ 1 / l2Z x₁ y₁ 1 x₂ y₂ 1
  let y₁₂ := l2Y x₁ y₁ 1 x₂ y₂ 1 / l2Z x₁ y₁ 1 x₂ y₂ 1
  let x₂₃ := l2X x₂ y₂ 1 x₃ y₃ 1 / l2Z x₂ y₂ 1 x₃ y₃ 1
  let y₂₃ := l2Y x₂ y₂ 1 x₃ y₃ 1 / l2Z x₂ y₂ 1 x₃ y₃ 1
  have hc1 : curveEq x₁ y₁ 1 = 0 := curveEq_one_of_eq h1
  have hc2 : curveEq x₂ y₂ 1 = 0 := curveEq_one_of_eq h2
  have hc3 : curveEq x₃ y₃ 1 = 0 := curveEq_one_of_eq h3
  let q1 : Spec (.of F) ⟶ EOver.left := projPt 0 x₁ y₁ 1 hc1 (isUnit_coord0_one x₁ y₁)
  let q2 : Spec (.of F) ⟶ EOver.left := projPt 0 x₂ y₂ 1 hc2 (isUnit_coord0_one x₂ y₂)
  let q3 : Spec (.of F) ⟶ EOver.left := projPt 0 x₃ y₃ 1 hc3 (isUnit_coord0_one x₃ y₃)
  let q12 : Spec (.of F) ⟶ EOver.left := projPt 0 x₁₂ y₁₂ 1 hc12 (isUnit_coord0_one x₁₂ y₁₂)
  let q23 : Spec (.of F) ⟶ EOver.left := projPt 0 x₂₃ y₂₃ 1 hc23 (isUnit_coord0_one x₂₃ y₂₃)
  have h12_eq : ιF ≫ (fst (EOver ⊗ EOver) EOver).left ≫ mulOver.left = q12 := by
    have hl : ιF ≫ (fst (EOver ⊗ EOver) EOver).left =
        Limits.pullback.lift q1 q2 ((projPt_comp_hom 0 _ _ _ hc1 _).trans (projPt_comp_hom 0 _ _ _ hc2 _).symm) := by
      apply Limits.pullback.hom_ext
      · exact (Category.assoc _ _ _).trans (hp1.trans (Limits.pullback.lift_fst q1 q2 _).symm)
      · exact (Category.assoc _ _ _).trans (hp2.trans (Limits.pullback.lift_snd q1 q2 _).symm)
    rw [← Category.assoc, hl, show mulOver.left = mulScheme from rfl]
    refine (mulScheme_comp_projPt 0 0 2 0 hc1 hc2 (isUnit_coord0_one x₁ y₁) (isUnit_coord0_one x₂ y₂)
      (IsUnit.mk0 _ hd₁₂)).trans ?_
    refine projPt_eq_of_proportional 0 0 _ _ _ _ ?_ ?_ ?_
    · dsimp only [x₁₂, y₁₂, lawX, lawY]; field_simp [hd₁₂]
    · dsimp only [x₁₂, lawX, lawZ]; field_simp [hd₁₂]
    · dsimp only [y₁₂, lawY, lawZ]; field_simp [hd₁₂]
  have h23_eq : ιF ≫ ((α_ EOver EOver EOver).hom.left ≫ (snd EOver (EOver ⊗ EOver)).left) ≫
      mulOver.left = q23 := by
    have hl : ιF ≫ (α_ EOver EOver EOver).hom.left ≫ (snd EOver (EOver ⊗ EOver)).left =
        Limits.pullback.lift q2 q3 ((projPt_comp_hom 0 _ _ _ hc2 _).trans (projPt_comp_hom 0 _ _ _ hc3 _).symm) := by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Category.assoc,
          show (α_ EOver EOver EOver).hom.left ≫ (snd EOver (EOver ⊗ EOver)).left ≫
              Limits.pullback.fst EOver.hom EOver.hom =
            (fst (EOver ⊗ EOver) EOver).left ≫ Limits.pullback.snd EOver.hom EOver.hom from
              congrArg Over.Hom.left (associator_hom_snd_fst EOver EOver EOver)]
        exact hp2.trans (Limits.pullback.lift_fst q2 q3 _).symm
      · rw [Category.assoc, Category.assoc,
          show (α_ EOver EOver EOver).hom.left ≫ (snd EOver (EOver ⊗ EOver)).left ≫
              Limits.pullback.snd EOver.hom EOver.hom =
            (snd (EOver ⊗ EOver) EOver).left from
              congrArg Over.Hom.left (associator_hom_snd_snd EOver EOver EOver)]
        exact hp3.trans (Limits.pullback.lift_snd q2 q3 _).symm
    rw [← Category.assoc, hl, show mulOver.left = mulScheme from rfl]
    refine (mulScheme_comp_projPt 0 0 2 0 hc2 hc3 (isUnit_coord0_one x₂ y₂) (isUnit_coord0_one x₃ y₃)
      (IsUnit.mk0 _ hd₂₃)).trans ?_
    refine projPt_eq_of_proportional 0 0 _ _ _ _ ?_ ?_ ?_
    · dsimp only [x₂₃, y₂₃, lawX, lawY]; field_simp [hd₂₃]
    · dsimp only [x₂₃, lawX, lawZ]; field_simp [hd₂₃]
    · dsimp only [y₂₃, lawY, lawZ]; field_simp [hd₂₃]
  have hlhs : ιF ≫ ((mulOver ▷ EOver) ≫ mulOver).left =
      projPt 0 (lawX 2 x₁₂ y₁₂ 1 x₃ y₃ 1) (lawY 2 x₁₂ y₁₂ 1 x₃ y₃ 1) (lawZ 2 x₁₂ y₁₂ 1 x₃ y₃ 1)
        (law_on_curve 2 hc12 hc3) (IsUnit.mk0 _ hd₁₂_3) := by
    have hl : ιF ≫ (mulOver ▷ EOver).left =
        Limits.pullback.lift q12 q3 ((projPt_comp_hom 0 _ _ _ hc12 _).trans (projPt_comp_hom 0 _ _ _ hc3 _).symm) := by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc,
          show (mulOver ▷ EOver).left ≫ Limits.pullback.fst EOver.hom EOver.hom =
            (fst (EOver ⊗ EOver) EOver).left ≫ mulOver.left from
              congrArg Over.Hom.left (whiskerRight_fst mulOver EOver)]
        exact h12_eq.trans (Limits.pullback.lift_fst q12 q3 _).symm
      · rw [Category.assoc,
          show (mulOver ▷ EOver).left ≫ Limits.pullback.snd EOver.hom EOver.hom =
            (snd (EOver ⊗ EOver) EOver).left from
              congrArg Over.Hom.left (whiskerRight_snd mulOver EOver)]
        exact hp3.trans (Limits.pullback.lift_snd q12 q3 _).symm
    change ιF ≫ (mulOver ▷ EOver).left ≫ mulOver.left = _
    rw [← Category.assoc, hl]
    exact mulScheme_comp_projPt 0 0 2 0 hc12 hc3 (isUnit_coord0_one x₁₂ y₁₂) (isUnit_coord0_one x₃ y₃)
      (IsUnit.mk0 _ hd₁₂_3)
  have hrhs : ιF ≫ ((α_ EOver EOver EOver).hom ≫ (EOver ◁ mulOver) ≫ mulOver).left =
      projPt 0 (lawX 2 x₁ y₁ 1 x₂₃ y₂₃ 1) (lawY 2 x₁ y₁ 1 x₂₃ y₂₃ 1) (lawZ 2 x₁ y₁ 1 x₂₃ y₂₃ 1)
        (law_on_curve 2 hc1 hc23) (IsUnit.mk0 _ hd₁_23) := by
    have hl : ιF ≫ (α_ EOver EOver EOver).hom.left ≫ (EOver ◁ mulOver).left =
        Limits.pullback.lift q1 q23 ((projPt_comp_hom 0 _ _ _ hc1 _).trans (projPt_comp_hom 0 _ _ _ hc23 _).symm) := by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, Category.assoc,
          show (EOver ◁ mulOver).left ≫ Limits.pullback.fst EOver.hom EOver.hom =
            (fst EOver (EOver ⊗ EOver)).left from
              congrArg Over.Hom.left (whiskerLeft_fst EOver mulOver),
          show (α_ EOver EOver EOver).hom.left ≫ (fst EOver (EOver ⊗ EOver)).left =
            (fst (EOver ⊗ EOver) EOver).left ≫ Limits.pullback.fst EOver.hom EOver.hom from
              congrArg Over.Hom.left (associator_hom_fst EOver EOver EOver)]
        exact hp1.trans (Limits.pullback.lift_fst q1 q23 _).symm
      · rw [Category.assoc, Category.assoc,
          show (EOver ◁ mulOver).left ≫ Limits.pullback.snd EOver.hom EOver.hom =
            (snd EOver (EOver ⊗ EOver)).left ≫ mulOver.left from
              congrArg Over.Hom.left (whiskerLeft_snd EOver mulOver)]
        exact h23_eq.trans (Limits.pullback.lift_snd q1 q23 _).symm
    change ((ιF ≫ (α_ EOver EOver EOver).hom.left) ≫ (EOver ◁ mulOver).left) ≫ mulOver.left = _
    rw [Category.assoc ιF, hl]
    exact mulScheme_comp_projPt 0 0 2 0 hc1 hc23 (isUnit_coord0_one x₁ y₁) (isUnit_coord0_one x₂₃ y₂₃)
      (IsUnit.mk0 _ hd₁_23)
  rw [hlhs, hrhs]
  have hx_eq : l2X x₁₂ y₁₂ 1 x₃ y₃ 1 * l2Z x₁ y₁ 1 x₂₃ y₂₃ 1 =
      l2X x₁ y₁ 1 x₂₃ y₂₃ 1 * l2Z x₁₂ y₁₂ 1 x₃ y₃ 1 :=
    (div_eq_div_iff hd₁₂_3 hd₁_23).mp hx_div
  have hy_eq : l2Y x₁₂ y₁₂ 1 x₃ y₃ 1 * l2Z x₁ y₁ 1 x₂₃ y₂₃ 1 =
      l2Y x₁ y₁ 1 x₂₃ y₂₃ 1 * l2Z x₁₂ y₁₂ 1 x₃ y₃ 1 :=
    (div_eq_div_iff hd₁₂_3 hd₁_23).mp hy_div
  refine projPt_eq_of_proportional 0 0 _ _ _ _ ?_ hx_eq hy_eq
  change l2X x₁₂ y₁₂ 1 x₃ y₃ 1 * l2Y x₁ y₁ 1 x₂₃ y₂₃ 1 =
    l2X x₁ y₁ 1 x₂₃ y₂₃ 1 * l2Y x₁₂ y₁₂ 1 x₃ y₃ 1
  have hcross : l2X x₁₂ y₁₂ 1 x₃ y₃ 1 * l2Y x₁ y₁ 1 x₂₃ y₂₃ 1 *
      (l2Z x₁ y₁ 1 x₂₃ y₂₃ 1 * l2Z x₁₂ y₁₂ 1 x₃ y₃ 1) =
      l2X x₁ y₁ 1 x₂₃ y₂₃ 1 * l2Y x₁₂ y₁₂ 1 x₃ y₃ 1 *
      (l2Z x₁ y₁ 1 x₂₃ y₂₃ 1 * l2Z x₁₂ y₁₂ 1 x₃ y₃ 1) := by
    calc _ = (l2X x₁₂ y₁₂ 1 x₃ y₃ 1 * l2Z x₁ y₁ 1 x₂₃ y₂₃ 1) *
            (l2Y x₁ y₁ 1 x₂₃ y₂₃ 1 * l2Z x₁₂ y₁₂ 1 x₃ y₃ 1) := by ring
      _ = (l2X x₁ y₁ 1 x₂₃ y₂₃ 1 * l2Z x₁₂ y₁₂ 1 x₃ y₃ 1) *
            (l2Y x₁₂ y₁₂ 1 x₃ y₃ 1 * l2Z x₁ y₁ 1 x₂₃ y₂₃ 1) := by rw [hx_eq, hy_eq]
      _ = _ := by ring
  exact mul_right_cancel₀ (mul_ne_zero hd₁_23 hd₁₂_3) hcross

private lemma r3_distinct_coords {R3 F : Type u} [CommRing R3] [Algebra K R3] [Field F] [Algebra K F]
    (i1 i2 i3 : affZRing K →ₐ[K] R3)
    (ev : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : K),
      b₁ ^ 2 - a₁ ^ 3 + a₁ = 0 → b₂ ^ 2 - a₂ ^ 3 + a₂ = 0 → b₃ ^ 2 - a₃ ^ 3 + a₃ = 0 →
      R3 →ₐ[K] K)
    (hev1 : ∀ a₁ b₁ a₂ b₂ a₃ b₃ e₁ e₂ e₃ t, ev a₁ b₁ a₂ b₂ a₃ b₃ e₁ e₂ e₃ (i1 t) = liftAffZ K a₁ b₁ e₁ t)
    (hev2 : ∀ a₁ b₁ a₂ b₂ a₃ b₃ e₁ e₂ e₃ t, ev a₁ b₁ a₂ b₂ a₃ b₃ e₁ e₂ e₃ (i2 t) = liftAffZ K a₂ b₂ e₂ t)
    (hev3 : ∀ a₁ b₁ a₂ b₂ a₃ b₃ e₁ e₂ e₃ t, ev a₁ b₁ a₂ b₂ a₃ b₃ e₁ e₂ e₃ (i3 t) = liftAffZ K a₃ b₃ e₃ t)
    (emb : R3 →ₐ[K] F) (hemb_inj : Function.Injective emb) :
    let x₁ := emb (i1 (xAffZ K)); let y₁ := emb (i1 (yAffZ K))
    let x₂ := emb (i2 (xAffZ K)); let y₂ := emb (i2 (yAffZ K))
    let x₃ := emb (i3 (xAffZ K)); let y₃ := emb (i3 (yAffZ K))
    x₁ ≠ x₂ ∧ x₂ ≠ x₃ ∧
    l2X x₁ y₁ 1 x₂ y₂ 1 / l2Z x₁ y₁ 1 x₂ y₂ 1 ≠ x₃ ∧
    x₁ ≠ l2X x₂ y₂ 1 x₃ y₃ 1 / l2Z x₂ y₂ 1 x₃ y₃ 1 := by
  let x₁ := emb (i1 (xAffZ K)); let y₁ := emb (i1 (yAffZ K))
  let x₂ := emb (i2 (xAffZ K)); let y₂ := emb (i2 (yAffZ K))
  let x₃ := emb (i3 (xAffZ K)); let y₃ := emb (i3 (yAffZ K))
  have h1 : y₁ ^ 2 = x₁ ^ 3 - x₁ := map_affZ_eq (emb.comp i1)
  have h2 : y₂ ^ 2 = x₂ ^ 3 - x₂ := map_affZ_eq (emb.comp i2)
  have h3 : y₃ ^ 2 = x₃ ^ 3 - x₃ := map_affZ_eq (emb.comp i3)
  have hx12 : x₁ ≠ x₂ := fun heq => by
    have h := congrArg (ev 0 0 1 0 0 0 (by ring) (by ring) (by ring)) (hemb_inj heq)
    rw [hev1, hev2, liftAffZ_x, liftAffZ_x] at h
    exact zero_ne_one (congrArg ULift.down h)
  have hx23 : x₂ ≠ x₃ := fun heq => by
    have h := congrArg (ev 0 0 0 0 1 0 (by ring) (by ring) (by ring)) (hemb_inj heq)
    rw [hev2, hev3, liftAffZ_x, liftAffZ_x] at h
    exact zero_ne_one (congrArg ULift.down h)
  have hx12_3 : l2X x₁ y₁ 1 x₂ y₂ 1 / l2Z x₁ y₁ 1 x₂ y₂ 1 ≠ x₃ := fun heq => by
    have hd : l2Z x₁ y₁ 1 x₂ y₂ 1 ≠ 0 := by
      rw [l2Z_affine h1 h2]; exact pow_ne_zero 3 (sub_ne_zero.mpr (Ne.symm hx12))
    have hmul : l2X x₁ y₁ 1 x₂ y₂ 1 = x₃ * l2Z x₁ y₁ 1 x₂ y₂ 1 := (div_eq_iff hd).mp heq
    have hr : emb (l2X (i1 (xAffZ K)) (i1 (yAffZ K)) 1 (i2 (xAffZ K)) (i2 (yAffZ K)) 1) =
        emb (i3 (xAffZ K) * l2Z (i1 (xAffZ K)) (i1 (yAffZ K)) 1 (i2 (xAffZ K)) (i2 (yAffZ K)) 1) := by
      simpa [l2X, l2Z, x₁, y₁, x₂, y₂, x₃, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
        using hmul
    have h := congrArg (ev 0 0 1 0 1 0 (by ring) (by ring) (by ring)) (hemb_inj hr)
    simp only [l2X, l2Z, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
      hev1, hev2, hev3, liftAffZ_x, liftAffZ_y] at h
    have hq : (-1 : ℚ) = 1 := by
      have := congrArg ULift.down h; simpa using this
    norm_num at hq
  have hx1_23 : x₁ ≠ l2X x₂ y₂ 1 x₃ y₃ 1 / l2Z x₂ y₂ 1 x₃ y₃ 1 := fun heq => by
    have hd : l2Z x₂ y₂ 1 x₃ y₃ 1 ≠ 0 := by
      rw [l2Z_affine h2 h3]; exact pow_ne_zero 3 (sub_ne_zero.mpr (Ne.symm hx23))
    have hmul : x₁ * l2Z x₂ y₂ 1 x₃ y₃ 1 = l2X x₂ y₂ 1 x₃ y₃ 1 := (eq_div_iff hd).mp heq
    have hr : emb (i1 (xAffZ K) * l2Z (i2 (xAffZ K)) (i2 (yAffZ K)) 1 (i3 (xAffZ K)) (i3 (yAffZ K)) 1) =
        emb (l2X (i2 (xAffZ K)) (i2 (yAffZ K)) 1 (i3 (xAffZ K)) (i3 (yAffZ K)) 1) := by
      simpa [l2X, l2Z, x₁, x₂, y₂, x₃, y₃, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
        using hmul
    have h := congrArg (ev 1 0 0 0 1 0 (by ring) (by ring) (by ring)) (hemb_inj hr)
    simp only [l2X, l2Z, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
      hev1, hev2, hev3, liftAffZ_x, liftAffZ_y] at h
    have hq : (1 : ℚ) = -1 := by
      have := congrArg ULift.down h; simpa using this
    norm_num at hq
  exact ⟨hx12, hx23, hx12_3, hx1_23⟩

private lemma pullbackSpec_map_fst {A B : Type u} [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    (p : Spec (.of A) ⟶ X) (q : Spec (.of B) ⟶ Y)
    (hp : p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (hq : q ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K B))) :
    ((pullbackSpecIso K A B).inv ≫
      Limits.pullback.map (Spec.map (CommRingCat.ofHom (algebraMap K A)))
        (Spec.map (CommRingCat.ofHom (algebraMap K B))) f g p q (𝟙 _)
        ((Category.comp_id _).trans hp.symm) ((Category.comp_id _).trans hq.symm)) ≫
      Limits.pullback.fst f g =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] B).toRingHom) ≫ p := by
  rw [Category.assoc, Limits.pullback.lift_fst, pullbackSpecIso_inv_fst_assoc]; rfl

private lemma pullbackSpec_map_snd {A B : Type u} [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    (p : Spec (.of A) ⟶ X) (q : Spec (.of B) ⟶ Y)
    (hp : p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (hq : q ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K B))) :
    ((pullbackSpecIso K A B).inv ≫
      Limits.pullback.map (Spec.map (CommRingCat.ofHom (algebraMap K A)))
        (Spec.map (CommRingCat.ofHom (algebraMap K B))) f g p q (𝟙 _)
        ((Category.comp_id _).trans hp.symm) ((Category.comp_id _).trans hq.symm)) ≫
      Limits.pullback.snd f g =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : B →ₐ[K] A ⊗[K] B).toRingHom) ≫ q := by
  rw [Category.assoc, Limits.pullback.lift_snd, pullbackSpecIso_inv_snd_assoc]; rfl

set_option maxHeartbeats 800000 in
lemma mul_assoc_EOver :
    (mulOver ▷ EOver) ≫ mulOver =
      (α_ EOver EOver EOver).hom ≫ (EOver ◁ mulOver) ≫ mulOver := by
  apply Over.OverMorphism.ext
  let R1 := affZRing K
  let R2 := R1 ⊗[K] R1
  letI : CommRing R2 := Algebra.TensorProduct.instCommRing
  letI : Algebra K R2 := Algebra.TensorProduct.leftAlgebra
  let R3 := R2 ⊗[K] R1
  letI : CommRing R3 := Algebra.TensorProduct.instCommRing
  letI : Algebra K R3 := Algebra.TensorProduct.leftAlgebra
  let prodZZ : Spec (.of R2) ⟶ E2 := prodChart 0 0
  let cZ : Spec (.of R1) ⟶ EOver.left := chartZ
  let prodZZZ : Spec (.of R3) ⟶
      ((EOver ⊗ EOver) ⊗ EOver).left :=
    (pullbackSpecIso K R2 R1).inv ≫
      Limits.pullback.map
        (Spec.map (CommRingCat.ofHom (algebraMap K R2)))
        (Spec.map (CommRingCat.ofHom (algebraMap K R1)))
        (Limits.pullback.fst EOver.hom EOver.hom ≫ EOver.hom) EOver.hom
        prodZZ cZ (𝟙 _)
        ((Category.comp_id _).trans (prodChart_comp_hom 0 0).symm)
        ((Category.comp_id _).trans chartZ_comp_hom.symm)
  haveI : IsOpenImmersion prodZZ := instIsOpenImmersionProdChart 0 0
  haveI : IsOpenImmersion cZ := instIsOpenImmersionChartOver 0
  haveI : IsOpenImmersion prodZZZ :=
    isOpenImmersion_pullbackSpec_comp
      (Limits.pullback.fst EOver.hom EOver.hom ≫ EOver.hom) EOver.hom prodZZ cZ
      (prodChart_comp_hom 0 0).symm chartZ_comp_hom.symm
  let ev (a₁ b₁ a₂ b₂ a₃ b₃ : K) (e₁ : b₁ ^ 2 - a₁ ^ 3 + a₁ = 0)
      (e₂ : b₂ ^ 2 - a₂ ^ 3 + a₂ = 0) (e₃ : b₃ ^ 2 - a₃ ^ 3 + a₃ = 0) : R3 →ₐ[K] K :=
    Algebra.TensorProduct.lift
      (Algebra.TensorProduct.lift (liftAffZ K a₁ b₁ e₁) (liftAffZ K a₂ b₂ e₂)
        (fun _ _ => Commute.all _ _))
      (liftAffZ K a₃ b₃ e₃) (fun _ _ => Commute.all _ _)
  haveI : Nonempty (Spec (.of R3)) := by
    haveI : Nontrivial R3 := (ev 0 0 1 0 1 0 (by ring) (by ring) (by ring)).toRingHom.domain_nontrivial
    exact inferInstance
  haveI : Nonempty ((EOver ⊗ EOver) ⊗ EOver).left := ⟨prodZZZ (Classical.arbitrary _)⟩
  haveI : Subsingleton (Spec (.of K)) := instSubsingletonSpecK
  haveI : IsIntegral (Spec (.of K)) := inferInstance
  haveI : UniversallyOpen EOver.hom := inferInstance
  haveI : IsIntegral EOver.left := instIsIntegralEOver
  haveI : IsLocallyNoetherian EOver.left := instIsLocallyNoetherianE
  haveI : IsIntegral E2 := instIsIntegralE2
  haveI : IsLocallyNoetherian E2 := instIsLocallyNoetherianE2
  haveI : IsIntegral ((EOver ⊗ EOver) ⊗ EOver).left :=
    isIntegral_of_isOpenImmersion (Limits.pullbackSymmetry
      (Limits.pullback.fst EOver.hom EOver.hom ≫ EOver.hom) EOver.hom).hom
  haveI : IsIntegral (Spec (.of R3)) := isIntegral_of_isOpenImmersion prodZZZ
  haveI : IsDomain R3 :=
    (AlgebraicGeometry.affine_isIntegral_iff (.of R3)).mp (inferInstance : IsIntegral (Spec (.of R3)))
  let F := FractionRing R3
  let locF : Spec (.of F) ⟶ Spec (.of R3) := Spec.map (CommRingCat.ofHom (algebraMap R3 F))
  let ιF : Spec (.of F) ⟶ ((EOver ⊗ EOver) ⊗ EOver).left := locF ≫ prodZZZ
  haveI : IsDominant prodZZZ :=
    ⟨dense_of_isOpen_nonempty prodZZZ.isOpenEmbedding.isOpen_range
      ⟨prodZZZ (Classical.arbitrary _), ⟨_, rfl⟩⟩⟩
  haveI : IsDominant locF := isDominant_spec_fractionRing
  haveI : IsDominant ιF := ⟨prodZZZ.denseRange.comp locF.denseRange prodZZZ.continuous⟩
  refine AlgebraicGeometry.ext_of_isDominant_of_isSeparated EOver.hom
    (by rw [((mulOver ▷ EOver) ≫ mulOver).w, ((α_ EOver EOver EOver).hom ≫ (EOver ◁ mulOver) ≫ mulOver).w])
    ιF ?_
  let emb : R3 →ₐ[K] F := IsScalarTower.toAlgHom K R3 F
  let i12 : R2 →ₐ[K] R3 := Algebra.TensorProduct.includeLeft
  let i1 : R1 →ₐ[K] R3 := i12.comp Algebra.TensorProduct.includeLeft
  let i2 : R1 →ₐ[K] R3 := i12.comp Algebra.TensorProduct.includeRight
  let i3 : R1 →ₐ[K] R3 := Algebra.TensorProduct.includeRight
  have h1 := map_affZ_eq (emb.comp i1)
  have h2 := map_affZ_eq (emb.comp i2)
  have h3 := map_affZ_eq (emb.comp i3)
  have hdist :=
    r3_distinct_coords i1 i2 i3 ev
      (fun a₁ b₁ a₂ b₂ a₃ b₃ e₁ e₂ e₃ t => by
        have hl : ev a₁ b₁ a₂ b₂ a₃ b₃ e₁ e₂ e₃ (i1 t) =
            (Algebra.TensorProduct.lift (liftAffZ K a₁ b₁ e₁) (liftAffZ K a₂ b₂ e₂)
              (fun _ _ => Commute.all _ _)) (t ⊗ₜ[K] 1) * (liftAffZ K a₃ b₃ e₃) 1 :=
          Algebra.TensorProduct.lift_tmul _ _ _ _ _
        rw [hl, map_one, mul_one, Algebra.TensorProduct.lift_tmul, map_one, mul_one])
      (fun a₁ b₁ a₂ b₂ a₃ b₃ e₁ e₂ e₃ t => by
        have hl : ev a₁ b₁ a₂ b₂ a₃ b₃ e₁ e₂ e₃ (i2 t) =
            (Algebra.TensorProduct.lift (liftAffZ K a₁ b₁ e₁) (liftAffZ K a₂ b₂ e₂)
              (fun _ _ => Commute.all _ _)) (1 ⊗ₜ[K] t) * (liftAffZ K a₃ b₃ e₃) 1 :=
          Algebra.TensorProduct.lift_tmul _ _ _ _ _
        rw [hl, map_one, mul_one, Algebra.TensorProduct.lift_tmul, map_one, one_mul])
      (fun a₁ b₁ a₂ b₂ a₃ b₃ e₁ e₂ e₃ t => by
        have hl : ev a₁ b₁ a₂ b₂ a₃ b₃ e₁ e₂ e₃ (i3 t) =
            (Algebra.TensorProduct.lift (liftAffZ K a₁ b₁ e₁) (liftAffZ K a₂ b₂ e₂)
              (fun _ _ => Commute.all _ _)) 1 * (liftAffZ K a₃ b₃ e₃) t :=
          Algebra.TensorProduct.lift_tmul _ _ _ _ _
        rw [hl, map_one, one_mul])
      emb (IsFractionRing.injective R3 F)
  have hpf := pullbackSpec_map_fst (Limits.pullback.fst EOver.hom EOver.hom ≫ EOver.hom)
    EOver.hom prodZZ cZ (prodChart_comp_hom 0 0) chartZ_comp_hom
  have hps := pullbackSpec_map_snd (Limits.pullback.fst EOver.hom EOver.hom ≫ EOver.hom)
    EOver.hom prodZZ cZ (prodChart_comp_hom 0 0) chartZ_comp_hom
  have hpc_fst : prodZZ ≫ Limits.pullback.fst EOver.hom EOver.hom =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : R1 →ₐ[K] R2).toRingHom) ≫ cZ :=
    prodChart_fst 0 0
  have hpc_snd : prodZZ ≫ Limits.pullback.snd EOver.hom EOver.hom =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : R1 →ₐ[K] R2).toRingHom) ≫ cZ :=
    prodChart_snd 0 0
  have hp1 : ιF ≫ (fst (EOver ⊗ EOver) EOver).left ≫ Limits.pullback.fst EOver.hom EOver.hom =
      projPt 0 (emb (i1 (xAffZ K))) (emb (i1 (yAffZ K))) 1 (curveEq_one_of_eq h1)
        (isUnit_coord0_one _ _) := by
    have h1' : prodZZZ ≫ (fst (EOver ⊗ EOver) EOver).left =
        Spec.map (CommRingCat.ofHom i12.toRingHom) ≫ prodZZ := hpf
    calc ιF ≫ (fst (EOver ⊗ EOver) EOver).left ≫ Limits.pullback.fst EOver.hom EOver.hom
        = locF ≫ (prodZZZ ≫ (fst (EOver ⊗ EOver) EOver).left) ≫
            Limits.pullback.fst EOver.hom EOver.hom := by simp only [ιF, Category.assoc]
      _ = locF ≫ Spec.map (CommRingCat.ofHom i12.toRingHom) ≫
            (prodZZ ≫ Limits.pullback.fst EOver.hom EOver.hom) := by rw [h1', Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (emb.comp i1).toRingHom) ≫ cZ := by
          rw [hpc_fst, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]; rfl
      _ = _ := by
          rw [show cZ = chart 0 from rfl, chart_eq_projPt 0]
          exact (comp_projPt (emb.comp i1) 0 (xAffZ K) (yAffZ K) 1
            (chart_on_curve 0) (isUnit_coord0_one _ _)).trans
            (projPt_eq_of_proportional 0 0 _ _ _ _ rfl
              (by rw [AlgHom.comp_apply, AlgHom.comp_apply, map_one])
              (by rw [AlgHom.comp_apply, AlgHom.comp_apply, map_one]))
  have hp2 : ιF ≫ (fst (EOver ⊗ EOver) EOver).left ≫ Limits.pullback.snd EOver.hom EOver.hom =
      projPt 0 (emb (i2 (xAffZ K))) (emb (i2 (yAffZ K))) 1 (curveEq_one_of_eq h2)
        (isUnit_coord0_one _ _) := by
    have h1' : prodZZZ ≫ (fst (EOver ⊗ EOver) EOver).left =
        Spec.map (CommRingCat.ofHom i12.toRingHom) ≫ prodZZ := hpf
    calc ιF ≫ (fst (EOver ⊗ EOver) EOver).left ≫ Limits.pullback.snd EOver.hom EOver.hom
        = locF ≫ (prodZZZ ≫ (fst (EOver ⊗ EOver) EOver).left) ≫
            Limits.pullback.snd EOver.hom EOver.hom := by simp only [ιF, Category.assoc]
      _ = locF ≫ Spec.map (CommRingCat.ofHom i12.toRingHom) ≫
            (prodZZ ≫ Limits.pullback.snd EOver.hom EOver.hom) := by rw [h1', Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (emb.comp i2).toRingHom) ≫ cZ := by
          rw [hpc_snd, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]; rfl
      _ = _ := by
          rw [show cZ = chart 0 from rfl, chart_eq_projPt 0]
          exact (comp_projPt (emb.comp i2) 0 (xAffZ K) (yAffZ K) 1
            (chart_on_curve 0) (isUnit_coord0_one _ _)).trans
            (projPt_eq_of_proportional 0 0 _ _ _ _ rfl
              (by rw [AlgHom.comp_apply, AlgHom.comp_apply, map_one])
              (by rw [AlgHom.comp_apply, AlgHom.comp_apply, map_one]))
  have hp3 : ιF ≫ (snd (EOver ⊗ EOver) EOver).left =
      projPt 0 (emb (i3 (xAffZ K))) (emb (i3 (yAffZ K))) 1 (curveEq_one_of_eq h3)
        (isUnit_coord0_one _ _) := by
    have h2' : prodZZZ ≫ (snd (EOver ⊗ EOver) EOver).left =
        Spec.map (CommRingCat.ofHom i3.toRingHom) ≫ cZ := hps
    calc ιF ≫ (snd (EOver ⊗ EOver) EOver).left
        = locF ≫ prodZZZ ≫ (snd (EOver ⊗ EOver) EOver).left := Category.assoc _ _ _
      _ = Spec.map (CommRingCat.ofHom (emb.comp i3).toRingHom) ≫ cZ := by
          rw [h2', ← Spec.map_comp_assoc]; rfl
      _ = _ := by
          rw [show cZ = chart 0 from rfl, chart_eq_projPt 0]
          exact (comp_projPt (emb.comp i3) 0 (xAffZ K) (yAffZ K) 1
            (chart_on_curve 0) (isUnit_coord0_one _ _)).trans
            (projPt_eq_of_proportional 0 0 _ _ _ _ rfl
              (congrArg (emb (i3 (xAffZ K)) * ·) (emb.comp i3).toRingHom.map_one.symm)
              (congrArg (emb (i3 (yAffZ K)) * ·) (emb.comp i3).toRingHom.map_one.symm))
  exact mul_assoc_on_generic ιF h1 h2 h3 hdist.1 hdist.2.1 hdist.2.2.1 hdist.2.2.2 hp1 hp2 hp3

noncomputable instance instGrpObjEOver : GrpObj EOver where
  one := one
  mul := mulOver
  inv := inv
  one_mul := one_mul_EOver
  mul_one := mul_one_EOver
  mul_assoc := mul_assoc_EOver
  left_inv := left_inv_EOver
  right_inv := right_inv_EOver

instance instSmoothEOver : Smooth EOver.hom := by
  letI : GrpObj (Over.mk EOver.hom) := instGrpObjEOver
  exact AlgebraicGeometry.smooth_of_grpObj EOver.hom

end OMA.P_mo_389948.Group

-- ===== Main.lean =====
/-!
# Proof of `mo_389948 target`

Exhibits the dimension-dropping surjective homomorphism `E ⟶ Spec K` from the
projective elliptic curve `E : y^2 z = x^3 - x z^2` over `K := ULift.{u} ℚ`
to the trivial abelian variety `Spec K`, with `pushQ = 0`; the equal-dimension
clause follows directly from `rank_of_dim_eq` and `degree_pos`.
-/

namespace OMA.P_mo_389948

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open OMA.S_mo_389948 OMA.P_mo_389948.Curve OMA.P_mo_389948.Group

universe u

theorem main_proof :
    (∃ D : AbelianPushforwardData.{u},
      topologicalKrullDim D.GY.left < topologicalKrullDim D.GX.left ∧
      D.pushQ = 0) ∧
    (∀ D : AbelianPushforwardData.{u},
      topologicalKrullDim D.GX.left = topologicalKrullDim D.GY.left →
      D.pushQ ≠ 0) := by
  constructor
  · let f : EOver.{u} ⟶ 𝟙_ (Over (Spec (.of K.{u}))) := toUnit EOver.{u}
    have hf_left : f.left = EOver.{u}.hom := by
      have h := f.w
      change f.left ≫ 𝟙 (Spec (.of K.{u})) = EOver.{u}.hom at h
      exact (Category.comp_id f.left).symm.trans h
    have : IsProper (𝟙_ (Over (Spec (.of K.{u})))).hom :=
      inferInstanceAs (IsProper (𝟙 (Spec (.of K.{u}))))
    have : Smooth (𝟙_ (Over (Spec (.of K.{u})))).hom :=
      inferInstanceAs (Smooth (𝟙 (Spec (.of K.{u}))))
    have : IsIntegral (𝟙_ (Over (Spec (.of K.{u})))).left :=
      inferInstanceAs (IsIntegral (Spec (.of K.{u})))
    refine ⟨{
      K := K.{u}
      GX := EOver.{u}
      GY := 𝟙_ (Over (Spec (.of K.{u})))
      f := f
      hom_mul := toUnit_unique _ _
      proper_f := hf_left ▸ (inferInstance : IsProper EOver.{u}.hom)
      surj_f := hf_left ▸ (inferInstance : Surjective EOver.{u}.hom)
      flat_f := hf_left ▸ (inferInstance : Flat EOver.{u}.hom)
      K0Q := ULift.{u} ℚ
      pushQ := 0
      rankQ :=
        { toFun := ULift.down
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      deg := 0
      rank_of_dim_lt := fun _ => rfl
      rank_of_dim_eq := fun h => absurd h (ne_of_gt topologicalKrullDim_lt.{u})
      degree_pos := fun h => absurd h (ne_of_gt topologicalKrullDim_lt.{u})
      push_eq_zero_of_rank_eq_zero := fun _ => rfl
    }, topologicalKrullDim_lt.{u}, rfl⟩
  · intro D hdim hzero
    have hrank : D.rankQ D.pushQ = (D.deg : ℚ) := D.rank_of_dim_eq hdim
    rw [hzero, map_zero] at hrank
    have hpos : (0 : ℚ) < (D.deg : ℚ) := by exact_mod_cast D.degree_pos hdim
    linarith

end OMA.P_mo_389948

theorem OMA.solution : type_of% @OMA.S_mo_389948.main := ⟨OMA.P_mo_389948.main_proof.1, OMA.P_mo_389948.main_proof.2⟩
