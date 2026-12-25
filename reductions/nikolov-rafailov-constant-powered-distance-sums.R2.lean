import OMAStatements.S_nikolov_rafailov_constant_powered_distance_sums
import Mathlib

/-!
# Nikolov–Rafailov conjecture reduced to the mo-234062 outer single-pair hypotheses

Attribution (Apache-2.0):
- Statement `S_mo_234062` definitions `moment` and `elementary`: `@MBMMurad`,
  https://github.com/lefttosolve2/open-math-agents/tree/d1b39b16f2d492afb397865e6860fd41f756d8ab
- Reduction `R_mo_234062_R2`, its 32 child reductions, 71 leaf proofs, and the circle-to-system
  bridge (`Circle.lean`): `@muhuuh`, https://github.com/muhuuh/nikolov-rafailov-lean
  (Copyright 2026 Guillaume Baud, Left to Solve contributors, and muhuuh; Apache-2.0).

This reduction embeds the definitions of `moment` and `elementary` together with the circle-to-
system bridge from `Circle.lean`, reducing `nikolov-rafailov-constant-powered-distance-sums`
directly to the three hypotheses `H1`, `H2`, `H3` of `mo-234062.R2`, which are completely proved
by the accompanying 32 child reductions and 71 leaf proofs in this closed atomic tree.
-/

namespace OMA.R_nikolov_rafailov_constant_powered_distance_sums_R2

/-- `∑_j ∑_{q=0}^{N-1-k} C(N-1,q) C(N-1,k+q) (r j)^{N-1-k-q} (a j)^k`. -/
def moment {R : Type*} [CommSemiring R] {N : ℕ} (a r : Fin N → R) (k : ℕ) : R :=
  ∑ j : Fin N, ∑ q ∈ Finset.range (N - k),
    ((N - 1).choose q : R) * ((N - 1).choose (k + q) : R) * r j ^ (N - 1 - k - q) * a j ^ k

/-- The elementary symmetric polynomial `e_k(a_1, …, a_N)`. -/
def elementary {R : Type*} [CommSemiring R] {N : ℕ} (a : Fin N → R) (k : ℕ) : R :=
  ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ j ∈ s, a j

/-- Base cases `N ≤ 30`: the statement for every `N ≤ 30`. -/
def H1 : Prop :=
  ∀ N : ℕ, N ≤ 30 → ∀ a : Fin N → ℂ,
    (∀ k : ℕ, 1 ≤ k → k < N → OMA.R_nikolov_rafailov_constant_powered_distance_sums_R2.moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) →
    ∀ k : ℕ, 1 ≤ k → k < N → OMA.R_nikolov_rafailov_constant_powered_distance_sums_R2.elementary a k = 0

/-- Assembly for `N ≥ 31`: the outer single-pair statements (`E₁ ≥ 0` and `D_N + Q_τ > 0` on short outer pairs) imply the
statement for `N` (corner: λ⁴ ≤ 0.52 m; long pairs: diagonal dominance; outer: Schur reduction). -/
def H2 : Prop :=
  ∀ N : ℕ, 31 ≤ N →
    let Q : ℕ → ℝ → ℝ := fun k x => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q)
    let Y : ℕ → ℝ → ℝ → ℝ := fun k a b =>
      ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (Q k (Real.exp b)) - Real.log (Q k (Real.exp a))) / (b - a)
    (∀ a b : ℝ, 0 ≤ a → a < b → b - a < 2 * Real.log 3 →
      (2 / 3 : ℝ) * ((13 / 25 : ℝ) * ((N : ℝ) - 1)) ^ (1 / 4 : ℝ) ≤ ((N : ℝ) - 1) / Real.sinh (b / 2) →
      (∀ θ : ℝ, 0 ≤ (N : ℝ) * (((N : ℝ) - 1) / 2) ^ 2 +
          2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * (Y k a b ^ 2 * Real.cos (k * θ)) ∧
        0 < (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cos (k * θ) +
          (N : ℝ) * ((b - a) * (((N : ℝ) - 1) / 2) - 1 + Real.exp (-((b - a) * (((N : ℝ) - 1) / 2)))) / 2 +
          2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) *
            (((b - a) * Y k a b - 1 + Real.exp (-((b - a) * Y k a b))) / 2 * Real.cos (k * θ))) ∨
        2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cosh ((b - a) * Y k a b) <
          (N : ℝ) * Real.cosh ((b - a) * (((N : ℝ) - 1) / 2))) →
    ∀ a : Fin N → ℂ,
      (∀ k : ℕ, 1 ≤ k → k < N → OMA.R_nikolov_rafailov_constant_powered_distance_sums_R2.moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) →
      ∀ k : ℕ, 1 ≤ k → k < N → OMA.R_nikolov_rafailov_constant_powered_distance_sums_R2.elementary a k = 0

/-- OUTER single pairs (wDH): for `N ≥ 31`, every path `0 ≤ a < b` (log-moduli) of length `b − a < 2 log 3` whose right end
is outer (`L(b) = m / sinh(b/2) ≥ L0(m) = (2/3)(0.52 m)^{1/4}`): [`E₁(θ) ≥ 0` and `D_N(θ) + Q_τ(θ) > 0` for all θ] or diagonal
dominance `2Σ(N−k) cosh(τY_k) < N cosh(τ m/2)`. -/
def H3 : Prop :=
  ∀ N : ℕ, 31 ≤ N →
    let Q : ℕ → ℝ → ℝ := fun k x => ∑ q ∈ Finset.range (N - k),
      ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * x ^ (N - 1 - k - q)
    let Y : ℕ → ℝ → ℝ → ℝ := fun k a b =>
      ((((k : ℝ) - ((N : ℝ) - 1)) / 2) * (b - a) + Real.log (Q k (Real.exp b)) - Real.log (Q k (Real.exp a))) / (b - a)
    ∀ a b : ℝ, 0 ≤ a → a < b → b - a < 2 * Real.log 3 →
      (2 / 3 : ℝ) * ((13 / 25 : ℝ) * ((N : ℝ) - 1)) ^ (1 / 4 : ℝ) ≤ ((N : ℝ) - 1) / Real.sinh (b / 2) →
      (∀ θ : ℝ, 0 ≤ (N : ℝ) * (((N : ℝ) - 1) / 2) ^ 2 +
          2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * (Y k a b ^ 2 * Real.cos (k * θ)) ∧
        0 < (N : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cos (k * θ) +
          (N : ℝ) * ((b - a) * (((N : ℝ) - 1) / 2) - 1 + Real.exp (-((b - a) * (((N : ℝ) - 1) / 2)))) / 2 +
          2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) *
            (((b - a) * Y k a b - 1 + Real.exp (-((b - a) * Y k a b))) / 2 * Real.cos (k * θ))) ∨
        2 * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - k) * Real.cosh ((b - a) * Y k a b) <
          (N : ℝ) * Real.cosh ((b - a) * (((N : ℝ) - 1) / 2))


section CircleBridge
open Polynomial Finset
open scoped ComplexConjugate


/-- Coefficients of `(1 - bX)^m`. -/
lemma coeff_one_sub_pow (b : ℂ) (m l : ℕ) :
    (((1 : ℂ[X]) - C b * X) ^ m).coeff l = (m.choose l : ℂ) * (-b) ^ l := by
  have h : ((1 : ℂ[X]) - C b * X) ^ m = ((1 + X) ^ m : ℂ[X]).comp (C (-b) * X) := by
    simp [sub_eq_add_neg]
  rw [h, comp_C_mul_X_coeff, coeff_one_add_X_pow]

/-- One summand of the coefficient of `X^(m-k)` in `(X - a)^m (1 - āX)^m`. -/
lemma coeff_term (a : ℂ) {m k : ℕ} (hk : k ≤ m) :
    (((X - C a) ^ m * (1 - C (conj a) * X) ^ m : ℂ[X])).coeff (m - k) =
      (-1) ^ k * ∑ q ∈ range (m + 1 - k),
        (m.choose q : ℂ) * (m.choose (k + q) : ℂ) * (Complex.normSq a : ℂ) ^ (m - k - q) * a ^ k := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum, show (m - k).succ = m + 1 - k by omega]
  refine sum_congr rfl fun q hq => ?_
  rw [mem_range] at hq
  dsimp only
  rw [show (X - C a : ℂ[X]) = X + C (-a) by rw [C_neg, sub_eq_add_neg], coeff_X_add_C_pow, coeff_one_sub_pow, ← Nat.choose_symm (show k + q ≤ m by omega),
    show m - (k + q) = m - k - q by omega, show m - q = (m - k - q) + k by omega, pow_add,
    ← Complex.mul_conj, mul_pow]
  have h1 : (-a) ^ (m - k - q) * (-conj a) ^ (m - k - q) = a ^ (m - k - q) * conj a ^ (m - k - q) := by
    rw [← mul_pow, ← mul_pow, neg_mul_neg]
  have h2 : (-a) ^ k = (-1) ^ k * a ^ k := by rw [← mul_pow, neg_one_mul]
  rw [h2]
  linear_combination ((-1) ^ k * a ^ k * (m.choose q : ℂ) * (m.choose (m - k - q) : ℂ)) * h1

lemma unit_circle_infinite : {w : ℂ | ‖w‖ = 1}.Infinite := by
  have h : IsPreconnected (Metric.sphere (0 : ℂ) 1) :=
    isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1
  have h' := h.infinite_of_nontrivial ⟨1, by simp, -1, by simp, by norm_num⟩
  refine h'.mono fun w hw => ?_
  simpa using hw

/-- A constant sum on the unit circle gives the system of equations. -/
theorem moment_eq_zero {m : ℕ} (a : Fin (m + 1) → ℂ) (K : ℝ)
    (h : ∀ w : ℂ, ‖w‖ = 1 → ∑ j, ‖w - a j‖ ^ (2 * m) = K) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < m + 1) :
    moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0 := by
  set P : ℂ[X] := ∑ j, (X - C (a j)) ^ m * (1 - C (conj (a j)) * X) ^ m - C (K : ℂ) * X ^ m with hP
  have hroot : ∀ w : ℂ, ‖w‖ = 1 → P.IsRoot w := by
    intro w hw
    have hww : w * conj w = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; norm_num
    have hterm : ∀ j, (w - a j) ^ m * (1 - conj (a j) * w) ^ m = w ^ m * ((‖w - a j‖ ^ (2 * m) : ℝ) : ℂ) := by
      intro j
      have e1 : 1 - conj (a j) * w = w * conj (w - a j) := by rw [map_sub]; linear_combination -hww
      have e2 : (w - a j) * conj (w - a j) = ((‖w - a j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [e1, ← mul_pow, show (w - a j) * (w * conj (w - a j)) = w * ((w - a j) * conj (w - a j)) by ring, e2,
        mul_pow, pow_mul, ← Complex.ofReal_pow]
    simp only [IsRoot.def, hP, eval_sub, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, eval_one]
    rw [sum_congr rfl fun j _ => hterm j, ← mul_sum, ← Complex.ofReal_sum, h w hw]
    ring
  have hP0 : P = 0 := eq_zero_of_infinite_isRoot P (unit_circle_infinite.mono fun w hw => hroot w hw)
  have hc : P.coeff (m - k) = 0 := by rw [hP0, coeff_zero]
  rw [hP, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero, sub_zero,
    sum_congr rfl fun j _ => coeff_term (a j) (show k ≤ m by omega), ← mul_sum] at hc
  have := (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ (by norm_num))
  simpa [moment] using this

/-- If all elementary symmetric polynomials except the last one vanish, the points are roots of `X^n - d`. -/
lemma prod_eq {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℂ) (h : ∀ k, 1 ≤ k → k < n → elementary a k = 0) :
    ∃ d : ℂ, ∏ j, (X - C (a j)) = (X ^ n - C d : ℂ[X]) := by
  refine ⟨-((-1) ^ n * elementary a n), ?_⟩
  have h1 := Multiset.prod_X_sub_X_eq_sum_esymm (univ.val.map a : Multiset ℂ)
  have hcard : Multiset.card (univ.val.map a : Multiset ℂ) = n := by simp
  have h2 : ∀ k, (univ.val.map a : Multiset ℂ).esymm k = elementary a k := fun k => by
    rw [Finset.esymm_map_val]; rfl
  rw [hcard, Multiset.map_map] at h1
  have h3 : ∏ j, (X - C (a j)) = (Multiset.map ((fun t => X - C t) ∘ a) univ.val).prod := rfl
  rw [h3, h1]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ, sum_range_succ', sum_eq_zero fun k hk => by
    rw [h2, h (k + 1) (by omega) (by have := mem_range.mp hk; omega)]; simp]
  have h0 : elementary a 0 = 1 := by simp [elementary]
  rw [h2, h2, h0]
  simp

/-- The points `u ζ^k`, up to order, if the elementary symmetric polynomials except the last one vanish. -/
lemma exists_perm {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℂ) (h : ∀ k, 1 ≤ k → k < n → elementary a k = 0) :
    ∃ (u : ℂ) (σ : Equiv.Perm (Fin n)), ∀ k : Fin n, a (σ k) = u * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) := by
  obtain ⟨d, hd⟩ := prod_eq hn a h
  have hn0 : (n : ℕ) ≠ 0 := by omega
  have hpow : ∀ j, a j ^ n = d := by
    intro j
    have := congrArg (eval (a j)) hd
    rw [eval_prod, prod_eq_zero (mem_univ j) (by simp)] at this
    simp only [eval_sub, eval_pow, eval_X, eval_C] at this
    exact (sub_eq_zero.mp this.symm)
  by_cases hd0 : d = 0
  · refine ⟨0, Equiv.refl _, fun k => ?_⟩
    have := hpow k
    rw [hd0] at this
    simpa using pow_eq_zero_iff hn0 |>.mp this
  have hinj : Function.Injective a := by
    have hsep : (X ^ n - C d : ℂ[X]).Separable := separable_X_pow_sub_C d (by exact_mod_cast hn0) hd0
    have hnd := nodup_roots hsep
    have hroots : ∏ j, (X - C (a j)) = ((univ.val.map a).map fun t => X - C t).prod := by rw [Multiset.map_map]; rfl
    rw [← hd, hroots, roots_multiset_prod_X_sub_C] at hnd
    exact fun i j hij => Multiset.inj_on_of_nodup_map hnd i (by simp) j (by simp) hij
  let j0 : Fin n := ⟨0, by omega⟩
  have hu : a j0 ≠ 0 := fun h0 => hd0 (by rw [← hpow j0, h0, zero_pow hn0])
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hζ
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0
  have : NeZero n := ⟨hn0⟩
  have hex : ∀ j, ∃ k : Fin n, a j = a j0 * ζ ^ (k : ℕ) := by
    intro j
    have h1 : (a j / a j0) ^ n = 1 := by rw [div_pow, hpow, hpow, div_self hd0]
    obtain ⟨k, hk, hk'⟩ := hprim.eq_pow_of_pow_eq_one h1
    exact ⟨⟨k, hk⟩, by rw [hk']; field_simp⟩
  choose f hf using hex
  have hfinj : Function.Injective f := fun i j hij => hinj (by rw [hf i, hf j, hij])
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨a j0, e.symm, fun k => ?_⟩
  have hk : f (e.symm k) = k := e.apply_symm_apply k
  rw [hf (e.symm k), hk, hζ, ← Complex.exp_nat_mul]
  congr 2
  ring

/-- **The Nikolov–Rafailov conjecture for points that may coincide.** If the sum of the `(2n-2)`-th powers of the
distances to `n ≥ 2` points is constant on one circle with centre `c`, the points are the vertices of a regular `n`-gon
with centre `c` in some order (`u ≠ 0`), or all of them are the centre (`u = 0`). -/
theorem regular_of_constant (hsys : ∀ N : ℕ, ∀ a : Fin N → ℂ, (∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) → ∀ k : ℕ, 1 ≤ k → k < N → elementary a k = 0) {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℂ) (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ∃ K : ℝ, ∀ z : ℂ, ‖z - c‖ = ρ → ∑ j, ‖z - a j‖ ^ (2 * n - 2) = K) :
    ∃ (u : ℂ) (σ : Equiv.Perm (Fin n)), ∀ k : Fin n,
      a (σ k) = c + u * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  let b : Fin (m + 1) → ℂ := fun j => (a j - c) / ρ
  have hb : ∀ w : ℂ, ‖w‖ = 1 → ∑ j, ‖w - b j‖ ^ (2 * m) = K / ρ ^ (2 * m) := by
    intro w hw
    have hz := hK (c + ρ * w) (by simp [hw, abs_of_pos hρ])
    rw [← hz, sum_div]
    refine sum_congr rfl fun j _ => ?_
    have e1 : c + ρ * w - a j = ρ * (w - b j) := by simp only [b]; field_simp; ring
    rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, mul_pow,
      show 2 * (m + 1) - 2 = 2 * m by omega]
    field_simp
  obtain ⟨u, σ, hu⟩ := exists_perm (by omega) b (hsys (m + 1) b (moment_eq_zero b _ hb))
  refine ⟨ρ * u, σ, fun k => ?_⟩
  have h1 : a (σ k) = c + ρ * b (σ k) := by simp only [b]; field_simp; ring
  rw [h1, hu k]; ring


/-- **The Nikolov–Rafailov conjecture** (2012, Conjecture 1 of arXiv:1211.2975), for every `n ≥ 3`. Let `W` be a set of
`n` different points. If the sum of the `(2n-2)`-th powers of the distances from `z` to the points of `W` is constant on
one circle with centre `c`, then `W` is the set of vertices of a regular `n`-gon with centre `c`. -/
theorem conjecture (hsys : ∀ N : ℕ, ∀ a : Fin N → ℂ, (∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) → ∀ k : ℕ, 1 ≤ k → k < N → elementary a k = 0) (n : ℕ) (hn : 3 ≤ n) (W : Finset ℂ) (hW : W.card = n) (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ∃ K : ℝ, ∀ z : ℂ, ‖z - c‖ = ρ → ∑ w ∈ W, ‖z - w‖ ^ (2 * n - 2) = K) :
    ∃ u : ℂ, u ≠ 0 ∧ W = OMA.S_nikolov_rafailov_constant_powered_distance_sums.regularPolygon n c u := by
  let e : Fin n ≃ W := (finCongr hW.symm).trans W.equivFin.symm
  let a : Fin n → ℂ := fun j => (e j : ℂ)
  have hinj : Function.Injective a := fun i j hij => e.injective (Subtype.ext hij)
  have hsum : ∀ f : ℂ → ℝ, ∑ j, f (a j) = ∑ w ∈ W, f w := fun f => by
    rw [← W.sum_coe_sort f]; exact e.sum_comp (fun w : W => f w)
  obtain ⟨u, σ, hu⟩ := regular_of_constant hsys (by omega) a c ρ hρ (by
    obtain ⟨K, hK⟩ := h
    exact ⟨K, fun z hz => by rw [hsum fun w => ‖z - w‖ ^ (2 * n - 2)]; exact hK z hz⟩)
  refine ⟨u, ?_, ?_⟩
  · rintro rfl
    have := hinj ((hu ⟨0, by omega⟩).trans (by simpa using (hu ⟨1, by omega⟩).symm))
    simpa using σ.injective this
  · ext w
    simp only [OMA.S_nikolov_rafailov_constant_powered_distance_sums.regularPolygon, mem_image, mem_range]
    constructor
    · intro hw
      let j : Fin n := e.symm ⟨w, hw⟩
      refine ⟨(σ.symm j : Fin n), (σ.symm j).isLt, ?_⟩
      rw [← hu (σ.symm j), Equiv.apply_symm_apply]
      simp [a, j]
    · rintro ⟨k, hk, rfl⟩
      have := hu ⟨k, hk⟩
      simp only at this
      rw [← this]
      exact (e _).2

/-- The converse, which was known: for a regular `n`-gon the sum is constant on every circle with the same centre. -/
theorem constant_of_regular {n : ℕ} (hn : 2 ≤ n) (c u : ℂ) (ρ : ℝ) :
    ∃ K : ℝ, ∀ z : ℂ, ‖z - c‖ = ρ →
      ∑ k : Fin n, ‖z - (c + u * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)))‖ ^ (2 * n - 2) = K := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨∑ p ∈ range (m + 1), (m.choose p : ℝ) ^ 2 * (ρ ^ 2) ^ p * (‖u‖ ^ 2) ^ (m - p) * (m + 1), fun z hz => ?_⟩
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m + 1 : ℕ)) with hζ
  have hprim : IsPrimitiveRoot ζ (m + 1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have hζn : conj ζ * ζ = 1 := by
    have : ‖ζ‖ = 1 := hprim.norm'_eq_one (by omega)
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, this]; norm_num
  have hexp : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((m + 1 : ℕ) : ℂ)) = ζ ^ k := fun k => by
    rw [hζ, ← Complex.exp_nat_mul]; congr 1; ring
  set y : ℂ := z - c with hy
  -- sums of powers of the roots of unity
  have horth : ∀ p ∈ range (m + 1), ∀ q ∈ range (m + 1),
      ∑ k ∈ range (m + 1), ((ζ ^ k) ^ p * (conj ζ ^ k) ^ q) = if p = q then ((m + 1 : ℕ) : ℂ) else 0 := by
    intro p hp q hq
    rw [mem_range] at hp hq
    split_ifs with hpq
    · subst hpq
      rw [sum_congr rfl fun k _ => show (ζ ^ k) ^ p * (conj ζ ^ k) ^ p = 1 by
        rw [← mul_pow, ← mul_pow, mul_comm ζ, hζn, one_pow, one_pow]]
      simp
    · have hgeom : ∑ k ∈ range (m + 1), (ζ ^ p * conj ζ ^ q) ^ k = 0 := by
        have h1 : (ζ ^ p * conj ζ ^ q) ^ (m + 1) = 1 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm p, mul_comm q, pow_mul, pow_mul, ← map_pow,
            hprim.pow_eq_one]; simp
        have h2 : ζ ^ p * conj ζ ^ q ≠ 1 := by
          intro h2
          have h3 : ζ ^ p = ζ ^ q := by
            calc ζ ^ p = ζ ^ p * (conj ζ * ζ) ^ q := by rw [hζn, one_pow, mul_one]
              _ = (ζ ^ p * conj ζ ^ q) * ζ ^ q := by rw [mul_pow]; ring
              _ = ζ ^ q := by rw [h2, one_mul]
          exact hpq (hprim.pow_inj hp hq h3)
        have h4 := geom_sum_mul (ζ ^ p * conj ζ ^ q) (m + 1)
        rw [h1, sub_self] at h4
        exact (mul_eq_zero.mp h4).resolve_right (sub_ne_zero.mpr h2)
      rw [← hgeom]
      exact sum_congr rfl fun k _ => by ring
  have hterm : ∀ k : ℕ, ((‖y - u * ζ ^ k‖ ^ (2 * m) : ℝ) : ℂ) =
      ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1),
        (y ^ p * (-u) ^ (m - p) * (m.choose p : ℂ)) * (conj y ^ q * (-conj u) ^ (m - q) * (m.choose q : ℂ)) *
          ((ζ ^ k) ^ (m - p) * (conj ζ ^ k) ^ (m - q)) := by
    intro k
    have e1 : ((‖y - u * ζ ^ k‖ ^ (2 * m) : ℝ) : ℂ) = (y + -u * ζ ^ k) ^ m * (conj y + -conj u * conj ζ ^ k) ^ m := by
      rw [pow_mul, Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_pow]
      simp [sub_eq_add_neg]
    rw [e1, add_pow, add_pow, sum_mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [mul_pow, mul_pow]; ring
  have hgoal : ((∑ k : Fin (m + 1), ‖z - (c + u * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((m + 1 : ℕ) : ℂ)))‖
      ^ (2 * (m + 1) - 2) : ℝ) : ℂ) =
      ((∑ p ∈ range (m + 1), (m.choose p : ℝ) ^ 2 * (ρ ^ 2) ^ p * (‖u‖ ^ 2) ^ (m - p) * (m + 1) : ℝ) : ℂ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      ‖z - (c + u * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((m + 1 : ℕ) : ℂ)))‖ ^ (2 * (m + 1) - 2)),
      Complex.ofReal_sum, sum_congr rfl fun (k : ℕ) _ => show
        ((‖z - (c + u * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((m + 1 : ℕ) : ℂ)))‖ ^ (2 * (m + 1) - 2) : ℝ) : ℂ)
          = _ by
        rw [hexp, show z - (c + u * ζ ^ k) = y - u * ζ ^ k by rw [hy]; ring,
          show 2 * (m + 1) - 2 = 2 * m by omega, hterm k],
      sum_comm, Complex.ofReal_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_comm, sum_eq_single p]
    · rw [← mul_sum, horth (m - p) (by rw [mem_range]; omega) (m - p) (by rw [mem_range]; omega), if_pos rfl]
      have e2 : y * conj y = ((ρ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      have e3 : -u * -conj u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
        rw [neg_mul_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast at e2 e3 ⊢
      rw [← e2, ← e3, mul_pow, mul_pow]
      ring
    · intro q hq hqp
      rw [mem_range] at hp hq
      rw [← mul_sum, horth (m - p) (by rw [mem_range]; omega) (m - q) (by rw [mem_range]; omega),
        if_neg (by omega), mul_zero]
    · exact fun hp' => absurd hp hp'
  exact_mod_cast hgoal

/-- **Enough points.** If the sum of the `2m`-th powers of the distances to `n ≤ m` points is constant on one circle with
centre `c`, then all points are equal to `c`. So a sum of `2m`-th powers that is constant without being trivial needs at
least `m + 1` points, and with exactly `m + 1` points only the regular polygon works (`regular_of_constant`). -/
theorem all_centre_of_constant (hsys : ∀ N : ℕ, ∀ a : Fin N → ℂ, (∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) → ∀ k : ℕ, 1 ≤ k → k < N → elementary a k = 0) {n m : ℕ} (hm : 1 ≤ m) (hnm : n ≤ m) (a : Fin n → ℂ) (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ∃ K : ℝ, ∀ z : ℂ, ‖z - c‖ = ρ → ∑ j, ‖z - a j‖ ^ (2 * m) = K) : ∀ j, a j = c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  obtain ⟨K, hK⟩ := h
  -- add `d + 1` points at the centre
  obtain ⟨u, σ, hu⟩ := regular_of_constant hsys (n := n + (d + 1)) (by omega) (Fin.append a fun _ : Fin (d + 1) => c) c ρ hρ
    ⟨K + ∑ _j : Fin (d + 1), ρ ^ (2 * (n + d)), fun z hz => by
      rw [Fin.sum_univ_add, show 2 * (n + (d + 1)) - 2 = 2 * (n + d) by omega]
      simp only [Fin.append_left, Fin.append_right]
      rw [hK z hz, hz]⟩
  have hu0 : u = 0 := by
    have h1 := hu (σ.symm (Fin.natAdd n 0))
    rw [Equiv.apply_symm_apply, Fin.append_right] at h1
    have h2 : u * Complex.exp (2 * Real.pi * Complex.I * ((σ.symm (Fin.natAdd n 0) : Fin (n + (d + 1))) : ℂ) /
      ((n + (d + 1) : ℕ) : ℂ)) = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_right (Complex.exp_ne_zero _)
  intro j
  have h1 := hu (σ.symm (Fin.castAdd (d + 1) j))
  rw [Equiv.apply_symm_apply, Fin.append_left, hu0, zero_mul, add_zero] at h1
  exact h1


end CircleBridge

theorem main : H1 → H2 → H3 → type_of% @OMA.S_nikolov_rafailov_constant_powered_distance_sums.main := by
  intro h1 h2 h3
  have hsys : ∀ N : ℕ, ∀ a : Fin N → ℂ,
      (∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) →
      ∀ k : ℕ, 1 ≤ k → k < N → elementary a k = 0 := by
    intro N a hyp
    rcases le_or_gt N 30 with hN | hN
    · exact h1 N hN a hyp
    · exact h2 N hN (h3 N hN) a hyp
  intro n hn W hW c ρ hρ hK
  exact conjecture hsys n hn W hW c ρ hρ hK

end OMA.R_nikolov_rafailov_constant_powered_distance_sums_R2
