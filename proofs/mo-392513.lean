import OMAStatements.S_mo_392513

namespace MO392513

open OMA.S_mo_392513 Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable def S0 (t : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-Real.pi * t * (n : ℝ) ^ 2)

noncomputable def S2 (t : ℝ) : ℝ :=
  ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-Real.pi * t * (n : ℝ) ^ 2)

noncomputable def S4 (t : ℝ) : ℝ :=
  ∑' n : ℤ, (n : ℝ) ^ 4 * Real.exp (-Real.pi * t * (n : ℝ) ^ 2)

noncomputable def theta4 (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (S4 t * S0 t - 3 * (S2 t) ^ 2)

lemma abs_int_le_sq (n : ℤ) : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  have h1 : (Int.natAbs n : ℝ) ≤ (Int.natAbs n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos (Int.natAbs n) with h0 | hpos
    · simp [h0]
    · have hge : (1 : ℝ) ≤ (Int.natAbs n : ℝ) := by exact_mod_cast hpos
      nlinarith
  have h2 : |(n : ℝ)| = (Int.natAbs n : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h3 : (n : ℝ) ^ 2 = (Int.natAbs n : ℝ) ^ 2 := by
    rw [← sq_abs, h2]
  rw [h2, h3]
  exact h1

lemma summable_exp_neg_mul_abs_int {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * |(n : ℝ)|)) := by
  have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hnat : Summable (fun k : ℕ => Real.exp (-c) ^ k) :=
    summable_geometric_of_lt_one hpos hlt
  have hnat' : Summable (fun k : ℕ => Real.exp (-c * (k : ℝ))) := by
    refine hnat.congr fun k => ?_
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine hnat'.congr fun k => ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  · refine hnat'.congr fun k => ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]

lemma summable_int_pow_exp (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => (n : ℝ) ^ (2 * m) * Real.exp (-Real.pi * a * (n : ℝ) ^ 2)) := by
  have hc : 0 < Real.pi * a / 2 := by positivity
  let C : ℝ := (m.factorial : ℝ) / (Real.pi * a / 2) ^ m
  have hdom : Summable (fun n : ℤ => C * Real.exp (-(Real.pi * a / 2) * |(n : ℝ)|)) :=
    (summable_exp_neg_mul_abs_int hc).mul_left C
  have hnn : ∀ n : ℤ, 0 ≤ (n : ℝ) ^ (2 * m) * Real.exp (-Real.pi * a * (n : ℝ) ^ 2) := fun n => by
    rw [pow_mul]
    exact mul_nonneg (pow_nonneg (sq_nonneg _) m) (Real.exp_pos _).le
  refine Summable.of_nonneg_of_le hnn (fun n => ?_) hdom
  have hx : 0 ≤ (Real.pi * a / 2) * (n : ℝ) ^ 2 := by positivity
  have hpow : ((Real.pi * a / 2) * (n : ℝ) ^ 2) ^ m / (m.factorial : ℝ) ≤
      Real.exp ((Real.pi * a / 2) * (n : ℝ) ^ 2) :=
    Real.pow_div_factorial_le_exp _ hx m
  have hfact : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hpow2 : (Real.pi * a / 2) ^ m * (n : ℝ) ^ (2 * m) ≤
      (m.factorial : ℝ) * Real.exp ((Real.pi * a / 2) * (n : ℝ) ^ 2) := by
    have h1 := (div_le_iff₀ hfact).mp hpow
    rw [mul_pow, ← pow_mul] at h1
    linarith
  have hpow3 : (n : ℝ) ^ (2 * m) ≤ C * Real.exp ((Real.pi * a / 2) * (n : ℝ) ^ 2) := by
    have hcm : (0 : ℝ) < (Real.pi * a / 2) ^ m := by positivity
    dsimp [C]
    rw [div_mul_eq_mul_div, le_div_iff₀ hcm]
    linarith
  have hC : 0 ≤ C := by positivity
  have hexp_le : Real.exp (-(Real.pi * a / 2) * (n : ℝ) ^ 2) ≤
      Real.exp (-(Real.pi * a / 2) * |(n : ℝ)|) := by
    apply Real.exp_le_exp.mpr
    have habs := abs_int_le_sq n
    nlinarith
  calc
    (n : ℝ) ^ (2 * m) * Real.exp (-Real.pi * a * (n : ℝ) ^ 2)
      ≤ C * Real.exp ((Real.pi * a / 2) * (n : ℝ) ^ 2) *
          Real.exp (-Real.pi * a * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hpow3 (Real.exp_pos _).le
    _ = C * Real.exp (-(Real.pi * a / 2) * (n : ℝ) ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
    _ ≤ C * Real.exp (-(Real.pi * a / 2) * |(n : ℝ)|) :=
          mul_le_mul_of_nonneg_left hexp_le hC

lemma summable_int_abs_pow_exp (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => |(n : ℝ)| ^ k * Real.exp (-Real.pi * a * (n : ℝ) ^ 2)) := by
  have hdom : Summable (fun n : ℤ =>
      (1 + (n : ℝ) ^ (2 * k)) * Real.exp (-Real.pi * a * (n : ℝ) ^ 2)) := by
    have h0 := summable_int_pow_exp 0 ha
    have hk := summable_int_pow_exp k ha
    simpa [add_mul] using h0.add hk
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hdom
  have hle : |(n : ℝ)| ^ k ≤ 1 + (n : ℝ) ^ (2 * k) := by
    have h1 : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := abs_int_le_sq n
    have h2 : |(n : ℝ)| ^ k ≤ ((n : ℝ) ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg _) h1 k
    rw [← pow_mul] at h2
    linarith
  exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

lemma summable_S0 {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) := by
  simpa using summable_int_pow_exp 0 ht

lemma summable_S2 {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => (n : ℝ) ^ 2 * Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) := by
  simpa using summable_int_pow_exp 1 ht

lemma summable_S4 {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => (n : ℝ) ^ 4 * Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) := by
  simpa using summable_int_pow_exp 2 ht

lemma hasDerivAt_S0 {t : ℝ} (ht : 0 < t) :
    HasDerivAt S0 (-Real.pi * S2 t) t := by
  have ha : 0 < t / 2 := by linarith
  have hu : Summable (fun n : ℤ =>
      Real.pi * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * (t / 2) * (n : ℝ) ^ 2))) :=
    (summable_S2 ha).mul_left Real.pi
  have hd : HasDerivAt S0
      (∑' n : ℤ, (-Real.pi * (n : ℝ) ^ 2) * Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) t := by
    unfold S0
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℤ) (y : ℝ) => Real.exp (-Real.pi * y * (n : ℝ) ^ 2))
      (g' := fun (n : ℤ) (y : ℝ) => (-Real.pi * (n : ℝ) ^ 2) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2))
      (t := Set.Ioi (t / 2)) (y₀ := t) hu isOpen_Ioi isPreconnected_Ioi ?_ ?_ ?_ ?_ ?_
    · intro n y _
      have h1 : HasDerivAt (fun z : ℝ => -Real.pi * z * (n : ℝ) ^ 2) (-Real.pi * (n : ℝ) ^ 2) y := by
        simpa [mul_one] using (((hasDerivAt_id y).const_mul (-Real.pi)).mul_const ((n : ℝ) ^ 2))
      exact h1.exp.congr_deriv (by ring)
    · intro n y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
        abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _), mul_assoc]
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)) Real.pi_pos.le
      have hy' : t / 2 < y := hy
      have hpi : 0 ≤ Real.pi * (n : ℝ) ^ 2 := by positivity
      nlinarith
    · exact show t / 2 < t by linarith
    · exact summable_S0 ht
    · exact show t / 2 < t by linarith
  have hsum : (∑' n : ℤ, (-Real.pi * (n : ℝ) ^ 2) * Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) =
      -Real.pi * S2 t := by
    unfold S2
    rw [← tsum_mul_left]
    congr 1
    ext n
    ring
  rwa [hsum] at hd

lemma hasDerivAt_S2 {t : ℝ} (ht : 0 < t) :
    HasDerivAt S2 (-Real.pi * S4 t) t := by
  have ha : 0 < t / 2 := by linarith
  have hu : Summable (fun n : ℤ =>
      Real.pi * ((n : ℝ) ^ 4 * Real.exp (-Real.pi * (t / 2) * (n : ℝ) ^ 2))) :=
    (summable_S4 ha).mul_left Real.pi
  have hd : HasDerivAt S2
      (∑' n : ℤ, (-Real.pi * (n : ℝ) ^ 4) * Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) t := by
    unfold S2
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℤ) (y : ℝ) => (n : ℝ) ^ 2 * Real.exp (-Real.pi * y * (n : ℝ) ^ 2))
      (g' := fun (n : ℤ) (y : ℝ) => (-Real.pi * (n : ℝ) ^ 4) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2))
      (t := Set.Ioi (t / 2)) (y₀ := t) hu isOpen_Ioi isPreconnected_Ioi ?_ ?_ ?_ ?_ ?_
    · intro n y _
      have h1 : HasDerivAt (fun z : ℝ => -Real.pi * z * (n : ℝ) ^ 2) (-Real.pi * (n : ℝ) ^ 2) y := by
        simpa [mul_one] using (((hasDerivAt_id y).const_mul (-Real.pi)).mul_const ((n : ℝ) ^ 2))
      exact (h1.exp.const_mul ((n : ℝ) ^ 2)).congr_deriv (by ring)
    · intro n y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 4),
        abs_of_pos (Real.exp_pos _), mul_assoc]
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) Real.pi_pos.le
      have hy' : t / 2 < y := hy
      have hpi : 0 ≤ Real.pi * (n : ℝ) ^ 2 := by positivity
      nlinarith
    · exact show t / 2 < t by linarith
    · exact summable_S2 ht
    · exact show t / 2 < t by linarith
  have hsum : (∑' n : ℤ, (-Real.pi * (n : ℝ) ^ 4) * Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) =
      -Real.pi * S4 t := by
    unfold S4
    rw [← tsum_mul_left]
    congr 1
    ext n
    ring
  rwa [hsum] at hd

lemma hasDerivAt_S4 {t : ℝ} (ht : 0 < t) :
    HasDerivAt S4 (-Real.pi * ∑' n : ℤ, (n : ℝ) ^ 6 * Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) t := by
  have ha : 0 < t / 2 := by linarith
  have hu : Summable (fun n : ℤ =>
      Real.pi * ((n : ℝ) ^ 6 * Real.exp (-Real.pi * (t / 2) * (n : ℝ) ^ 2))) :=
    (summable_int_pow_exp 3 ha).mul_left Real.pi
  have hd : HasDerivAt S4
      (∑' n : ℤ, (-Real.pi * (n : ℝ) ^ 6) * Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) t := by
    unfold S4
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℤ) (y : ℝ) => (n : ℝ) ^ 4 * Real.exp (-Real.pi * y * (n : ℝ) ^ 2))
      (g' := fun (n : ℤ) (y : ℝ) => (-Real.pi * (n : ℝ) ^ 6) * Real.exp (-Real.pi * y * (n : ℝ) ^ 2))
      (t := Set.Ioi (t / 2)) (y₀ := t) hu isOpen_Ioi isPreconnected_Ioi ?_ ?_ ?_ ?_ ?_
    · intro n y _
      have h1 : HasDerivAt (fun z : ℝ => -Real.pi * z * (n : ℝ) ^ 2) (-Real.pi * (n : ℝ) ^ 2) y := by
        simpa [mul_one] using (((hasDerivAt_id y).const_mul (-Real.pi)).mul_const ((n : ℝ) ^ 2))
      exact (h1.exp.const_mul ((n : ℝ) ^ 4)).congr_deriv (by ring)
    · intro n y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 6),
        abs_of_pos (Real.exp_pos _), mul_assoc]
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) Real.pi_pos.le
      have hy' : t / 2 < y := hy
      have hpi : 0 ≤ Real.pi * (n : ℝ) ^ 2 := by positivity
      nlinarith
    · exact show t / 2 < t by linarith
    · exact summable_S4 ht
    · exact show t / 2 < t by linarith
  have hsum : (∑' n : ℤ, (-Real.pi * (n : ℝ) ^ 6) * Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) =
      -Real.pi * ∑' n : ℤ, (n : ℝ) ^ 6 * Real.exp (-Real.pi * t * (n : ℝ) ^ 2) := by
    rw [← tsum_mul_left]
    congr 1
    ext n
    ring
  rwa [hsum] at hd

lemma continuousOn_theta4 : ContinuousOn theta4 (Set.Ioi 0) := by
  intro t ht
  have h0 : ContinuousAt S0 t := (hasDerivAt_S0 ht).continuousAt
  have h2 : ContinuousAt S2 t := (hasDerivAt_S2 ht).continuousAt
  have h4 : ContinuousAt S4 t := (hasDerivAt_S4 ht).continuousAt
  have hc : ContinuousAt theta4 t := by
    unfold theta4
    exact (((h4.mul h0).sub ((h2.pow 2).const_mul 3)).const_mul (1 / 2))
  exact hc.continuousWithinAt

lemma S0_inv {t : ℝ} (ht : 0 < t) :
    S0 (1 / t) = t ^ ((1 : ℝ) / 2) * S0 t := by
  have h := Real.tsum_exp_neg_mul_int_sq ht
  have hpos : (0 : ℝ) < t ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos ht _
  have hne : t ^ ((1 : ℝ) / 2) ≠ 0 := hpos.ne'
  have hL : S0 t = (1 / t ^ ((1 : ℝ) / 2)) * S0 (1 / t) := by
    unfold S0
    convert h using 2
    congr 1
    ext n
    congr 1
    ring
  calc
    S0 (1 / t) = t ^ ((1 : ℝ) / 2) * ((1 / t ^ ((1 : ℝ) / 2)) * S0 (1 / t)) := by
      field_simp [hne]
    _ = t ^ ((1 : ℝ) / 2) * S0 t := by rw [← hL]

lemma S2_inv {t : ℝ} (ht : 0 < t) :
    S2 (1 / t) = (1 / (2 * Real.pi)) * t ^ ((3 : ℝ) / 2) * S0 t -
      t ^ ((5 : ℝ) / 2) * S2 t := by
  have hinv_pos : 0 < 1 / t := one_div_pos.mpr ht
  have hLHS : HasDerivAt (fun x : ℝ => S0 (1 / x)) (Real.pi * t ^ (-2 : ℝ) * S2 (1 / t)) t := by
    have h1 : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / t ^ 2)) t := by
      simpa using (hasDerivAt_inv ht.ne')
    have h2 : HasDerivAt (fun x : ℝ => S0 (1 / x)) (-Real.pi * S2 (1 / t) * -(1 / t ^ 2)) t :=
      (hasDerivAt_S0 hinv_pos).comp t h1
    refine h2.congr_deriv ?_
    have ht2 : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]
    rw [ht2]
    ring
  have hRHS : HasDerivAt (fun x : ℝ => x ^ ((1 : ℝ) / 2) * S0 x)
      ((1 / 2) * t ^ (-(1 : ℝ) / 2) * S0 t - Real.pi * t ^ ((1 : ℝ) / 2) * S2 t) t := by
    have hp : HasDerivAt (fun x : ℝ => x ^ ((1 : ℝ) / 2))
        (((1 : ℝ) / 2) * t ^ (((1 : ℝ) / 2) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hm : HasDerivAt (fun x : ℝ => x ^ ((1 : ℝ) / 2) * S0 x)
        (((1 : ℝ) / 2) * t ^ (((1 : ℝ) / 2) - 1) * S0 t +
          t ^ ((1 : ℝ) / 2) * (-Real.pi * S2 t)) t :=
      hp.mul (hasDerivAt_S0 ht)
    refine hm.congr_deriv ?_
    have hexp : ((1 : ℝ) / 2) - 1 = -(1 : ℝ) / 2 := by norm_num
    rw [hexp]
    ring
  have heq : (fun x : ℝ => S0 (1 / x)) =ᶠ[𝓝 t] (fun x : ℝ => x ^ ((1 : ℝ) / 2) * S0 x) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
    exact S0_inv hx
  have hderiv : Real.pi * t ^ (-2 : ℝ) * S2 (1 / t) =
      (1 / 2) * t ^ (-(1 : ℝ) / 2) * S0 t - Real.pi * t ^ ((1 : ℝ) / 2) * S2 t :=
    (hLHS.congr_of_eventuallyEq heq.symm).unique hRHS
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hmul := congrArg (fun u => Real.pi⁻¹ * t ^ (2 : ℝ) * u) hderiv
  have hL : Real.pi⁻¹ * t ^ (2 : ℝ) * (Real.pi * t ^ (-2 : ℝ) * S2 (1 / t)) = S2 (1 / t) := by
    have hpow : t ^ (2 : ℝ) * t ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_add ht]
      norm_num
    calc
      Real.pi⁻¹ * t ^ (2 : ℝ) * (Real.pi * t ^ (-2 : ℝ) * S2 (1 / t))
        = (Real.pi⁻¹ * Real.pi) * (t ^ (2 : ℝ) * t ^ (-2 : ℝ)) * S2 (1 / t) := by ring
      _ = 1 * 1 * S2 (1 / t) := by rw [inv_mul_cancel₀ hpi, hpow]
      _ = S2 (1 / t) := by ring
  rw [hL] at hmul
  rw [hmul]
  have hp1 : t ^ (2 : ℝ) * t ^ (-(1 : ℝ) / 2) = t ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_add ht]
    norm_num
  have hp2 : t ^ (2 : ℝ) * t ^ ((1 : ℝ) / 2) = t ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_add ht]
    norm_num
  calc
    Real.pi⁻¹ * t ^ (2 : ℝ) *
        ((1 / 2) * t ^ (-(1 : ℝ) / 2) * S0 t - Real.pi * t ^ ((1 : ℝ) / 2) * S2 t)
      = (1 / (2 * Real.pi)) * (t ^ (2 : ℝ) * t ^ (-(1 : ℝ) / 2)) * S0 t -
          (Real.pi⁻¹ * Real.pi) * (t ^ (2 : ℝ) * t ^ ((1 : ℝ) / 2)) * S2 t := by
            field_simp [hpi]
    _ = (1 / (2 * Real.pi)) * t ^ ((3 : ℝ) / 2) * S0 t - t ^ ((5 : ℝ) / 2) * S2 t := by
          rw [hp1, hp2, inv_mul_cancel₀ hpi, one_mul]

lemma S4_inv {t : ℝ} (ht : 0 < t) :
    S4 (1 / t) = (3 / (4 * Real.pi ^ 2)) * t ^ ((5 : ℝ) / 2) * S0 t -
      (3 / Real.pi) * t ^ ((7 : ℝ) / 2) * S2 t + t ^ ((9 : ℝ) / 2) * S4 t := by
  have hinv_pos : 0 < 1 / t := one_div_pos.mpr ht
  have hLHS : HasDerivAt (fun x : ℝ => S2 (1 / x)) (Real.pi * t ^ (-2 : ℝ) * S4 (1 / t)) t := by
    have h1 : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / t ^ 2)) t := by
      simpa using (hasDerivAt_inv ht.ne')
    have h2 : HasDerivAt (fun x : ℝ => S2 (1 / x)) (-Real.pi * S4 (1 / t) * -(1 / t ^ 2)) t :=
      (hasDerivAt_S2 hinv_pos).comp t h1
    refine h2.congr_deriv ?_
    have ht2 : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]
    rw [ht2]
    ring
  have hRHS : HasDerivAt
      (fun x : ℝ => (1 / (2 * Real.pi)) * x ^ ((3 : ℝ) / 2) * S0 x - x ^ ((5 : ℝ) / 2) * S2 x)
      ((3 / (4 * Real.pi)) * t ^ ((1 : ℝ) / 2) * S0 t -
        3 * t ^ ((3 : ℝ) / 2) * S2 t + Real.pi * t ^ ((5 : ℝ) / 2) * S4 t) t := by
    have hp3 : HasDerivAt (fun x : ℝ => x ^ ((3 : ℝ) / 2))
        (((3 : ℝ) / 2) * t ^ (((3 : ℝ) / 2) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hp5 : HasDerivAt (fun x : ℝ => x ^ ((5 : ℝ) / 2))
        (((5 : ℝ) / 2) * t ^ (((5 : ℝ) / 2) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hA : HasDerivAt (fun x : ℝ => (1 / (2 * Real.pi)) * x ^ ((3 : ℝ) / 2) * S0 x)
        (((1 / (2 * Real.pi)) * (((3 : ℝ) / 2) * t ^ (((3 : ℝ) / 2) - 1))) * S0 t +
          ((1 / (2 * Real.pi)) * t ^ ((3 : ℝ) / 2)) * (-Real.pi * S2 t)) t :=
      (hp3.const_mul (1 / (2 * Real.pi))).mul (hasDerivAt_S0 ht)
    have hB : HasDerivAt (fun x : ℝ => x ^ ((5 : ℝ) / 2) * S2 x)
        ((((5 : ℝ) / 2) * t ^ (((5 : ℝ) / 2) - 1)) * S2 t +
          t ^ ((5 : ℝ) / 2) * (-Real.pi * S4 t)) t :=
      hp5.mul (hasDerivAt_S2 ht)
    refine (hA.sub hB).congr_deriv ?_
    have he1 : ((3 : ℝ) / 2) - 1 = (1 : ℝ) / 2 := by norm_num
    have he2 : ((5 : ℝ) / 2) - 1 = (3 : ℝ) / 2 := by norm_num
    rw [he1, he2]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    ring
  have heq : (fun x : ℝ => S2 (1 / x)) =ᶠ[𝓝 t]
      (fun x : ℝ => (1 / (2 * Real.pi)) * x ^ ((3 : ℝ) / 2) * S0 x - x ^ ((5 : ℝ) / 2) * S2 x) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
    exact S2_inv hx
  have hderiv : Real.pi * t ^ (-2 : ℝ) * S4 (1 / t) =
      (3 / (4 * Real.pi)) * t ^ ((1 : ℝ) / 2) * S0 t -
        3 * t ^ ((3 : ℝ) / 2) * S2 t + Real.pi * t ^ ((5 : ℝ) / 2) * S4 t :=
    (hLHS.congr_of_eventuallyEq heq.symm).unique hRHS
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hmul := congrArg (fun u => Real.pi⁻¹ * t ^ (2 : ℝ) * u) hderiv
  have hL : Real.pi⁻¹ * t ^ (2 : ℝ) * (Real.pi * t ^ (-2 : ℝ) * S4 (1 / t)) = S4 (1 / t) := by
    have hpow : t ^ (2 : ℝ) * t ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_add ht]
      norm_num
    calc
      Real.pi⁻¹ * t ^ (2 : ℝ) * (Real.pi * t ^ (-2 : ℝ) * S4 (1 / t))
        = (Real.pi⁻¹ * Real.pi) * (t ^ (2 : ℝ) * t ^ (-2 : ℝ)) * S4 (1 / t) := by ring
      _ = 1 * 1 * S4 (1 / t) := by rw [inv_mul_cancel₀ hpi, hpow]
      _ = S4 (1 / t) := by ring
  rw [hL] at hmul
  rw [hmul]
  have hp1 : t ^ (2 : ℝ) * t ^ ((1 : ℝ) / 2) = t ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_add ht]; norm_num
  have hp2 : t ^ (2 : ℝ) * t ^ ((3 : ℝ) / 2) = t ^ ((7 : ℝ) / 2) := by
    rw [← Real.rpow_add ht]; norm_num
  have hp3 : t ^ (2 : ℝ) * t ^ ((5 : ℝ) / 2) = t ^ ((9 : ℝ) / 2) := by
    rw [← Real.rpow_add ht]; norm_num
  calc
    Real.pi⁻¹ * t ^ (2 : ℝ) *
        ((3 / (4 * Real.pi)) * t ^ ((1 : ℝ) / 2) * S0 t -
          3 * t ^ ((3 : ℝ) / 2) * S2 t + Real.pi * t ^ ((5 : ℝ) / 2) * S4 t)
      = (3 / (4 * Real.pi ^ 2)) * (t ^ (2 : ℝ) * t ^ ((1 : ℝ) / 2)) * S0 t -
          (3 / Real.pi) * (t ^ (2 : ℝ) * t ^ ((3 : ℝ) / 2)) * S2 t +
          (Real.pi⁻¹ * Real.pi) * (t ^ (2 : ℝ) * t ^ ((5 : ℝ) / 2)) * S4 t := by
            field_simp [hpi]
    _ = (3 / (4 * Real.pi ^ 2)) * t ^ ((5 : ℝ) / 2) * S0 t -
          (3 / Real.pi) * t ^ ((7 : ℝ) / 2) * S2 t + t ^ ((9 : ℝ) / 2) * S4 t := by
            rw [hp1, hp2, hp3, inv_mul_cancel₀ hpi, one_mul]

lemma theta4_inv {t : ℝ} (ht : 0 < t) :
    theta4 (1 / t) = t ^ (5 : ℕ) * theta4 t := by
  unfold theta4
  rw [S0_inv ht, S2_inv ht, S4_inv ht]
  have h3 : t ^ ((5 : ℝ) / 2) * t ^ ((1 : ℝ) / 2) = t ^ (3 : ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  have h4 : t ^ ((7 : ℝ) / 2) * t ^ ((1 : ℝ) / 2) = t ^ (4 : ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  have h5 : t ^ ((9 : ℝ) / 2) * t ^ ((1 : ℝ) / 2) = t ^ (5 : ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  have h3' : t ^ ((3 : ℝ) / 2) * t ^ ((3 : ℝ) / 2) = t ^ (3 : ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  have h4' : t ^ ((3 : ℝ) / 2) * t ^ ((5 : ℝ) / 2) = t ^ (4 : ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  have h5' : t ^ ((5 : ℝ) / 2) * t ^ ((5 : ℝ) / 2) = t ^ (5 : ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  have h5nat : t ^ (5 : ℝ) = t ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  calc
    (1 / 2 : ℝ) *
      (((3 / (4 * Real.pi ^ 2)) * t ^ ((5 : ℝ) / 2) * S0 t -
          (3 / Real.pi) * t ^ ((7 : ℝ) / 2) * S2 t +
          t ^ ((9 : ℝ) / 2) * S4 t) * (t ^ ((1 : ℝ) / 2) * S0 t) -
        3 * ((1 / (2 * Real.pi)) * t ^ ((3 : ℝ) / 2) * S0 t -
          t ^ ((5 : ℝ) / 2) * S2 t) ^ 2)
      = (1 / 2 : ℝ) *
        ((3 / (4 * Real.pi ^ 2)) * (t ^ ((5 : ℝ) / 2) * t ^ ((1 : ℝ) / 2)) * (S0 t) ^ 2 -
          (3 / Real.pi) * (t ^ ((7 : ℝ) / 2) * t ^ ((1 : ℝ) / 2)) * S2 t * S0 t +
          (t ^ ((9 : ℝ) / 2) * t ^ ((1 : ℝ) / 2)) * S4 t * S0 t -
          (3 / (4 * Real.pi ^ 2)) * (t ^ ((3 : ℝ) / 2) * t ^ ((3 : ℝ) / 2)) * (S0 t) ^ 2 +
          (3 / Real.pi) * (t ^ ((3 : ℝ) / 2) * t ^ ((5 : ℝ) / 2)) * S0 t * S2 t -
          3 * (t ^ ((5 : ℝ) / 2) * t ^ ((5 : ℝ) / 2)) * (S2 t) ^ 2) := by
            field_simp [hpi]
            ring
    _ = t ^ (5 : ℕ) * ((1 / 2 : ℝ) * (S4 t * S0 t - 3 * (S2 t) ^ 2)) := by
          rw [h3, h4, h5, h3', h4', h5', h5nat]
          ring

lemma S0_le_S0_one {t : ℝ} (ht : 1 ≤ t) : S0 t ≤ S0 1 := by
  have ht0 : 0 < t := by linarith
  refine Summable.tsum_le_tsum (fun n => Real.exp_le_exp.mpr ?_) (summable_S0 ht0) (summable_S0 one_pos)
  have hpi : 0 ≤ Real.pi * (n : ℝ) ^ 2 := by positivity
  nlinarith

lemma S0_nonneg (t : ℝ) : 0 ≤ S0 t :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

lemma S2_nonneg (t : ℝ) : 0 ≤ S2 t :=
  tsum_nonneg fun _ => by positivity

lemma S4_nonneg (t : ℝ) : 0 ≤ S4 t :=
  tsum_nonneg fun _ => by positivity

lemma S2_decay {t : ℝ} (ht : 1 ≤ t) :
    S2 t ≤ (Real.exp Real.pi * S2 1) * Real.exp (-Real.pi * t) := by
  have ht0 : 0 < t := by linarith
  have hdom : Summable (fun n : ℤ =>
      (Real.exp Real.pi * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * 1 * (n : ℝ) ^ 2))) *
        Real.exp (-Real.pi * t)) :=
    ((summable_S2 one_pos).mul_left (Real.exp Real.pi)).mul_right _
  calc
    S2 t ≤ ∑' n : ℤ,
        (Real.exp Real.pi * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * 1 * (n : ℝ) ^ 2))) *
          Real.exp (-Real.pi * t) := by
      refine Summable.tsum_le_tsum (fun n => ?_) (summable_S2 ht0) hdom
      by_cases hn : n = 0
      · simp [hn]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : 1 ≤ Int.natAbs n := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn)
          have h1 : (1 : ℝ) ≤ (Int.natAbs n : ℝ) := by exact_mod_cast this
          have h2 : (n : ℝ) ^ 2 = (Int.natAbs n : ℝ) ^ 2 := by
            rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [h2]; nlinarith
        have hmul : Real.exp Real.pi * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * 1 * (n : ℝ) ^ 2)) *
            Real.exp (-Real.pi * t) =
            (n : ℝ) ^ 2 * Real.exp (Real.pi - Real.pi * (n : ℝ) ^ 2 - Real.pi * t) := by
          rw [show Real.exp Real.pi * ((n : ℝ) ^ 2 * Real.exp (-Real.pi * 1 * (n : ℝ) ^ 2)) *
              Real.exp (-Real.pi * t) =
              (n : ℝ) ^ 2 * (Real.exp Real.pi * Real.exp (-Real.pi * 1 * (n : ℝ) ^ 2) *
                Real.exp (-Real.pi * t)) by ring]
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
        rw [hmul]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
        have hpi : 0 ≤ Real.pi := Real.pi_pos.le
        have hfac : 0 ≤ Real.pi * (t - 1) * ((n : ℝ) ^ 2 - 1) := by
          exact mul_nonneg (mul_nonneg hpi (by linarith)) (by linarith)
        linarith
    _ = (Real.exp Real.pi * S2 1) * Real.exp (-Real.pi * t) := by
      rw [tsum_mul_right, tsum_mul_left]
      rfl

lemma S4_decay {t : ℝ} (ht : 1 ≤ t) :
    S4 t ≤ (Real.exp Real.pi * S4 1) * Real.exp (-Real.pi * t) := by
  have ht0 : 0 < t := by linarith
  have hdom : Summable (fun n : ℤ =>
      (Real.exp Real.pi * ((n : ℝ) ^ 4 * Real.exp (-Real.pi * 1 * (n : ℝ) ^ 2))) *
        Real.exp (-Real.pi * t)) :=
    ((summable_S4 one_pos).mul_left (Real.exp Real.pi)).mul_right _
  calc
    S4 t ≤ ∑' n : ℤ,
        (Real.exp Real.pi * ((n : ℝ) ^ 4 * Real.exp (-Real.pi * 1 * (n : ℝ) ^ 2))) *
          Real.exp (-Real.pi * t) := by
      refine Summable.tsum_le_tsum (fun n => ?_) (summable_S4 ht0) hdom
      by_cases hn : n = 0
      · simp [hn]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : 1 ≤ Int.natAbs n := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn)
          have h1 : (1 : ℝ) ≤ (Int.natAbs n : ℝ) := by exact_mod_cast this
          have h2 : (n : ℝ) ^ 2 = (Int.natAbs n : ℝ) ^ 2 := by
            rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [h2]; nlinarith
        have hmul : Real.exp Real.pi * ((n : ℝ) ^ 4 * Real.exp (-Real.pi * 1 * (n : ℝ) ^ 2)) *
            Real.exp (-Real.pi * t) =
            (n : ℝ) ^ 4 * Real.exp (Real.pi - Real.pi * (n : ℝ) ^ 2 - Real.pi * t) := by
          rw [show Real.exp Real.pi * ((n : ℝ) ^ 4 * Real.exp (-Real.pi * 1 * (n : ℝ) ^ 2)) *
              Real.exp (-Real.pi * t) =
              (n : ℝ) ^ 4 * (Real.exp Real.pi * Real.exp (-Real.pi * 1 * (n : ℝ) ^ 2) *
                Real.exp (-Real.pi * t)) by ring]
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
        rw [hmul]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hpi : 0 ≤ Real.pi := Real.pi_pos.le
        have hfac : 0 ≤ Real.pi * (t - 1) * ((n : ℝ) ^ 2 - 1) :=
          mul_nonneg (mul_nonneg hpi (by linarith)) (by linarith)
        linarith
    _ = (Real.exp Real.pi * S4 1) * Real.exp (-Real.pi * t) := by
      rw [tsum_mul_right, tsum_mul_left]
      rfl

lemma theta4_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → |theta4 t| ≤ C * Real.exp (-Real.pi * t) := by
  let C : ℝ := 1 + (1 / 2 : ℝ) * (Real.exp Real.pi * S4 1 * S0 1 +
    3 * (Real.exp Real.pi * S2 1) ^ 2)
  have hS01 : 0 ≤ S0 1 := S0_nonneg 1
  have hS21 : 0 ≤ S2 1 := S2_nonneg 1
  have hS41 : 0 ≤ S4 1 := S4_nonneg 1
  have hCpos : 0 < C := by
    have hexp : 0 < Real.exp Real.pi := Real.exp_pos _
    dsimp [C]
    positivity
  refine ⟨C, hCpos, fun t ht => ?_⟩
  have h0 := S0_le_S0_one ht
  have h0n := S0_nonneg t
  have h2 := S2_decay ht
  have h2n := S2_nonneg t
  have h4 := S4_decay ht
  have h4n := S4_nonneg t
  have hexp1 : Real.exp (-Real.pi * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := Real.pi_pos
    nlinarith
  have hexp0 : 0 ≤ Real.exp (-Real.pi * t) := (Real.exp_pos _).le
  have hsq : (S2 t) ^ 2 ≤ (Real.exp Real.pi * S2 1) ^ 2 * Real.exp (-Real.pi * t) := by
    calc
      (S2 t) ^ 2 ≤ ((Real.exp Real.pi * S2 1) * Real.exp (-Real.pi * t)) ^ 2 :=
        pow_le_pow_left₀ h2n h2 2
      _ = (Real.exp Real.pi * S2 1) ^ 2 * (Real.exp (-Real.pi * t) * Real.exp (-Real.pi * t)) := by
        ring
      _ ≤ (Real.exp Real.pi * S2 1) ^ 2 * (1 * Real.exp (-Real.pi * t)) := by
        gcongr
      _ = (Real.exp Real.pi * S2 1) ^ 2 * Real.exp (-Real.pi * t) := by ring
  have hprod : S4 t * S0 t ≤ (Real.exp Real.pi * S4 1 * S0 1) * Real.exp (-Real.pi * t) := by
    have hnn : 0 ≤ Real.exp Real.pi * S4 1 * Real.exp (-Real.pi * t) := by positivity
    calc
      S4 t * S0 t ≤ ((Real.exp Real.pi * S4 1) * Real.exp (-Real.pi * t)) * S0 1 :=
        mul_le_mul h4 h0 h0n hnn
      _ = (Real.exp Real.pi * S4 1 * S0 1) * Real.exp (-Real.pi * t) := by ring
  unfold theta4
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have habs : |S4 t * S0 t - 3 * (S2 t) ^ 2| ≤ S4 t * S0 t + 3 * (S2 t) ^ 2 := by
    calc
      |S4 t * S0 t - 3 * (S2 t) ^ 2| ≤ |S4 t * S0 t| + |3 * (S2 t) ^ 2| := abs_sub _ _
      _ = S4 t * S0 t + 3 * (S2 t) ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg h4n h0n), abs_of_nonneg (by positivity)]
  calc
    (1 / 2 : ℝ) * |S4 t * S0 t - 3 * (S2 t) ^ 2|
      ≤ (1 / 2 : ℝ) * (S4 t * S0 t + 3 * (S2 t) ^ 2) := by gcongr
    _ ≤ (1 / 2 : ℝ) * ((Real.exp Real.pi * S4 1 * S0 1) * Real.exp (-Real.pi * t) +
          3 * ((Real.exp Real.pi * S2 1) ^ 2 * Real.exp (-Real.pi * t))) := by gcongr
    _ ≤ C * Real.exp (-Real.pi * t) := by
          dsimp [C]
          nlinarith

lemma tsum_odd_pow_exp (k : ℕ) {t : ℝ} :
    (∑' n : ℤ, (n : ℝ) ^ (2 * k + 1) * Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) = 0 := by
  have hneg : (∑' n : ℤ, (n : ℝ) ^ (2 * k + 1) * Real.exp (-Real.pi * t * (n : ℝ) ^ 2)) =
      ∑' n : ℤ, (-((n : ℝ) ^ (2 * k + 1) * Real.exp (-Real.pi * t * (n : ℝ) ^ 2))) := by
    rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
    congr 1
    ext n
    simp [Odd.neg_pow ⟨k, rfl⟩]
  rw [tsum_neg] at hneg
  linarith

private lemma summable_prod_real {f g : ℤ → ℝ}
    (hf : Summable (fun a => ‖f a‖)) (hg : Summable (fun b => ‖g b‖)) :
    Summable (fun z : ℤ × ℤ => f z.1 * g z.2) := by
  have hmul : Summable (fun z : ℤ × ℤ => ‖f z.1‖ * ‖g z.2‖) :=
    Summable.mul_of_nonneg hf hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  exact Summable.of_norm_bounded hmul fun z => by rw [norm_mul]

lemma summable_lattice_z4 {t : ℝ} (ht : 0 < t) :
    Summable (fun z : ℤ × ℤ =>
      ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ 4 *
        Complex.exp (-Real.pi * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2) * (t : ℂ))) := by
  let f0 : ℤ → ℝ := fun n => Real.exp (-Real.pi * t * (n : ℝ) ^ 2)
  let f2 : ℤ → ℝ := fun n => (n : ℝ) ^ 2 * Real.exp (-Real.pi * t * (n : ℝ) ^ 2)
  let f4 : ℤ → ℝ := fun n => (n : ℝ) ^ 4 * Real.exp (-Real.pi * t * (n : ℝ) ^ 2)
  have h0 : Summable (fun n => ‖f0 n‖) := (summable_S0 ht).norm
  have h2 : Summable (fun n => ‖f2 n‖) := (summable_S2 ht).norm
  have h4 : Summable (fun n => ‖f4 n‖) := (summable_S4 ht).norm
  have ha : Summable (fun z : ℤ × ℤ => f4 z.1 * f0 z.2) := summable_prod_real h4 h0
  have hb : Summable (fun z : ℤ × ℤ => (2 * f2 z.1) * f2 z.2) :=
    summable_prod_real ((summable_S2 ht).mul_left 2).norm h2
  have hc : Summable (fun z : ℤ × ℤ => f0 z.1 * f4 z.2) := summable_prod_real h0 h4
  have hreal : Summable (fun z : ℤ × ℤ =>
      (((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ 2) *
        Real.exp (-Real.pi * t * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2))) := by
    refine ((ha.add hb).add hc).congr fun z => ?_
    dsimp only [f0, f2, f4]
    rw [mul_add, Real.exp_add]
    ring
  refine Summable.of_norm_bounded hreal fun z => ?_
  rw [norm_mul, norm_pow]
  have hnorm_z : ‖(z.1 : ℂ) + (z.2 : ℂ) * Complex.I‖ ^ 2 = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    ring
  have hnorm_z4 : ‖(z.1 : ℂ) + (z.2 : ℂ) * Complex.I‖ ^ 4 = ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ 2 := by
    calc
      ‖(z.1 : ℂ) + (z.2 : ℂ) * Complex.I‖ ^ 4 = (‖(z.1 : ℂ) + (z.2 : ℂ) * Complex.I‖ ^ 2) ^ 2 := by ring
      _ = ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ 2 := by rw [hnorm_z]
  have hnorm_exp : ‖Complex.exp (-Real.pi * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2) * (t : ℂ))‖ =
      Real.exp (-Real.pi * t * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) := by
    rw [Complex.norm_exp]
    congr 1
    have hcast : (-Real.pi * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2) * (t : ℂ)) =
        ((-Real.pi * t * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
  rw [hnorm_z4, hnorm_exp]

private lemma summable_norm_mul_const (c : ℝ) {f : ℤ → ℝ}
    (hf : Summable (fun n => ‖f n‖)) : Summable (fun n => ‖c * f n‖) := by
  refine (hf.mul_left ‖c‖).congr fun n => ?_
  rw [norm_mul]

private noncomputable def gPow (k : ℕ) (t : ℝ) (n : ℤ) : ℝ :=
  (n : ℝ) ^ k * Real.exp (-Real.pi * t * (n : ℝ) ^ 2)

private lemma summable_norm_gPow (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => ‖gPow k t n‖) := by
  refine (summable_int_abs_pow_exp k ht).congr fun n => ?_
  change |(n : ℝ)| ^ k * Real.exp (-Real.pi * t * (n : ℝ) ^ 2) =
    |(n : ℝ) ^ k * Real.exp (-Real.pi * t * (n : ℝ) ^ 2)|
  rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]

private lemma z4_expand_pointwise (t : ℝ) (z : ℤ × ℤ) :
    ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ 4 *
      Complex.exp (-Real.pi * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2) * (t : ℂ)) =
    (((gPow 4 t z.1 * gPow 0 t z.2 - (6 * gPow 2 t z.1) * gPow 2 t z.2 +
        gPow 0 t z.1 * gPow 4 t z.2) : ℝ) : ℂ) +
    Complex.I * ((((4 * gPow 3 t z.1) * gPow 1 t z.2 -
        (4 * gPow 1 t z.1) * gPow 3 t z.2) : ℝ) : ℂ) := by
  have hE : Complex.exp (-Real.pi * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2) * (t : ℂ)) =
      ((gPow 0 t z.1 : ℝ) : ℂ) * ((gPow 0 t z.2 : ℝ) : ℂ) := by
    simp only [gPow, pow_zero, one_mul]
    rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hE]
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
    _ = -Complex.I := by rw [hi2]; ring
  have hi4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hi2]; ring
  simp only [gPow, pow_zero, one_mul, pow_one, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast, Complex.ofReal_ofNat]
  calc
    ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ 4 *
        (↑(Real.exp (-Real.pi * t * (z.1 : ℝ) ^ 2)) * ↑(Real.exp (-Real.pi * t * (z.2 : ℝ) ^ 2)))
      = ((z.1 : ℂ) ^ 4 + 4 * (z.1 : ℂ) ^ 3 * (z.2 : ℂ) * Complex.I +
          6 * (z.1 : ℂ) ^ 2 * (z.2 : ℂ) ^ 2 * Complex.I ^ 2 +
          4 * (z.1 : ℂ) * (z.2 : ℂ) ^ 3 * Complex.I ^ 3 +
          (z.2 : ℂ) ^ 4 * Complex.I ^ 4) *
          (↑(Real.exp (-Real.pi * t * (z.1 : ℝ) ^ 2)) *
            ↑(Real.exp (-Real.pi * t * (z.2 : ℝ) ^ 2))) := by ring
    _ = _ := by rw [hi2, hi3, hi4]; ring

private lemma lattice_re_part {t : ℝ} (ht : 0 < t) :
    Summable (fun z : ℤ × ℤ =>
      gPow 4 t z.1 * gPow 0 t z.2 - (6 * gPow 2 t z.1) * gPow 2 t z.2 +
        gPow 0 t z.1 * gPow 4 t z.2) ∧
    (∑' z : ℤ × ℤ, (gPow 4 t z.1 * gPow 0 t z.2 - (6 * gPow 2 t z.1) * gPow 2 t z.2 +
        gPow 0 t z.1 * gPow 4 t z.2)) = 2 * (S4 t * S0 t - 3 * (S2 t) ^ 2) := by
  have h0 := summable_norm_gPow 0 ht
  have h2 := summable_norm_gPow 2 ht
  have h4 := summable_norm_gPow 4 ht
  have h62 := summable_norm_mul_const 6 h2
  have hA := summable_prod_real h4 h0
  have hB := summable_prod_real h62 h2
  have hC := summable_prod_real h0 h4
  refine ⟨(hA.sub hB).add hC, ?_⟩
  rw [(hA.sub hB).tsum_add hC, hA.tsum_sub hB,
    ← tsum_mul_tsum_of_summable_norm h4 h0,
    ← tsum_mul_tsum_of_summable_norm h62 h2,
    ← tsum_mul_tsum_of_summable_norm h0 h4,
    tsum_mul_left]
  have hs0 : (∑' n : ℤ, gPow 0 t n) = S0 t := by simp [gPow, S0]
  have hs2 : (∑' n : ℤ, gPow 2 t n) = S2 t := rfl
  have hs4 : (∑' n : ℤ, gPow 4 t n) = S4 t := rfl
  rw [hs0, hs2, hs4]
  ring

private lemma lattice_im_part {t : ℝ} (ht : 0 < t) :
    Summable (fun z : ℤ × ℤ =>
      (4 * gPow 3 t z.1) * gPow 1 t z.2 - (4 * gPow 1 t z.1) * gPow 3 t z.2) ∧
    (∑' z : ℤ × ℤ, ((4 * gPow 3 t z.1) * gPow 1 t z.2 - (4 * gPow 1 t z.1) * gPow 3 t z.2)) = 0 := by
  have h1 := summable_norm_gPow 1 ht
  have h3 := summable_norm_gPow 3 ht
  have h43 := summable_norm_mul_const 4 h3
  have h41 := summable_norm_mul_const 4 h1
  have hD := summable_prod_real h43 h1
  have hE := summable_prod_real h41 h3
  refine ⟨hD.sub hE, ?_⟩
  rw [hD.tsum_sub hE,
    ← tsum_mul_tsum_of_summable_norm h43 h1,
    ← tsum_mul_tsum_of_summable_norm h41 h3]
  have ho1 : (∑' n : ℤ, gPow 1 t n) = 0 := by
    simpa [gPow] using tsum_odd_pow_exp 0 (t := t)
  have ho3 : (∑' n : ℤ, gPow 3 t n) = 0 := by
    simpa [gPow] using tsum_odd_pow_exp 1 (t := t)
  rw [ho1, ho3]
  ring

lemma theta4_eq_lattice_tsum {t : ℝ} (ht : 0 < t) :
    (theta4 t : ℂ) =
      (1 / 4 : ℂ) * ∑' z : ℤ × ℤ,
        ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ 4 *
          Complex.exp (-Real.pi * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2) * (t : ℂ)) := by
  obtain ⟨hRe, hsum_re⟩ := lattice_re_part ht
  obtain ⟨hIm, hsum_im⟩ := lattice_im_part ht
  have htsum : (∑' z : ℤ × ℤ,
      ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ 4 *
        Complex.exp (-Real.pi * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2) * (t : ℂ))) =
      ((2 * (S4 t * S0 t - 3 * (S2 t) ^ 2) : ℝ) : ℂ) := by
    have hcongr := funext (z4_expand_pointwise t)
    rw [hcongr, (Complex.summable_ofReal.mpr hRe).tsum_add
      ((Complex.summable_ofReal.mpr hIm).mul_left Complex.I),
      tsum_mul_left, ← Complex.ofReal_tsum, ← Complex.ofReal_tsum, hsum_re, hsum_im]
    simp
  rw [htsum]
  unfold theta4
  push_cast
  ring

lemma fiber_eq_filter (n : ℕ) :
    {z : ℤ × ℤ | Int.toNat (z.1 ^ 2 + z.2 ^ 2) = n} =
      (((Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
        (fun z => z.1 ^ 2 + z.2 ^ 2 = (n : ℤ))) : Set (ℤ × ℤ)) := by
  ext z
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc]
  have hnn : 0 ≤ z.1 ^ 2 + z.2 ^ 2 := by positivity
  constructor
  · intro h
    have hsq : z.1 ^ 2 + z.2 ^ 2 = (n : ℤ) := by
      rw [← Int.toNat_of_nonneg hnn, h]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hsq⟩ <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  · intro ⟨_, hsq⟩
    rw [hsq]
    exact Int.toNat_natCast n

private lemma summable_nat_poly_exp {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * t * (n : ℝ))) := by
  have hc : 0 < Real.pi * t / 2 := by positivity
  have hlt : Real.exp (-(Real.pi * t / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => Real.exp (-(Real.pi * t / 2) * (n : ℝ))) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).congr fun n => ?_
    rw [← Real.exp_nat_mul]; ring_nf
  let C : ℝ := 9 * (24 / (Real.pi * t / 2) ^ 4 + 1)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hgeom.mul_left C)
  have hx : 0 ≤ (Real.pi * t / 2) * (n : ℝ) := by positivity
  have h4 := Real.pow_div_factorial_le_exp _ hx 4
  have h4' : ((Real.pi * t / 2) * (n : ℝ)) ^ 4 ≤ 24 * Real.exp ((Real.pi * t / 2) * (n : ℝ)) := by
    have hf : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    rw [hf, div_le_iff₀ (by norm_num : (0 : ℝ) < 24)] at h4
    linarith
  have hn4 : (n : ℝ) ^ 4 ≤ (24 / (Real.pi * t / 2) ^ 4) * Real.exp ((Real.pi * t / 2) * (n : ℝ)) := by
    rw [mul_pow] at h4'
    have hpos : (0 : ℝ) < (Real.pi * t / 2) ^ 4 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  have hpoly : ((2 * n + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤ 9 * ((n : ℝ) ^ 4 + 1) := by
    have hcast : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hle : 2 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) := by linarith
      have hsq : (2 * (n : ℝ) + 1) ^ 2 ≤ (3 * (n : ℝ)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (n : ℝ)]
  have hexp1 : (1 : ℝ) ≤ Real.exp ((Real.pi * t / 2) * (n : ℝ)) := Real.one_le_exp hx
  have hbound : ((2 * n + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤
      C * Real.exp ((Real.pi * t / 2) * (n : ℝ)) := by
    dsimp [C]
    nlinarith
  calc
    ((2 * n + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * t * (n : ℝ))
      ≤ C * Real.exp ((Real.pi * t / 2) * (n : ℝ)) * Real.exp (-Real.pi * t * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    _ = C * Real.exp (-(Real.pi * t / 2) * (n : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma theta4_eq_tsum_gaussianCoeff {t : ℝ} (ht : 0 < t) :
    (theta4 t : ℂ) =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ 2 * gaussianCoeff (k + 1) *
        Complex.exp (-Real.pi * ((k + 1 : ℕ) : ℂ) * (t : ℂ)) := by
  rw [theta4_eq_lattice_tsum ht]
  let f : ℤ × ℤ → ℂ := fun z =>
    ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ 4 *
      Complex.exp (-Real.pi * ((z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2) * (t : ℂ))
  let g : ℤ × ℤ → ℕ := fun z => Int.toNat (z.1 ^ 2 + z.2 ^ 2)
  have hf : Summable f := summable_lattice_z4 ht
  have hf_sig : Summable (fun p : (n : ℕ) × {z : ℤ × ℤ // g z = n} => f p.2.val) :=
    (Equiv.sigmaFiberEquiv g).summable_iff.mpr hf
  have hfib : (∑' z : ℤ × ℤ, f z) = ∑' n : ℕ, ∑' z : {z : ℤ × ℤ // g z = n}, f z.val := by
    rw [← (Equiv.sigmaFiberEquiv g).tsum_eq]
    exact hf_sig.tsum_sigma' fun n => hf.subtype {z : ℤ × ℤ | g z = n}
  have hfiber_val : ∀ n : ℕ,
      (∑' z : {z : ℤ × ℤ // g z = n}, f z.val) =
        if n = 0 then 0 else
          4 * (n : ℂ) ^ 2 * gaussianCoeff n * Complex.exp (-Real.pi * (n : ℂ) * (t : ℂ)) := by
    intro n
    let S : Finset (ℤ × ℤ) :=
      (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
        (fun z => z.1 ^ 2 + z.2 ^ 2 = (n : ℤ))
    have hS : ∀ z : ℤ × ℤ, g z = n ↔ z ∈ S := fun z => by
      have h := Set.ext_iff.mp (fiber_eq_filter n) z
      simpa [g, S] using h
    let e : {z : ℤ × ℤ // g z = n} ≃ {z : ℤ × ℤ // z ∈ S} :=
      Equiv.subtypeEquivRight hS
    have hts : (∑' z : {z : ℤ × ℤ // g z = n}, f z.val) = ∑' z : {z : ℤ × ℤ // z ∈ S}, f z.val :=
      e.tsum_eq (fun z : {z : ℤ × ℤ // z ∈ S} => f z.val)
    rw [hts, tsum_fintype, Finset.sum_coe_sort S f]
    split_ifs with hn
    · subst hn
      refine Finset.sum_eq_zero fun z hz => ?_
      have hsq : z.1 ^ 2 + z.2 ^ 2 = 0 := (Finset.mem_filter.mp hz).2
      have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
      simp [f, h1, h2]
    · have hsum_eq : ∑ z ∈ S, f z =
          (∑ z ∈ S, ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ 4) *
            Complex.exp (-Real.pi * (n : ℂ) * (t : ℂ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hsq : z.1 ^ 2 + z.2 ^ 2 = (n : ℤ) := (Finset.mem_filter.mp hz).2
        have hsqC : (z.1 : ℂ) ^ 2 + (z.2 : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast hsq
        simp only [f, hsqC]
      rw [hsum_eq]
      unfold gaussianCoeff
      have hne : (4 * (n : ℂ) ^ 2) ≠ 0 := by
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hnC)
      have hcancel : 4 * (n : ℂ) ^ 2 *
          ((∑ z ∈ S, ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ 4) / (4 * (n : ℂ) ^ 2)) =
          ∑ z ∈ S, ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ 4 :=
        mul_div_cancel₀ _ hne
      rw [hcancel]
  have hsum_nat : Summable (fun n : ℕ =>
      if n = 0 then (0 : ℂ) else
        4 * (n : ℂ) ^ 2 * gaussianCoeff n * Complex.exp (-Real.pi * (n : ℂ) * (t : ℂ))) := by
    refine Summable.of_norm_bounded (summable_nat_poly_exp ht) fun n => ?_
    split_ifs with hn
    · simp; positivity
    · let S : Finset (ℤ × ℤ) :=
        (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
          (fun z => z.1 ^ 2 + z.2 ^ 2 = (n : ℤ))
      have hne : (4 * (n : ℂ) ^ 2) ≠ 0 := by
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hnC)
      have hcancel : 4 * (n : ℂ) ^ 2 * gaussianCoeff n =
          ∑ z ∈ S, ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ 4 := by
        unfold gaussianCoeff
        exact mul_div_cancel₀ _ hne
      rw [hcancel, norm_mul]
      have hnorm_exp : ‖Complex.exp (-Real.pi * (n : ℂ) * (t : ℂ))‖ =
          Real.exp (-Real.pi * t * (n : ℝ)) := by
        rw [Complex.norm_exp]
        congr 1
        have hc : (-Real.pi * (n : ℂ) * (t : ℂ)) = ((-Real.pi * t * (n : ℝ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hc, Complex.ofReal_re]
      rw [hnorm_exp]
      have hcard : S.card ≤ (2 * n + 1) ^ 2 := by
        calc
          S.card ≤ (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).card :=
            Finset.card_filter_le _ _
          _ = (2 * n + 1) ^ 2 := by
            rw [Finset.card_product, Int.card_Icc]
            have : (n : ℤ) + 1 - -(n : ℤ) = (2 * n + 1 : ℕ) := by push_cast; ring
            rw [this, Int.toNat_natCast, sq]
      have hsum_le : ‖∑ z ∈ S, ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ 4‖ ≤
          ((2 * n + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ z ∈ S, ‖((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ 4‖ = (n : ℝ) ^ 2 := by
          intro z hz
          have hsq : z.1 ^ 2 + z.2 ^ 2 = (n : ℤ) := (Finset.mem_filter.mp hz).2
          have hsqR : (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 = (n : ℝ) := by exact_mod_cast hsq
          rw [norm_pow]
          have h2 : ‖(z.1 : ℂ) + (z.2 : ℂ) * Complex.I‖ ^ 2 = (n : ℝ) := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
              Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
              Complex.mul_im, zero_add]
            linarith [show (z.1 : ℝ) * (z.1 : ℝ) + (z.2 : ℝ) * (z.2 : ℝ) = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 by ring]
          calc
            ‖(z.1 : ℂ) + (z.2 : ℂ) * Complex.I‖ ^ 4 =
                (‖(z.1 : ℂ) + (z.2 : ℂ) * Complex.I‖ ^ 2) ^ 2 := by ring
            _ = (n : ℝ) ^ 2 := by rw [h2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        have hcardR : (S.card : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcardR (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le
  rw [hfib]
  simp_rw [hfiber_val]
  rw [hsum_nat.tsum_eq_zero_add]
  simp only [↓reduceIte, zero_add]
  have hshift : (∑' k : ℕ, if k + 1 = 0 then (0 : ℂ) else
      4 * ((k + 1 : ℕ) : ℂ) ^ 2 * gaussianCoeff (k + 1) *
        Complex.exp (-Real.pi * ((k + 1 : ℕ) : ℂ) * (t : ℂ))) =
      ∑' k : ℕ, 4 * ((k + 1 : ℕ) : ℂ) ^ 2 * gaussianCoeff (k + 1) *
        Complex.exp (-Real.pi * ((k + 1 : ℕ) : ℂ) * (t : ℂ)) := by
    simp
  rw [hshift, ← tsum_mul_left]
  congr 1
  ext k
  ring

noncomputable def sqFinset (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
    (fun z => z.1 ^ 2 + z.2 ^ 2 = (n : ℤ))

noncomputable def shellFinset (m : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
    (fun z => max z.1.natAbs z.2.natAbs = m)

lemma mem_shellFinset_iff (m : ℕ) (z : ℤ × ℤ) :
    z ∈ shellFinset m ↔ max z.1.natAbs z.2.natAbs = m := by
  simp only [shellFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h⟩
    · have h1 : z.1.natAbs ≤ m := le_trans (le_max_left _ _) h.le
      have h2 : |z.1| ≤ (m : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
      exact neg_le_of_abs_le h2
    · have h1 : z.1.natAbs ≤ m := le_trans (le_max_left _ _) h.le
      have h2 : |z.1| ≤ (m : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
      exact le_of_abs_le h2
    · have h1 : z.2.natAbs ≤ m := le_trans (le_max_right _ _) h.le
      have h2 : |z.2| ≤ (m : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
      exact neg_le_of_abs_le h2
    · have h1 : z.2.natAbs ≤ m := le_trans (le_max_right _ _) h.le
      have h2 : |z.2| ≤ (m : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
      exact le_of_abs_le h2

private lemma sqFinset_one :
    sqFinset 1 = {(1, 0), (-1, 0), (0, 1), (0, -1)} := by
  ext ⟨a, b⟩
  simp only [sqFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Nat.cast_one]
  constructor
  · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hsq⟩
    rcases (show a = -1 ∨ a = 0 ∨ a = 1 by omega) with rfl | rfl | rfl <;>
    rcases (show b = -1 ∨ b = 0 ∨ b = 1 by omega) with rfl | rfl | rfl <;>
    simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

private lemma shellFinset_one :
    shellFinset 1 = {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)} := by
  ext ⟨a, b⟩
  simp only [shellFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Nat.cast_one]
  constructor
  · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hmax⟩
    rcases (show a = -1 ∨ a = 0 ∨ a = 1 by omega) with rfl | rfl | rfl <;>
    rcases (show b = -1 ∨ b = 0 ∨ b = 1 by omega) with rfl | rfl | rfl <;>
    simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

lemma shellFinset_card_le (m : ℕ) (hm : 1 ≤ m) :
    (shellFinset m).card ≤ 8 * m := by
  let I := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let J := Finset.Icc (-(m - 1 : ℤ)) ((m - 1 : ℤ))
  let E1 : Finset (ℤ × ℤ) := I.image (fun b => ((m : ℤ), b))
  let E2 : Finset (ℤ × ℤ) := I.image (fun b => (-(m : ℤ), b))
  let E3 : Finset (ℤ × ℤ) := J.image (fun a => (a, (m : ℤ)))
  let E4 : Finset (ℤ × ℤ) := J.image (fun a => (a, -(m : ℤ)))
  have hsub : shellFinset m ⊆ ((E1 ∪ E2) ∪ (E3 ∪ E4)) := by
    intro z hz
    have hm_eq : max z.1.natAbs z.2.natAbs = m := (mem_shellFinset_iff m z).mp hz
    have ha_le : z.1.natAbs ≤ m := le_trans (le_max_left _ _) hm_eq.le
    have hb_le : z.2.natAbs ≤ m := le_trans (le_max_right _ _) hm_eq.le
    have haI : z.1 ∈ I := by
      simp only [I, Finset.mem_Icc]
      have h2 : |z.1| ≤ (m : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast ha_le
      exact ⟨neg_le_of_abs_le h2, le_of_abs_le h2⟩
    have hbI : z.2 ∈ I := by
      simp only [I, Finset.mem_Icc]
      have h2 : |z.2| ≤ (m : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hb_le
      exact ⟨neg_le_of_abs_le h2, le_of_abs_le h2⟩
    by_cases ha : z.1.natAbs = m
    · rcases Int.natAbs_eq z.1 with h1 | h1
      · rw [ha] at h1
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨z.2, hbI, by ext <;> simp [h1]⟩))
      · rw [ha] at h1
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨z.2, hbI, by ext <;> simp [h1]⟩))
    · have hb : z.2.natAbs = m := by omega
      have ha_lt : z.1.natAbs ≤ m - 1 := by omega
      have haJ : z.1 ∈ J := by
        simp only [J, Finset.mem_Icc]
        have h2 : |z.1| ≤ ((m - 1 : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast ha_lt
        have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
        rw [hcast] at h2
        exact ⟨neg_le_of_abs_le h2, le_of_abs_le h2⟩
      rcases Int.natAbs_eq z.2 with h2 | h2
      · rw [hb] at h2
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨z.1, haJ, by ext <;> simp [h2]⟩))
      · rw [hb] at h2
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨z.1, haJ, by ext <;> simp [h2]⟩))
  have hI : I.card = 2 * m + 1 := by
    simp only [I, Int.card_Icc]
    omega
  have hJ : J.card = 2 * m - 1 := by
    simp only [J, Int.card_Icc]
    omega
  have h1 : E1.card ≤ 2 * m + 1 := (Finset.card_image_le).trans_eq hI
  have h2 : E2.card ≤ 2 * m + 1 := (Finset.card_image_le).trans_eq hI
  have h3 : E3.card ≤ 2 * m - 1 := (Finset.card_image_le).trans_eq hJ
  have h4 : E4.card ≤ 2 * m - 1 := (Finset.card_image_le).trans_eq hJ
  have hc : (shellFinset m).card ≤ (E1.card + E2.card) + (E3.card + E4.card) :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
  omega

private lemma sum_sqFinset_le_sum_shellFinset {f : ℤ × ℤ → ℝ} (hf : ∀ z, 0 ≤ f z)
    (F : Finset ℕ) (M : ℕ) (hM : ∀ n ∈ F, n ≤ M) :
    ∑ n ∈ F, ∑ z ∈ sqFinset n, f z ≤ ∑ m ∈ Finset.range (M + 1), ∑ z ∈ shellFinset m, f z := by
  have hdisj_sq : Set.PairwiseDisjoint (F : Set ℕ) sqFinset := by
    intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hzi hzj
    have hi : z.1 ^ 2 + z.2 ^ 2 = (i : ℤ) := (Finset.mem_filter.mp hzi).2
    have hj : z.1 ^ 2 + z.2 ^ 2 = (j : ℤ) := (Finset.mem_filter.mp hzj).2
    exact hij (by omega)
  have hdisj_sh : Set.PairwiseDisjoint ((Finset.range (M + 1) : Finset ℕ) : Set ℕ) shellFinset := by
    intro i _ j _ hij
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hzi hzj
    have hi := (mem_shellFinset_iff i z).mp hzi
    have hj := (mem_shellFinset_iff j z).mp hzj
    exact hij (hi.symm.trans hj)
  rw [← Finset.sum_biUnion hdisj_sq, ← Finset.sum_biUnion hdisj_sh]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => hf z)
  intro z hz
  rcases Finset.mem_biUnion.mp hz with ⟨n, hnF, hzn⟩
  have hbounds := Finset.mem_product.mp (Finset.mem_filter.mp hzn).1
  have ha : z.1.natAbs ≤ n := by
    have h1 := Finset.mem_Icc.mp hbounds.1
    omega
  have hb : z.2.natAbs ≤ n := by
    have h2 := Finset.mem_Icc.mp hbounds.2
    omega
  have hm_le : max z.1.natAbs z.2.natAbs ≤ M := (max_le ha hb).trans (hM n hnF)
  exact Finset.mem_biUnion.mpr ⟨max z.1.natAbs z.2.natAbs,
    Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le), (mem_shellFinset_iff _ z).mpr rfl⟩

lemma gaussianCoeff_norm_le {n : ℕ} (hn : 1 ≤ n) :
    ‖gaussianCoeff n‖ ≤ ((sqFinset n).card : ℝ) / 4 := by
  unfold gaussianCoeff
  dsimp only
  rw [norm_div]
  have hden : ‖(4 : ℂ) * (n : ℂ) ^ 2‖ = 4 * (n : ℝ) ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    norm_num
  rw [hden]
  have hsum : ‖∑ z ∈ sqFinset n, ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ 4‖ ≤
      ((sqFinset n).card : ℝ) * (n : ℝ) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ z ∈ sqFinset n, ‖((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ 4‖ = (n : ℝ) ^ 2 := by
      intro z hz
      have hsq : z.1 ^ 2 + z.2 ^ 2 = (n : ℤ) := (Finset.mem_filter.mp hz).2
      have hsqR : (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 = (n : ℝ) := by exact_mod_cast hsq
      rw [norm_pow]
      have h2 : ‖(z.1 : ℂ) + (z.2 : ℂ) * Complex.I‖ ^ 2 = (n : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
          Complex.mul_im, zero_add]
        linarith [show (z.1 : ℝ) * (z.1 : ℝ) + (z.2 : ℝ) * (z.2 : ℝ) = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 by ring]
      calc
        ‖(z.1 : ℂ) + (z.2 : ℂ) * Complex.I‖ ^ 4 = (‖(z.1 : ℂ) + (z.2 : ℂ) * Complex.I‖ ^ 2) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 := by rw [h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  calc
    ‖∑ z ∈ sqFinset n, ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I) ^ 4‖ / (4 * (n : ℝ) ^ 2)
      ≤ (((sqFinset n).card : ℝ) * (n : ℝ) ^ 2) / (4 * (n : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = ((sqFinset n).card : ℝ) / 4 := by
        field_simp [hn0.ne']

lemma summable_sqFinset_card_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun k : ℕ => ((sqFinset (k + 1)).card : ℝ) / ((k + 1 : ℕ) : ℝ) ^ σ) := by
  let f : ℤ × ℤ → ℝ := fun z =>
    if z = (0, 0) then (0 : ℝ) else ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ (-σ)
  have hf_nn : ∀ z : ℤ × ℤ, 0 ≤ f z := fun z => by
    dsimp [f]; split_ifs <;> positivity
  have hdom : Summable (fun m : ℕ => 8 * ((m : ℝ) ^ (2 * σ - 1))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left 8
  have hsh_le : ∀ m : ℕ, ∑ z ∈ shellFinset m, f z ≤ 8 * ((m : ℝ) ^ (2 * σ - 1))⁻¹ := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : ∑ z ∈ shellFinset 0, f z = 0 := by
        refine Finset.sum_eq_zero fun z hz => ?_
        have hm0 : max z.1.natAbs z.2.natAbs = 0 := (mem_shellFinset_iff 0 z).mp hz
        have h1 : z.1 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (le_trans (le_max_left _ _) hm0.le))
        have h2 : z.2 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (le_trans (le_max_right _ _) hm0.le))
        have hz0 : z = (0, 0) := Prod.ext h1 h2
        simp [f, hz0]
      rw [h0]; positivity
    · have hterm : ∀ z ∈ shellFinset m, f z ≤ ((m : ℝ) ^ 2) ^ (-σ) := by
        intro z hz
        dsimp [f]
        split_ifs with hz0
        · positivity
        · have hge : (m : ℝ) ^ 2 ≤ (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
            have hmax : max z.1.natAbs z.2.natAbs = m := (mem_shellFinset_iff m z).mp hz
            have h1 : (z.1 : ℝ) ^ 2 = (z.1.natAbs : ℝ) ^ 2 := by
              rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            have h2 : (z.2 : ℝ) ^ 2 = (z.2.natAbs : ℝ) ^ 2 := by
              rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rw [h1, h2]
            rcases max_choice z.1.natAbs z.2.natAbs with hL | hR
            · have : z.1.natAbs = m := hL.symm.trans hmax
              rw [this]; linarith [sq_nonneg (z.2.natAbs : ℝ)]
            · have : z.2.natAbs = m := hR.symm.trans hmax
              rw [this]; linarith [sq_nonneg (z.1.natAbs : ℝ)]
          have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
          exact Real.rpow_le_rpow_of_nonpos hm2 hge (by linarith)
      have hcard : ((shellFinset m).card : ℝ) ≤ 8 * (m : ℝ) := by
        exact_mod_cast shellFinset_card_le m hm
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      calc
        ∑ z ∈ shellFinset m, f z ≤ ∑ _z ∈ shellFinset m, ((m : ℝ) ^ 2) ^ (-σ) :=
          Finset.sum_le_sum hterm
        _ = ((shellFinset m).card : ℝ) * ((m : ℝ) ^ 2) ^ (-σ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (8 * (m : ℝ)) * ((m : ℝ) ^ 2) ^ (-σ) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 8 * ((m : ℝ) ^ (2 * σ - 1))⁻¹ := by
          rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hmpos.le,
            ← Real.rpow_neg hmpos.le, mul_assoc]
          congr 1
          conv_lhs => arg 1; rw [← Real.rpow_one (m : ℝ)]
          rw [← Real.rpow_add hmpos]
          congr 1
          ring
  refine summable_of_sum_range_le (c := ∑' m : ℕ, 8 * ((m : ℝ) ^ (2 * σ - 1))⁻¹)
    (fun _ => by positivity) fun N => ?_
  have hterm_sq : ∀ k : ℕ,
      ((sqFinset (k + 1)).card : ℝ) / ((k + 1 : ℕ) : ℝ) ^ σ = ∑ z ∈ sqFinset (k + 1), f z := by
    intro k
    have hpt : ∀ z ∈ sqFinset (k + 1), f z = (((k + 1 : ℕ) : ℝ) ^ σ)⁻¹ := by
      intro z hz
      have hsq : z.1 ^ 2 + z.2 ^ 2 = ((k + 1 : ℕ) : ℤ) := (Finset.mem_filter.mp hz).2
      have hne : z ≠ (0, 0) := by
        intro h0; rw [h0] at hsq; norm_num at hsq; omega
      have hsqR : (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hsq
      simp only [f, hne, ↓reduceIte, hsqR, Real.rpow_neg (Nat.cast_nonneg (k + 1))]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  simp_rw [hterm_sq]
  have himg : ∑ k ∈ Finset.range N, ∑ z ∈ sqFinset (k + 1), f z =
      ∑ n ∈ (Finset.range N).image Nat.succ, ∑ z ∈ sqFinset n, f z := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.succ.inj h)]
  rw [himg]
  have hM : ∀ n ∈ (Finset.range N).image Nat.succ, n ≤ N := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
    exact Finset.mem_range.mp hk
  calc
    ∑ n ∈ (Finset.range N).image Nat.succ, ∑ z ∈ sqFinset n, f z
      ≤ ∑ m ∈ Finset.range (N + 1), ∑ z ∈ shellFinset m, f z :=
        sum_sqFinset_le_sum_shellFinset hf_nn _ N hM
    _ ≤ ∑ m ∈ Finset.range (N + 1), 8 * ((m : ℝ) ^ (2 * σ - 1))⁻¹ :=
        Finset.sum_le_sum fun m _ => hsh_le m
    _ ≤ ∑' m : ℕ, 8 * ((m : ℝ) ^ (2 * σ - 1))⁻¹ :=
        hdom.sum_le_tsum (Finset.range (N + 1)) (fun _ _ => by positivity)

lemma summable_norm_gaussianCoeff_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun k : ℕ => ‖gaussianCoeff (k + 1)‖ / ((k + 1 : ℕ) : ℝ) ^ σ) := by
  have hdom := (summable_sqFinset_card_div_rpow hσ).mul_right (1 / 4 : ℝ)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hdom
  have hc := gaussianCoeff_norm_le (Nat.succ_pos k)
  have hpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ σ := by positivity
  calc
    ‖gaussianCoeff (k + 1)‖ / ((k + 1 : ℕ) : ℝ) ^ σ
      ≤ (((sqFinset (k + 1)).card : ℝ) / 4) / ((k + 1 : ℕ) : ℝ) ^ σ :=
        div_le_div_of_nonneg_right hc hpos
    _ = ((sqFinset (k + 1)).card : ℝ) / ((k + 1 : ℕ) : ℝ) ^ σ * (1 / 4) := by ring

lemma norm_nat_add_one_cpow (k : ℕ) (s : ℂ) :
    ‖((k + 1 : ℕ) : ℂ) ^ s‖ = ((k + 1 : ℕ) : ℝ) ^ s.re := by
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  simpa [Complex.ofReal_natCast] using Complex.norm_cpow_eq_rpow_re_of_pos hpos s

lemma summable_norm_heckeSeries {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k : ℕ => ‖gaussianCoeff (k + 1) / ((k + 1 : ℕ) : ℂ) ^ s‖) := by
  refine (summable_norm_gaussianCoeff_div_rpow hs).congr fun k => ?_
  rw [norm_div, norm_nat_add_one_cpow]

lemma summable_norm_zeta_terms {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k : ℕ => ‖(1 : ℂ) / ((k + 1 : ℕ) : ℂ) ^ s‖) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ s.re)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hs
  refine (h1.comp_injective Nat.succ_injective).congr fun k => ?_
  change (((k + 1 : ℕ) : ℝ) ^ s.re)⁻¹ = ‖(1 : ℂ) / ((k + 1 : ℕ) : ℂ) ^ s‖
  rw [norm_div, norm_one, norm_nat_add_one_cpow, one_div]

private lemma sum_range_divisors_eq_sum_hyperbola {α : Type*} [AddCommMonoid α]
    (N : ℕ) (F : ℕ × ℕ → α) :
    ∑ n ∈ Finset.range N, ∑ d ∈ (n + 1).divisors, F ((n + 1) / d - 1, d - 1) =
      ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 + 1) * (p.2 + 1) ≤ N), F p := by
  let fiber : ℕ → Finset (ℕ × ℕ) := fun n =>
    (n + 1).divisors.image (fun d => ((n + 1) / d - 1, d - 1))
  have hfib_sum : ∀ n : ℕ,
      ∑ d ∈ (n + 1).divisors, F ((n + 1) / d - 1, d - 1) = ∑ p ∈ fiber n, F p := by
    intro n
    symm
    refine Finset.sum_image fun d₁ hd₁ d₂ hd₂ h => ?_
    have h1 : 0 < d₁ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd₁).1 (Nat.succ_pos n)
    have h2 : 0 < d₂ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd₂).1 (Nat.succ_pos n)
    have hsnd : d₁ - 1 = d₂ - 1 := congrArg Prod.snd h
    omega
  have hdisj : Set.PairwiseDisjoint ((Finset.range N : Finset ℕ) : Set ℕ) fiber := by
    intro n₁ _ n₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨d₁, hd₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨d₂, hd₂, heq⟩
    have hd1_dvd : d₁ ∣ n₁ + 1 := (Nat.mem_divisors.mp hd₁).1
    have hd2_dvd : d₂ ∣ n₂ + 1 := (Nat.mem_divisors.mp hd₂).1
    have h1pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd1_dvd (Nat.succ_pos n₁)
    have h2pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd2_dvd (Nat.succ_pos n₂)
    have hq1 : 0 < (n₁ + 1) / d₁ := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n₁) hd1_dvd) h1pos
    have hq2 : 0 < (n₂ + 1) / d₂ := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n₂) hd2_dvd) h2pos
    have hf : (n₂ + 1) / d₂ - 1 = (n₁ + 1) / d₁ - 1 := congrArg Prod.fst heq
    have hs : d₂ - 1 = d₁ - 1 := congrArg Prod.snd heq
    have hm1 : ((n₁ + 1) / d₁) * d₁ = n₁ + 1 := Nat.div_mul_cancel hd1_dvd
    have hm2 : ((n₂ + 1) / d₂) * d₂ = n₂ + 1 := Nat.div_mul_cancel hd2_dvd
    have hd_eq : d₂ = d₁ := by omega
    have hq_eq : (n₂ + 1) / d₂ = (n₁ + 1) / d₁ := by omega
    rw [hq_eq, hd_eq] at hm2
    exact hne (by omega)
  have hbi : (Finset.range N).biUnion fiber =
      (Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 + 1) * (p.2 + 1) ≤ N) := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_product,
      fiber, Finset.mem_image]
    constructor
    · rintro ⟨n, hn, d, hd, rfl⟩
      have hd_dvd : d ∣ n + 1 := (Nat.mem_divisors.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.succ_pos n)
      have hq_pos : 0 < (n + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hd_dvd) hd_pos
      have hm : ((n + 1) / d) * d = n + 1 := Nat.div_mul_cancel hd_dvd
      have hprod : ((n + 1) / d - 1 + 1) * (d - 1 + 1) = n + 1 := by
        rw [Nat.sub_add_cancel hq_pos, Nat.sub_add_cancel hd_pos, hm]
      have hq_le : (n + 1) / d ≤ n + 1 := Nat.div_le_self (n + 1) d
      have hd_le : d ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hd_dvd
      refine ⟨⟨by omega, by omega⟩, by dsimp only; omega⟩
    · rintro ⟨⟨_, _⟩, hle⟩
      have hpos : 0 < (p.1 + 1) * (p.2 + 1) := by positivity
      refine ⟨(p.1 + 1) * (p.2 + 1) - 1, by omega, p.2 + 1, ?_, ?_⟩
      · refine Nat.mem_divisors.mpr ⟨⟨p.1 + 1, ?_⟩, by omega⟩
        rw [Nat.sub_add_cancel hpos, mul_comm]
      · rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel _ (Nat.succ_pos p.2)]
        ext <;> simp
  simp_rw [hfib_sum]
  rw [← Finset.sum_biUnion hdisj, hbi]

lemma summable_norm_productTerm {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖productTerm s n‖) := by
  let a : ℕ → ℝ := fun k => ‖(1 : ℂ) / ((k + 1 : ℕ) : ℂ) ^ s‖
  let b : ℕ → ℝ := fun k => ‖gaussianCoeff (k + 1) / ((k + 1 : ℕ) : ℂ) ^ s‖
  have ha : Summable a := summable_norm_zeta_terms hs
  have hb : Summable b := summable_norm_heckeSeries hs
  have hterm : ∀ n : ℕ, ‖productTerm s n‖ ≤
      ∑ d ∈ (n + 1).divisors, a ((n + 1) / d - 1) * b (d - 1) := by
    intro n
    unfold productTerm
    rw [norm_div, norm_nat_add_one_cpow]
    refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_dvd : d ∣ n + 1 := (Nat.mem_divisors.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.succ_pos n)
    have hq_pos : 0 < (n + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hd_dvd) hd_pos
    have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
    have hmul : ((n + 1) / d - 1 + 1) * d = n + 1 := by
      rw [Nat.sub_add_cancel hq_pos, Nat.div_mul_cancel hd_dvd]
    dsimp only [a, b]
    rw [norm_div, norm_div, norm_one, norm_nat_add_one_cpow, norm_nat_add_one_cpow, hd_eq,
      div_mul_div_comm, one_mul]
    have hrpow : (((n + 1) / d - 1 + 1 : ℕ) : ℝ) ^ s.re * (d : ℝ) ^ s.re =
        ((n + 1 : ℕ) : ℝ) ^ s.re := by
      rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, hmul]
    rw [hrpow]
  refine summable_of_sum_range_le (c := (∑' j, a j) * (∑' k, b k))
    (fun _ => norm_nonneg _) fun N => ?_
  calc
    ∑ n ∈ Finset.range N, ‖productTerm s n‖
      ≤ ∑ n ∈ Finset.range N, ∑ d ∈ (n + 1).divisors, a ((n + 1) / d - 1) * b (d - 1) :=
        Finset.sum_le_sum fun n _ => hterm n
    _ = ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 + 1) * (p.2 + 1) ≤ N),
          a p.1 * b p.2 := sum_range_divisors_eq_sum_hyperbola N (fun p => a p.1 * b p.2)
    _ ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N, a p.1 * b p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (∑ j ∈ Finset.range N, a j) * (∑ k ∈ Finset.range N, b k) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ (∑' j, a j) * (∑' k, b k) :=
        mul_le_mul
          (ha.sum_le_tsum (Finset.range N) (fun _ _ => norm_nonneg _))
          (hb.sum_le_tsum (Finset.range N) (fun _ _ => norm_nonneg _))
          (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (tsum_nonneg fun _ => norm_nonneg _)

lemma riemannZeta_mul_heckeSeries {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * heckeSeries s = ∑' n : ℕ, productTerm s n := by
  let u : ℕ → ℂ := fun k => (1 : ℂ) / ((k + 1 : ℕ) : ℂ) ^ s
  let v : ℕ → ℂ := fun k => gaussianCoeff (k + 1) / ((k + 1 : ℕ) : ℂ) ^ s
  have hu_norm : Summable (fun k => ‖u k‖) := summable_norm_zeta_terms hs
  have hv_norm : Summable (fun k => ‖v k‖) := summable_norm_heckeSeries hs
  have hp_norm : Summable (fun n => ‖productTerm s n‖) := summable_norm_productTerm hs
  have hzeta : riemannZeta s = ∑' k : ℕ, u k := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    congr 1; ext k; simp [u]
  rw [hzeta, show heckeSeries s = ∑' k : ℕ, v k from rfl]
  have hA : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, u j) atTop (𝓝 (∑' j, u j)) :=
    hu_norm.of_norm.hasSum.tendsto_sum_nat
  have hB : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, v k) atTop (𝓝 (∑' k, v k)) :=
    hv_norm.of_norm.hasSum.tendsto_sum_nat
  have hC : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, productTerm s n) atTop
      (𝓝 (∑' n, productTerm s n)) :=
    hp_norm.of_norm.hasSum.tendsto_sum_nat
  have hdiff_lim : Tendsto
      (fun N : ℕ => (∑ j ∈ Finset.range N, u j) * (∑ k ∈ Finset.range N, v k) -
        ∑ n ∈ Finset.range N, productTerm s n)
      atTop (𝓝 ((∑' j, u j) * (∑' k, v k) - ∑' n, productTerm s n)) :=
    (hA.mul hB).sub hC
  have hterm_eq : ∀ n : ℕ, productTerm s n =
      ∑ d ∈ (n + 1).divisors, u ((n + 1) / d - 1) * v (d - 1) := by
    intro n
    unfold productTerm
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ n + 1 := (Nat.mem_divisors.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.succ_pos n)
    have hq_pos : 0 < (n + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hd_dvd) hd_pos
    have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel hd_pos
    have hmul : ((n + 1) / d - 1 + 1) * d = n + 1 := by
      rw [Nat.sub_add_cancel hq_pos, Nat.div_mul_cancel hd_dvd]
    dsimp only [u, v]
    rw [hd_eq, div_mul_div_comm, one_mul]
    congr 1
    have h1 : (((n + 1) / d - 1 + 1 : ℕ) : ℂ) = ((((n + 1) / d - 1 + 1 : ℕ) : ℝ) : ℂ) := by norm_cast
    have h2 : (d : ℂ) = ((d : ℝ) : ℂ) := by norm_cast
    have h3 : ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) := by norm_cast
    rw [h1, h2, ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      ← Complex.ofReal_mul, ← Nat.cast_mul, hmul, ← h3]
  have hdiff_bound : ∀ N : ℕ,
      ‖(∑ j ∈ Finset.range N, u j) * (∑ k ∈ Finset.range N, v k) -
        ∑ n ∈ Finset.range N, productTerm s n‖ ≤
      ((∑ j ∈ Finset.range N, ‖u j‖) - (∑ j ∈ Finset.range (Nat.sqrt N), ‖u j‖)) * (∑' k, ‖v k‖) +
      (∑' j, ‖u j‖) * ((∑ k ∈ Finset.range N, ‖v k‖) - (∑ k ∈ Finset.range (Nat.sqrt N), ‖v k‖)) := by
    intro N
    let Q := Finset.range N ×ˢ Finset.range N
    let S := Q.filter (fun p => (p.1 + 1) * (p.2 + 1) ≤ N)
    let m := Nat.sqrt N
    have hm_le : m ≤ N := Nat.sqrt_le_self N
    have hAB : (∑ j ∈ Finset.range N, u j) * (∑ k ∈ Finset.range N, v k) =
        ∑ p ∈ Q, u p.1 * v p.2 := by
      symm
      rw [Finset.sum_product, Finset.sum_mul_sum]
    have hCN : ∑ n ∈ Finset.range N, productTerm s n = ∑ p ∈ S, u p.1 * v p.2 := by
      simp_rw [hterm_eq]
      exact sum_range_divisors_eq_sum_hyperbola N (fun p => u p.1 * v p.2)
    have hsdiff : (∑ p ∈ Q, u p.1 * v p.2) - (∑ p ∈ S, u p.1 * v p.2) =
        ∑ p ∈ Q \ S, u p.1 * v p.2 := by
      rw [← Finset.sum_sdiff (Finset.filter_subset (fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1) ≤ N) Q)]
      ring
    have hsub : Q \ S ⊆ (Finset.Ico m N ×ˢ Finset.range N) ∪ (Finset.range N ×ˢ Finset.Ico m N) := by
      intro p hp
      have hpQ : p ∈ Q := (Finset.mem_sdiff.mp hp).1
      have hpS : p ∉ S := (Finset.mem_sdiff.mp hp).2
      have h1 : p.1 < N := Finset.mem_range.mp (Finset.mem_product.mp hpQ).1
      have h2 : p.2 < N := Finset.mem_range.mp (Finset.mem_product.mp hpQ).2
      have hgt : N < (p.1 + 1) * (p.2 + 1) := by
        by_contra hle
        exact hpS (Finset.mem_filter.mpr ⟨hpQ, Nat.le_of_not_lt hle⟩)
      by_cases hp1 : m ≤ p.1
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨Finset.mem_Ico.mpr ⟨hp1, h1⟩, Finset.mem_range.mpr h2⟩)
      · have hp2 : m ≤ p.2 := by
          by_contra hlt2
          have ha : p.1 + 1 ≤ m := by omega
          have hb : p.2 + 1 ≤ m := by omega
          have hm2 : m * m ≤ N := Nat.sqrt_le N
          have hprod_le : (p.1 + 1) * (p.2 + 1) ≤ m * m := Nat.mul_le_mul ha hb
          omega
        exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr h1, Finset.mem_Ico.mpr ⟨hp2, h2⟩⟩)
    rw [hAB, hCN, hsdiff]
    have hIco_u : ∑ j ∈ Finset.Ico m N, ‖u j‖ =
        (∑ j ∈ Finset.range N, ‖u j‖) - (∑ j ∈ Finset.range m, ‖u j‖) := by
      rw [Finset.sum_Ico_eq_sub _ hm_le]
    have hIco_v : ∑ k ∈ Finset.Ico m N, ‖v k‖ =
        (∑ k ∈ Finset.range N, ‖v k‖) - (∑ k ∈ Finset.range m, ‖v k‖) := by
      rw [Finset.sum_Ico_eq_sub _ hm_le]
    calc
      ‖∑ p ∈ Q \ S, u p.1 * v p.2‖
        ≤ ∑ p ∈ Q \ S, ‖u p.1 * v p.2‖ := norm_sum_le _ _
      _ = ∑ p ∈ Q \ S, ‖u p.1‖ * ‖v p.2‖ := by
          refine Finset.sum_congr rfl fun p _ => norm_mul _ _
      _ ≤ ∑ p ∈ (Finset.Ico m N ×ˢ Finset.range N) ∪ (Finset.range N ×ˢ Finset.Ico m N),
            ‖u p.1‖ * ‖v p.2‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (∑ p ∈ Finset.Ico m N ×ˢ Finset.range N, ‖u p.1‖ * ‖v p.2‖) +
          (∑ p ∈ Finset.range N ×ˢ Finset.Ico m N, ‖u p.1‖ * ‖v p.2‖) := by
          have hui := Finset.sum_union_inter
            (s₁ := Finset.Ico m N ×ˢ Finset.range N)
            (s₂ := Finset.range N ×ˢ Finset.Ico m N)
            (f := fun p : ℕ × ℕ => ‖u p.1‖ * ‖v p.2‖)
          have hinter : 0 ≤ ∑ p ∈ (Finset.Ico m N ×ˢ Finset.range N) ∩
              (Finset.range N ×ˢ Finset.Ico m N), ‖u p.1‖ * ‖v p.2‖ :=
            Finset.sum_nonneg fun _ _ => by positivity
          linarith
      _ = (∑ j ∈ Finset.Ico m N, ‖u j‖) * (∑ k ∈ Finset.range N, ‖v k‖) +
          (∑ j ∈ Finset.range N, ‖u j‖) * (∑ k ∈ Finset.Ico m N, ‖v k‖) := by
          rw [Finset.sum_product, Finset.sum_mul_sum, Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ (∑ j ∈ Finset.Ico m N, ‖u j‖) * (∑' k, ‖v k‖) +
          (∑' j, ‖u j‖) * (∑ k ∈ Finset.Ico m N, ‖v k‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (hv_norm.sum_le_tsum (Finset.range N) (fun _ _ => norm_nonneg _))
              (Finset.sum_nonneg fun _ _ => norm_nonneg _))
            (mul_le_mul_of_nonneg_right
              (hu_norm.sum_le_tsum (Finset.range N) (fun _ _ => norm_nonneg _))
              (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      _ = ((∑ j ∈ Finset.range N, ‖u j‖) - (∑ j ∈ Finset.range m, ‖u j‖)) * (∑' k, ‖v k‖) +
          (∑' j, ‖u j‖) * ((∑ k ∈ Finset.range N, ‖v k‖) - (∑ k ∈ Finset.range m, ‖v k‖)) := by
          rw [hIco_u, hIco_v]
  have hsqrt_top : Tendsto Nat.sqrt atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨K * K, fun N hN => Nat.le_sqrt.mpr hN⟩
  have hAn : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, ‖u j‖) atTop (𝓝 (∑' j, ‖u j‖)) :=
    hu_norm.hasSum.tendsto_sum_nat
  have hBn : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ‖v k‖) atTop (𝓝 (∑' k, ‖v k‖)) :=
    hv_norm.hasSum.tendsto_sum_nat
  have hbound_zero : Tendsto (fun N : ℕ =>
      ((∑ j ∈ Finset.range N, ‖u j‖) - (∑ j ∈ Finset.range (Nat.sqrt N), ‖u j‖)) * (∑' k, ‖v k‖) +
      (∑' j, ‖u j‖) * ((∑ k ∈ Finset.range N, ‖v k‖) - (∑ k ∈ Finset.range (Nat.sqrt N), ‖v k‖)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ =>
        (∑ j ∈ Finset.range N, ‖u j‖) - (∑ j ∈ Finset.range (Nat.sqrt N), ‖u j‖))
        atTop (𝓝 0) := by
      simpa using hAn.sub (hAn.comp hsqrt_top)
    have h2 : Tendsto (fun N : ℕ =>
        (∑ k ∈ Finset.range N, ‖v k‖) - (∑ k ∈ Finset.range (Nat.sqrt N), ‖v k‖))
        atTop (𝓝 0) := by
      simpa using hBn.sub (hBn.comp hsqrt_top)
    simpa using (h1.mul_const (∑' k, ‖v k‖)).add (tendsto_const_nhds.mul h2)
  have hnorm_zero : Tendsto (fun N : ℕ =>
      ‖(∑ j ∈ Finset.range N, u j) * (∑ k ∈ Finset.range N, v k) -
        ∑ n ∈ Finset.range N, productTerm s n‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) hdiff_bound hbound_zero
  have hdiff_zero : Tendsto (fun N : ℕ =>
      (∑ j ∈ Finset.range N, u j) * (∑ k ∈ Finset.range N, v k) -
        ∑ n ∈ Finset.range N, productTerm s n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hdiff_zero)

lemma gaussianCoeff_one : gaussianCoeff 1 = 1 := by
  have hfilt : (Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) ×ˢ Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ)).filter
      (fun z => z.1 ^ 2 + z.2 ^ 2 = ((1 : ℕ) : ℤ)) = sqFinset 1 := rfl
  unfold gaussianCoeff
  dsimp only
  rw [hfilt, sqFinset_one]
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hi2]; ring
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  push_cast
  calc
    (((1 : ℂ) + 0 * Complex.I) ^ 4 + (((-1 : ℂ) + 0 * Complex.I) ^ 4 +
        ((0 + 1 * Complex.I) ^ 4 + (0 + -1 * Complex.I) ^ 4))) / (4 * (1 : ℂ) ^ 2)
      = (1 + 1 + (Complex.I ^ 4 + Complex.I ^ 4)) / 4 := by ring
    _ = 1 := by rw [hi4]; norm_num

lemma heckeSeries_two_re_pos : 0 < (heckeSeries 2).re := by
  have hsum : Summable (fun k : ℕ => gaussianCoeff (k + 1) / ((k + 1 : ℕ) : ℂ) ^ (2 : ℂ)) :=
    (summable_norm_heckeSeries (by norm_num : (1 : ℝ) < (2 : ℂ).re)).of_norm
  have hsplit : heckeSeries 2 =
      1 + ∑' k : ℕ, gaussianCoeff (k + 2) / ((k + 2 : ℕ) : ℂ) ^ (2 : ℂ) := by
    unfold heckeSeries
    rw [hsum.tsum_eq_zero_add]
    have h0 : gaussianCoeff (0 + 1) / ((0 + 1 : ℕ) : ℂ) ^ (2 : ℂ) = 1 := by
      simp [gaussianCoeff_one]
    rw [h0]
  let f : ℤ × ℤ → ℝ := fun z =>
    if z.1 ^ 2 + z.2 ^ 2 ≤ 1 then (0 : ℝ) else ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ (-(2 : ℝ))
  have hf_nn : ∀ z : ℤ × ℤ, 0 ≤ f z := fun z => by
    dsimp [f]; split_ifs <;> positivity
  have hsh0 : ∑ z ∈ shellFinset 0, f z = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    have hm0 : max z.1.natAbs z.2.natAbs = 0 := (mem_shellFinset_iff 0 z).mp hz
    have h1 : z.1 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (le_trans (le_max_left _ _) hm0.le))
    have h2 : z.2 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (le_trans (le_max_right _ _) hm0.le))
    simp [f, h1, h2]
  have hsh1 : ∑ z ∈ shellFinset 1, f z ≤ 1 := by
    rw [shellFinset_one]
    simp [f]
    norm_num
  have hsh2 : ∑ z ∈ shellFinset 2, f z ≤ 1 := by
    have hcard : ((shellFinset 2).card : ℝ) ≤ 16 := by
      exact_mod_cast (shellFinset_card_le 2 (by omega))
    have hterm : ∀ z ∈ shellFinset 2, f z ≤ (1 / 16 : ℝ) := by
      intro z hz
      dsimp [f]
      split_ifs with h1
      · norm_num
      · have hmax : max z.1.natAbs z.2.natAbs = 2 := (mem_shellFinset_iff 2 z).mp hz
        have hge : (4 : ℝ) ≤ (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
          have h1' : (z.1 : ℝ) ^ 2 = (z.1.natAbs : ℝ) ^ 2 := by
            rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have h2' : (z.2 : ℝ) ^ 2 = (z.2.natAbs : ℝ) ^ 2 := by
            rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [h1', h2']
          rcases max_choice z.1.natAbs z.2.natAbs with hL | hR
          · have : z.1.natAbs = 2 := hL.symm.trans hmax
            rw [this]; norm_num; positivity
          · have : z.2.natAbs = 2 := hR.symm.trans hmax
            rw [this]; norm_num; positivity
        calc
          ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ (-(2 : ℝ)) ≤ (4 : ℝ) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hge (by norm_num)
          _ = 1 / 16 := by norm_num
    calc
      ∑ z ∈ shellFinset 2, f z ≤ ∑ _z ∈ shellFinset 2, (1 / 16 : ℝ) := Finset.sum_le_sum hterm
      _ = ((shellFinset 2).card : ℝ) * (1 / 16 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 16 * (1 / 16 : ℝ) := by linarith
      _ = 1 := by norm_num
  have hsh_ge3 : ∀ j : ℕ,
      ∑ z ∈ shellFinset (j + 3), f z ≤
        4 * (1 / ((j + 2 : ℕ) : ℝ) ^ 2 - 1 / ((j + 3 : ℕ) : ℝ) ^ 2) := by
    intro j
    let m := j + 3
    have hm1 : 1 ≤ m := by omega
    have hcard : ((shellFinset m).card : ℝ) ≤ 8 * (m : ℝ) := by
      exact_mod_cast shellFinset_card_le m hm1
    have hterm : ∀ z ∈ shellFinset m, f z ≤ (1 : ℝ) / (m : ℝ) ^ 4 := by
      intro z hz
      dsimp [f]
      split_ifs with h1
      · positivity
      · have hmax : max z.1.natAbs z.2.natAbs = m := (mem_shellFinset_iff m z).mp hz
        have hge : (m : ℝ) ^ 2 ≤ (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
          have h1' : (z.1 : ℝ) ^ 2 = (z.1.natAbs : ℝ) ^ 2 := by
            rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have h2' : (z.2 : ℝ) ^ 2 = (z.2.natAbs : ℝ) ^ 2 := by
            rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [h1', h2']
          rcases max_choice z.1.natAbs z.2.natAbs with hL | hR
          · have : z.1.natAbs = m := hL.symm.trans hmax
            rw [this]; linarith [sq_nonneg (z.2.natAbs : ℝ)]
          · have : z.2.natAbs = m := hR.symm.trans hmax
            rw [this]; linarith [sq_nonneg (z.1.natAbs : ℝ)]
        have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
        calc
          ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ (-(2 : ℝ)) ≤ ((m : ℝ) ^ 2) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hm2 hge (by norm_num)
          _ = 1 / (m : ℝ) ^ 4 := by
            rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hm2.le,
              Real.rpow_natCast, one_div]
            ring
    have hstep1 : ∑ z ∈ shellFinset m, f z ≤ 8 / (m : ℝ) ^ 3 := by
      calc
        ∑ z ∈ shellFinset m, f z ≤ ∑ _z ∈ shellFinset m, ((1 : ℝ) / (m : ℝ) ^ 4) :=
          Finset.sum_le_sum hterm
        _ = ((shellFinset m).card : ℝ) * (1 / (m : ℝ) ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (8 * (m : ℝ)) * (1 / (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 8 / (m : ℝ) ^ 3 := by
          have hm0 : (m : ℝ) ≠ 0 := by positivity
          field_simp [hm0]
    refine hstep1.trans ?_
    have hm_eq : (m : ℝ) = ((j + 2 : ℕ) : ℝ) + 1 := by dsimp [m]; push_cast; ring
    have ha : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 3)]
    have hdiff : 4 * (1 / ((j + 2 : ℕ) : ℝ) ^ 2 - 1 / (m : ℝ) ^ 2) * (m : ℝ) ^ 3 - 8 =
        (4 * (3 * ((j + 2 : ℕ) : ℝ) + 1)) / ((j + 2 : ℕ) : ℝ) ^ 2 := by
      rw [hm_eq]
      field_simp [ha.ne']
      ring
    have hpos_diff : 0 ≤ (4 * (3 * ((j + 2 : ℕ) : ℝ) + 1)) / ((j + 2 : ℕ) : ℝ) ^ 2 := by
      positivity
    linarith
  have htel_eq : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, 4 * (1 / ((j + 2 : ℕ) : ℝ) ^ 2 - 1 / ((j + 3 : ℕ) : ℝ) ^ 2)) =
        1 - 4 / ((N + 2 : ℕ) : ℝ) ^ 2 := by
    intro N
    induction N with
    | zero => simp; norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have htail_sq_sum :
      Summable (fun k : ℕ => ((sqFinset (k + 2)).card : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) := by
    have h1 := (summable_sqFinset_card_div_rpow (by norm_num : (1 : ℝ) < 2)).comp_injective
      Nat.succ_injective
    refine h1.congr fun k => ?_
    change ((sqFinset (k + 2)).card : ℝ) / ((k + 2 : ℕ) : ℝ) ^ (2 : ℝ) = _
    rw [Real.rpow_two]
  have htail_sq_partial : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, ((sqFinset (k + 2)).card : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 3 := by
    intro N
    have hterm_sq : ∀ k : ℕ,
        ((sqFinset (k + 2)).card : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 = ∑ z ∈ sqFinset (k + 2), f z := by
      intro k
      have hpt : ∀ z ∈ sqFinset (k + 2), f z = (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 := by
        intro z hz
        have hsq : z.1 ^ 2 + z.2 ^ 2 = ((k + 2 : ℕ) : ℤ) := (Finset.mem_filter.mp hz).2
        have hgt : ¬ z.1 ^ 2 + z.2 ^ 2 ≤ 1 := by omega
        have hsqR : (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 = ((k + 2 : ℕ) : ℝ) := by exact_mod_cast hsq
        simp only [f, hgt, ↓reduceIte, hsqR]
        rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, one_div]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    simp_rw [hterm_sq]
    have himg : ∑ k ∈ Finset.range N, ∑ z ∈ sqFinset (k + 2), f z =
        ∑ n ∈ (Finset.range N).image (fun k => k + 2), ∑ z ∈ sqFinset n, f z := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
    rw [himg]
    have hM : ∀ n ∈ (Finset.range N).image (fun k => k + 2), n ≤ N + 2 := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
      have := Finset.mem_range.mp hk
      omega
    have hsplit_sh : ∑ m ∈ Finset.range (N + 3), ∑ z ∈ shellFinset m, f z =
        (∑ z ∈ shellFinset 0, f z) + (∑ z ∈ shellFinset 1, f z) + (∑ z ∈ shellFinset 2, f z) +
          ∑ j ∈ Finset.range N, ∑ z ∈ shellFinset (j + 3), f z := by
      rw [show N + 3 = (N + 2) + 1 from rfl, Finset.sum_range_succ',
        show N + 2 = (N + 1) + 1 from rfl, Finset.sum_range_succ',
        Finset.sum_range_succ']
      ring
    have htel_le : ∑ j ∈ Finset.range N, ∑ z ∈ shellFinset (j + 3), f z ≤ 1 := by
      calc
        ∑ j ∈ Finset.range N, ∑ z ∈ shellFinset (j + 3), f z
          ≤ ∑ j ∈ Finset.range N, 4 * (1 / ((j + 2 : ℕ) : ℝ) ^ 2 - 1 / ((j + 3 : ℕ) : ℝ) ^ 2) :=
            Finset.sum_le_sum fun j _ => hsh_ge3 j
        _ = 1 - 4 / ((N + 2 : ℕ) : ℝ) ^ 2 := htel_eq N
        _ ≤ 1 := by linarith [show (0 : ℝ) ≤ 4 / ((N + 2 : ℕ) : ℝ) ^ 2 by positivity]
    calc
      ∑ n ∈ (Finset.range N).image (fun k => k + 2), ∑ z ∈ sqFinset n, f z
        ≤ ∑ m ∈ Finset.range (N + 3), ∑ z ∈ shellFinset m, f z :=
          sum_sqFinset_le_sum_shellFinset hf_nn _ (N + 2) hM
      _ = (∑ z ∈ shellFinset 0, f z) + (∑ z ∈ shellFinset 1, f z) + (∑ z ∈ shellFinset 2, f z) +
            ∑ j ∈ Finset.range N, ∑ z ∈ shellFinset (j + 3), f z := hsplit_sh
      _ ≤ 0 + 1 + 1 + 1 := by linarith
      _ = 3 := by norm_num
  have htail_sq_le3 :
      (∑' k : ℕ, ((sqFinset (k + 2)).card : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) ≤ 3 :=
    le_of_tendsto htail_sq_sum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall htail_sq_partial)
  have htail_norm_sum :
      Summable (fun k : ℕ => ‖gaussianCoeff (k + 2) / ((k + 2 : ℕ) : ℂ) ^ (2 : ℂ)‖) :=
    (summable_norm_heckeSeries (by norm_num : (1 : ℝ) < (2 : ℂ).re)).comp_injective Nat.succ_injective
  have htail_le :
      ‖∑' k : ℕ, gaussianCoeff (k + 2) / ((k + 2 : ℕ) : ℂ) ^ (2 : ℂ)‖ ≤ 3 / 4 := by
    calc
      ‖∑' k : ℕ, gaussianCoeff (k + 2) / ((k + 2 : ℕ) : ℂ) ^ (2 : ℂ)‖
        ≤ ∑' k : ℕ, ‖gaussianCoeff (k + 2) / ((k + 2 : ℕ) : ℂ) ^ (2 : ℂ)‖ :=
          norm_tsum_le_tsum_norm htail_norm_sum
      _ ≤ ∑' k : ℕ, (1 / 4 : ℝ) * (((sqFinset (k + 2)).card : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) := by
          refine Summable.tsum_le_tsum (fun k => ?_) htail_norm_sum (htail_sq_sum.mul_left _)
          rw [norm_div, norm_nat_add_one_cpow]
          simp only [Complex.re_ofNat, Real.rpow_ofNat]
          have hc := gaussianCoeff_norm_le (by omega : 1 ≤ k + 2)
          have hpos : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by positivity
          calc
            ‖gaussianCoeff (k + 2)‖ / ((k + 2 : ℕ) : ℝ) ^ 2
              ≤ (((sqFinset (k + 2)).card : ℝ) / 4) / ((k + 2 : ℕ) : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right hc hpos
            _ = (1 / 4 : ℝ) * (((sqFinset (k + 2)).card : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) := by ring
      _ = (1 / 4 : ℝ) * ∑' k : ℕ, ((sqFinset (k + 2)).card : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 :=
          tsum_mul_left
      _ ≤ (1 / 4 : ℝ) * 3 := by linarith
      _ = 3 / 4 := by norm_num
  rw [hsplit, Complex.add_re, Complex.one_re]
  have hre : -(∑' k : ℕ, gaussianCoeff (k + 2) / ((k + 2 : ℕ) : ℂ) ^ (2 : ℂ)).re ≤
      ‖∑' k : ℕ, gaussianCoeff (k + 2) / ((k + 2 : ℕ) : ℂ) ^ (2 : ℂ)‖ := by
    calc
      -(∑' k : ℕ, gaussianCoeff (k + 2) / ((k + 2 : ℕ) : ℂ) ^ (2 : ℂ)).re
        ≤ |(∑' k : ℕ, gaussianCoeff (k + 2) / ((k + 2 : ℕ) : ℂ) ^ (2 : ℂ)).re| := neg_le_abs _
      _ ≤ ‖∑' k : ℕ, gaussianCoeff (k + 2) / ((k + 2 : ℕ) : ℂ) ^ (2 : ℂ)‖ := Complex.abs_re_le_norm _
  linarith

noncomputable def heckeM (s : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), ((t : ℂ) ^ (s + 1) + (t : ℂ) ^ (2 - s)) * (theta4 t : ℂ)

lemma heckeM_one_sub (s : ℂ) : heckeM (1 - s) = heckeM s := by
  unfold heckeM
  congr 1
  ext t
  have h1 : (1 - s) + 1 = 2 - s := by ring
  have h2 : 2 - (1 - s) = s + 1 := by ring
  rw [h1, h2, add_comm]

lemma cpow_ofReal_conj {t : ℝ} (ht : 0 < t) (w : ℂ) :
    star ((t : ℂ) ^ w) = (t : ℂ) ^ (star w) := by
  have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne]
  change (starRingEnd ℂ) (Complex.exp (Complex.log (t : ℂ) * w)) = _
  rw [← Complex.exp_conj, map_mul, ← Complex.ofReal_log ht.le, Complex.conj_ofReal]
  rfl

lemma heckeM_conj (s : ℂ) : star (heckeM (star s)) = heckeM s := by
  unfold heckeM
  change (starRingEnd ℂ) (∫ t in Ioi (1 : ℝ),
    ((t : ℂ) ^ (star s + 1) + (t : ℂ) ^ (2 - star s)) * (theta4 t : ℂ)) = _
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := by linarith [show (1 : ℝ) < t from ht]
  have h1 : (starRingEnd ℂ) ((t : ℂ) ^ (star s + 1)) = (t : ℂ) ^ (s + 1) := by
    have := cpow_ofReal_conj ht0 (star s + 1)
    simpa using this
  have h2 : (starRingEnd ℂ) ((t : ℂ) ^ (2 - star s)) = (t : ℂ) ^ (2 - s) := by
    have := cpow_ofReal_conj ht0 (2 - star s)
    simpa using this
  simp only [map_mul, map_add, h1, h2, Complex.conj_ofReal]

lemma integrableOn_pow_mul_exp_Ioi (k : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-c * t)) (Ioi (1 : ℝ)) := by
  have hc2 : 0 < c / 2 := by linarith
  have hexp : IntegrableOn (fun t : ℝ => Real.exp (-(c / 2) * t)) (Ioi (1 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(c / 2) < 0) 1)
  let C : ℝ := (k.factorial : ℝ) / (c / 2) ^ k
  have hdom : IntegrableOn (fun t : ℝ => C * Real.exp (-(c / 2) * t)) (Ioi (1 : ℝ)) :=
    hexp.const_mul C
  refine hdom.mono' ?_ ?_
  · exact ((continuous_pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := by linarith [show (1 : ℝ) < t from ht]
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow := Real.pow_div_factorial_le_exp ((c / 2) * t) (by positivity) k
    have hfact : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have h1 := (div_le_iff₀ hfact).mp hpow
    rw [mul_pow] at h1
    have hck : (0 : ℝ) < (c / 2) ^ k := by positivity
    have htk : t ^ k ≤ C * Real.exp ((c / 2) * t) := by
      dsimp [C]
      rw [div_mul_eq_mul_div, le_div_iff₀ hck]
      linarith
    calc
      t ^ k * Real.exp (-c * t)
        ≤ C * Real.exp ((c / 2) * t) * Real.exp (-c * t) :=
          mul_le_mul_of_nonneg_right htk (Real.exp_pos _).le
      _ = C * Real.exp (-(c / 2) * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma integrableOn_cpow_mul_theta4_Ioi (w : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ w * (theta4 t : ℂ)) (Ioi (1 : ℝ)) := by
  obtain ⟨C, hCpos, hdecay⟩ := theta4_decay
  let k : ℕ := Nat.ceil (max w.re 0)
  have hdom : IntegrableOn (fun t : ℝ => C * (t ^ k * Real.exp (-Real.pi * t))) (Ioi (1 : ℝ)) :=
    (integrableOn_pow_mul_exp_Ioi k Real.pi_pos).const_mul C
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ w * (theta4 t : ℂ)) (Ioi (1 : ℝ)) := by
    refine ContinuousOn.mul ?_ (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_theta4.mono fun t ht => Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp ht])))
    intro t ht
    have ht0 : 0 < t := by linarith [show (1 : ℝ) < t from ht]
    exact ((Complex.continuousAt_ofReal_cpow_const t w (Or.inr (by linarith))).continuousWithinAt)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := le_of_lt ht
  have ht0 : 0 < t := by linarith
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
  have hpow : t ^ w.re ≤ t ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1
      ((le_max_left w.re 0).trans (Nat.le_ceil _))
  have hd := hdecay t ht1
  calc
    t ^ w.re * |theta4 t| ≤ t ^ k * (C * Real.exp (-Real.pi * t)) :=
      mul_le_mul hpow hd (abs_nonneg _) (by positivity)
    _ = C * (t ^ k * Real.exp (-Real.pi * t)) := by ring

lemma differentiable_heckeM : Differentiable ℂ heckeM := by
  intro s₀
  obtain ⟨C, hCpos, hdecay⟩ := theta4_decay
  let R : ℝ := ‖s₀‖ + 1
  let k : ℕ := Nat.ceil (R + 3)
  let bound : ℝ → ℝ := fun t => (2 * C) * (t ^ k * Real.exp (-Real.pi * t))
  have hbound_int : IntegrableOn bound (Ioi (1 : ℝ)) :=
    (integrableOn_pow_mul_exp_Ioi k Real.pi_pos).const_mul (2 * C)
  let F : ℂ → ℝ → ℂ := fun s t => ((t : ℂ) ^ (s + 1) + (t : ℂ) ^ (2 - s)) * (theta4 t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun s t =>
    (((t : ℂ) ^ (s + 1) - (t : ℂ) ^ (2 - s)) * (Real.log t : ℂ)) * (theta4 t : ℂ)
  have hderiv : HasDerivAt heckeM (∫ t in Ioi (1 : ℝ), F' s₀ t) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := bound) (s := Metric.ball s₀ 1) (Metric.ball_mem_nhds s₀ zero_lt_one)
      ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Filter.Eventually.of_forall fun s =>
        ((integrableOn_cpow_mul_theta4_Ioi (s + 1)).add
          (integrableOn_cpow_mul_theta4_Ioi (2 - s))).congr_fun
            (fun t _ => by dsimp [F]; ring) measurableSet_Ioi
          |>.aestronglyMeasurable
    · exact ((integrableOn_cpow_mul_theta4_Ioi (s₀ + 1)).add
        (integrableOn_cpow_mul_theta4_Ioi (2 - s₀))).congr_fun
          (fun t _ => by dsimp [F]; ring) measurableSet_Ioi
    · have hcont : ContinuousOn (F' s₀) (Ioi (1 : ℝ)) := by
        refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_)
          (Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_theta4.mono fun t ht => Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp ht])))
        · refine ContinuousOn.sub ?_ ?_
          · intro t ht
            exact (Complex.continuousAt_ofReal_cpow_const t (s₀ + 1)
              (Or.inr (by linarith [show (1 : ℝ) < t from ht]))).continuousWithinAt
          · intro t ht
            exact (Complex.continuousAt_ofReal_cpow_const t (2 - s₀)
              (Or.inr (by linarith [show (1 : ℝ) < t from ht]))).continuousWithinAt
        · exact Complex.continuous_ofReal.comp_continuousOn
            (Real.continuousOn_log.mono fun t ht => by
              exact ne_of_gt (by linarith [show (1 : ℝ) < t from ht]))
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
      have ht1 : 1 ≤ t := le_of_lt ht
      have ht0 : 0 < t := by linarith
      have hs_norm : ‖s‖ ≤ R := by
        have hdist : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
        have htri : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by
          calc ‖s‖ = ‖(s - s₀) + s₀‖ := by congr 1; ring
          _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
        dsimp [R]; linarith
      have hs_re_le : s.re ≤ R := (Complex.re_le_norm s).trans hs_norm
      have hs_neg_re : -s.re ≤ R := by
        have h1 : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
        linarith [(neg_le_abs s.re).trans (h1.trans hs_norm)]
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
      have hlog_le : Real.log t ≤ t := by
        linarith [Real.log_le_sub_one_of_pos ht0]
      have h1 : ‖(t : ℂ) ^ (s + 1)‖ ≤ t ^ (R + 2) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        exact Real.rpow_le_rpow_of_exponent_le ht1 (by simp; linarith)
      have h2 : ‖(t : ℂ) ^ (2 - s)‖ ≤ t ^ (R + 2) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        exact Real.rpow_le_rpow_of_exponent_le ht1 (by simp; linarith)
      have hsub : ‖(t : ℂ) ^ (s + 1) - (t : ℂ) ^ (2 - s)‖ ≤ 2 * t ^ (R + 2) := by
        calc
          ‖(t : ℂ) ^ (s + 1) - (t : ℂ) ^ (2 - s)‖
            ≤ ‖(t : ℂ) ^ (s + 1)‖ + ‖(t : ℂ) ^ (2 - s)‖ := norm_sub_le _ _
          _ ≤ t ^ (R + 2) + t ^ (R + 2) := add_le_add h1 h2
          _ = 2 * t ^ (R + 2) := by ring
      have hpow_k : t ^ (R + 2) * t ≤ t ^ k := by
        have hadd : t ^ (R + 2) * t = t ^ (R + 3) := by
          conv_lhs => arg 2; rw [← Real.rpow_one t]
          rw [← Real.rpow_add ht0]
          congr 1; ring
        rw [hadd, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le ht1 (Nat.le_ceil (R + 3))
      dsimp only [F', bound]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hlog_nn, Real.norm_eq_abs]
      calc
        ‖(t : ℂ) ^ (s + 1) - (t : ℂ) ^ (2 - s)‖ * Real.log t * |theta4 t|
          ≤ (2 * t ^ (R + 2)) * t * (C * Real.exp (-Real.pi * t)) :=
            mul_le_mul (mul_le_mul hsub hlog_le hlog_nn (by positivity))
              (hdecay t ht1) (abs_nonneg _) (by positivity)
        _ = (2 * C) * ((t ^ (R + 2) * t) * Real.exp (-Real.pi * t)) := by ring
        _ ≤ (2 * C) * (t ^ k * Real.exp (-Real.pi * t)) := by
            gcongr
    · exact hbound_int
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
      have ht0 : 0 < t := by linarith [show (1 : ℝ) < t from ht]
      have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have hlog : Complex.log (t : ℂ) = (Real.log t : ℂ) := (Complex.ofReal_log ht0.le).symm
      have hd1 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (z + 1))
          ((t : ℂ) ^ (s + 1) * (Real.log t : ℂ)) s := by
        have h := ((hasDerivAt_id s).add_const (1 : ℂ)).const_cpow (Or.inl hne)
        simpa [hlog] using h
      have hd2 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (2 - z))
          (-((t : ℂ) ^ (2 - s) * (Real.log t : ℂ))) s := by
        have h := ((hasDerivAt_id s).const_sub (2 : ℂ)).const_cpow (Or.inl hne)
        refine h.congr_deriv ?_
        dsimp only [id]
        rw [hlog]; ring
      have hsum := (hd1.add hd2).mul_const (theta4 t : ℂ)
      exact hsum.congr_deriv (by dsimp [F']; ring)
  exact hderiv.differentiableAt

private lemma gamma_scaled_integral {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(a : ℂ) * (t : ℂ))) =
      (a : ℂ) ^ (-s) * Complex.Gamma s := by
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => (u : ℂ) ^ (s - 1) * Complex.exp (-(u : ℂ))) (0 : ℝ) ha
  simp only [mul_zero] at hsub
  have h1 : (∫ t in Ioi (0 : ℝ), ((a * t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-((a * t : ℝ) : ℂ))) =
      (a : ℂ) ^ (s - 1) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(a : ℂ) * (t : ℂ)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le ht0.le]
    ring
  rw [h1] at hsub
  have hgam : (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * Complex.exp (-(u : ℂ))) =
      Complex.Gamma s := by
    rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [mul_comm, Complex.ofReal_exp]
    simp
  rw [hgam] at hsub
  have hsmul : (a⁻¹ : ℝ) • Complex.Gamma s = (a : ℂ) ^ (-1 : ℂ) * Complex.Gamma s := by
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.cpow_neg_one]
  rw [hsmul] at hsub
  have ha_ne : (a : ℂ) ^ (s - 1) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    intro h
    exact Complex.ofReal_ne_zero.mpr ha.ne' h.1
  have hinv := congrArg (fun z : ℂ => (a : ℂ) ^ (1 - s) * z) hsub
  have hL : (a : ℂ) ^ (1 - s) * ((a : ℂ) ^ (s - 1) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(a : ℂ) * (t : ℂ))) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(a : ℂ) * (t : ℂ)) := by
    rw [← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
    have : (1 - s) + (s - 1) = 0 := by ring
    rw [this, Complex.cpow_zero, one_mul]
  have hR : (a : ℂ) ^ (1 - s) * ((a : ℂ) ^ (-1 : ℂ) * Complex.Gamma s) =
      (a : ℂ) ^ (-s) * Complex.Gamma s := by
    rw [← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
    congr 2; ring
  rw [hL, hR] at hinv
  exact hinv

private lemma real_gamma_scaled_lintegral {a : ℝ} (ha : 0 < a) {σ : ℝ} (hσ : 0 < σ) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (σ - 1) * Real.exp (-a * t))) =
      ENNReal.ofReal (a ^ (-σ) * Real.Gamma σ) := by
  have hint_u : IntegrableOn (fun u : ℝ => u ^ (σ - 1) * Real.exp (-u)) (Ioi (0 : ℝ)) := by
    have h := Complex.GammaIntegral_convergent (s := (σ : ℂ)) (by simpa using hσ)
    have hnorm : IntegrableOn (fun u : ℝ => ‖(Real.exp (-u) : ℂ) * (u : ℂ) ^ ((σ : ℂ) - 1)‖)
        (Ioi (0 : ℝ)) := h.norm
    refine hnorm.congr_fun (fun u hu => ?_) measurableSet_Ioi
    dsimp only
    have hu0 : 0 < u := hu
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    simp [mul_comm]
  have hint_t : IntegrableOn (fun t : ℝ => t ^ (σ - 1) * Real.exp (-a * t)) (Ioi (0 : ℝ)) := by
    have himg : (fun t : ℝ => a * t) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext x
      simp only [Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨t, ht, rfl⟩; positivity
      · intro hx; exact ⟨a⁻¹ * x, by positivity, by field_simp [ha.ne']⟩
    have hint_img : IntegrableOn
        (fun t : ℝ => |a| • ((a * t) ^ (σ - 1) * Real.exp (-(a * t)))) (Ioi (0 : ℝ)) := by
      have h1 : IntegrableOn (fun u : ℝ => u ^ (σ - 1) * Real.exp (-u))
          ((fun t : ℝ => a * t) '' Ioi (0 : ℝ)) := by
        rw [himg]; exact hint_u
      exact (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun t _ => by
          have hd := ((hasDerivAt_id t).const_mul a).hasDerivWithinAt (s := Ioi (0 : ℝ))
          simpa using hd)
        (fun _ _ _ _ h => mul_left_cancel₀ ha.ne' h)
        (fun u : ℝ => u ^ (σ - 1) * Real.exp (-u))).mp h1
    have hsc : IntegrableOn
        (fun t : ℝ => a ^ (-σ) * (|a| • ((a * t) ^ (σ - 1) * Real.exp (-(a * t))))) (Ioi (0 : ℝ)) :=
      hint_img.const_mul (a ^ (-σ))
    refine hsc.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    have ht0 : 0 < t := ht
    rw [smul_eq_mul, abs_of_pos ha, Real.mul_rpow ha.le ht0.le]
    have hpow : a ^ (-σ) * (a * a ^ (σ - 1)) = 1 := by
      conv_lhs => arg 2; arg 1; rw [← Real.rpow_one a]
      rw [← Real.rpow_add ha, ← Real.rpow_add ha]
      have : -σ + (1 + (σ - 1)) = 0 := by ring
      rw [this, Real.rpow_zero]
    calc
      a ^ (-σ) * (a * (a ^ (σ - 1) * t ^ (σ - 1) * Real.exp (-(a * t))))
        = (a ^ (-σ) * (a * a ^ (σ - 1))) * (t ^ (σ - 1) * Real.exp (-a * t)) := by
            rw [neg_mul]; ring
      _ = t ^ (σ - 1) * Real.exp (-a * t) := by rw [hpow, one_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_t
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        positivity)]
  congr 1
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => u ^ (σ - 1) * Real.exp (-u)) (0 : ℝ) ha
  simp only [mul_zero] at hsub
  have h1 : (∫ t in Ioi (0 : ℝ), (a * t) ^ (σ - 1) * Real.exp (-(a * t))) =
      a ^ (σ - 1) * ∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * Real.exp (-a * t) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Real.mul_rpow ha.le (le_of_lt ht)]
    ring
  rw [h1] at hsub
  have hgam : (∫ u in Ioi (0 : ℝ), u ^ (σ - 1) * Real.exp (-u)) = Real.Gamma σ := by
    rw [Real.Gamma_eq_integral hσ]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => mul_comm _ _
  rw [hgam, smul_eq_mul] at hsub
  have ha_ne : a ^ (σ - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hinv := congrArg (fun x : ℝ => a ^ (1 - σ) * x) hsub
  have hL : a ^ (1 - σ) * (a ^ (σ - 1) * ∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * Real.exp (-a * t)) =
      ∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * Real.exp (-a * t) := by
    rw [← mul_assoc, ← Real.rpow_add ha]
    have : (1 - σ) + (σ - 1) = 0 := by ring
    rw [this, Real.rpow_zero, one_mul]
  have hR : a ^ (1 - σ) * (a⁻¹ * Real.Gamma σ) = a ^ (-σ) * Real.Gamma σ := by
    rw [← mul_assoc, ← Real.rpow_neg_one a, ← Real.rpow_add ha]
    congr 2; ring
  rw [hL, hR] at hinv
  exact hinv

lemma heckeM_eq_integral_Ioi_zero (s : ℂ) :
    heckeM s = ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s + 1) * (theta4 t : ℂ) := by
  -- Change of variables u ↦ u⁻¹ on Ioi 1 gives ∫_{Ioo 0 1} t^(s+1) theta4(t) = ∫_{Ioi 1} u^(2-s) theta4(u)
  have hinv_int :
      (∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (s + 1) * (theta4 t : ℂ)) =
        ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ (2 - s) * (theta4 u : ℂ) := by
    have himg : Inv.inv '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
      ext x
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hu⟩
      · rintro ⟨hx0, hx1⟩
        exact ⟨x⁻¹, one_lt_inv_iff₀.mpr ⟨hx0, hx1⟩, inv_inv x⟩
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u hu => (hasDerivAt_inv (ne_of_gt (by linarith [show (1 : ℝ) < u from hu]))).hasDerivWithinAt)
      (fun u _ v _ huv => inv_injective huv)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := by linarith [show (1 : ℝ) < u from hu]
    have hne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    rw [abs_neg, abs_of_pos (by positivity : 0 < (u ^ 2)⁻¹), Complex.real_smul,
      show u⁻¹ = 1 / u by rw [one_div], theta4_inv hu0]
    push_cast
    have hpow1 : ((u : ℂ)⁻¹) ^ (s + 1) = (u : ℂ) ^ (-(s + 1)) := by
      rw [Complex.cpow_def_of_ne_zero (inv_ne_zero hne), Complex.cpow_def_of_ne_zero hne,
        ← Complex.ofReal_inv, ← Complex.ofReal_log (inv_pos.mpr hu0).le, Real.log_inv,
        ← Complex.ofReal_log hu0.le]
      push_cast; congr 1; ring
    have hpow2 : (((u : ℂ) ^ 2)⁻¹) = (u : ℂ) ^ (-2 : ℂ) := by
      rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
    have hpow5 : (u : ℂ) ^ (5 : ℕ) = (u : ℂ) ^ (5 : ℂ) := by
      rw [← Complex.cpow_natCast]; norm_num
    rw [show (1 : ℂ) / (u : ℂ) = (u : ℂ)⁻¹ by rw [one_div], hpow1, hpow2, hpow5]
    calc
      (u : ℂ) ^ (-2 : ℂ) * ((u : ℂ) ^ (-(s + 1)) * ((u : ℂ) ^ (5 : ℂ) * (theta4 u : ℂ)))
        = ((u : ℂ) ^ (-2 : ℂ) * (u : ℂ) ^ (-(s + 1)) * (u : ℂ) ^ (5 : ℂ)) * (theta4 u : ℂ) := by ring
      _ = (u : ℂ) ^ (2 - s) * (theta4 u : ℂ) := by
        rw [← Complex.cpow_add _ _ hne, ← Complex.cpow_add _ _ hne]
        congr 2; ring
  have hint_gt1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s + 1) * (theta4 t : ℂ)) (Ioi (1 : ℝ)) :=
    integrableOn_cpow_mul_theta4_Ioi (s + 1)
  have hint_gt1_2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (2 - s) * (theta4 t : ℂ)) (Ioi (1 : ℝ)) :=
    integrableOn_cpow_mul_theta4_Ioi (2 - s)
  have hint_lt1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s + 1) * (theta4 t : ℂ)) (Ioo (0 : ℝ) 1) := by
    have himg : Inv.inv '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
      ext x
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hu⟩
      · rintro ⟨hx0, hx1⟩
        exact ⟨x⁻¹, one_lt_inv_iff₀.mpr ⟨hx0, hx1⟩, inv_inv x⟩
    rw [← himg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun u hu => (hasDerivAt_inv (ne_of_gt (by linarith [show (1 : ℝ) < u from hu]))).hasDerivWithinAt)
      (fun u _ v _ huv => inv_injective huv)]
    refine hint_gt1_2.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu0 : 0 < u := by linarith [show (1 : ℝ) < u from hu]
    have hne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    rw [abs_neg, abs_of_pos (by positivity : 0 < (u ^ 2)⁻¹), Complex.real_smul,
      show u⁻¹ = 1 / u by rw [one_div], theta4_inv hu0]
    push_cast
    have hpow1 : ((u : ℂ)⁻¹) ^ (s + 1) = (u : ℂ) ^ (-(s + 1)) := by
      rw [Complex.cpow_def_of_ne_zero (inv_ne_zero hne), Complex.cpow_def_of_ne_zero hne,
        ← Complex.ofReal_inv, ← Complex.ofReal_log (inv_pos.mpr hu0).le, Real.log_inv,
        ← Complex.ofReal_log hu0.le]
      push_cast; congr 1; ring
    have hpow2 : (((u : ℂ) ^ 2)⁻¹) = (u : ℂ) ^ (-2 : ℂ) := by
      rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
    have hpow5 : (u : ℂ) ^ (5 : ℕ) = (u : ℂ) ^ (5 : ℂ) := by
      rw [← Complex.cpow_natCast]; norm_num
    rw [show (1 : ℂ) / (u : ℂ) = (u : ℂ)⁻¹ by rw [one_div], hpow1, hpow2, hpow5]
    calc
      (u : ℂ) ^ (2 - s) * (theta4 u : ℂ)
        = ((u : ℂ) ^ (-2 : ℂ) * (u : ℂ) ^ (-(s + 1)) * (u : ℂ) ^ (5 : ℂ)) * (theta4 u : ℂ) := by
          rw [← Complex.cpow_add _ _ hne, ← Complex.cpow_add _ _ hne]
          congr 2; ring
      _ = (u : ℂ) ^ (-2 : ℂ) * ((u : ℂ) ^ (-(s + 1)) * ((u : ℂ) ^ (5 : ℂ) * (theta4 u : ℂ))) := by ring
  have hint_Ioc : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s + 1) * (theta4 t : ℂ)) (Ioc (0 : ℝ) 1) :=
    hint_lt1.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) := Set.Ioc_disjoint_Ioi_same
  rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_gt1,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, hinv_int, ← MeasureTheory.integral_add hint_gt1_2 hint_gt1]
  unfold heckeM
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  ring

lemma heckeM_eq_gamma_mul_heckeSeries {s : ℂ} (hs : 1 < s.re) :
    heckeM s = (Real.pi : ℂ) ^ (-(s + 2)) * Complex.Gamma (s + 2) * heckeSeries s := by
  rw [heckeM_eq_integral_Ioi_zero s]
  let term : ℕ → ℝ → ℂ := fun k t =>
    ((k + 1 : ℕ) : ℂ) ^ 2 * gaussianCoeff (k + 1) *
      ((t : ℂ) ^ (s + 1) * Complex.exp (-Real.pi * ((k + 1 : ℕ) : ℂ) * (t : ℂ)))
  have hpoint : ∀ t ∈ Ioi (0 : ℝ),
      (t : ℂ) ^ (s + 1) * (theta4 t : ℂ) = ∑' k : ℕ, term k t := by
    intro t ht
    rw [theta4_eq_tsum_gaussianCoeff ht, ← tsum_mul_left]
    congr 1; ext k; dsimp [term]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint]
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (term k) (volume.restrict (Ioi (0 : ℝ))) := by
    intro k
    have hcont : ContinuousOn (term k) (Ioi (0 : ℝ)) := by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul ?_ ?_)
      · intro t ht
        exact (Complex.continuousAt_ofReal_cpow_const t (s + 1) (Or.inr ht.ne')).continuousWithinAt
      · exact (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hnorm_int : ∀ k : ℕ,
      (∫⁻ t in Ioi (0 : ℝ), ‖term k t‖ₑ) =
        ENNReal.ofReal ((Real.pi ^ (-(s.re + 2)) * Real.Gamma (s.re + 2)) *
          (‖gaussianCoeff (k + 1)‖ / ((k + 1 : ℕ) : ℝ) ^ s.re)) := by
    intro k
    have ha : 0 < Real.pi * ((k + 1 : ℕ) : ℝ) := by positivity
    have hσ : 0 < s.re + 2 := by linarith
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        ‖term k t‖ₑ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ 2 * ‖gaussianCoeff (k + 1)‖) *
          ENNReal.ofReal (t ^ ((s.re + 2) - 1) * Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ)) * t)) := by
      intro t ht
      have ht0 : 0 < t := ht
      rw [← ENNReal.ofReal_mul (by positivity)]
      rw [← ofReal_norm]
      congr 1
      dsimp only [term]
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp]
      have hre1 : (s + 1).re = (s.re + 2) - 1 := by simp; ring
      have hre2 : (-Real.pi * ((k + 1 : ℕ) : ℂ) * (t : ℂ)).re =
          -(Real.pi * ((k + 1 : ℕ) : ℝ)) * t := by
        have hc : (-Real.pi * ((k + 1 : ℕ) : ℂ) * (t : ℂ)) =
            ((-(Real.pi * ((k + 1 : ℕ) : ℝ)) * t : ℝ) : ℂ) := by push_cast; ring
        rw [hc, Complex.ofReal_re]
      rw [hre1, hre2]
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      real_gamma_scaled_lintegral ha hσ, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hk0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [Real.mul_rpow hpi0.le hk0.le]
    have hcomb : ((k + 1 : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-(s.re + 2)) =
        (((k + 1 : ℕ) : ℝ) ^ s.re)⁻¹ := by
      rw [← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) 2, ← Real.rpow_add hk0, ← Real.rpow_neg hk0.le]
      congr 1; push_cast; ring
    calc
      ((k + 1 : ℕ) : ℝ) ^ 2 * ‖gaussianCoeff (k + 1)‖ *
          (Real.pi ^ (-(s.re + 2)) * ((k + 1 : ℕ) : ℝ) ^ (-(s.re + 2)) * Real.Gamma (s.re + 2))
        = (Real.pi ^ (-(s.re + 2)) * Real.Gamma (s.re + 2)) *
            (‖gaussianCoeff (k + 1)‖ * (((k + 1 : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-(s.re + 2)))) := by
          ring
      _ = (Real.pi ^ (-(s.re + 2)) * Real.Gamma (s.re + 2)) *
            (‖gaussianCoeff (k + 1)‖ / ((k + 1 : ℕ) : ℝ) ^ s.re) := by
          rw [hcomb, div_eq_mul_inv]
  have htsum_ne_top : (∑' k : ℕ, ∫⁻ t in Ioi (0 : ℝ), ‖term k t‖ₑ) ≠ ⊤ := by
    simp_rw [hnorm_int]
    have hs_real : Summable (fun k : ℕ =>
        (Real.pi ^ (-(s.re + 2)) * Real.Gamma (s.re + 2)) *
          (‖gaussianCoeff (k + 1)‖ / ((k + 1 : ℕ) : ℝ) ^ s.re)) :=
      (summable_norm_gaussianCoeff_div_rpow hs).mul_left _
    have hnn : ∀ k : ℕ, 0 ≤ (Real.pi ^ (-(s.re + 2)) * Real.Gamma (s.re + 2)) *
        (‖gaussianCoeff (k + 1)‖ / ((k + 1 : ℕ) : ℝ) ^ s.re) := fun k => by
      have hg : 0 < Real.Gamma (s.re + 2) := Real.Gamma_pos_of_pos (by linarith)
      positivity
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs_real]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hmeas htsum_ne_top]
  have hterm_int : ∀ k : ℕ,
      (∫ t in Ioi (0 : ℝ), term k t) =
        ((Real.pi : ℂ) ^ (-(s + 2)) * Complex.Gamma (s + 2)) *
          (gaussianCoeff (k + 1) / ((k + 1 : ℕ) : ℂ) ^ s) := by
    intro k
    have ha : 0 < Real.pi * ((k + 1 : ℕ) : ℝ) := by positivity
    have hs2 : 0 < (s + 2).re := by simp; linarith
    dsimp only [term]
    rw [MeasureTheory.integral_const_mul]
    have harg : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s + 1) *
          Complex.exp (-Real.pi * ((k + 1 : ℕ) : ℂ) * (t : ℂ))) =
        (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((s + 2) - 1) *
          Complex.exp (-((Real.pi * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (t : ℂ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      have h1 : (s + 2) - 1 = s + 1 := by ring
      rw [h1]
      congr 2; push_cast; ring
    rw [harg, gamma_scaled_integral ha hs2]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hmul_cpow : ((Real.pi * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (-(s + 2)) =
        (Real.pi : ℂ) ^ (-(s + 2)) * ((k + 1 : ℕ) : ℂ) ^ (-(s + 2)) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (Nat.cast_nonneg _)]
      norm_cast
    rw [hmul_cpow]
    have hcomb : ((k + 1 : ℕ) : ℂ) ^ 2 * ((k + 1 : ℕ) : ℂ) ^ (-(s + 2)) =
        (((k + 1 : ℕ) : ℂ) ^ s)⁻¹ := by
      rw [← Complex.cpow_natCast ((k + 1 : ℕ) : ℂ) 2, ← Complex.cpow_add _ _ hk_ne,
        ← Complex.cpow_neg]
      congr 1; push_cast; ring
    calc
      ((k + 1 : ℕ) : ℂ) ^ 2 * gaussianCoeff (k + 1) *
          ((Real.pi : ℂ) ^ (-(s + 2)) * ((k + 1 : ℕ) : ℂ) ^ (-(s + 2)) * Complex.Gamma (s + 2))
        = ((Real.pi : ℂ) ^ (-(s + 2)) * Complex.Gamma (s + 2)) *
            (gaussianCoeff (k + 1) * (((k + 1 : ℕ) : ℂ) ^ 2 * ((k + 1 : ℕ) : ℂ) ^ (-(s + 2)))) := by
          ring
      _ = ((Real.pi : ℂ) ^ (-(s + 2)) * Complex.Gamma (s + 2)) *
            (gaussianCoeff (k + 1) / ((k + 1 : ℕ) : ℂ) ^ s) := by
          rw [hcomb, div_eq_mul_inv]
  simp_rw [hterm_int]
  rw [tsum_mul_left]
  rfl

lemma heckeM_two_ne_zero : heckeM 2 ≠ 0 := by
  rw [heckeM_eq_gamma_mul_heckeSeries (by norm_num : (1 : ℝ) < (2 : ℂ).re)]
  have h1 : (Real.pi : ℂ) ^ (-(2 + 2 : ℂ)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    intro h
    exact Complex.ofReal_ne_zero.mpr Real.pi_pos.ne' h.1
  have h2 : Complex.Gamma (2 + 2 : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have h3 : heckeSeries 2 ≠ 0 := by
    intro h
    have hre := heckeSeries_two_re_pos
    rw [h] at hre
    simp at hre
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

private lemma gammaR_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : s.Gammaℝ ≠ 0 := by
  rw [Complex.Gammaℝ_def]
  have h1 : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    intro h
    exact Complex.ofReal_ne_zero.mpr Real.pi_pos.ne' h.1
  have h2 : Complex.Gamma (s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  exact mul_ne_zero h1 h2

private lemma completedRiemannZeta_eq_gammaR_mul_zeta {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = s.Gammaℝ * riemannZeta s := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs
  rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ (gammaR_ne_zero_of_re_pos hs)]

private lemma hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {s c : ℂ}
    (hf : HasDerivAt f c (star s)) :
    HasDerivAt (fun z : ℂ => star (f (star z))) (star c) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hlim : Tendsto (fun t : ℂ => star ((star t)⁻¹ • (f (star s + star t) - f (star s))))
      (𝓝[≠] (0 : ℂ)) (𝓝 (star c)) := by
    have hcomp : Tendsto (fun t : ℂ => (star t)⁻¹ • (f (star s + star t) - f (star s)))
        (𝓝[≠] (0 : ℂ)) (𝓝 c) := by
      have hconj_t : Tendsto (fun t : ℂ => star t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          intro h0
          apply ht
          have := congrArg star h0
          simpa using this
      exact hf.comp hconj_t
    exact (Complex.continuous_conj.tendsto c).comp hcomp
  refine hlim.congr fun t => ?_
  simp only [smul_eq_mul, Complex.star_def, map_mul, map_inv₀, map_sub, map_add,
    starRingEnd_self_apply]

private lemma completedRiemannZeta_conj (s : ℂ) :
    star (completedRiemannZeta (star s)) = completedRiemannZeta s := by
  have hre_gt1 : ∀ z : ℂ, 1 < z.re →
      star (completedRiemannZeta (star z)) = completedRiemannZeta z := by
    intro z hz
    have hz0 : 0 < z.re := by linarith
    have hsz0 : 0 < (star z).re := by simpa using hz0
    rw [completedRiemannZeta_eq_gammaR_mul_zeta hsz0, completedRiemannZeta_eq_gammaR_mul_zeta hz0,
      Complex.Gammaℝ_def, Complex.Gammaℝ_def]
    change (starRingEnd ℂ)
      ((Real.pi : ℂ) ^ (-(starRingEnd ℂ z) / 2) * Complex.Gamma ((starRingEnd ℂ z) / 2) *
        riemannZeta (starRingEnd ℂ z)) = _
    rw [map_mul, map_mul, riemannZeta_conj, starRingEnd_self_apply]
    have hgam : (starRingEnd ℂ) (Complex.Gamma ((starRingEnd ℂ z) / 2)) =
        Complex.Gamma (z / 2) := by
      have harg : (starRingEnd ℂ z) / 2 = (starRingEnd ℂ) (z / 2) := by
        rw [map_div₀, map_ofNat]
      rw [harg, Complex.Gamma_conj, starRingEnd_self_apply]
    have hpi : (starRingEnd ℂ) ((Real.pi : ℂ) ^ (-(starRingEnd ℂ z) / 2)) =
        (Real.pi : ℂ) ^ (-z / 2) := by
      have := cpow_ofReal_conj Real.pi_pos (-(star z) / 2)
      simpa using this
    rw [hgam, hpi]
  let h : ℂ → ℂ := fun z => star (completedRiemannZeta₀ (star z))
  have hh_diff : Differentiable ℂ h := fun z =>
    (hasDerivAt_conj_comp_conj (differentiable_completedZeta₀ (star z)).hasDerivAt).differentiableAt
  have hh_an : AnalyticOnNhd ℂ h Set.univ :=
    hh_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hz0_an : AnalyticOnNhd ℂ completedRiemannZeta₀ Set.univ :=
    differentiable_completedZeta₀.differentiableOn.analyticOnNhd isOpen_univ
  have heq_open : ∀ z : ℂ, 1 < z.re → h z = completedRiemannZeta₀ z := by
    intro z hz
    have hcz := hre_gt1 z hz
    rw [completedRiemannZeta_eq, completedRiemannZeta_eq] at hcz
    dsimp only [h]
    have h1 : star (1 / star z) = (1 : ℂ) / z := by simp
    have h2 : star (1 / (1 - star z)) = (1 : ℂ) / (1 - z) := by simp
    rw [star_sub, star_sub, h1, h2] at hcz
    linear_combination hcz
  have hev : h =ᶠ[𝓝 (2 : ℂ)] completedRiemannZeta₀ := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact heq_open z hz
  have hglob : ∀ z : ℂ, h z = completedRiemannZeta₀ z := fun z =>
    hh_an.eqOn_of_preconnected_of_eventuallyEq hz0_an isPreconnected_univ (Set.mem_univ 2) hev
      (Set.mem_univ z)
  rw [completedRiemannZeta_eq, completedRiemannZeta_eq]
  have h0 : star (completedRiemannZeta₀ (star s)) = completedRiemannZeta₀ s := hglob s
  rw [star_sub, star_sub, h0]
  simp

private lemma meromorphic_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Meromorphic f := fun x =>
  (hf.differentiableOn.analyticAt (isOpen_univ.mem_nhds (Set.mem_univ x))).meromorphicAt

private lemma meromorphic_completedRiemannZeta : Meromorphic completedRiemannZeta := by
  have heq : completedRiemannZeta = fun s : ℂ =>
      completedRiemannZeta₀ s - 1 / s - 1 / (1 - s) :=
    funext completedRiemannZeta_eq
  rw [heq]
  have h0 : Meromorphic completedRiemannZeta₀ :=
    meromorphic_of_differentiable differentiable_completedZeta₀
  have h1 : Meromorphic (fun s : ℂ => (1 : ℂ) / s) :=
    (Meromorphic.const 1).div (meromorphic_of_differentiable differentiable_id)
  have h2 : Meromorphic (fun s : ℂ => (1 : ℂ) / (1 - s)) :=
    (Meromorphic.const 1).div (meromorphic_of_differentiable (differentiable_const 1 |>.sub differentiable_id))
  exact (h0.sub h1).sub h2

private lemma main_F_def (s : ℂ) :
    (fun s : ℂ => 2 * (Real.pi : ℂ) ^ 2 * completedRiemannZeta s * heckeM s /
      ((s - 2) * (s + 1))) s =
    2 * (Real.pi : ℂ) ^ 2 * completedRiemannZeta s * heckeM s / ((s - 2) * (s + 1)) := rfl

lemma main_proof :
    ∃ M : ℂ → ℂ, Differentiable ℂ M ∧ M 2 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re →
        M s = (Real.pi : ℂ) ^ (-(s + 2)) * Complex.Gamma (s + 2) * heckeSeries s) ∧
      let F := fun s : ℂ =>
        2 * (Real.pi : ℂ) ^ 2 * completedRiemannZeta s * M s / ((s - 2) * (s + 1))
      Meromorphic F ∧
      (∀ s : ℂ, F s = star (F (star (1 - s)))) ∧
      (∀ s : ℂ, 1 < s.re → Summable (fun n : ℕ => ‖productTerm s n‖)) ∧
      (∀ s : ℂ, 1 < s.re → s ≠ 2 →
        F s = gammaFactor s * ∑' n : ℕ, productTerm s n) ∧
      ∃ r : ℂ, r ≠ 0 ∧
        Tendsto (fun s : ℂ => (s - 2) * F s) (𝓝[≠] (2 : ℂ)) (𝓝 r) := by
  refine ⟨heckeM, differentiable_heckeM, heckeM_two_ne_zero,
    fun s hs => heckeM_eq_gamma_mul_heckeSeries hs, ?_, ?_, ?_, ?_, ?_⟩
  · -- Meromorphic F
    have hnum : Meromorphic (fun s : ℂ =>
        2 * (Real.pi : ℂ) ^ 2 * completedRiemannZeta s * heckeM s) :=
      ((Meromorphic.const (2 * (Real.pi : ℂ) ^ 2)).mul meromorphic_completedRiemannZeta).mul
        (meromorphic_of_differentiable differentiable_heckeM)
    have hden : Meromorphic (fun s : ℂ => (s - 2) * (s + 1)) :=
      meromorphic_of_differentiable
        ((differentiable_id.sub (differentiable_const 2)).mul
          (differentiable_id.add (differentiable_const 1)))
    exact hnum.div hden
  · -- Functional equation F s = star (F (star (1 - s)))
    intro s
    dsimp only
    have hpi : star (2 * (Real.pi : ℂ) ^ 2) = 2 * (Real.pi : ℂ) ^ 2 := by
      simp
    have hcz : star (completedRiemannZeta (star (1 - s))) = completedRiemannZeta s := by
      rw [completedRiemannZeta_conj, completedRiemannZeta_one_sub]
    have hm : star (heckeM (star (1 - s))) = heckeM s := by
      rw [heckeM_conj, heckeM_one_sub]
    have hden : star ((star (1 - s) - 2) * (star (1 - s) + 1)) = (s - 2) * (s + 1) := by
      simp only [Complex.star_def, map_mul, map_sub, map_add, map_ofNat, map_one,
        starRingEnd_self_apply]
      ring
    rw [Complex.star_def, map_div₀, map_mul, map_mul, ← Complex.star_def, hpi, hcz, hm, hden]
  · -- Summable (fun n => ‖productTerm s n‖) for 1 < s.re
    intro s hs
    exact summable_norm_productTerm hs
  · -- F s = gammaFactor s * ∑' n, productTerm s n for 1 < s.re, s ≠ 2
    intro s hs hs2
    dsimp only
    have hs0 : 0 < s.re := by linarith
    have hs1_ne : s + 1 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    have hs2_ne : s - 2 ≠ 0 := sub_ne_zero.mpr hs2
    have hhalf_ne : s / 2 - 1 ≠ 0 := by
      intro h
      apply hs2_ne
      linear_combination 2 * h
    have hgam1 : Complex.Gamma (s / 2) = (s / 2 - 1) * Complex.Gamma (s / 2 - 1) := by
      have h := Complex.Gamma_add_one (s / 2 - 1) hhalf_ne
      rwa [sub_add_cancel] at h
    have hgam2 : Complex.Gamma (s + 2) = (s + 1) * Complex.Gamma (s + 1) := by
      have h := Complex.Gamma_add_one (s + 1) hs1_ne
      have heq : (s + 1) + 1 = s + 2 := by ring
      rwa [heq] at h
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hpi_pow : ((Real.rpow Real.pi (-(3 : ℝ) / 2) : ℝ) : ℂ) ^ s =
        (Real.pi : ℂ) ^ 2 * (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-(s + 2)) := by
      have hL : ((Real.rpow Real.pi (-(3 : ℝ) / 2) : ℝ) : ℂ) ^ s =
          (Real.pi : ℂ) ^ ((-(3 : ℂ) / 2) * s) := by
        change ((Real.pi ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) ^ s = _
        rw [← Complex.cpow_mul_ofReal_nonneg Real.pi_pos.le]
        push_cast; rfl
      have h2 : (Real.pi : ℂ) ^ (2 : ℕ) = (Real.pi : ℂ) ^ (2 : ℂ) := by
        rw [← Complex.cpow_natCast]; norm_num
      rw [hL, h2, ← Complex.cpow_add _ _ hpi_ne, ← Complex.cpow_add _ _ hpi_ne]
      congr 1
      ring
    rw [completedRiemannZeta_eq_gammaR_mul_zeta hs0, Complex.Gammaℝ_def,
      heckeM_eq_gamma_mul_heckeSeries hs, ← riemannZeta_mul_heckeSeries hs,
      hgam1, hgam2]
    unfold gammaFactor
    rw [hpi_pow]
    have hden_ne : (s - 2) * (s + 1) ≠ 0 := mul_ne_zero hs2_ne hs1_ne
    field_simp [hden_ne]
  · -- Nonzero residue at s = 2
    let r : ℂ := 2 * (Real.pi : ℂ) ^ 2 * completedRiemannZeta 2 * heckeM 2 / 3
    have hr_ne : r ≠ 0 := by
      dsimp only [r]
      have hpi2 : 2 * (Real.pi : ℂ) ^ 2 ≠ 0 :=
        mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      have hcz2 : completedRiemannZeta 2 ≠ 0 := by
        rw [completedRiemannZeta_eq_gammaR_mul_zeta (by norm_num : (0 : ℝ) < (2 : ℂ).re)]
        exact mul_ne_zero (gammaR_ne_zero_of_re_pos (by norm_num))
          (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hpi2 hcz2) heckeM_two_ne_zero) (by norm_num)
    refine ⟨r, hr_ne, ?_⟩
    have hcont_cz : ContinuousAt completedRiemannZeta 2 :=
      (differentiableAt_completedZeta (by norm_num) (by norm_num)).continuousAt
    have hcont_m : ContinuousAt heckeM 2 := differentiable_heckeM.continuous.continuousAt
    have hcont_g : ContinuousAt
        (fun s : ℂ => 2 * (Real.pi : ℂ) ^ 2 * completedRiemannZeta s * heckeM s / (s + 1)) 2 := by
      refine ContinuousAt.div ?_ (continuousAt_id.add continuousAt_const) (by norm_num)
      exact ((continuousAt_const.mul hcont_cz).mul hcont_m)
    have htend : Tendsto
        (fun s : ℂ => 2 * (Real.pi : ℂ) ^ 2 * completedRiemannZeta s * heckeM s / (s + 1))
        (𝓝[≠] (2 : ℂ)) (𝓝 r) := by
      have hval : 2 * (Real.pi : ℂ) ^ 2 * completedRiemannZeta 2 * heckeM 2 / ((2 : ℂ) + 1) = r := by
        dsimp only [r]; norm_num
      rw [← hval]
      exact hcont_g.tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs2 : s - 2 ≠ 0 := sub_ne_zero.mpr hs
    field_simp [hs2]

end MO392513

theorem OMA.solution : type_of% @OMA.S_mo_392513.main :=
  MO392513.main_proof
