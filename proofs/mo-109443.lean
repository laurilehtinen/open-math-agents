import OMAStatements.S_mo_109443
import Mathlib

namespace MO109443Proof

section Summability

open Filter MeasureTheory Set OMA.S_mo_109443
open scoped Topology

/-! ### Elementary factorial and Gamma bounds -/

lemma factorial_le_pow (m : ℕ) : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hk : (k : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) k
    calc
      ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)
          ≤ ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
      _ ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
      _ = ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by rw [pow_succ']

lemma div_exp_pow_le_factorial (m : ℕ) :
    ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hsum : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
    have h1 := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    have h2 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) := by
      refine Finset.single_le_sum (f := fun i => (m : ℝ) ^ i / (i.factorial : ℝ)) (fun i _ => ?_) hmem
      positivity
    exact h2.trans h1
  have hexp_pow : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_pow] at hsum
  rw [div_pow, div_le_iff₀ (pow_pos hexp_pos m)]
  have h3 := (div_le_iff₀ hfac_pos).mp hsum
  linarith

lemma gamma_integrand_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (x - 1)) (Ioi 0) volume :=
  Real.GammaIntegral_convergent hx

lemma gamma_le_one_add_factorial {x : ℝ} {N : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ (N : ℝ)) :
    Real.Gamma x ≤ 1 + (N.factorial : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsum_eq :
      1 + (N.factorial : ℝ) =
        ∫ t in Ioi (0 : ℝ),
          (Real.exp (-t) * t ^ ((1 : ℝ) - 1) + Real.exp (-t) * t ^ (((N : ℝ) + 1) - 1)) := by
    rw [integral_add (gamma_integrand_integrable zero_lt_one) (gamma_integrand_integrable hN1),
      ← Real.Gamma_eq_integral zero_lt_one, ← Real.Gamma_eq_integral hN1,
      Real.Gamma_one, Real.Gamma_nat_eq_factorial]
  rw [Real.Gamma_eq_integral hx0, hsum_eq]
  refine setIntegral_mono_on (gamma_integrand_integrable hx0)
    ((gamma_integrand_integrable zero_lt_one).add (gamma_integrand_integrable hN1))
    measurableSet_Ioi ?_
  intro t ht
  simp only [mem_Ioi] at ht
  have hexp : 0 ≤ Real.exp (-t) := le_of_lt (Real.exp_pos _)
  have hr : t ^ (x - 1) ≤ t ^ ((1 : ℝ) - 1) + t ^ (((N : ℝ) + 1) - 1) := by
    have hsimp1 : t ^ ((1 : ℝ) - 1) = 1 := by simp
    have hsimp2 : ((N : ℝ) + 1) - 1 = (N : ℝ) := by ring
    rw [hsimp1, hsimp2]
    rcases le_or_gt t 1 with hle | hgt
    · have hpow : t ^ (x - 1) ≤ 1 := Real.rpow_le_one ht.le hle (by linarith)
      have hnn : 0 ≤ t ^ (N : ℝ) := Real.rpow_nonneg ht.le _
      linarith
    · have hpow : t ^ (x - 1) ≤ t ^ (N : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)
      linarith
  calc
    Real.exp (-t) * t ^ (x - 1)
        ≤ Real.exp (-t) * (t ^ ((1 : ℝ) - 1) + t ^ (((N : ℝ) + 1) - 1)) :=
          mul_le_mul_of_nonneg_left hr hexp
    _ = Real.exp (-t) * t ^ ((1 : ℝ) - 1) + Real.exp (-t) * t ^ (((N : ℝ) + 1) - 1) := by
          ring

lemma gamma_le_two_mul_pow {x : ℝ} {N : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ (N : ℝ)) :
    Real.Gamma x ≤ 2 * (N : ℝ) ^ N := by
  have h1 := gamma_le_one_add_factorial hx1 hxN
  have h2 := factorial_le_pow N
  have h3 : (1 : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  linarith

lemma gamma_le_two_div_mul_pow {c x : ℝ} {N : ℕ} (hc : 0 < c) (hcx : c ≤ x)
    (hxN : x + 1 ≤ (N : ℝ)) :
    Real.Gamma x ≤ (2 / c) * (N : ℝ) ^ N := by
  have hx0 : 0 < x := lt_of_lt_of_le hc hcx
  have h1 : Real.Gamma (x + 1) ≤ 2 * (N : ℝ) ^ N :=
    gamma_le_two_mul_pow (by linarith) hxN
  rw [Real.Gamma_add_one (ne_of_gt hx0)] at h1
  have hgpos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx0
  have h2 : c * Real.Gamma x ≤ 2 * (N : ℝ) ^ N :=
    le_trans (mul_le_mul_of_nonneg_right hcx hgpos.le) h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

lemma factorial_sub_one_le_gamma {x : ℝ} {m : ℕ} (hmx : (m : ℝ) + 1 ≤ x) :
    (m.factorial : ℝ) - 1 ≤ Real.Gamma x := by
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hx0 : 0 < x := lt_of_lt_of_le hm0 hmx
  have hle : Real.Gamma ((m : ℝ) + 1) ≤ Real.Gamma x + Real.Gamma 1 := by
    rw [Real.Gamma_eq_integral hm0, Real.Gamma_eq_integral hx0, Real.Gamma_eq_integral zero_lt_one]
    rw [← integral_add (gamma_integrand_integrable hx0) (gamma_integrand_integrable zero_lt_one)]
    refine setIntegral_mono_on (gamma_integrand_integrable hm0)
      ((gamma_integrand_integrable hx0).add (gamma_integrand_integrable zero_lt_one))
      measurableSet_Ioi ?_
    intro t ht
    simp only [mem_Ioi] at ht
    have hexp : 0 ≤ Real.exp (-t) := le_of_lt (Real.exp_pos _)
    have hr : t ^ (((m : ℝ) + 1) - 1) ≤ t ^ (x - 1) + t ^ ((1 : ℝ) - 1) := by
      have hsimp1 : t ^ ((1 : ℝ) - 1) = 1 := by simp
      have hsimp2 : ((m : ℝ) + 1) - 1 = (m : ℝ) := by ring
      rw [hsimp1, hsimp2]
      rcases le_or_gt t 1 with hle1 | hgt1
      · have hpow : t ^ (m : ℝ) ≤ 1 := Real.rpow_le_one ht.le hle1 (Nat.cast_nonneg m)
        have hnn : 0 ≤ t ^ (x - 1) := Real.rpow_nonneg ht.le _
        linarith
      · have hpow : t ^ (m : ℝ) ≤ t ^ (x - 1) :=
          Real.rpow_le_rpow_of_exponent_le hgt1.le (by linarith)
        linarith
    calc
      Real.exp (-t) * t ^ (((m : ℝ) + 1) - 1)
          ≤ Real.exp (-t) * (t ^ (x - 1) + t ^ ((1 : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hr hexp
      _ = Real.exp (-t) * t ^ (x - 1) + Real.exp (-t) * t ^ ((1 : ℝ) - 1) := by ring
  rw [Real.Gamma_nat_eq_factorial, Real.Gamma_one] at hle
  linarith

lemma half_factorial_le_gamma {x : ℝ} {m : ℕ} (hm2 : 2 ≤ m) (hmx : (m : ℝ) + 1 ≤ x) :
    (m.factorial : ℝ) / 2 ≤ Real.Gamma x := by
  have h1 := factorial_sub_one_le_gamma hmx
  have h2 : (2 : ℝ) ≤ (m.factorial : ℝ) := by
    have : 2 ≤ m.factorial := by
      have hfac := Nat.factorial_le hm2
      simpa using hfac
    exact_mod_cast this
  linarith

/-! ### Complex power norm helper -/

lemma norm_cpow_neg_real {z : ℂ} (hz : z ≠ 0) (a : ℝ) :
    ‖z ^ (-(a : ℂ))‖ = ‖z‖ ^ (-a) := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp]
  have hre : (Complex.log z * -(a : ℂ)).re = Real.log ‖z‖ * (-a) := by
    simp [Complex.mul_re, Complex.log_re]
  rw [hre, Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

/-! ### Super-exponential series summability helper -/

lemma tendsto_add_rpow_div_self_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {D : ℝ} (hD : 0 ≤ D) :
    Tendsto (fun m : ℕ => ((m : ℝ) + D) ^ θ / (m : ℝ)) atTop (𝓝 0) := by
  have hsub : 0 < 1 - θ := by linarith
  have hpow : Tendsto (fun m : ℕ => (2 : ℝ) ^ θ * ((m : ℝ) ^ (-(1 - θ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-(1 - θ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hsub
    have h2 : Tendsto (fun m : ℕ => ((m : ℝ) ^ (-(1 - θ)))) atTop (𝓝 0) :=
      h1.comp tendsto_natCast_atTop_atTop
    simpa using h2.const_mul ((2 : ℝ) ^ θ)
  refine squeeze_zero_norm' ?_ hpow
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil D))] with m hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_of_max_le_left hm)
  have hmD : D ≤ (m : ℝ) := le_trans (Nat.le_ceil D) (by exact_mod_cast (le_of_max_le_right hm))
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hadd_nn : (0 : ℝ) ≤ (m : ℝ) + D := by linarith
  have hadd_le : (m : ℝ) + D ≤ 2 * (m : ℝ) := by linarith
  have hnn : 0 ≤ ((m : ℝ) + D) ^ θ / (m : ℝ) :=
    div_nonneg (Real.rpow_nonneg hadd_nn _) hm0.le
  rw [Real.norm_of_nonneg hnn]
  have h1 : ((m : ℝ) + D) ^ θ ≤ (2 * (m : ℝ)) ^ θ :=
    Real.rpow_le_rpow hadd_nn hadd_le hθ0
  rw [Real.mul_rpow (by positivity) hm0.le] at h1
  calc
    ((m : ℝ) + D) ^ θ / (m : ℝ)
        ≤ (2 : ℝ) ^ θ * (m : ℝ) ^ θ / (m : ℝ) := div_le_div_of_nonneg_right h1 hm0.le
    _ = (2 : ℝ) ^ θ * ((m : ℝ) ^ θ / (m : ℝ)) := by ring
    _ = (2 : ℝ) ^ θ * (m : ℝ) ^ (-(1 - θ)) := by
          congr 1
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (m : ℝ), ← Real.rpow_add hm0]
          congr 1; ring

lemma summable_poly_mul_superexp {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {C D A : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 ≤ A) (P : ℕ) :
    Summable (fun m : ℕ =>
      C * ((m : ℝ) + D) ^ P * (A * ((m : ℝ) + D) ^ θ / (m : ℝ)) ^ m) := by
  have hbase : Tendsto (fun m : ℕ => A * ((m : ℝ) + D) ^ θ / (m : ℝ)) atTop (𝓝 0) := by
    have h1 := (tendsto_add_rpow_div_self_nonneg hθ0 hθ1 hD).const_mul A
    simpa [mul_div_assoc] using h1
  have hev1 : ∀ᶠ m : ℕ in atTop, A * ((m : ℝ) + D) ^ θ / (m : ℝ) ≤ (1 / 4 : ℝ) :=
    hbase.eventually (ge_mem_nhds (by positivity))
  have hpoly : Tendsto (fun m : ℕ => C * ((m : ℝ) + D) ^ P * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    have h2 : Tendsto (fun m : ℕ => ((m : ℝ) ^ P) / (2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt P (by norm_num : (1 : ℝ) < 2)
    have h3 : Tendsto (fun m : ℕ => (C * (2 : ℝ) ^ P) * (((m : ℝ) ^ P) / (2 : ℝ) ^ m))
        atTop (𝓝 0) := by
      simpa using h2.const_mul (C * (2 : ℝ) ^ P)
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_ge_atTop (Nat.ceil D)] with m hm
    have hmD : D ≤ (m : ℝ) := le_trans (Nat.le_ceil D) (by exact_mod_cast hm)
    have hnn : 0 ≤ C * ((m : ℝ) + D) ^ P * (1 / 2 : ℝ) ^ m := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hadd : ((m : ℝ) + D) ^ P ≤ (2 * (m : ℝ)) ^ P :=
      pow_le_pow_left₀ (by positivity) (by linarith) P
    rw [mul_pow] at hadd
    have hhalf : (1 / 2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ := by rw [one_div, inv_pow]
    rw [hhalf]
    calc
      C * ((m : ℝ) + D) ^ P * ((2 : ℝ) ^ m)⁻¹
          ≤ C * ((2 : ℝ) ^ P * (m : ℝ) ^ P) * ((2 : ℝ) ^ m)⁻¹ := by gcongr
      _ = C * (2 : ℝ) ^ P * ((m : ℝ) ^ P / (2 : ℝ) ^ m) := by ring
  have hev2 : ∀ᶠ m : ℕ in atTop, C * ((m : ℝ) + D) ^ P * (1 / 2 : ℝ) ^ m ≤ 1 :=
    hpoly.eventually (ge_mem_nhds zero_lt_one)
  refine Summable.of_norm_bounded_eventually (g := fun m : ℕ => (1 / 2 : ℝ) ^ m)
    summable_geometric_two ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev1, hev2] with m hm1 hm2
  have hbase_nn : 0 ≤ A * ((m : ℝ) + D) ^ θ / (m : ℝ) := by positivity
  have hterm_nn : 0 ≤ C * ((m : ℝ) + D) ^ P * (A * ((m : ℝ) + D) ^ θ / (m : ℝ)) ^ m := by
    positivity
  rw [Real.norm_of_nonneg hterm_nn]
  calc
    C * ((m : ℝ) + D) ^ P * (A * ((m : ℝ) + D) ^ θ / (m : ℝ)) ^ m
        ≤ C * ((m : ℝ) + D) ^ P * (1 / 4 : ℝ) ^ m := by gcongr
    _ = (C * ((m : ℝ) + D) ^ P * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ m := by
          rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, mul_pow]
          ring
    _ ≤ 1 * (1 / 2 : ℝ) ^ m := by gcongr
    _ = (1 / 2 : ℝ) ^ m := one_mul _

/-! ### Uniform majorant and summability for `radialTermBelow` (`0 < q < 1`) -/

noncomputable def radialBelowMajorant (n : ℕ) (q M r₀ : ℝ) (P_extra : ℕ) (m : ℕ) : ℝ :=
  let D : ℝ := (n : ℝ) + 4
  let A : ℝ := Real.exp 1 * max M 1 * (4 / min (r₀ ^ 2) 1) ^ (q / 2)
  let C : ℝ := 8 / (Real.pi ^ ((n : ℝ) / 2 + 1) * r₀ ^ (n : ℝ))
  C * ((m : ℝ) + D) ^ (n + 5 + P_extra) * (A * ((m : ℝ) + D) ^ q / (m : ℝ)) ^ m

lemma summable_radialBelowMajorant (n : ℕ) {q : ℝ} (M : ℝ) {r₀ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hr₀ : 0 < r₀) (P_extra : ℕ) :
    Summable (fun k : ℕ => radialBelowMajorant n q M r₀ P_extra (k + 1)) := by
  have h1 : Summable (fun m : ℕ => radialBelowMajorant n q M r₀ P_extra m) := by
    unfold radialBelowMajorant
    refine summable_poly_mul_superexp hq0.le hq1 ?_ ?_ ?_ (n + 5 + P_extra)
    · positivity
    · positivity
    · have : (0 : ℝ) < min (r₀ ^ 2) 1 := lt_min (sq_pos_of_pos hr₀) zero_lt_one
      positivity
  exact h1.comp_injective Nat.succ_injective

lemma norm_radialTermBelow_le {n : ℕ} (hn : 0 < n) {q M r₀ r : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hr₀ : 0 < r₀) (hr : r₀ ≤ r) {z : ℂ} (hz : ‖z‖ ≤ M) (m : ℕ) (hm : 1 ≤ m) :
    ‖radialTermBelow n q z r m‖ ≤ radialBelowMajorant n q M r₀ 0 m := by
  have hrpos : 0 < r := lt_of_lt_of_le hr₀ hr
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hb_pos : 0 < q * (m : ℝ) / 2 := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold radialTermBelow radialBelowMajorant
  set b : ℝ := q * (m : ℝ) / 2 with hb_def
  set D : ℝ := (n : ℝ) + 4
  set mD : ℝ := (m : ℝ) + D
  have hmD_ge1 : (1 : ℝ) ≤ mD := by dsimp [mD, D]; linarith
  rw [norm_mul, Complex.norm_real, norm_pow, norm_neg, Real.norm_eq_abs]
  have hpi_pos : 0 < Real.pi ^ ((n : ℝ) / 2 + 1) := Real.rpow_pos_of_pos Real.pi_pos _
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hrpow_pos : 0 < r ^ ((n : ℝ) + 2 * b) := Real.rpow_pos_of_pos hrpos _
  have hg1_pos : 0 < Real.Gamma (1 + b) := Real.Gamma_pos_of_pos (by linarith)
  have hg2_pos : 0 < Real.Gamma ((n : ℝ) / 2 + b) := Real.Gamma_pos_of_pos (by linarith)
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ b := Real.rpow_pos_of_pos (by norm_num) _
  have habs_le :
      |-Real.sin (Real.pi * b) * Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b) * 4 ^ b /
          (Real.pi ^ ((n : ℝ) / 2 + 1) * (m.factorial : ℝ) * r ^ ((n : ℝ) + 2 * b))| * ‖z‖ ^ m ≤
        Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b) * 4 ^ b /
          (Real.pi ^ ((n : ℝ) / 2 + 1) * (m.factorial : ℝ) * r ^ ((n : ℝ) + 2 * b)) *
          (max M 1) ^ m := by
    have hsin : |Real.sin (Real.pi * b)| ≤ 1 := Real.abs_sin_le_one _
    have hzM : ‖z‖ ≤ max M 1 := le_trans hz (le_max_left _ _)
    have hdenom_pos : 0 < Real.pi ^ ((n : ℝ) / 2 + 1) * (m.factorial : ℝ) * r ^ ((n : ℝ) + 2 * b) := by
      positivity
    rw [abs_div, abs_of_pos hdenom_pos, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos hg1_pos, abs_of_pos hg2_pos, abs_of_pos h4_pos]
    gcongr
    simpa using mul_le_mul_of_nonneg_right hsin hg1_pos.le
  set N1 : ℕ := Nat.ceil (1 + b)
  set N2 : ℕ := Nat.ceil ((n : ℝ) / 2 + b + 1)
  have hN1_ge : 1 + b ≤ (N1 : ℝ) := Nat.le_ceil _
  have hN1_le_exp : (N1 : ℝ) ≤ b + 2 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 1 + b)
    linarith
  have hbm : b ≤ (m : ℝ) := by
    have : q * (m : ℝ) ≤ 1 * (m : ℝ) := by gcongr
    dsimp [b]; linarith
  have hN1_le_mD : (N1 : ℝ) ≤ mD := by dsimp [mD, D]; linarith
  have hN2_ge : (n : ℝ) / 2 + b + 1 ≤ (N2 : ℝ) := Nat.le_ceil _
  have hN2_le_exp : (N2 : ℝ) ≤ (n : ℝ) + b + 2 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (n : ℝ) / 2 + b + 1)
    linarith
  have hN2_le_mD : (N2 : ℝ) ≤ mD := by dsimp [mD, D]; linarith
  have hg1_le : Real.Gamma (1 + b) ≤ 2 * mD ^ (b + 2) := by
    have h1 := gamma_le_two_mul_pow (by linarith) hN1_ge
    have h2 : (N1 : ℝ) ^ N1 ≤ mD ^ (b + 2) := by
      rw [← Real.rpow_natCast]
      calc
        (N1 : ℝ) ^ (N1 : ℝ) ≤ mD ^ (N1 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hN1_le_mD (Nat.cast_nonneg _)
        _ ≤ mD ^ (b + 2) := Real.rpow_le_rpow_of_exponent_le hmD_ge1 hN1_le_exp
    linarith
  have hg2_le : Real.Gamma ((n : ℝ) / 2 + b) ≤ 4 * mD ^ ((n : ℝ) + b + 2) := by
    have h1 : Real.Gamma ((n : ℝ) / 2 + b) ≤ (2 / (1 / 2 : ℝ)) * (N2 : ℝ) ^ N2 :=
      gamma_le_two_div_mul_pow (by norm_num) (by linarith) hN2_ge
    norm_num at h1
    have h2 : (N2 : ℝ) ^ N2 ≤ mD ^ ((n : ℝ) + b + 2) := by
      rw [← Real.rpow_natCast]
      calc
        (N2 : ℝ) ^ (N2 : ℝ) ≤ mD ^ (N2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hN2_le_mD (Nat.cast_nonneg _)
        _ ≤ mD ^ ((n : ℝ) + b + 2) := Real.rpow_le_rpow_of_exponent_le hmD_ge1 hN2_le_exp
    linarith
  have hg_prod :
      Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b) ≤
        8 * mD ^ (n + 5) * (mD ^ q) ^ m := by
    have hmul := mul_le_mul hg1_le hg2_le hg2_pos.le (by positivity)
    have hpow_add : mD ^ (b + 2) * mD ^ ((n : ℝ) + b + 2) = mD ^ ((n : ℝ) + 4 + 2 * b) := by
      rw [← Real.rpow_add (by linarith : 0 < mD)]
      congr 1; ring
    have h2b : 2 * b = q * (m : ℝ) := by dsimp [b]; ring
    have hsplit : mD ^ ((n : ℝ) + 4 + 2 * b) = mD ^ ((n : ℝ) + 4) * (mD ^ q) ^ m := by
      rw [h2b, Real.rpow_add (by linarith : 0 < mD), ← Real.rpow_natCast (mD ^ q) m,
        ← Real.rpow_mul (by linarith : 0 ≤ mD)]
    have hle5 : mD ^ ((n : ℝ) + 4) ≤ mD ^ (n + 5) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hmD_ge1 ?_
      push_cast; linarith
    calc
      Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b)
          ≤ 2 * mD ^ (b + 2) * (4 * mD ^ ((n : ℝ) + b + 2)) := hmul
      _ = 8 * (mD ^ (b + 2) * mD ^ ((n : ℝ) + b + 2)) := by ring
      _ = 8 * (mD ^ ((n : ℝ) + 4) * (mD ^ q) ^ m) := by rw [hpow_add, hsplit]
      _ ≤ 8 * (mD ^ (n + 5) * (mD ^ q) ^ m) := by gcongr
      _ = 8 * mD ^ (n + 5) * (mD ^ q) ^ m := by ring
  have hmin_pos : (0 : ℝ) < min (r₀ ^ 2) 1 := lt_min (sq_pos_of_pos hr₀) zero_lt_one
  have hr_split : r ^ ((n : ℝ) + 2 * b) = r ^ (n : ℝ) * (r ^ 2) ^ b := by
    rw [Real.rpow_add hrpos, ← Real.rpow_natCast r 2, ← Real.rpow_mul hrpos.le]
    norm_num
  have hrn_ge : r₀ ^ (n : ℝ) ≤ r ^ (n : ℝ) :=
    Real.rpow_le_rpow hr₀.le hr (Nat.cast_nonneg n)
  have h4r_le : (4 : ℝ) ^ b / (r ^ 2) ^ b ≤ ((4 / min (r₀ ^ 2) 1) ^ (q / 2)) ^ m := by
    have hr2_ge : min (r₀ ^ 2) 1 ≤ r ^ 2 := le_trans (min_le_left _ _) (by nlinarith)
    have hdiv_le : (4 : ℝ) / r ^ 2 ≤ 4 / min (r₀ ^ 2) 1 :=
      div_le_div_of_nonneg_left (by norm_num) hmin_pos hr2_ge
    rw [← Real.div_rpow (by norm_num) (sq_nonneg r)]
    have hpow_le : (4 / r ^ 2) ^ b ≤ (4 / min (r₀ ^ 2) 1) ^ b :=
      Real.rpow_le_rpow (by positivity) hdiv_le hb_pos.le
    have hbm_eq : (4 / min (r₀ ^ 2) 1) ^ b = ((4 / min (r₀ ^ 2) 1) ^ (q / 2)) ^ m := by
      rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (by positivity)]
      congr 1; dsimp [b]; ring
    rwa [← hbm_eq]
  have hfac_inv : ((m.factorial : ℝ))⁻¹ ≤ (Real.exp 1 / (m : ℝ)) ^ m := by
    have hfac_ge := div_exp_pow_le_factorial m
    have hpos_lhs : 0 < ((m : ℝ) / Real.exp 1) ^ m := by positivity
    have h1 := inv_anti₀ hpos_lhs hfac_ge
    rwa [← inv_pow, inv_div] at h1
  have hcomb :
      Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b) * 4 ^ b /
          (Real.pi ^ ((n : ℝ) / 2 + 1) * (m.factorial : ℝ) * r ^ ((n : ℝ) + 2 * b)) *
          (max M 1) ^ m ≤
        8 / (Real.pi ^ ((n : ℝ) / 2 + 1) * r₀ ^ (n : ℝ)) * mD ^ (n + 5 + 0) *
          (Real.exp 1 * max M 1 * (4 / min (r₀ ^ 2) 1) ^ (q / 2) * mD ^ q / (m : ℝ)) ^ m := by
    rw [hr_split, Nat.add_zero]
    have hrew :
        Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b) * 4 ^ b /
            (Real.pi ^ ((n : ℝ) / 2 + 1) * (m.factorial : ℝ) * (r ^ (n : ℝ) * (r ^ 2) ^ b)) *
            (max M 1) ^ m =
          (Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b)) *
            ((4 : ℝ) ^ b / (r ^ 2) ^ b) * ((m.factorial : ℝ))⁻¹ *
            (Real.pi ^ ((n : ℝ) / 2 + 1) * r ^ (n : ℝ))⁻¹ * (max M 1) ^ m := by
      field_simp
    rw [hrew]
    have hpi_r_inv : (Real.pi ^ ((n : ℝ) / 2 + 1) * r ^ (n : ℝ))⁻¹ ≤
        (Real.pi ^ ((n : ℝ) / 2 + 1) * r₀ ^ (n : ℝ))⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      gcongr
    calc
      (Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b)) *
            ((4 : ℝ) ^ b / (r ^ 2) ^ b) * ((m.factorial : ℝ))⁻¹ *
            (Real.pi ^ ((n : ℝ) / 2 + 1) * r ^ (n : ℝ))⁻¹ * (max M 1) ^ m
          ≤ (8 * mD ^ (n + 5) * (mD ^ q) ^ m) *
              (((4 / min (r₀ ^ 2) 1) ^ (q / 2)) ^ m) *
              ((Real.exp 1 / (m : ℝ)) ^ m) *
              (Real.pi ^ ((n : ℝ) / 2 + 1) * r₀ ^ (n : ℝ))⁻¹ * (max M 1) ^ m := by
            gcongr
      _ = 8 / (Real.pi ^ ((n : ℝ) / 2 + 1) * r₀ ^ (n : ℝ)) * mD ^ (n + 5) *
            (Real.exp 1 * max M 1 * (4 / min (r₀ ^ 2) 1) ^ (q / 2) * mD ^ q / (m : ℝ)) ^ m := by
            have hpow_comb :
                (mD ^ q) ^ m * ((4 / min (r₀ ^ 2) 1) ^ (q / 2)) ^ m *
                  (Real.exp 1 / (m : ℝ)) ^ m * (max M 1) ^ m =
                  (Real.exp 1 * max M 1 * (4 / min (r₀ ^ 2) 1) ^ (q / 2) * mD ^ q / (m : ℝ)) ^ m := by
              rw [← mul_pow, ← mul_pow, ← mul_pow]
              congr 1; ring
            calc
              8 * mD ^ (n + 5) * (mD ^ q) ^ m * ((4 / min (r₀ ^ 2) 1) ^ (q / 2)) ^ m *
                  (Real.exp 1 / (m : ℝ)) ^ m *
                  (Real.pi ^ ((n : ℝ) / 2 + 1) * r₀ ^ (n : ℝ))⁻¹ * (max M 1) ^ m
                  = 8 * (Real.pi ^ ((n : ℝ) / 2 + 1) * r₀ ^ (n : ℝ))⁻¹ * mD ^ (n + 5) *
                      ((mD ^ q) ^ m * ((4 / min (r₀ ^ 2) 1) ^ (q / 2)) ^ m *
                        (Real.exp 1 / (m : ℝ)) ^ m * (max M 1) ^ m) := by ring
              _ = 8 / (Real.pi ^ ((n : ℝ) / 2 + 1) * r₀ ^ (n : ℝ)) * mD ^ (n + 5) *
                    (Real.exp 1 * max M 1 * (4 / min (r₀ ^ 2) 1) ^ (q / 2) * mD ^ q / (m : ℝ)) ^ m := by
                    rw [hpow_comb]; ring
  exact habs_le.trans hcomb

lemma summable_radialTermBelow {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Summable (fun k : ℕ => radialTermBelow n q z r (k + 1)) := by
  refine Summable.of_norm_bounded (summable_radialBelowMajorant n ‖z‖ hq0 hq1 hr 0) ?_
  intro k
  exact norm_radialTermBelow_le hn hq0 hq1 hr le_rfl le_rfl (k + 1) (Nat.succ_pos k)

/-! ### Uniform majorant and summability for `radialTermAbove` (`1 < q`) -/

noncomputable def radialAboveTailMajorant (n : ℕ) (q δ R : ℝ) (P_extra : ℕ) (k : ℕ) : ℝ :=
  let D : ℝ := (n : ℝ) / q + 4
  let A : ℝ := 2 * Real.exp 1 * Real.sqrt (max (R ^ 2 / 4) 1) * (1 / min δ 1) ^ (1 / q)
  let c : ℝ := 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q)
  let C : ℝ := 2 * c * q * (1 / min δ 1) ^ ((n : ℝ) / q)
  C * ((2 * k : ℝ) + D) ^ (n + 3 + P_extra) *
    (A * ((2 * k : ℝ) + D) ^ (1 / q) / (2 * k : ℝ)) ^ (2 * k)

lemma summable_radialAboveTailMajorant (n : ℕ) {q δ : ℝ} (R : ℝ) (hq1 : 1 < q) (hδ : 0 < δ)
    (P_extra : ℕ) :
    Summable (fun k : ℕ => radialAboveTailMajorant n q δ R P_extra k) := by
  have hq0 : 0 < q := by linarith
  have hθ0 : 0 ≤ 1 / q := by positivity
  have hθ1 : 1 / q < 1 := (div_lt_one hq0).mpr hq1
  have hmin_pos : (0 : ℝ) < min δ 1 := lt_min hδ zero_lt_one
  have h1 : Summable (fun m : ℕ =>
      let D : ℝ := (n : ℝ) / q + 4
      let A : ℝ := 2 * Real.exp 1 * Real.sqrt (max (R ^ 2 / 4) 1) * (1 / min δ 1) ^ (1 / q)
      let c : ℝ := 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q)
      let C : ℝ := 2 * c * q * (1 / min δ 1) ^ ((n : ℝ) / q)
      C * ((m : ℝ) + D) ^ (n + 3 + P_extra) * (A * ((m : ℝ) + D) ^ (1 / q) / (m : ℝ)) ^ m) := by
    refine summable_poly_mul_superexp hθ0 hθ1 ?_ ?_ ?_ (n + 3 + P_extra)
    · positivity
    · positivity
    · positivity
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp at h; omega
  have hcomp := h1.comp_injective hinj
  simpa [radialAboveTailMajorant, Function.comp_def, Nat.cast_mul, Nat.cast_ofNat] using hcomp

lemma norm_radialTermAbove_le_tail {n : ℕ} (hn : 0 < n) {q δ R r : ℝ} (hq1 : 1 < q)
    (hδ : 0 < δ) (hr0 : 0 ≤ r) (hrR : r ≤ R) {z : ℂ} (hz : δ ≤ ‖z‖)
    {k : ℕ} (hk : 3 ≤ k) :
    ‖radialTermAbove n q z r k‖ ≤ radialAboveTailMajorant n q δ R 0 k := by
  have hq0 : 0 < q := by linarith
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hδ hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hmin_pos : (0 : ℝ) < min δ 1 := lt_min hδ zero_lt_one
  have hmin_le : min δ 1 ≤ ‖z‖ := le_trans (min_le_left _ _) hz
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hk)
  unfold radialTermAbove radialAboveTailMajorant
  set a : ℝ := ((n : ℝ) + 2 * (k : ℝ)) / q with ha_def
  set c : ℝ := 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q)
  set D : ℝ := (n : ℝ) / q + 4
  set mD : ℝ := (2 * (k : ℝ)) + D
  have hmD_ge1 : (1 : ℝ) ≤ mD := by
    dsimp [mD, D]
    have : (0 : ℝ) ≤ (n : ℝ) / q := by positivity
    linarith
  have hc_pos : 0 < c := by positivity
  have ha_ge : 1 / q ≤ a := by
    dsimp [a]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    linarith
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_ge
  have hg_a_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha_pos
  have hg_den_pos : 0 < Real.Gamma ((n : ℝ) / 2 + (k : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_neg_real hz_ne a, Nat.add_zero]
  have habs :
      |c * (-r ^ 2 / 4) ^ k * Real.Gamma a /
          ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ)))| =
        c * (r ^ 2 / 4) ^ k * Real.Gamma a /
          ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ))) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ))),
      abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_pos hg_a_pos, abs_pow]
    congr 2
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
  rw [habs]
  have hz_bound :
      ‖z‖ ^ (-a) ≤ (1 / min δ 1) ^ ((n : ℝ) / q) * ((1 / min δ 1) ^ (1 / q)) ^ (2 * k) := by
    rw [Real.rpow_neg hz_pos.le, ← Real.inv_rpow hz_pos.le]
    have h1 : ‖z‖⁻¹ ≤ 1 / min δ 1 := by
      rw [one_div]; exact inv_anti₀ hmin_pos hmin_le
    have h2 : (‖z‖⁻¹) ^ a ≤ (1 / min δ 1) ^ a :=
      Real.rpow_le_rpow (by positivity) h1 ha_pos.le
    have h3 : (1 / min δ 1) ^ a =
        (1 / min δ 1) ^ ((n : ℝ) / q) * ((1 / min δ 1) ^ (1 / q)) ^ (2 * k) := by
      have ha_split : a = (n : ℝ) / q + (1 / q) * ((2 * k : ℕ) : ℝ) := by
        dsimp [a]; push_cast; ring
      rw [ha_split, Real.rpow_add (by positivity), ← Real.rpow_natCast _ (2 * k),
        ← Real.rpow_mul (by positivity)]
    rwa [← h3]
  have hr_bound : (r ^ 2 / 4) ^ k ≤ (Real.sqrt (max (R ^ 2 / 4) 1)) ^ (2 * k) := by
    have hr2 : r ^ 2 / 4 ≤ max (R ^ 2 / 4) 1 := by
      refine le_trans ?_ (le_max_left _ _)
      have : r ^ 2 ≤ R ^ 2 := by nlinarith
      linarith
    have hsq : (Real.sqrt (max (R ^ 2 / 4) 1)) ^ (2 * k) = (max (R ^ 2 / 4) 1) ^ k := by
      rw [pow_mul, Real.sq_sqrt (le_trans zero_le_one (le_max_right _ _))]
    rw [hsq]
    exact pow_le_pow_left₀ (by positivity) hr2 k
  set N : ℕ := Nat.ceil (a + 1)
  have hN_ge : a + 1 ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ a + 2 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ a + 1)
    linarith
  have hN_le_mD : (N : ℝ) ≤ mD := by
    have h1 : (2 * (k : ℝ)) / q ≤ 2 * (k : ℝ) := div_le_self (by positivity) hq1.le
    have h2 : a = (n : ℝ) / q + (2 * (k : ℝ)) / q := by dsimp [a]; ring
    dsimp [mD, D]; linarith
  have hg_a_le : Real.Gamma a ≤ (2 * q) * mD ^ (n + 2) * (mD ^ (1 / q)) ^ (2 * k) := by
    have h1 : Real.Gamma a ≤ (2 / (1 / q)) * (N : ℝ) ^ N :=
      gamma_le_two_div_mul_pow (by positivity) ha_ge hN_ge
    have h2q : 2 / (1 / q) = 2 * q := by field_simp
    rw [h2q] at h1
    have hpow : (N : ℝ) ^ N ≤ mD ^ (n + 2) * (mD ^ (1 / q)) ^ (2 * k) := by
      rw [← Real.rpow_natCast]
      have hstep1 : (N : ℝ) ^ (N : ℝ) ≤ mD ^ (a + 2) :=
        le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le_mD (Nat.cast_nonneg _))
          (Real.rpow_le_rpow_of_exponent_le hmD_ge1 hN_le)
      have ha2 : a + 2 = ((n : ℝ) / q + 2) + (1 / q) * ((2 * k : ℕ) : ℝ) := by
        dsimp [a]; push_cast; ring
      have hsplit : mD ^ (a + 2) = mD ^ ((n : ℝ) / q + 2) * (mD ^ (1 / q)) ^ (2 * k) := by
        rw [ha2, Real.rpow_add (by linarith : 0 < mD), ← Real.rpow_natCast (mD ^ (1 / q)) (2 * k),
          ← Real.rpow_mul (by linarith : 0 ≤ mD)]
      have hnq : (n : ℝ) / q + 2 ≤ ((n + 2 : ℕ) : ℝ) := by
        have : (n : ℝ) / q ≤ (n : ℝ) := div_le_self (Nat.cast_nonneg n) hq1.le
        push_cast; linarith
      have hstep2 : mD ^ ((n : ℝ) / q + 2) ≤ mD ^ (n + 2) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hmD_ge1 hnq
      calc
        (N : ℝ) ^ (N : ℝ) ≤ mD ^ (a + 2) := hstep1
        _ = mD ^ ((n : ℝ) / q + 2) * (mD ^ (1 / q)) ^ (2 * k) := hsplit
        _ ≤ mD ^ (n + 2) * (mD ^ (1 / q)) ^ (2 * k) := by gcongr
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 2 * q)
    linarith
  have hdenom_inv :
      ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ)))⁻¹ ≤
        mD * (2 * Real.exp 1 / (2 * (k : ℝ))) ^ (2 * k) := by
    have hkm1 : 2 ≤ k - 1 := by omega
    have hkm1_le : ((k - 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) / 2 + (k : ℝ) := by
      have hk1 : 1 ≤ k := by omega
      rw [Nat.cast_sub hk1]; push_cast; linarith
    have hg_low : (((k - 1).factorial : ℝ) / 2) ≤ Real.Gamma ((n : ℝ) / 2 + (k : ℝ)) :=
      half_factorial_le_gamma hkm1 hkm1_le
    have hk_fac : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
      have hk_ne : k ≠ 0 := by omega
      have := Nat.mul_factorial_pred hk_ne
      exact_mod_cast this
    have hprod_low : (k.factorial : ℝ) ^ 2 / (2 * (k : ℝ)) ≤
        (k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ)) := by
      have h1 : (k.factorial : ℝ) * (((k - 1).factorial : ℝ) / 2) =
          (k.factorial : ℝ) ^ 2 / (2 * (k : ℝ)) := by
        have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        field_simp [hk_ne]
        nlinarith [hk_fac]
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hg_low hfac_pos.le
    have hpow_low : ((2 * (k : ℝ)) / (2 * Real.exp 1)) ^ (2 * k) / (2 * (k : ℝ)) ≤
        (k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ)) := by
      have h2k : ((2 * (k : ℝ)) / (2 * Real.exp 1)) ^ (2 * k) =
          (((k : ℝ) / Real.exp 1) ^ k) ^ 2 := by
        rw [show (2 * (k : ℝ)) / (2 * Real.exp 1) = (k : ℝ) / Real.exp 1 by field_simp,
          mul_comm 2 k, pow_mul]
      have hfac_ge := div_exp_pow_le_factorial k
      have hsq_le : (((k : ℝ) / Real.exp 1) ^ k) ^ 2 ≤ (k.factorial : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hfac_ge 2
      rw [h2k]
      exact le_trans (div_le_div_of_nonneg_right hsq_le (by positivity)) hprod_low
    have hinv1 := inv_anti₀ (by positivity : 0 < ((2 * (k : ℝ)) / (2 * Real.exp 1)) ^ (2 * k) / (2 * (k : ℝ)))
      hpow_low
    have hinv_eq :
        (((2 * (k : ℝ)) / (2 * Real.exp 1)) ^ (2 * k) / (2 * (k : ℝ)))⁻¹ =
          2 * (k : ℝ) * (2 * Real.exp 1 / (2 * (k : ℝ))) ^ (2 * k) := by
      rw [inv_div, div_pow, div_div_eq_mul_div, mul_div_assoc, ← div_pow]
    rw [hinv_eq] at hinv1
    have h2k_le_mD : 2 * (k : ℝ) ≤ mD := by
      dsimp [mD, D]
      have : (0 : ℝ) ≤ (n : ℝ) / q := by positivity
      linarith
    calc
      ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ)))⁻¹
          ≤ 2 * (k : ℝ) * (2 * Real.exp 1 / (2 * (k : ℝ))) ^ (2 * k) := hinv1
      _ ≤ mD * (2 * Real.exp 1 / (2 * (k : ℝ))) ^ (2 * k) := by gcongr
  -- Combine all pieces
  have hrew :
      c * (r ^ 2 / 4) ^ k * Real.Gamma a /
          ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ))) * ‖z‖ ^ (-a) =
        c * (r ^ 2 / 4) ^ k * Real.Gamma a *
          ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ)))⁻¹ * ‖z‖ ^ (-a) := by
    ring
  rw [hrew]
  calc
    c * (r ^ 2 / 4) ^ k * Real.Gamma a *
          ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ)))⁻¹ * ‖z‖ ^ (-a)
        ≤ c * ((Real.sqrt (max (R ^ 2 / 4) 1)) ^ (2 * k)) *
            ((2 * q) * mD ^ (n + 2) * (mD ^ (1 / q)) ^ (2 * k)) *
            (mD * (2 * Real.exp 1 / (2 * (k : ℝ))) ^ (2 * k)) *
            ((1 / min δ 1) ^ ((n : ℝ) / q) * ((1 / min δ 1) ^ (1 / q)) ^ (2 * k)) := by
          gcongr
    _ = 2 * c * q * (1 / min δ 1) ^ ((n : ℝ) / q) * mD ^ (n + 3) *
          (2 * Real.exp 1 * Real.sqrt (max (R ^ 2 / 4) 1) * (1 / min δ 1) ^ (1 / q) *
            mD ^ (1 / q) / (2 * (k : ℝ))) ^ (2 * k) := by
          have hmD_pow : mD ^ (n + 2) * mD = mD ^ (n + 3) := by rw [← pow_succ]
          have hpow_comb :
              (Real.sqrt (max (R ^ 2 / 4) 1)) ^ (2 * k) *
                (mD ^ (1 / q)) ^ (2 * k) *
                (2 * Real.exp 1 / (2 * (k : ℝ))) ^ (2 * k) *
                ((1 / min δ 1) ^ (1 / q)) ^ (2 * k) =
                (2 * Real.exp 1 * Real.sqrt (max (R ^ 2 / 4) 1) * (1 / min δ 1) ^ (1 / q) *
                  mD ^ (1 / q) / (2 * (k : ℝ))) ^ (2 * k) := by
            rw [← mul_pow, ← mul_pow, ← mul_pow]
            congr 1; ring
          calc
            c * (Real.sqrt (max (R ^ 2 / 4) 1)) ^ (2 * k) *
                (2 * q * mD ^ (n + 2) * (mD ^ (1 / q)) ^ (2 * k)) *
                (mD * (2 * Real.exp 1 / (2 * (k : ℝ))) ^ (2 * k)) *
                ((1 / min δ 1) ^ ((n : ℝ) / q) * ((1 / min δ 1) ^ (1 / q)) ^ (2 * k))
                = 2 * c * q * (1 / min δ 1) ^ ((n : ℝ) / q) * (mD ^ (n + 2) * mD) *
                    ((Real.sqrt (max (R ^ 2 / 4) 1)) ^ (2 * k) *
                      (mD ^ (1 / q)) ^ (2 * k) *
                      (2 * Real.exp 1 / (2 * (k : ℝ))) ^ (2 * k) *
                      ((1 / min δ 1) ^ (1 / q)) ^ (2 * k)) := by ring
            _ = 2 * c * q * (1 / min δ 1) ^ ((n : ℝ) / q) * mD ^ (n + 3) *
                  (2 * Real.exp 1 * Real.sqrt (max (R ^ 2 / 4) 1) * (1 / min δ 1) ^ (1 / q) *
                    mD ^ (1 / q) / (2 * (k : ℝ))) ^ (2 * k) := by rw [hmD_pow, hpow_comb]

noncomputable def radialAboveUniformMajorant (n : ℕ) (q δ R : ℝ) (k : ℕ) : ℝ :=
  if k < 3 then
    let a : ℝ := ((n : ℝ) + 2 * (k : ℝ)) / q
    let c : ℝ := 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q)
    c * (max (R ^ 2 / 4) 1) ^ k * Real.Gamma a /
      ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ))) * (1 / min δ 1) ^ a
  else
    radialAboveTailMajorant n q δ R 0 k

lemma summable_radialAboveUniformMajorant (n : ℕ) {q δ : ℝ} (R : ℝ) (hq1 : 1 < q) (hδ : 0 < δ) :
    Summable (radialAboveUniformMajorant n q δ R) := by
  refine (summable_radialAboveTailMajorant n R hq1 hδ 0).congr_cofinite ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 3] with k hk
  simp [radialAboveUniformMajorant, Nat.not_lt.mpr hk]

lemma norm_radialTermAbove_le {n : ℕ} (hn : 0 < n) {q δ R r : ℝ} (hq1 : 1 < q)
    (hδ : 0 < δ) (hr0 : 0 ≤ r) (hrR : r ≤ R) {z : ℂ} (hz : δ ≤ ‖z‖) (k : ℕ) :
    ‖radialTermAbove n q z r k‖ ≤ radialAboveUniformMajorant n q δ R k := by
  by_cases hk : k < 3
  · simp only [radialAboveUniformMajorant, hk, ite_true]
    have hq0 : 0 < q := by linarith
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hδ hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hmin_pos : (0 : ℝ) < min δ 1 := lt_min hδ zero_lt_one
    have hmin_le : min δ 1 ≤ ‖z‖ := le_trans (min_le_left _ _) hz
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    unfold radialTermAbove
    set a : ℝ := ((n : ℝ) + 2 * (k : ℝ)) / q
    set c : ℝ := 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q)
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hc_pos : 0 < c := by positivity
    have hg_a_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha_pos
    have hg_den_pos : 0 < Real.Gamma ((n : ℝ) / 2 + (k : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_neg_real hz_ne a]
    have habs :
        |c * (-r ^ 2 / 4) ^ k * Real.Gamma a /
            ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ)))| =
          c * (r ^ 2 / 4) ^ k * Real.Gamma a /
            ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ))) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ))),
        abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_pos hg_a_pos, abs_pow]
      congr 2
      rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
    rw [habs]
    have hr2 : r ^ 2 / 4 ≤ max (R ^ 2 / 4) 1 := by
      refine le_trans ?_ (le_max_left _ _)
      have : r ^ 2 ≤ R ^ 2 := by nlinarith
      linarith
    have hz_le : ‖z‖ ^ (-a) ≤ (1 / min δ 1) ^ a := by
      rw [Real.rpow_neg hz_pos.le, ← Real.inv_rpow hz_pos.le]
      refine Real.rpow_le_rpow (by positivity) ?_ ha_pos.le
      rw [one_div]; exact inv_anti₀ hmin_pos hmin_le
    gcongr
  · simp only [radialAboveUniformMajorant, hk, ite_false]
    exact norm_radialTermAbove_le_tail hn hq1 hδ hr0 hrR hz (Nat.not_lt.mp hk)

lemma summable_radialTermAbove {n : ℕ} (hn : 0 < n) {q : ℝ} (hq1 : 1 < q)
    {z : ℂ} (hz : z ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun k : ℕ => radialTermAbove n q z r k) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine Summable.of_norm_bounded (summable_radialAboveUniformMajorant n r hq1 hz_pos) ?_
  intro k
  exact norm_radialTermAbove_le hn hq1 hz_pos hr le_rfl le_rfl k

/-! ### Derivative majorants for holomorphic differentiation under the sum -/

lemma summable_radialBelow_deriv_majorant {n : ℕ} (hn : 0 < n) {q : ℝ} (M : ℝ) {r₀ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hr₀ : 0 < r₀) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * radialBelowMajorant n q M r₀ 0 (k + 1)) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (summable_radialBelowMajorant n M hq0 hq1 hr₀ 1)
  · unfold radialBelowMajorant
    have : (0 : ℝ) < min (r₀ ^ 2) 1 := lt_min (sq_pos_of_pos hr₀) zero_lt_one
    positivity
  · unfold radialBelowMajorant
    set D : ℝ := (n : ℝ) + 4
    set m : ℕ := k + 1
    set mD : ℝ := (m : ℝ) + D
    have hle : (m : ℝ) ≤ mD := by dsimp [mD, D]; linarith
    have hpow : mD * mD ^ (n + 5 + 0) = mD ^ (n + 5 + 1) := by
      rw [Nat.add_zero, ← pow_succ']
    have hmin_pos : (0 : ℝ) < min (r₀ ^ 2) 1 := lt_min (sq_pos_of_pos hr₀) zero_lt_one
    have hrest_nn : 0 ≤ 8 / (Real.pi ^ ((n : ℝ) / 2 + 1) * r₀ ^ (n : ℝ)) *
        (Real.exp 1 * max M 1 * (4 / min (r₀ ^ 2) 1) ^ (q / 2) * mD ^ q / (m : ℝ)) ^ m := by
      positivity
    calc
      (m : ℝ) * (8 / (Real.pi ^ ((n : ℝ) / 2 + 1) * r₀ ^ (n : ℝ)) * mD ^ (n + 5 + 0) *
          (Real.exp 1 * max M 1 * (4 / min (r₀ ^ 2) 1) ^ (q / 2) * mD ^ q / (m : ℝ)) ^ m)
          ≤ mD * (8 / (Real.pi ^ ((n : ℝ) / 2 + 1) * r₀ ^ (n : ℝ)) * mD ^ (n + 5 + 0) *
              (Real.exp 1 * max M 1 * (4 / min (r₀ ^ 2) 1) ^ (q / 2) * mD ^ q / (m : ℝ)) ^ m) := by
            gcongr
      _ = 8 / (Real.pi ^ ((n : ℝ) / 2 + 1) * r₀ ^ (n : ℝ)) * (mD * mD ^ (n + 5 + 0)) *
            (Real.exp 1 * max M 1 * (4 / min (r₀ ^ 2) 1) ^ (q / 2) * mD ^ q / (m : ℝ)) ^ m := by
            ring
      _ = 8 / (Real.pi ^ ((n : ℝ) / 2 + 1) * r₀ ^ (n : ℝ)) * mD ^ (n + 5 + 1) *
            (Real.exp 1 * max M 1 * (4 / min (r₀ ^ 2) 1) ^ (q / 2) * mD ^ q / (m : ℝ)) ^ m := by
            rw [hpow]

lemma summable_radialAbove_deriv_majorant (n : ℕ) {q δ : ℝ} (R : ℝ) (hq1 : 1 < q) (hδ : 0 < δ) :
    Summable (fun k : ℕ =>
      (((n : ℝ) + 2 * (k : ℝ)) / q / δ) * radialAboveUniformMajorant n q δ R k) := by
  have hq0 : 0 < q := by linarith
  have hmin_pos : (0 : ℝ) < min δ 1 := lt_min hδ zero_lt_one
  refine Summable.of_norm_bounded_eventually
    (g := fun k : ℕ => (1 / δ) * radialAboveTailMajorant n q δ R 1 k)
    ((summable_radialAboveTailMajorant n R hq1 hδ 1).mul_left (1 / δ)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 3] with k hk
  have hnotlt : ¬ k < 3 := Nat.not_lt.mpr hk
  simp only [radialAboveUniformMajorant, hnotlt, ite_false]
  unfold radialAboveTailMajorant
  set D : ℝ := (n : ℝ) / q + 4
  set mD : ℝ := (2 * (k : ℝ)) + D
  have hnn : 0 ≤ (((n : ℝ) + 2 * (k : ℝ)) / q / δ) *
      (2 * (2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q)) * q * (1 / min δ 1) ^ ((n : ℝ) / q) *
        mD ^ (n + 3 + 0) *
        (2 * Real.exp 1 * Real.sqrt (max (R ^ 2 / 4) 1) * (1 / min δ 1) ^ (1 / q) *
          mD ^ (1 / q) / (2 * (k : ℝ))) ^ (2 * k)) := by
    positivity
  rw [Real.norm_of_nonneg hnn]
  have ha_le_mD : ((n : ℝ) + 2 * (k : ℝ)) / q ≤ mD := by
    have h1 : (2 * (k : ℝ)) / q ≤ 2 * (k : ℝ) := div_le_self (by positivity) hq1.le
    have h2 : ((n : ℝ) + 2 * (k : ℝ)) / q = (n : ℝ) / q + (2 * (k : ℝ)) / q := add_div _ _ _
    dsimp [mD, D]; linarith
  have hpow : mD * mD ^ (n + 3 + 0) = mD ^ (n + 3 + 1) := by
    rw [Nat.add_zero, ← pow_succ']
  calc
    (((n : ℝ) + 2 * (k : ℝ)) / q / δ) *
        (2 * (2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q)) * q * (1 / min δ 1) ^ ((n : ℝ) / q) *
          mD ^ (n + 3 + 0) *
          (2 * Real.exp 1 * Real.sqrt (max (R ^ 2 / 4) 1) * (1 / min δ 1) ^ (1 / q) *
            mD ^ (1 / q) / (2 * (k : ℝ))) ^ (2 * k))
        ≤ (mD / δ) *
          (2 * (2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q)) * q * (1 / min δ 1) ^ ((n : ℝ) / q) *
            mD ^ (n + 3 + 0) *
            (2 * Real.exp 1 * Real.sqrt (max (R ^ 2 / 4) 1) * (1 / min δ 1) ^ (1 / q) *
              mD ^ (1 / q) / (2 * (k : ℝ))) ^ (2 * k)) := by
          gcongr
    _ = 1 / δ *
          (2 * (2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q)) * q * (1 / min δ 1) ^ ((n : ℝ) / q) *
            (mD * mD ^ (n + 3 + 0)) *
            (2 * Real.exp 1 * Real.sqrt (max (R ^ 2 / 4) 1) * (1 / min δ 1) ^ (1 / q) *
              mD ^ (1 / q) / (2 * (k : ℝ))) ^ (2 * k)) := by
          ring
    _ = 1 / δ *
          (2 * (2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q)) * q * (1 / min δ 1) ^ ((n : ℝ) / q) *
            mD ^ (n + 3 + 1) *
            (2 * Real.exp 1 * Real.sqrt (max (R ^ 2 / 4) 1) * (1 / min δ 1) ^ (1 / q) *
              mD ^ (1 / q) / (2 * (k : ℝ))) ^ (2 * k)) := by
          rw [hpow]

end Summability

section RadialMoments

open Filter MeasureTheory Set OMA.S_mo_109443
open scoped Topology InnerProductSpace

/-! ### Reusable calculus and symmetry helpers -/

lemma hasDerivAt_const_div (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => c / t) (-(c / x ^ 2)) x := by
  have h := (hasDerivAt_inv hx).const_mul c
  have hfun : (fun t : ℝ => c * t⁻¹) = (fun t : ℝ => c / t) := by
    funext t; rw [div_eq_mul_inv]
  have hval : c * -(x ^ 2)⁻¹ = -(c / x ^ 2) := by ring
  rwa [hfun, hval] at h

lemma integral_Iic_zero_eq_Ioi_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ t in Iic (0 : ℝ), f t = ∫ t in Ioi (0 : ℝ), f (-t) := by
  rw [MeasureTheory.integral_Iic_eq_integral_Iio]
  have himg : (fun t : ℝ => -t) '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioi, mem_Iio]
    constructor
    · rintro ⟨t, ht, rfl⟩; linarith
    · intro hu; exact ⟨-u, by linarith, neg_neg u⟩
  have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := fun t : ℝ => -t) (f' := fun _ => (-1 : ℝ))
    measurableSet_Ioi
    (fun t _ => (hasDerivAt_id t).neg.hasDerivWithinAt)
    (fun _ _ _ _ h => neg_inj.mp h) f
  rw [himg] at hch
  rw [hch]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp

lemma integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal

lemma integrableOn_Iic_zero_of_Ioi_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : IntegrableOn (fun t : ℝ => f (-t)) (Ioi 0) volume) :
    IntegrableOn f (Iic 0) volume := by
  have hIio : IntegrableOn f (Iio 0) volume := by
    have himg : (fun t : ℝ => -t) '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext u; simp only [mem_image, mem_Ioi, mem_Iio]
      constructor
      · rintro ⟨t, ht, rfl⟩; linarith
      · intro hu; exact ⟨-u, by linarith, neg_neg u⟩
    rw [← himg]
    refine (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ioi (0 : ℝ)) (f := fun t : ℝ => -t) (f' := fun _ => (-1 : ℝ))
      measurableSet_Ioi
      (fun t _ => (hasDerivAt_id t).neg.hasDerivWithinAt)
      (fun _ _ _ _ h => neg_inj.mp h) f).mpr ?_
    simpa using hf
  exact hIio.congr_set_ae Iio_ae_eq_Iic.symm

lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℝ}
    (heven : ∀ t : ℝ, f (-t) = f t) (hf : IntegrableOn f (Ioi 0) volume) :
    ∫ t : ℝ, f t = 2 * ∫ t in Ioi (0 : ℝ), f t := by
  have hneg : IntegrableOn f (Iic 0) volume := by
    refine integrableOn_Iic_zero_of_Ioi_neg ?_
    exact hf.congr_fun (fun t _ => (heven t).symm) measurableSet_Ioi
  have hint : Integrable f volume := by
    have hunion := hneg.union hf
    simpa [Iic_union_Ioi, integrableOn_univ] using hunion
  have hsplit := MeasureTheory.integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint
  rw [compl_Ioi, integral_Iic_zero_eq_Ioi_neg] at hsplit
  have hneg_eq : ∫ t in Ioi (0 : ℝ), f (-t) = ∫ t in Ioi (0 : ℝ), f t :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => heven t
  rw [hneg_eq] at hsplit
  linarith

/-! ### Orthogonal invariance via Householder reflections -/

noncomputable def householderLinearMap {n : ℕ} (w : Space n) : Space n →ₗ[ℝ] Space n where
  toFun y := y - ((2 * ⟪y, w⟫_ℝ) / ‖w‖ ^ 2) • w
  map_add' x y := by
    rw [inner_add_left]
    have h : 2 * (⟪x, w⟫_ℝ + ⟪y, w⟫_ℝ) / ‖w‖ ^ 2 =
        (2 * ⟪x, w⟫_ℝ) / ‖w‖ ^ 2 + (2 * ⟪y, w⟫_ℝ) / ‖w‖ ^ 2 := by ring
    rw [h, add_smul]
    abel
  map_smul' c x := by
    simp only [RingHom.id_apply, inner_smul_left, RCLike.conj_to_real]
    have h : 2 * (c * ⟪x, w⟫_ℝ) / ‖w‖ ^ 2 = c * ((2 * ⟪x, w⟫_ℝ) / ‖w‖ ^ 2) := by ring
    rw [h, mul_smul, smul_sub]

lemma householder_invol {n : ℕ} {w : Space n} (hw : w ≠ 0) (y : Space n) :
    householderLinearMap w (householderLinearMap w y) = y := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hww : ⟪w, w⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  simp only [householderLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hww]
  have hcoeff : 2 * (⟪y, w⟫_ℝ - 2 * ⟪y, w⟫_ℝ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
      -(2 * ⟪y, w⟫_ℝ / ‖w‖ ^ 2) := by
    field_simp [hw2]; ring
  rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

lemma householder_norm {n : ℕ} {w : Space n} (hw : w ≠ 0) (y : Space n) :
    ‖householderLinearMap w y‖ = ‖y‖ := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hww : ⟪w, w⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
  have hsq : ‖householderLinearMap w y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [householderLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm w y, hww]
    field_simp [hw2]; ring
  nlinarith [norm_nonneg (householderLinearMap w y), norm_nonneg y]

noncomputable def householderEquiv {n : ℕ} {w : Space n} (hw : w ≠ 0) :
    Space n ≃ₗᵢ[ℝ] Space n where
  toFun := householderLinearMap w
  map_add' := (householderLinearMap w).map_add'
  map_smul' := (householderLinearMap w).map_smul'
  invFun := householderLinearMap w
  left_inv := householder_invol hw
  right_inv := householder_invol hw
  norm_map' := householder_norm hw

lemma householderEquiv_apply {n : ℕ} {w : Space n} (hw : w ≠ 0) (y : Space n) :
    householderEquiv hw y = householderLinearMap w y := rfl

lemma exists_isometry_inner_e0 {n : ℕ} (hn : 0 < n) (x : Space n) :
    ∃ T : Space n ≃ₗᵢ[ℝ] Space n,
      ∀ ξ : Space n, ⟪x, T ξ⟫_ℝ = ‖x‖ * ξ ⟨0, hn⟩ := by
  let e0 : Space n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_inner : ∀ ξ : Space n, ⟪e0, ξ⟫_ℝ = ξ ⟨0, hn⟩ := by
    intro ξ
    rw [real_inner_comm]
    simp [e0, EuclideanSpace.inner_single_right]
  by_cases hx : x = 0
  · refine ⟨LinearIsometryEquiv.refl ℝ (Space n), fun ξ => ?_⟩
    simp [hx]
  · let u : Space n := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hx_eq : x = ‖x‖ • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    by_cases hue : u = e0
    · refine ⟨LinearIsometryEquiv.refl ℝ (Space n), fun ξ => ?_⟩
      change ⟪x, ξ⟫_ℝ = ‖x‖ * ξ ⟨0, hn⟩
      conv_lhs => rw [hx_eq, hue]
      rw [inner_smul_left, RCLike.conj_to_real, he0_inner]
    · have hw : u - e0 ≠ 0 := sub_ne_zero.mpr hue
      refine ⟨householderEquiv hw, fun ξ => ?_⟩
      have hTe0 : householderEquiv hw e0 = u := by
        rw [householderEquiv_apply]
        simp only [householderLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        have hnorm_sq : ‖u - e0‖ ^ 2 = 2 - 2 * ⟪e0, u⟫_ℝ := by
          rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu_norm, he0_norm,
            real_inner_comm u e0]
          ring
        have hnum : 2 * ⟪e0, u - e0⟫_ℝ = -(2 - 2 * ⟪e0, u⟫_ℝ) := by
          rw [inner_sub_right, real_inner_self_eq_norm_sq, he0_norm]
          ring
        have hne : (2 - 2 * ⟪e0, u⟫_ℝ) ≠ 0 := by
          rw [← hnorm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
        rw [hnorm_sq, hnum, neg_div, div_self hne, neg_one_smul, sub_neg_eq_add]
        abel
      have hinner_u : ⟪u, householderEquiv hw ξ⟫_ℝ = ξ ⟨0, hn⟩ := by
        calc
          ⟪u, householderEquiv hw ξ⟫_ℝ
              = ⟪householderEquiv hw e0, householderEquiv hw ξ⟫_ℝ := by rw [hTe0]
          _ = ⟪e0, ξ⟫_ℝ := (householderEquiv hw).inner_map_map e0 ξ
          _ = ξ ⟨0, hn⟩ := he0_inner ξ
      conv_lhs => rw [hx_eq]
      rw [inner_smul_left, RCLike.conj_to_real, hinner_u]

lemma integral_radial_inner_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : 0 < n) (x : Space n) (f : ℝ → ℝ → E) :
    ∫ ξ : Space n, f ‖ξ‖ ⟪x, ξ⟫_ℝ = ∫ ξ : Space n, f ‖ξ‖ (‖x‖ * ξ ⟨0, hn⟩) := by
  obtain ⟨T, hT⟩ := exists_isometry_inner_e0 hn x
  have hmp : MeasurePreserving T volume volume := T.measurePreserving
  have hcomp := hmp.integral_comp' (f := T.toHomeomorph.toMeasurableEquiv)
    (g := fun ξ => f ‖ξ‖ ⟪x, ξ⟫_ℝ)
  rw [← hcomp]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  change f ‖T ξ‖ ⟪x, T ξ⟫_ℝ = f ‖ξ‖ (‖x‖ * ξ ⟨0, hn⟩)
  rw [T.norm_map, hT ξ]

/-! ### Volume-preserving bridge between `Space n` and `Fin n → ℝ` -/

lemma volume_preserving_toLp_fin (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm

lemma integral_space_eq_pi {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space n → E) :
    ∫ ξ : Space n, f ξ = ∫ y : Fin n → ℝ, f (WithLp.toLp 2 y) := by
  have h := (volume_preserving_toLp_fin n).integral_comp' (g := f)
  exact h.symm

lemma lintegral_space_eq_pi {n : ℕ} (f : Space n → ENNReal) :
    ∫⁻ ξ : Space n, f ξ = ∫⁻ y : Fin n → ℝ, f (WithLp.toLp 2 y) := by
  have h := (volume_preserving_toLp_fin n).lintegral_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding f
  exact h.symm

lemma norm_sq_toLp_fin {n : ℕ} (y : Fin n → ℝ) :
    ‖WithLp.toLp 2 y‖ ^ 2 = ∑ i : Fin n, (y i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-! ### 1D Gamma power integral and Gaussian moments -/

lemma integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow {a lam q : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (hq : 0 < q) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-lam * t ^ q)) (Ioi 0) volume := by
  have hg0 : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ (a / q - 1)) (Ioi 0) volume :=
    gamma_integrand_integrable (div_pos ha hq)
  have hcomp_mul : IntegrableOn (fun u : ℝ => Real.exp (-(lam * u)) * (lam * u) ^ (a / q - 1))
      (Ioi 0) volume :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (f := fun v : ℝ => Real.exp (-v) * v ^ (a / q - 1)) 0 hlam).mpr
      (by simpa [mul_zero] using hg0)
  have hgam_lam : IntegrableOn (fun u : ℝ => u ^ (a / q - 1) * Real.exp (-lam * u)) (Ioi 0) volume := by
    have hsm : IntegrableOn (fun u : ℝ =>
        lam ^ (-(a / q - 1)) * (Real.exp (-(lam * u)) * (lam * u) ^ (a / q - 1))) (Ioi 0) volume :=
      hcomp_mul.const_mul (lam ^ (-(a / q - 1)))
    refine hsm.congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp only [mem_Ioi] at hu
    dsimp only
    rw [Real.mul_rpow hlam.le hu.le]
    have hc : lam ^ (-(a / q - 1)) * lam ^ (a / q - 1) = 1 := by
      rw [← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero]
    calc
      lam ^ (-(a / q - 1)) * (Real.exp (-(lam * u)) * (lam ^ (a / q - 1) * u ^ (a / q - 1)))
          = (lam ^ (-(a / q - 1)) * lam ^ (a / q - 1)) * (u ^ (a / q - 1) * Real.exp (-lam * u)) := by
            ring_nf
      _ = u ^ (a / q - 1) * Real.exp (-lam * u) := by rw [hc, one_mul]
  have hcomp_rpow : IntegrableOn
      (fun t : ℝ => (|q| * t ^ (q - 1)) • ((t ^ q) ^ (a / q - 1) * Real.exp (-lam * t ^ q)))
      (Ioi 0) volume :=
    (MeasureTheory.integrableOn_Ioi_comp_rpow_iff
      (f := fun u : ℝ => u ^ (a / q - 1) * Real.exp (-lam * u)) (p := q) hq.ne').mpr hgam_lam
  have hsm2 : IntegrableOn
      (fun t : ℝ => (1 / q) * ((|q| * t ^ (q - 1)) • ((t ^ q) ^ (a / q - 1) * Real.exp (-lam * t ^ q))))
      (Ioi 0) volume :=
    hcomp_rpow.const_mul (1 / q)
  refine hsm2.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [mem_Ioi] at ht
  simp only [smul_eq_mul, abs_of_pos hq]
  have hp1 : (t ^ q) ^ (a / q - 1) = t ^ (a - q) := by
    rw [← Real.rpow_mul ht.le]; congr 1; field_simp [hq.ne']
  have hp2 : t ^ (q - 1) * t ^ (a - q) = t ^ (a - 1) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  rw [hp1]
  calc
    (1 / q) * (q * t ^ (q - 1) * (t ^ (a - q) * Real.exp (-lam * t ^ q)))
        = (1 / q * q) * ((t ^ (q - 1) * t ^ (a - q)) * Real.exp (-lam * t ^ q)) := by ring
    _ = t ^ (a - 1) * Real.exp (-lam * t ^ q) := by
          rw [one_div_mul_cancel hq.ne', one_mul, hp2]

lemma integral_Ioi_rpow_mul_exp_neg_mul_rpow {a lam q : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (hq : 0 < q) :
    ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-lam * t ^ q) =
      (1 / q) * lam ^ (-(a / q)) * Real.Gamma (a / q) := by
  have hstep1 :
      ∫ u in Ioi (0 : ℝ), u ^ (a / q - 1) * Real.exp (-lam * u) =
        q * ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-lam * t ^ q) := by
    have hcomp := MeasureTheory.integral_comp_rpow_Ioi
      (g := fun u : ℝ => u ^ (a / q - 1) * Real.exp (-lam * u)) (ne_of_gt hq)
    rw [← hcomp, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [mem_Ioi] at ht
    simp only [smul_eq_mul, abs_of_pos hq]
    have hpow1 : (t ^ q) ^ (a / q - 1) = t ^ (a - q) := by
      rw [← Real.rpow_mul ht.le]
      congr 1; field_simp [ne_of_gt hq]
    have hpow2 : t ^ (q - 1) * t ^ (a - q) = t ^ (a - 1) := by
      rw [← Real.rpow_add ht]
      congr 1; ring
    rw [hpow1]
    calc
      q * t ^ (q - 1) * (t ^ (a - q) * Real.exp (-lam * t ^ q))
          = q * ((t ^ (q - 1) * t ^ (a - q)) * Real.exp (-lam * t ^ q)) := by ring
      _ = q * (t ^ (a - 1) * Real.exp (-lam * t ^ q)) := by rw [hpow2]
  have hstep2 :
      ∫ u in Ioi (0 : ℝ), u ^ (a / q - 1) * Real.exp (-lam * u) =
        lam ^ (-(a / q)) * Real.Gamma (a / q) := by
    rw [Real.Gamma_eq_integral (div_pos ha hq)]
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (g := fun s : ℝ => Real.exp (-s) * s ^ (a / q - 1)) (0 : ℝ) hlam
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hscale :
        ∫ u in Ioi (0 : ℝ), Real.exp (-(lam * u)) * (lam * u) ^ (a / q - 1) =
          lam ^ (a / q - 1) * ∫ u in Ioi (0 : ℝ), u ^ (a / q - 1) * Real.exp (-lam * u) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      simp only [mem_Ioi] at hu
      rw [Real.mul_rpow hlam.le hu.le]
      ring_nf
    rw [hscale] at hcomp
    have hpow_lam : lam ^ (-(a / q)) = lam⁻¹ * (lam ^ (a / q - 1))⁻¹ := by
      rw [← Real.rpow_neg_one lam, ← Real.rpow_neg hlam.le, ← Real.rpow_add hlam]
      congr 1; ring
    have hlam_ne : lam ^ (a / q - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hlam _)
    calc
      ∫ u in Ioi (0 : ℝ), u ^ (a / q - 1) * Real.exp (-lam * u)
          = (lam ^ (a / q - 1))⁻¹ *
              (lam ^ (a / q - 1) * ∫ u in Ioi (0 : ℝ), u ^ (a / q - 1) * Real.exp (-lam * u)) := by
            rw [inv_mul_cancel_left₀ hlam_ne]
      _ = (lam ^ (a / q - 1))⁻¹ * (lam⁻¹ * ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ (a / q - 1)) := by
            rw [hcomp]
      _ = (lam⁻¹ * (lam ^ (a / q - 1))⁻¹) * ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ (a / q - 1) := by
            ring
      _ = lam ^ (-(a / q)) * ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ (a / q - 1) := by
            rw [← hpow_lam]
  have hq_ne : q ≠ 0 := ne_of_gt hq
  calc
    ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-lam * t ^ q)
        = (1 / q) * (q * ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-lam * t ^ q)) := by
          field_simp [hq_ne]
    _ = (1 / q) * (lam ^ (-(a / q)) * Real.Gamma (a / q)) := by rw [← hstep1, hstep2]
    _ = (1 / q) * lam ^ (-(a / q)) * Real.Gamma (a / q) := by ring

lemma integrable_even_pow_mul_gaussian (k : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * k) * Real.exp (-t ^ 2)) volume := by
  have heven : ∀ t : ℝ, (-t) ^ (2 * k) * Real.exp (-(-t) ^ 2) = t ^ (2 * k) * Real.exp (-t ^ 2) := by
    intro t; rw [neg_sq, show (-t) ^ (2 * k) = t ^ (2 * k) by rw [pow_mul, neg_sq, ← pow_mul]]
  have hpos : IntegrableOn (fun t : ℝ => t ^ (2 * k) * Real.exp (-t ^ 2)) (Ioi 0) volume := by
    have h1 := integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow
      (a := 2 * (k : ℝ) + 1) (lam := 1) (q := 2) (by positivity) zero_lt_one (by norm_num)
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [mem_Ioi] at ht
    dsimp only
    have hp : t ^ (2 * (k : ℝ) + 1 - 1) = t ^ (2 * k) := by
      rw [show 2 * (k : ℝ) + 1 - 1 = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hsq : t ^ (2 : ℝ) = t ^ 2 := by exact_mod_cast Real.rpow_natCast t 2
    rw [hp, hsq]; ring_nf
  have hneg : IntegrableOn (fun t : ℝ => t ^ (2 * k) * Real.exp (-t ^ 2)) (Iic 0) volume :=
    integrableOn_Iic_zero_of_Ioi_neg (hpos.congr_fun (fun t _ => (heven t).symm) measurableSet_Ioi)
  simpa [Iic_union_Ioi, integrableOn_univ] using hneg.union hpos

lemma integral_even_pow_mul_gaussian (k : ℕ) :
    ∫ t : ℝ, t ^ (2 * k) * Real.exp (-t ^ 2) = Real.Gamma ((k : ℝ) + 1 / 2) := by
  have heven : ∀ t : ℝ, (-t) ^ (2 * k) * Real.exp (-(-t) ^ 2) = t ^ (2 * k) * Real.exp (-t ^ 2) := by
    intro t; rw [neg_sq, show (-t) ^ (2 * k) = t ^ (2 * k) by rw [pow_mul, neg_sq, ← pow_mul]]
  rw [integral_even_eq_two_mul_Ioi heven (integrable_even_pow_mul_gaussian k).integrableOn]
  have hIoi_eq :
      ∫ t in Ioi (0 : ℝ), t ^ (2 * k) * Real.exp (-t ^ 2) =
        ∫ t in Ioi (0 : ℝ), t ^ ((2 * (k : ℝ) + 1) - 1) * Real.exp (-1 * t ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [mem_Ioi] at ht
    have hpow : t ^ (2 * (k : ℝ) + 1 - 1) = t ^ (2 * k) := by
      rw [show 2 * (k : ℝ) + 1 - 1 = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hsq : t ^ (2 : ℝ) = t ^ 2 := by exact_mod_cast Real.rpow_natCast t 2
    rw [hpow, hsq]; ring_nf
  rw [hIoi_eq, integral_Ioi_rpow_mul_exp_neg_mul_rpow (by positivity) zero_lt_one (by norm_num)]
  have harg : (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 := by ring
  rw [harg, Real.one_rpow]
  ring

lemma integral_space_coord_pow_gaussian {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∫ ξ : Space n, (ξ ⟨0, hn⟩) ^ (2 * k) * Real.exp (-‖ξ‖ ^ 2) =
      Real.Gamma ((k : ℝ) + 1 / 2) * Real.pi ^ (((n : ℝ) - 1) / 2) := by
  rw [integral_space_eq_pi]
  let i0 : Fin n := ⟨0, hn⟩
  let g : Fin n → ℝ → ℝ := fun i t =>
    (if i = i0 then t ^ (2 * k) else 1) * Real.exp (-t ^ 2)
  have hfun : (fun y : Fin n → ℝ => (WithLp.toLp 2 y i0) ^ (2 * k) * Real.exp (-‖WithLp.toLp 2 y‖ ^ 2)) =
      (fun y : Fin n → ℝ => ∏ i : Fin n, g i (y i)) := by
    funext y
    rw [norm_sq_toLp_fin, ← Finset.sum_neg_distrib, Real.exp_sum]
    simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  rw [hfun]
  change ∫ y : Fin n → ℝ, ∏ i : Fin n, g i (y i) ∂Measure.pi (fun _ : Fin n => volume) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin n => ∫ t : ℝ, g i t) (Finset.mem_univ i0)]
  have h0 : ∫ t : ℝ, g i0 t = Real.Gamma ((k : ℝ) + 1 / 2) := by
    simp only [g, ite_true]
    exact integral_even_pow_mul_gaussian k
  have hother : ∀ i ∈ Finset.univ.erase i0, ∫ t : ℝ, g i t = √Real.pi := by
    intro i hi
    have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
    simp only [g, hne, ite_false, one_mul]
    simpa using integral_gaussian (1 : ℝ)
  rw [h0, Finset.prod_congr rfl hother, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
    Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (n - 1), ← Real.rpow_mul Real.pi_pos.le]
  congr 1
  rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]
  ring

lemma gamma_half_add_nat_div_factorial (k : ℕ) :
    Real.Gamma ((k : ℝ) + 1 / 2) / ((2 * k).factorial : ℝ) =
      √Real.pi / ((4 : ℝ) ^ k * (k.factorial : ℝ)) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_add, mul_zero, Nat.factorial_zero, Nat.cast_one, pow_zero,
      one_mul, div_one, div_one, Real.Gamma_one_half_eq]
  | succ m ih =>
    have hm_ne : ((m : ℝ) + 1 / 2) ≠ 0 := by positivity
    have hgam : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 / 2) =
        ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) := by
      rw [show ((m + 1 : ℕ) : ℝ) + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one hm_ne]
    have hfac2 : ((2 * (m + 1)).factorial : ℝ) =
        ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1)) * ((2 * m).factorial : ℝ) := by
      have hnat : (2 * (m + 1)).factorial = (2 * m + 2) * ((2 * m + 1) * (2 * m).factorial) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      rw [hnat]; push_cast; ring
    have hfac1 : (((m + 1).factorial : ℝ)) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hgam, hfac2, hfac1, pow_succ]
    have hdiv :
        ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) /
            ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ)) =
          (1 / (4 * ((m : ℝ) + 1))) * (Real.Gamma ((m : ℝ) + 1 / 2) / ((2 * m).factorial : ℝ)) := by
      have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    rw [hdiv, ih]
    have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    field_simp [h2, h3]

/-! ### Gaussian Fourier transform in `Space n` -/

lemma integral_space_gaussian_fourier {n : ℕ} {s : ℝ} (hs : 0 < s) (x : Space n) :
    (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : Space n, inversePhase x ξ * Complex.exp (-(s : ℂ) * (‖ξ‖ ^ 2 : ℝ)) =
      (((4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * s)) : ℝ) : ℂ) := by
  rw [integral_space_eq_pi]
  let g : Fin n → ℝ → ℂ := fun i t =>
    Complex.exp (Complex.I * (x i : ℂ) * (t : ℂ)) * Complex.exp (-(s : ℂ) * (t : ℂ) ^ 2)
  have hfun :
      (fun y : Fin n → ℝ =>
        inversePhase x (WithLp.toLp 2 y) * Complex.exp (-(s : ℂ) * (‖WithLp.toLp 2 y‖ ^ 2 : ℝ))) =
      (fun y : Fin n → ℝ => ∏ i : Fin n, g i (y i)) := by
    funext y
    unfold inversePhase
    rw [EuclideanSpace.inner_eq_star_dotProduct, norm_sq_toLp_fin]
    simp only [dotProduct, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      Finset.mul_sum, Complex.exp_sum, g, Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; ring
  rw [hfun]
  change _ * ∫ y : Fin n → ℝ, ∏ i : Fin n, g i (y i) ∂Measure.pi (fun _ : Fin n => volume) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  have hfactor : ∀ i : Fin n,
      ∫ t : ℝ, g i t =
        ((Real.pi / s : ℝ) ^ (1 / 2 : ℝ) : ℝ) * Complex.exp (-((x i : ℝ) ^ 2 / (4 * s) : ℝ)) := by
    intro i
    have h1 := fourierIntegral_gaussian (b := (s : ℂ)) (by simpa using hs) (x i : ℂ)
    have hps : ((Real.pi : ℂ) / (s : ℂ)) ^ (1 / 2 : ℂ) = (((Real.pi / s : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hs.le)]
      norm_num
    have hexp : Complex.exp (-(x i : ℂ) ^ 2 / (4 * (s : ℂ))) =
        Complex.exp (-((x i : ℝ) ^ 2 / (4 * s) : ℝ)) := by
      congr 1; push_cast; ring
    rw [hps, hexp] at h1
    exact h1
  rw [Finset.prod_congr rfl fun i _ => hfactor i, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum]
  have hsum_x : ∑ i : Fin n, -(((x i : ℝ) ^ 2 / (4 * s) : ℝ) : ℂ) =
      ((-(‖x‖ ^ 2) / (4 * s) : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    push_cast
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_x, ← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hconst :
      (1 / (2 * Real.pi) ^ n : ℝ) * ((Real.pi / s) ^ (1 / 2 : ℝ)) ^ n =
        (4 * Real.pi * s) ^ (-(n : ℝ) / 2) := by
    have h1 : ((Real.pi / s) ^ (1 / 2 : ℝ)) ^ n = (Real.pi / s) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (div_nonneg Real.pi_pos.le hs.le)]
      congr 1; ring
    have h2 : (1 / (2 * Real.pi) ^ n : ℝ) = ((4 * Real.pi ^ 2) ^ ((n : ℝ) / 2))⁻¹ := by
      rw [one_div]
      congr 1
      have hsq : (4 * Real.pi ^ 2) = (2 * Real.pi) ^ 2 := by ring
      rw [hsq, ← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul (by positivity)]
      push_cast
      rw [show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring, Real.rpow_natCast]
    rw [h1, h2, show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), ← Real.inv_rpow (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp [Real.pi_pos.ne', hs.ne']
  rw [← mul_assoc, hconst]

/-! ### 6-line Tonelli radial scaling identity on `Space n` -/

lemma lintegral_comp_smul_space {n : ℕ} {r : ℝ} (hr : 0 < r) (f : Space n → ENNReal) :
    ∫⁻ ξ : Space n, f (r • ξ) = ENNReal.ofReal (r ^ (-(n : ℝ))) * ∫⁻ η : Space n, f η := by
  let e : Space n ≃ᵐ Space n :=
    (Homeomorph.smulOfNeZero r (ne_of_gt hr)).toMeasurableEquiv
  have hmap : Measure.map e volume = ENNReal.ofReal (r ^ (-(n : ℝ))) • volume := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.smul_apply, smul_eq_mul]
    have hpre := Measure.addHaar_preimage_smul (volume : Measure (Space n)) (ne_of_gt hr) s
    have hdim : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
    rw [hdim] at hpre
    have habs : |(r ^ n)⁻¹| = r ^ (-(n : ℝ)) := by
      rw [abs_of_pos (inv_pos.mpr (pow_pos hr n)), Real.rpow_neg hr.le, Real.rpow_natCast]
    rw [habs] at hpre
    exact hpre
  have h2 := MeasureTheory.lintegral_map_equiv f e (μ := (volume : Measure (Space n)))
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at h2
  exact h2.symm

lemma lintegral_Ioi_comp_mul_left {c : ℝ} (hc : 0 < c) (g : ℝ → ENNReal) :
    ∫⁻ t in Ioi (0 : ℝ), g (c * t) = ENNReal.ofReal c⁻¹ * ∫⁻ u in Ioi (0 : ℝ), g u := by
  have himg : (fun t : ℝ => c * t) '' Ioi 0 = Ioi 0 := by
    ext u; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩; positivity
    · intro hu; exact ⟨c⁻¹ * u, by positivity, by field_simp [hc.ne']⟩
  have h := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (s := Ioi (0 : ℝ)) (f := fun t => c * t) (f' := fun _ => c)
    measurableSet_Ioi
    (fun t _ => by simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt)
    (fun x _ y _ hxy => mul_left_cancel₀ hc.ne' hxy) g
  rw [himg, abs_of_pos hc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  have hinv : ENNReal.ofReal c⁻¹ * ENNReal.ofReal c = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]
  calc
    ∫⁻ t in Ioi (0 : ℝ), g (c * t)
        = (ENNReal.ofReal c⁻¹ * ENNReal.ofReal c) * ∫⁻ t in Ioi (0 : ℝ), g (c * t) := by
          rw [hinv, one_mul]
    _ = ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * ∫⁻ t in Ioi (0 : ℝ), g (c * t)) := by
          rw [mul_assoc]
    _ = ENNReal.ofReal c⁻¹ * ∫⁻ u in Ioi (0 : ℝ), g u := by rw [← h]

lemma lintegral_Ioi_comp_div_left {c : ℝ} (hc : 0 < c) (g : ℝ → ENNReal) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (c / t ^ 2) * g (c / t) =
      ∫⁻ s in Ioi (0 : ℝ), g s := by
  have himg : (fun t : ℝ => c / t) '' Ioi 0 = Ioi 0 := by
    ext s; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩; positivity
    · intro hs; exact ⟨c / s, by positivity, by field_simp [hc.ne', hs.ne']⟩
  have h := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (s := Ioi (0 : ℝ)) (f := fun t => c / t) (f' := fun t => -(c / t ^ 2))
    measurableSet_Ioi
    (fun t ht => (hasDerivAt_const_div c (mem_Ioi.mp ht).ne').hasDerivWithinAt)
    (fun x hx y hy hxy => by
      simp only [mem_Ioi] at hx hy
      have h2 := congr_arg (fun z => z * x * y) hxy
      dsimp at h2
      field_simp [hx.ne', hy.ne'] at h2
      exact h2.symm) g
  rw [himg] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [mem_Ioi] at ht
  rw [abs_neg, abs_of_pos (by positivity)]

lemma volume_singleton_zero_space {n : ℕ} (hn : 0 < n) :
    (volume : Measure (Space n)) ({(0 : Space n)} : Set (Space n)) = 0 := by
  have : Nontrivial (Space n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), 0, by
    intro h
    have h0 := congr_arg (fun v : Space n => v ⟨0, hn⟩) h
    simp at h0⟩⟩
  exact measure_singleton (0 : Space n)

lemma lintegral_radial_scaling_eq {n : ℕ} (hn : 0 < n) {p : ℝ} (_hp : 0 ≤ p)
    {φ : Space n → ENNReal} (hφ_meas : Measurable φ)
    (hφ_hom : ∀ (t : ℝ), 0 < t → ∀ ξ : Space n, φ (t • ξ) = ENNReal.ofReal (t ^ p) * φ ξ)
    {f g : ℝ → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ ξ : Space n, φ ξ * f ‖ξ‖) * (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ ((n : ℝ) + p - 1)) * g u) =
    (∫⁻ η : Space n, φ η * g ‖η‖) * (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ ((n : ℝ) + p - 1)) * f s) := by
  have hzero : volume ({(0 : Space n)} : Set (Space n)) = 0 := volume_singleton_zero_space hn
  have hstep1 :
      (∫⁻ ξ : Space n, φ ξ * f ‖ξ‖) * (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ ((n : ℝ) + p - 1)) * g u) =
        ∫⁻ ξ : Space n, ∫⁻ t in Ioi (0 : ℝ),
          φ ξ * f ‖ξ‖ * ENNReal.ofReal (‖ξ‖ ^ ((n : ℝ) + p) * t ^ ((n : ℝ) + p - 1)) * g (t * ‖ξ‖) := by
    rw [← lintegral_mul_const _ (by fun_prop : Measurable fun ξ : Space n => φ ξ * f ‖ξ‖)]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hzero] with ξ hξ
    have hξ_ne : ξ ≠ 0 := hξ
    have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
    have hsub := lintegral_Ioi_comp_mul_left hr (fun u => ENNReal.ofReal (u ^ ((n : ℝ) + p - 1)) * g u)
    have hsub2 :
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ ((n : ℝ) + p - 1)) * g u =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖ξ‖ ^ ((n : ℝ) + p) * t ^ ((n : ℝ) + p - 1)) * g (t * ‖ξ‖) := by
      have hmul_c : ENNReal.ofReal ‖ξ‖ * ENNReal.ofReal ‖ξ‖⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
      have htmp : ENNReal.ofReal ‖ξ‖ * ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((‖ξ‖ * t) ^ ((n : ℝ) + p - 1)) * g (‖ξ‖ * t) =
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ ((n : ℝ) + p - 1)) * g u := by
        rw [hsub, ← mul_assoc, hmul_c, one_mul]
      rw [← htmp, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [mem_Ioi] at ht
      rw [mul_comm t ‖ξ‖, ← mul_assoc, ← ENNReal.ofReal_mul hr.le, Real.mul_rpow hr.le ht.le]
      congr 2
      have hpow : ‖ξ‖ * ‖ξ‖ ^ ((n : ℝ) + p - 1) = ‖ξ‖ ^ ((n : ℝ) + p) := by
        conv_lhs => arg 1; rw [← Real.rpow_one ‖ξ‖]
        rw [← Real.rpow_add hr]
        congr 1; ring
      rw [← mul_assoc, hpow]
    rw [hsub2, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  have hmeas_prod :
      Measurable (Function.uncurry fun (ξ : Space n) (t : ℝ) =>
        φ ξ * f ‖ξ‖ * ENNReal.ofReal (‖ξ‖ ^ ((n : ℝ) + p) * t ^ ((n : ℝ) + p - 1)) * g (t * ‖ξ‖)) := by
    unfold Function.uncurry
    fun_prop
  rw [hstep1, MeasureTheory.lintegral_lintegral_swap hmeas_prod.aemeasurable]
  have hstep2 :
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ξ : Space n,
          φ ξ * f ‖ξ‖ * ENNReal.ofReal (‖ξ‖ ^ ((n : ℝ) + p) * t ^ ((n : ℝ) + p - 1)) * g (t * ‖ξ‖) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ η : Space n,
          φ η * g ‖η‖ * ENNReal.ofReal (‖η‖ ^ ((n : ℝ) + p) * t ^ (-((n : ℝ) + p) - 1)) * f (t⁻¹ * ‖η‖) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [mem_Ioi] at ht
    have hcomp := lintegral_comp_smul_space (n := n) (inv_pos.mpr ht)
      (fun ξ : Space n =>
        φ ξ * f ‖ξ‖ * ENNReal.ofReal (‖ξ‖ ^ ((n : ℝ) + p) * t ^ ((n : ℝ) + p - 1)) * g (t * ‖ξ‖))
    have hsc : ENNReal.ofReal ((t⁻¹) ^ (-(n : ℝ))) = ENNReal.ofReal (t ^ (n : ℝ)) := by
      congr 1
      rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
    rw [hsc] at hcomp
    have hmul_c : ENNReal.ofReal (t ^ (-(n : ℝ))) * ENNReal.ofReal (t ^ (n : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht, neg_add_cancel,
        Real.rpow_zero, ENNReal.ofReal_one]
    have hrew :
        ∫⁻ ξ : Space n,
            φ ξ * f ‖ξ‖ * ENNReal.ofReal (‖ξ‖ ^ ((n : ℝ) + p) * t ^ ((n : ℝ) + p - 1)) * g (t * ‖ξ‖) =
          ENNReal.ofReal (t ^ (-(n : ℝ))) *
            ∫⁻ η : Space n,
              φ (t⁻¹ • η) * f ‖t⁻¹ • η‖ *
                ENNReal.ofReal (‖t⁻¹ • η‖ ^ ((n : ℝ) + p) * t ^ ((n : ℝ) + p - 1)) *
                g (t * ‖t⁻¹ • η‖) := by
      rw [hcomp, ← mul_assoc, hmul_c, one_mul]
    rw [hrew, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun η => ?_
    rw [hφ_hom t⁻¹ (inv_pos.mpr ht) η, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
      ← mul_assoc t t⁻¹, mul_inv_cancel₀ ht.ne', one_mul]
    rw [Real.mul_rpow (inv_nonneg.mpr ht.le) (norm_nonneg η)]
    have hpow_combine :
        ENNReal.ofReal (t ^ (-(n : ℝ))) *
          (ENNReal.ofReal ((t⁻¹) ^ p) *
            ENNReal.ofReal (((t⁻¹) ^ ((n : ℝ) + p) * ‖η‖ ^ ((n : ℝ) + p)) * t ^ ((n : ℝ) + p - 1))) =
        ENNReal.ofReal (‖η‖ ^ ((n : ℝ) + p) * t ^ (-((n : ℝ) + p) - 1)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.inv_rpow ht.le, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, ← Real.rpow_neg ht.le]
      have h1 : t ^ (-(n : ℝ)) * (t ^ (-p) * (t ^ (-((n : ℝ) + p)) * ‖η‖ ^ ((n : ℝ) + p) * t ^ ((n : ℝ) + p - 1))) =
          ‖η‖ ^ ((n : ℝ) + p) * (t ^ (-(n : ℝ)) * t ^ (-p) * t ^ (-((n : ℝ) + p)) * t ^ ((n : ℝ) + p - 1)) := by
        ring
      rw [h1, ← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 2; ring
    calc
      ENNReal.ofReal (t ^ (-(n : ℝ))) *
          (ENNReal.ofReal ((t⁻¹) ^ p) * φ η * f (t⁻¹ * ‖η‖) *
            ENNReal.ofReal ((t⁻¹) ^ ((n : ℝ) + p) * ‖η‖ ^ ((n : ℝ) + p) * t ^ ((n : ℝ) + p - 1)) * g ‖η‖)
          = φ η * g ‖η‖ *
              (ENNReal.ofReal (t ^ (-(n : ℝ))) *
                (ENNReal.ofReal ((t⁻¹) ^ p) *
                  ENNReal.ofReal (((t⁻¹) ^ ((n : ℝ) + p) * ‖η‖ ^ ((n : ℝ) + p)) * t ^ ((n : ℝ) + p - 1)))) *
              f (t⁻¹ * ‖η‖) := by ring
      _ = φ η * g ‖η‖ * ENNReal.ofReal (‖η‖ ^ ((n : ℝ) + p) * t ^ (-((n : ℝ) + p) - 1)) * f (t⁻¹ * ‖η‖) := by
            rw [hpow_combine]
  rw [hstep2]
  have hmeas_prod2 :
      Measurable (Function.uncurry fun (t : ℝ) (η : Space n) =>
        φ η * g ‖η‖ * ENNReal.ofReal (‖η‖ ^ ((n : ℝ) + p) * t ^ (-((n : ℝ) + p) - 1)) * f (t⁻¹ * ‖η‖)) := by
    unfold Function.uncurry
    fun_prop
  rw [MeasureTheory.lintegral_lintegral_swap hmeas_prod2.aemeasurable]
  rw [← lintegral_mul_const _ (by fun_prop : Measurable fun η : Space n => φ η * g ‖η‖)]
  refine lintegral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr hzero] with η hη
  have hη_ne : η ≠ 0 := hη
  have hr : 0 < ‖η‖ := norm_pos_iff.mpr hη_ne
  have hdiv := lintegral_Ioi_comp_div_left hr
    (fun s => ENNReal.ofReal (s ^ ((n : ℝ) + p - 1)) * f s)
  rw [← hdiv, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [mem_Ioi] at ht
  rw [show ‖η‖ / t = t⁻¹ * ‖η‖ by ring]
  have hpow_div :
      ENNReal.ofReal (‖η‖ ^ ((n : ℝ) + p) * t ^ (-((n : ℝ) + p) - 1)) =
        ENNReal.ofReal (‖η‖ / t ^ 2) * ENNReal.ofReal ((t⁻¹ * ‖η‖) ^ ((n : ℝ) + p - 1)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (inv_nonneg.mpr ht.le) hr.le, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
    have h1 : ‖η‖ / t ^ 2 = ‖η‖ ^ (1 : ℝ) * t ^ (-2 : ℝ) := by
      rw [Real.rpow_one, Real.rpow_neg ht.le, div_eq_mul_inv]
      congr 2; exact_mod_cast (Real.rpow_natCast t 2).symm
    rw [h1]
    have h2 : ‖η‖ ^ (1 : ℝ) * ‖η‖ ^ ((n : ℝ) + p - 1) = ‖η‖ ^ ((n : ℝ) + p) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    have h3 : t ^ (-2 : ℝ) * t ^ (-((n : ℝ) + p - 1)) = t ^ (-((n : ℝ) + p) - 1) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    calc
      ‖η‖ ^ ((n : ℝ) + p) * t ^ (-((n : ℝ) + p) - 1)
          = (‖η‖ ^ (1 : ℝ) * ‖η‖ ^ ((n : ℝ) + p - 1)) * (t ^ (-2 : ℝ) * t ^ (-((n : ℝ) + p - 1))) := by
            rw [h2, h3]
      _ = ‖η‖ ^ (1 : ℝ) * t ^ (-2 : ℝ) * (t ^ (-((n : ℝ) + p - 1)) * ‖η‖ ^ ((n : ℝ) + p - 1)) := by ring
  rw [hpow_div]; ring

/-! ### Consequences of radial scaling: moments of `exp(-λ ‖ξ‖^q)` and unit ball integrals -/

lemma integral_space_coord_pow_mul_exp_neg_rpow {n : ℕ} (hn : 0 < n) (k : ℕ)
    {lam q : ℝ} (hlam : 0 < lam) (hq : 0 < q) :
    ∫ ξ : Space n, (ξ ⟨0, hn⟩) ^ (2 * k) * Real.exp (-lam * ‖ξ‖ ^ q) =
      (2 / q) * lam ^ (-(((n : ℝ) + 2 * (k : ℝ)) / q)) *
        Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / q) *
        Real.Gamma ((k : ℝ) + 1 / 2) * Real.pi ^ (((n : ℝ) - 1) / 2) /
        Real.Gamma ((n : ℝ) / 2 + (k : ℝ)) := by
  let φ : Space n → ENNReal := fun ξ => ENNReal.ofReal ((ξ ⟨0, hn⟩) ^ (2 * k))
  let f : ℝ → ENNReal := fun r => ENNReal.ofReal (Real.exp (-lam * r ^ q))
  let g : ℝ → ENNReal := fun r => ENNReal.ofReal (Real.exp (-r ^ 2))
  have hφ_meas : Measurable φ := by
    have hcoord : Measurable (fun ξ : Space n => ξ ⟨0, hn⟩) :=
      (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous.measurable
    dsimp [φ]; fun_prop
  have hφ_hom : ∀ (t : ℝ), 0 < t → ∀ ξ : Space n,
      φ (t • ξ) = ENNReal.ofReal (t ^ (2 * (k : ℝ))) * φ ξ := by
    intro t ht ξ
    dsimp [φ]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change (t * ξ ⟨0, hn⟩) ^ (2 * k) = t ^ (2 * (k : ℝ)) * (ξ ⟨0, hn⟩) ^ (2 * k)
    rw [mul_pow, show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hf_meas : Measurable f := by dsimp [f]; fun_prop
  have hg_meas : Measurable g := by dsimp [g]; fun_prop
  have hscale := lintegral_radial_scaling_eq hn (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
    hφ_meas hφ_hom hf_meas hg_meas
  have hG1 : ∫⁻ η : Space n, φ η * g ‖η‖ =
      ENNReal.ofReal (Real.Gamma ((k : ℝ) + 1 / 2) * Real.pi ^ (((n : ℝ) - 1) / 2)) := by
    rw [← integral_space_coord_pow_gaussian hn k]
    have hnn : 0 ≤ᶠ[ae volume] fun η : Space n => (η ⟨0, hn⟩) ^ (2 * k) * Real.exp (-‖η‖ ^ 2) :=
      Eventually.of_forall fun η => mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_pos _).le
    have hint : Integrable (fun η : Space n => (η ⟨0, hn⟩) ^ (2 * k) * Real.exp (-‖η‖ ^ 2)) volume := by
      rw [← (volume_preserving_toLp_fin n).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
      let i0 : Fin n := ⟨0, hn⟩
      let h1d : Fin n → ℝ → ℝ := fun i t => (if i = i0 then t ^ (2 * k) else 1) * Real.exp (-t ^ 2)
      have hfun :
          ((fun η : Space n => (η i0) ^ (2 * k) * Real.exp (-‖η‖ ^ 2)) ∘
            (MeasurableEquiv.toLp 2 (Fin n → ℝ))) =
          (fun y : Fin n → ℝ => ∏ i : Fin n, h1d i (y i)) := by
        funext y
        simp only [Function.comp_apply, MeasurableEquiv.toLp_apply]
        rw [norm_sq_toLp_fin, ← Finset.sum_neg_distrib, Real.exp_sum]
        simp only [h1d, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
      rw [hfun]
      change Integrable (fun y : Fin n → ℝ => ∏ i : Fin n, h1d i (y i)) (Measure.pi fun _ : Fin n => volume)
      refine MeasureTheory.Integrable.fintype_prod (fun i => ?_)
      by_cases hi : i = i0
      · subst hi
        simp only [h1d, ite_true]
        exact integrable_even_pow_mul_gaussian k
      · simp only [h1d, hi, ite_false, one_mul]
        simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
    refine lintegral_congr fun η => ?_
    dsimp [φ, g]
    rw [ENNReal.ofReal_mul (by rw [pow_mul]; positivity)]
  have h1d_g : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ ((n : ℝ) + 2 * (k : ℝ) - 1)) * g u =
      ENNReal.ofReal ((1 / 2) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ))) := by
    have ha : 0 < (n : ℝ) + 2 * (k : ℝ) := by positivity
    have hint := integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow ha zero_lt_one (by norm_num : (0 : ℝ) < 2)
    have hval := integral_Ioi_rpow_mul_exp_neg_mul_rpow ha zero_lt_one (by norm_num : (0 : ℝ) < 2)
    rw [Real.one_rpow, mul_one, show ((n : ℝ) + 2 * (k : ℝ)) / 2 = (n : ℝ) / 2 + (k : ℝ) by ring] at hval
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      simp only [mem_Ioi] at hu
      dsimp [g]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
      congr 2
      have hsq : u ^ (2 : ℝ) = u ^ 2 := by exact_mod_cast Real.rpow_natCast u 2
      rw [hsq]; ring
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
      simp only [mem_Ioi] at hu
      exact mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
  have h1d_f : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ ((n : ℝ) + 2 * (k : ℝ) - 1)) * f s =
      ENNReal.ofReal ((1 / q) * lam ^ (-(((n : ℝ) + 2 * (k : ℝ)) / q)) * Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / q)) := by
    have ha : 0 < (n : ℝ) + 2 * (k : ℝ) := by positivity
    have hint := integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow ha hlam hq
    have hval := integral_Ioi_rpow_mul_exp_neg_mul_rpow ha hlam hq
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      simp only [mem_Ioi] at hs
      dsimp [f]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
      simp only [mem_Ioi] at hs
      exact mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le
  rw [hG1, h1d_g, h1d_f] at hscale
  set RHS_real : ℝ :=
    (2 / q) * lam ^ (-(((n : ℝ) + 2 * (k : ℝ)) / q)) *
      Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / q) *
      Real.Gamma ((k : ℝ) + 1 / 2) * Real.pi ^ (((n : ℝ) - 1) / 2) /
      Real.Gamma ((n : ℝ) / 2 + (k : ℝ))
  have hGden_pos : 0 < (1 / 2 : ℝ) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ)) := by
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 2 + (k : ℝ))
    positivity
  have hLHS_eq : ∫⁻ ξ : Space n, φ ξ * f ‖ξ‖ = ENNReal.ofReal RHS_real := by
    have hmul_eq :
        (∫⁻ ξ : Space n, φ ξ * f ‖ξ‖) * ENNReal.ofReal ((1 / 2) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ))) =
          ENNReal.ofReal RHS_real * ENNReal.ofReal ((1 / 2) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ))) := by
      rw [hscale, ← ENNReal.ofReal_mul (by
        have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1 / 2)
        positivity), ← ENNReal.ofReal_mul (by
        have h1 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 2 * (k : ℝ)) / q)
        have h2 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1 / 2)
        have h3 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 2 + (k : ℝ))
        dsimp [RHS_real]; positivity)]
      congr 1
      have hgd : Real.Gamma ((n : ℝ) / 2 + (k : ℝ)) ≠ 0 :=
        ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
      dsimp [RHS_real]; field_simp [hgd, hq.ne']
    have hne0 : ENNReal.ofReal ((1 / 2) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hGden_pos).ne'
    exact (ENNReal.mul_left_inj hne0 ENNReal.ofReal_ne_top).mp hmul_eq
  have hint_f : Integrable (fun ξ : Space n => (ξ ⟨0, hn⟩) ^ (2 * k) * Real.exp (-lam * ‖ξ‖ ^ q)) volume := by
    have hcoord : Measurable (fun ξ : Space n => ξ ⟨0, hn⟩) :=
      (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)).continuous.measurable
    refine ⟨(by fun_prop : Measurable fun ξ : Space n => (ξ ⟨0, hn⟩) ^ (2 * k) * Real.exp (-lam * ‖ξ‖ ^ q)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ ξ : Space n, ‖(ξ ⟨0, hn⟩) ^ (2 * k) * Real.exp (-lam * ‖ξ‖ ^ q)‖ₑ =
        ∫⁻ ξ : Space n, φ ξ * f ‖ξ‖ := by
      refine lintegral_congr fun ξ => ?_
      have hnn : 0 ≤ (ξ ⟨0, hn⟩) ^ (2 * k) * Real.exp (-lam * ‖ξ‖ ^ q) :=
        mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_pos _).le
      rw [Real.enorm_eq_ofReal hnn, ENNReal.ofReal_mul (by rw [pow_mul]; positivity)]
    rw [heq, hLHS_eq]
    exact ENNReal.ofReal_lt_top
  have hof : ENNReal.ofReal (∫ ξ : Space n, (ξ ⟨0, hn⟩) ^ (2 * k) * Real.exp (-lam * ‖ξ‖ ^ q)) =
      ENNReal.ofReal RHS_real := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_f (Eventually.of_forall fun ξ =>
      mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_pos _).le)]
    rw [← hLHS_eq]
    refine lintegral_congr fun ξ => ?_
    dsimp [φ, f]
    rw [ENNReal.ofReal_mul (by rw [pow_mul]; positivity)]
  have hRHS_nn : 0 ≤ RHS_real := by
    have h1 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 2 * (k : ℝ)) / q)
    have h2 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1 / 2)
    have h3 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 2 + (k : ℝ))
    dsimp [RHS_real]; positivity
  have hint_nn : 0 ≤ ∫ ξ : Space n, (ξ ⟨0, hn⟩) ^ (2 * k) * Real.exp (-lam * ‖ξ‖ ^ q) :=
    integral_nonneg fun ξ => mul_nonneg (by rw [pow_mul]; positivity) (Real.exp_pos _).le
  exact (ENNReal.ofReal_eq_ofReal_iff hint_nn hRHS_nn).mp hof

lemma integrable_exp_neg_rpow_space {n : ℕ} (hn : 0 < n) {lam q : ℝ}
    (hlam : 0 < lam) (hq : 0 < q) :
    Integrable (fun ξ : Space n => Real.exp (-lam * ‖ξ‖ ^ q)) volume := by
  let φ : Space n → ENNReal := fun _ => 1
  let f : ℝ → ENNReal := fun r => ENNReal.ofReal (Real.exp (-lam * r ^ q))
  let g : ℝ → ENNReal := fun r => ENNReal.ofReal (Real.exp (-r ^ 2))
  have hf_meas : Measurable f := by dsimp [f]; fun_prop
  have hg_meas : Measurable g := by dsimp [g]; fun_prop
  have hscale := lintegral_radial_scaling_eq hn (le_refl (0 : ℝ))
    (measurable_const : Measurable φ) (fun t _ _ => by simp) hf_meas hg_meas
  refine ⟨(by fun_prop : Measurable fun ξ : Space n => Real.exp (-lam * ‖ξ‖ ^ q)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hg_fin : ∫⁻ η : Space n, φ η * g ‖η‖ < ⊤ := by
    have hint_g : Integrable (fun η : Space n => Real.exp (-‖η‖ ^ 2)) volume := by
      rw [← (volume_preserving_toLp_fin n).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
      have hfun :
          ((fun η : Space n => Real.exp (-‖η‖ ^ 2)) ∘ (MeasurableEquiv.toLp 2 (Fin n → ℝ))) =
          (fun y : Fin n → ℝ => ∏ i : Fin n, Real.exp (-(y i) ^ 2)) := by
        funext y
        simp only [Function.comp_apply, MeasurableEquiv.toLp_apply]
        rw [norm_sq_toLp_fin, ← Finset.sum_neg_distrib, Real.exp_sum]
      rw [hfun]
      change Integrable (fun y : Fin n → ℝ => ∏ i : Fin n, Real.exp (-(y i) ^ 2)) (Measure.pi fun _ : Fin n => volume)
      exact MeasureTheory.Integrable.fintype_prod (ι := Fin n) (fun _ => by
        simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1))
    have heq : ∫⁻ η : Space n, φ η * g ‖η‖ = ∫⁻ η : Space n, ‖Real.exp (-‖η‖ ^ 2)‖ₑ := by
      refine lintegral_congr fun η => by simp [φ, g, Real.enorm_eq_ofReal (Real.exp_pos _).le]
    rw [heq]; exact hint_g.hasFiniteIntegral
  have h1d_f_fin : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ ((n : ℝ) + 0 - 1)) * f s < ⊤ := by
    have ha : 0 < (n : ℝ) := by exact_mod_cast hn
    have hint_s := integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow ha hlam hq
    have heq : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ ((n : ℝ) + 0 - 1)) * f s =
        ∫⁻ s in Ioi (0 : ℝ), ‖s ^ ((n : ℝ) - 1) * Real.exp (-lam * s ^ q)‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      simp only [mem_Ioi] at hs
      dsimp [f]
      rw [add_zero, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
        Real.enorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)]
    rw [heq]; exact hint_s.hasFiniteIntegral
  have h1d_g_pos : 0 < ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ ((n : ℝ) + 0 - 1)) * g u := by
    have hsub : ∫⁻ u in Ioo (1 : ℝ) 2, ENNReal.ofReal (1 ^ ((n : ℝ) + 0 - 1) * Real.exp (-4)) ≤
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ ((n : ℝ) + 0 - 1)) * g u := by
      refine le_trans ?_ (lintegral_mono_set (s := Ioo (1 : ℝ) 2)
        (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)))
      refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
      dsimp [g]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith [hu.1]) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (1 : ℝ) ^ ((n : ℝ) + 0 - 1) ≤ u ^ ((n : ℝ) + 0 - 1) := by
        have hn1 : (0 : ℝ) ≤ (n : ℝ) + 0 - 1 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        exact Real.rpow_le_rpow zero_le_one hu.1.le hn1
      have h2 : Real.exp (-4) ≤ Real.exp (-u ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [hu.1, hu.2]
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [hu.1]) _)
    refine lt_of_lt_of_le ?_ hsub
    rw [setLIntegral_const, Real.volume_Ioo]
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' ?_
    simp
  have hprod_fin :
      (∫⁻ ξ : Space n, φ ξ * f ‖ξ‖) * (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ ((n : ℝ) + 0 - 1)) * g u) < ⊤ := by
    rw [hscale]
    exact ENNReal.mul_lt_top hg_fin h1d_f_fin
  have hf_fin : ∫⁻ ξ : Space n, φ ξ * f ‖ξ‖ < ⊤ := by
    by_contra htop
    rw [not_lt_top_iff] at htop
    rw [htop, ENNReal.top_mul h1d_g_pos.ne'] at hprod_fin
    exact lt_irrefl ⊤ hprod_fin
  have heq : ∫⁻ ξ : Space n, ‖Real.exp (-lam * ‖ξ‖ ^ q)‖ₑ = ∫⁻ ξ : Space n, φ ξ * f ‖ξ‖ := by
    refine lintegral_congr fun ξ => by simp [φ, f, Real.enorm_eq_ofReal (Real.exp_pos _).le]
  rwa [heq]

lemma integrable_rpow_mul_exp_neg_rpow_space {n : ℕ} (hn : 0 < n) {p lam q : ℝ}
    (hp : 0 ≤ p) (hlam : 0 < lam) (hq : 0 < q) :
    Integrable (fun ξ : Space n => ‖ξ‖ ^ p * Real.exp (-lam * ‖ξ‖ ^ q)) volume := by
  have hint_half := integrable_exp_neg_rpow_space hn (half_pos hlam) hq
  have hbd : ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → r ^ p * Real.exp (-(lam / 2) * r ^ q) ≤ C := by
    have htend : Tendsto (fun r : ℝ => r ^ p * Real.exp (-(lam / 2) * r ^ q)) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun u : ℝ => u ^ (p / q) * Real.exp (-(lam / 2) * u)) atTop (𝓝 0) := by
        have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / q) (lam / 2) (half_pos hlam)
        simpa [neg_mul] using h1
      have h2 := hcomp.comp (tendsto_rpow_atTop hq)
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      simp only [Function.comp_apply]
      rw [← Real.rpow_mul hr.le, mul_div_cancel₀ _ hq.ne']
    obtain ⟨M, hM⟩ := (htend.eventually (ge_mem_nhds zero_lt_one)).exists_forall_of_atTop
    have hcont : ContinuousOn (fun r : ℝ => r ^ p * Real.exp (-(lam / 2) * r ^ q)) (Icc 0 (max M 0)) := by
      refine ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr hp) ?_
      exact ContinuousOn.rexp (ContinuousOn.mul continuousOn_const
        (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr hq.le))
    obtain ⟨C0, hC0⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    refine ⟨max C0 1, fun r hr => ?_⟩
    rcases le_or_gt r (max M 0) with hle | hgt
    · exact le_trans (hC0 ⟨r, ⟨hr, hle⟩, rfl⟩) (le_max_left _ _)
    · exact le_trans (hM r (le_trans (le_max_left _ _) hgt.le)) (le_max_right _ _)
  obtain ⟨C, hC⟩ := hbd
  refine Integrable.mono' (hint_half.const_mul (max C 0))
    (by fun_prop : Measurable fun ξ : Space n => ‖ξ‖ ^ p * Real.exp (-lam * ‖ξ‖ ^ q)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  have hnn : 0 ≤ ‖ξ‖ ^ p * Real.exp (-lam * ‖ξ‖ ^ q) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) p) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn]
  have hsplit : Real.exp (-lam * ‖ξ‖ ^ q) =
      Real.exp (-(lam / 2) * ‖ξ‖ ^ q) * Real.exp (-(lam / 2) * ‖ξ‖ ^ q) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_trans (hC ‖ξ‖ (norm_nonneg ξ)) (le_max_left _ _))
    (Real.exp_pos _).le

/-! ### Unit ball Beta-function integral (used in `SubcriticalContour.lean` for `q < 1`) -/

lemma real_beta_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hC := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ)) (t := (b : ℂ))
    (by simpa using ha) (by simpa using hb)
  have hbeta_eq : ((a : ℂ).betaIntegral (b : ℂ)) =
      ((∫ u in Ioo (0 : ℝ) 1, u ^ (a - 1) * (1 - u) ^ (b - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    simp only [mem_Ioo] at hu
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.1.le, Complex.ofReal_cpow (by linarith : 0 ≤ 1 - u)]
    push_cast; rfl
  rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add,
    Complex.Gamma_ofReal, hbeta_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at hC
  have hR := Complex.ofReal_injective hC
  have hGne : Real.Gamma (a + b) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  exact (eq_div_iff hGne).mpr (by linarith)

lemma integral_Ioo_one_sub_sq_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ s in Ioo (0 : ℝ) 1, s ^ (a - 1) * (1 - s ^ 2) ^ (b - 1) =
      (1 / 2) * Real.Gamma (a / 2) * Real.Gamma b / Real.Gamma (a / 2 + b) := by
  have himg : (fun s : ℝ => s ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact ⟨sq_pos_of_pos hs0, by nlinarith⟩
    · intro ⟨hu0, hu1⟩
      refine ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt hu0.le⟩
      rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioo (0 : ℝ) 1) (f := fun s : ℝ => s ^ 2) (f' := fun s : ℝ => 2 * s)
    measurableSet_Ioo
    (fun s _ => by simpa using (hasDerivAt_pow 2 s).hasDerivWithinAt)
    (fun x hx y hy hxy => by
      simp only [mem_Ioo] at hx hy
      nlinarith [sq_nonneg (x - y)])
    (fun u : ℝ => u ^ (a / 2 - 1) * (1 - u) ^ (b - 1))
  rw [himg, real_beta_integral (div_pos ha (by norm_num)) hb] at hch
  have h2 : ∫ s in Ioo (0 : ℝ) 1, |(2 : ℝ) * s| • ((s ^ 2) ^ (a / 2 - 1) * (1 - s ^ 2) ^ (b - 1)) =
      2 * ∫ s in Ioo (0 : ℝ) 1, s ^ (a - 1) * (1 - s ^ 2) ^ (b - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    simp only [mem_Ioo] at hs
    simp only [smul_eq_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * s)]
    have hpow1 : (s ^ 2) ^ (a / 2 - 1) = s ^ (a - 2) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.1.le]
      congr 1; norm_num; ring
    have hpow2 : s * s ^ (a - 2) = s ^ (a - 1) := by
      conv_lhs => arg 1; rw [← Real.rpow_one s]
      rw [← Real.rpow_add hs.1]
      congr 1; ring
    rw [hpow1]
    calc
      2 * s * (s ^ (a - 2) * (1 - s ^ 2) ^ (b - 1))
          = 2 * ((s * s ^ (a - 2)) * (1 - s ^ 2) ^ (b - 1)) := by ring
      _ = 2 * (s ^ (a - 1) * (1 - s ^ 2) ^ (b - 1)) := by rw [hpow2]
  rw [h2] at hch
  have hgoal : (1 / 2) * Real.Gamma (a / 2) * Real.Gamma b / Real.Gamma (a / 2 + b) =
      (Real.Gamma (a / 2) * Real.Gamma b / Real.Gamma (a / 2 + b)) / 2 := by ring
  rw [hgoal, hch]
  ring

lemma integral_ball_one_sub_sq_rpow {m : ℕ} (hm : 0 < m) {b : ℝ} (hb : 0 ≤ b) :
    ∫ u in {u : Space m | ‖u‖ < 1}, (1 - ‖u‖ ^ 2) ^ b =
      Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (b + 1) / Real.Gamma ((m : ℝ) / 2 + (b + 1)) := by
  let φ : Space m → ENNReal := fun _ => 1
  let f : ℝ → ENNReal := fun s => if s < 1 then ENNReal.ofReal ((1 - s ^ 2) ^ b) else 0
  let g : ℝ → ENNReal := fun s => ENNReal.ofReal (Real.exp (-s ^ 2))
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop) measurable_const
  have hg_meas : Measurable g := by dsimp [g]; fun_prop
  have hscale := lintegral_radial_scaling_eq hm (le_refl (0 : ℝ))
    (measurable_const : Measurable φ) (fun t _ _ => by simp) hf_meas hg_meas
  have hG_space : ∫⁻ η : Space m, φ η * g ‖η‖ = ENNReal.ofReal (Real.pi ^ ((m : ℝ) / 2)) := by
    have hval := integral_space_coord_pow_gaussian hm 0
    simp only [mul_zero, pow_zero, one_mul, Nat.cast_zero, zero_add] at hval
    rw [Real.Gamma_one_half_eq] at hval
    have hpi : √Real.pi * Real.pi ^ (((m : ℝ) - 1) / 2) = Real.pi ^ ((m : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
      congr 1; ring
    rw [hpi] at hval
    have hint_g : Integrable (fun η : Space m => Real.exp (-‖η‖ ^ 2)) volume := by
      have := integrable_exp_neg_rpow_space hm zero_lt_one (by norm_num : (0 : ℝ) < 2)
      refine this.congr (Eventually.of_forall fun η => ?_)
      dsimp only
      have hsq : ‖η‖ ^ (2 : ℝ) = ‖η‖ ^ 2 := by exact_mod_cast Real.rpow_natCast ‖η‖ 2
      rw [hsq]; ring_nf
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_g
      (Eventually.of_forall fun η => (Real.exp_pos _).le)]
    refine lintegral_congr fun η => by simp [φ, g]
  have h1d_g : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ ((m : ℝ) + 0 - 1)) * g u =
      ENNReal.ofReal ((1 / 2) * Real.Gamma ((m : ℝ) / 2)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hint_u := integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow hm_pos zero_lt_one (by norm_num : (0 : ℝ) < 2)
    have hval := integral_Ioi_rpow_mul_exp_neg_mul_rpow hm_pos zero_lt_one (by norm_num : (0 : ℝ) < 2)
    rw [Real.one_rpow, mul_one] at hval
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_u]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      simp only [mem_Ioi] at hu
      dsimp [g]
      rw [add_zero, ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
      congr 2
      have hsq : u ^ (2 : ℝ) = u ^ 2 := by exact_mod_cast Real.rpow_natCast u 2
      rw [hsq]; ring
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
      simp only [mem_Ioi] at hu
      exact mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
  have h1d_f : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ ((m : ℝ) + 0 - 1)) * f s =
      ENNReal.ofReal ((1 / 2) * Real.Gamma ((m : ℝ) / 2) * Real.Gamma (b + 1) /
        Real.Gamma ((m : ℝ) / 2 + (b + 1))) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hb1 : 0 < b + 1 := by linarith
    have hint_s : IntegrableOn (fun s : ℝ => s ^ ((m : ℝ) - 1) * (1 - s ^ 2) ^ ((b + 1) - 1)) (Ioo 0 1) volume := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      refine Integrable.mono' (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)))
        (by fun_prop : Measurable fun s : ℝ => s ^ ((m : ℝ) - 1) * (1 - s ^ 2) ^ ((b + 1) - 1)).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs => ?_))
      have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hnn : 0 ≤ s ^ ((m : ℝ) - 1) * (1 - s ^ 2) ^ ((b + 1) - 1) :=
        mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg h1 _)
      rw [Real.norm_of_nonneg hnn]
      have hle1 : s ^ ((m : ℝ) - 1) ≤ 1 := Real.rpow_le_one hs.1.le hs.2.le (by linarith)
      have hle2 : (1 - s ^ 2) ^ ((b + 1) - 1) ≤ 1 := by
        rw [add_sub_cancel_right]
        exact Real.rpow_le_one h1 (by nlinarith [hs.1]) hb
      nlinarith [Real.rpow_nonneg h1 ((b + 1) - 1)]
    have hval := integral_Ioo_one_sub_sq_rpow hm_pos hb1
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_s]
    · rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun s => ?_
      by_cases hs0 : 0 < s
      · by_cases hs1 : s < 1
        · have hmem : s ∈ Ioo (0 : ℝ) 1 := ⟨hs0, hs1⟩
          simp only [indicator_of_mem hmem, indicator_of_mem (mem_Ioi.mpr hs0), f, hs1, ite_true,
            add_zero, add_sub_cancel_right]
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
        · have hnot : s ∉ Ioo (0 : ℝ) 1 := fun h => hs1 h.2
          simp only [indicator_of_notMem hnot, indicator_of_mem (mem_Ioi.mpr hs0), f, hs1, ite_false,
            mul_zero]
      · have hnot1 : s ∉ Ioo (0 : ℝ) 1 := fun h => hs0 h.1
        have hnot2 : s ∉ Ioi (0 : ℝ) := fun h => hs0 h
        simp only [indicator_of_notMem hnot1, indicator_of_notMem hnot2]
    · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs => ?_)
      have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      exact mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg h1 _)
  rw [hG_space, h1d_g, h1d_f] at hscale
  set RHS_real : ℝ :=
    Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (b + 1) / Real.Gamma ((m : ℝ) / 2 + (b + 1))
  have hGden_pos : 0 < (1 / 2 : ℝ) * Real.Gamma ((m : ℝ) / 2) := by
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (m : ℝ) / 2)
    positivity
  have hRHS_nn : 0 ≤ RHS_real := by
    have h1 := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < b + 1)
    have h2 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (m : ℝ) / 2 + (b + 1))
    dsimp [RHS_real]; positivity
  have hLHS_eq : ∫⁻ u : Space m, φ u * f ‖u‖ = ENNReal.ofReal RHS_real := by
    have hmul_eq :
        (∫⁻ u : Space m, φ u * f ‖u‖) * ENNReal.ofReal ((1 / 2) * Real.Gamma ((m : ℝ) / 2)) =
          ENNReal.ofReal RHS_real * ENNReal.ofReal ((1 / 2) * Real.Gamma ((m : ℝ) / 2)) := by
      rw [hscale, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hRHS_nn]
      congr 1
      have hg1 : Real.Gamma ((m : ℝ) / 2 + (b + 1)) ≠ 0 :=
        ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
      dsimp [RHS_real]; field_simp [hg1]
    exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr hGden_pos).ne' ENNReal.ofReal_ne_top).mp hmul_eq
  have hset_meas : MeasurableSet {u : Space m | ‖u‖ < 1} :=
    measurableSet_lt measurable_norm measurable_const
  have hint_ball : IntegrableOn (fun u : Space m => (1 - ‖u‖ ^ 2) ^ b) {u : Space m | ‖u‖ < 1} volume := by
    refine ⟨(by fun_prop : Measurable fun u : Space m => (1 - ‖u‖ ^ 2) ^ b).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← lintegral_indicator hset_meas]
    have heq : ∫⁻ u : Space m, {u : Space m | ‖u‖ < 1}.indicator (fun u => ‖(1 - ‖u‖ ^ 2) ^ b‖ₑ) u =
        ∫⁻ u : Space m, φ u * f ‖u‖ := by
      refine lintegral_congr fun u => ?_
      by_cases hu : ‖u‖ < 1
      · have h1 : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
        simp only [indicator_of_mem (show u ∈ {u : Space m | ‖u‖ < 1} from hu), φ, f, hu,
          ite_true, one_mul, Real.enorm_eq_ofReal (Real.rpow_nonneg h1 b)]
      · simp only [indicator_of_notMem (show u ∉ {u : Space m | ‖u‖ < 1} from hu), φ, f, hu,
          ite_false, mul_zero]
    rw [heq, hLHS_eq]
    exact ENNReal.ofReal_lt_top
  have hof : ENNReal.ofReal (∫ u in {u : Space m | ‖u‖ < 1}, (1 - ‖u‖ ^ 2) ^ b) =
      ENNReal.ofReal RHS_real := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_ball
      ((ae_restrict_iff' hset_meas).mpr (Eventually.of_forall fun u hu => by
        exact Real.rpow_nonneg (by nlinarith [norm_nonneg u, show ‖u‖ < 1 from hu]) b))]
    rw [← hLHS_eq, ← lintegral_indicator hset_meas]
    refine lintegral_congr fun u => ?_
    by_cases hu : ‖u‖ < 1
    · simp only [indicator_of_mem (show u ∈ {u : Space m | ‖u‖ < 1} from hu), φ, f, hu,
        ite_true, one_mul]
    · simp only [indicator_of_notMem (show u ∉ {u : Space m | ‖u‖ < 1} from hu), φ, f, hu,
        ite_false, mul_zero]
  have hint_nn : 0 ≤ ∫ u in {u : Space m | ‖u‖ < 1}, (1 - ‖u‖ ^ 2) ^ b := by
    refine setIntegral_nonneg hset_meas fun u hu => ?_
    exact Real.rpow_nonneg (by nlinarith [norm_nonneg u, show ‖u‖ < 1 from hu]) b
  exact (ENNReal.ofReal_eq_ofReal_iff hint_nn hRHS_nn).mp hof

/-! ### Real-λ kernel identity for `q > 1` -/

lemma explicitKernel_eq_integral_above_real {n : ℕ} (hn : 0 < n) {q lam : ℝ}
    (hq1 : 1 < q) (hlam : 0 < lam) (x : Space n) :
    explicitKernel n q (lam : ℂ) ‖x‖ =
      (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q (lam : ℂ) ξ := by
  have hq0 : 0 < q := by linarith
  have hnotlt : ¬ q < 1 := not_lt.mpr hq1.le
  have hne1 : q ≠ 1 := ne_of_gt hq1
  simp only [explicitKernel, hnotlt, hne1, ite_false]
  have hdom_int : Integrable (fun ξ : Space n => Real.exp (‖x‖ * ‖ξ‖ - lam * ‖ξ‖ ^ q)) volume := by
    have hint_half := integrable_exp_neg_rpow_space hn (half_pos hlam) hq0
    have hbd : ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → ‖x‖ * r - (lam / 2) * r ^ q ≤ C := by
      have hpow_top : Tendsto (fun r : ℝ => (lam / 2) * r ^ (q - 1)) atTop atTop :=
        (tendsto_rpow_atTop (by linarith : 0 < q - 1)).const_mul_atTop (half_pos hlam)
      obtain ⟨M, hM⟩ := (hpow_top.eventually_ge_atTop ‖x‖).exists_forall_of_atTop
      have hcont : ContinuousOn (fun r : ℝ => ‖x‖ * r - (lam / 2) * r ^ q) (Icc 0 (max M 1)) :=
        (continuousOn_const.mul continuousOn_id).sub
          (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr hq0.le))
      obtain ⟨C0, hC0⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
      refine ⟨max C0 0, fun r hr => ?_⟩
      rcases le_or_gt r (max M 1) with hle | hgt
      · exact le_trans (hC0 ⟨r, ⟨hr, hle⟩, rfl⟩) (le_max_left _ _)
      · have hr_pos : 0 < r := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) hgt.le
        have hM_r : ‖x‖ ≤ (lam / 2) * r ^ (q - 1) := hM r (le_trans (le_max_left M 1) hgt.le)
        have hrr : r * r ^ (q - 1) = r ^ q := by
          conv_lhs => arg 1; rw [← Real.rpow_one r]
          rw [← Real.rpow_add hr_pos]; congr 1; ring
        have hneg : ‖x‖ * r - (lam / 2) * r ^ q ≤ 0 := by
          have := mul_le_mul_of_nonneg_right hM_r hr_pos.le
          nlinarith [hrr]
        exact le_trans hneg (le_max_right _ _)
    obtain ⟨C, hC⟩ := hbd
    refine Integrable.mono' (hint_half.const_mul (Real.exp C))
      (by fun_prop : Measurable fun ξ : Space n => Real.exp (‖x‖ * ‖ξ‖ - lam * ‖ξ‖ ^ q)).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := hC ‖ξ‖ (norm_nonneg ξ)
    linarith
  have hterm_int : ∀ m : ℕ, Integrable
      (fun ξ : Space n =>
        (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ m / (m.factorial : ℂ) * dampedMultiplier q (lam : ℂ) ξ) volume := by
    intro m
    have hint_m := integrable_rpow_mul_exp_neg_rpow_space hn (Nat.cast_nonneg m) hlam hq0
    have hmeas : Measurable (fun ξ : Space n =>
        (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ m / (m.factorial : ℂ) * dampedMultiplier q (lam : ℂ) ξ) := by
      have hinner : Measurable (fun ξ : Space n => ⟪x, ξ⟫_ℝ) :=
        (continuous_const.inner continuous_id).measurable
      change Measurable (fun ξ : Space n =>
        (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ m / (m.factorial : ℂ) *
          Complex.exp (-(lam : ℂ) * (‖ξ‖ ^ q : ℝ)))
      fun_prop
    refine Integrable.mono' (hint_m.const_mul (‖x‖ ^ m / (m.factorial : ℝ)))
      hmeas.aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    unfold dampedMultiplier
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_natCast, Complex.norm_exp]
    have hre : (-(lam : ℂ) * ((‖ξ‖ ^ q : ℝ) : ℂ)).re = -lam * ‖ξ‖ ^ q := by
      simp [Complex.mul_re]
    rw [hre]
    have hcs : ‖⟪x, ξ⟫_ℝ‖ ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm x ξ
    have hpow : ‖⟪x, ξ⟫_ℝ‖ ^ m ≤ ‖x‖ ^ m * ‖ξ‖ ^ (m : ℝ) := by
      rw [Real.rpow_natCast, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hcs m
    calc
      ‖⟪x, ξ⟫_ℝ‖ ^ m / (m.factorial : ℝ) * Real.exp (-lam * ‖ξ‖ ^ q)
          ≤ (‖x‖ ^ m * ‖ξ‖ ^ (m : ℝ)) / (m.factorial : ℝ) * Real.exp (-lam * ‖ξ‖ ^ q) := by
            gcongr
      _ = ‖x‖ ^ m / (m.factorial : ℝ) * (‖ξ‖ ^ (m : ℝ) * Real.exp (-lam * ‖ξ‖ ^ q)) := by ring
  have htend_int :
      Tendsto (fun N : ℕ =>
        ∑ m ∈ Finset.range N,
          ∫ ξ : Space n,
            (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ m / (m.factorial : ℂ) * dampedMultiplier q (lam : ℂ) ξ)
        atTop (𝓝 (∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q (lam : ℂ) ξ)) := by
    have hrew : ∀ N : ℕ,
        ∑ m ∈ Finset.range N,
            ∫ ξ : Space n,
              (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ m / (m.factorial : ℂ) * dampedMultiplier q (lam : ℂ) ξ =
          ∫ ξ : Space n,
            (∑ m ∈ Finset.range N, (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ m / (m.factorial : ℂ)) *
              dampedMultiplier q (lam : ℂ) ξ := by
      intro N
      rw [← MeasureTheory.integral_finsetSum _ fun m _ => hterm_int m]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [← Finset.sum_mul]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun ξ : Space n => Real.exp (‖x‖ * ‖ξ‖ - lam * ‖ξ‖ ^ q)) ?_ hdom_int ?_ ?_
    · intro N
      have hsum : Integrable (fun ξ : Space n => ∑ m ∈ Finset.range N,
          (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ m / (m.factorial : ℂ) * dampedMultiplier q (lam : ℂ) ξ) volume :=
        MeasureTheory.integrable_finsetSum _ fun m _ => hterm_int m
      exact (hsum.congr (Eventually.of_forall fun ξ => (Finset.sum_mul _ _ _).symm)).aestronglyMeasurable
    · intro N
      refine Eventually.of_forall fun ξ => ?_
      unfold dampedMultiplier
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(lam : ℂ) * ((‖ξ‖ ^ q : ℝ) : ℂ)).re = -lam * ‖ξ‖ ^ q := by simp [Complex.mul_re]
      rw [hre]
      have hsum_le : ‖∑ m ∈ Finset.range N, (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ m / (m.factorial : ℂ)‖ ≤
          Real.exp (‖x‖ * ‖ξ‖) := by
        calc
          ‖∑ m ∈ Finset.range N, (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ m / (m.factorial : ℂ)‖
              ≤ ∑ m ∈ Finset.range N, ‖(Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ m / (m.factorial : ℂ)‖ :=
                norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.range N, (‖x‖ * ‖ξ‖) ^ m / (m.factorial : ℝ) := by
                refine Finset.sum_le_sum fun m _ => ?_
                rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                  Complex.norm_natCast]
                gcongr
                exact abs_real_inner_le_norm x ξ
          _ ≤ Real.exp (‖x‖ * ‖ξ‖) := Real.sum_le_exp_of_nonneg (by positivity) N
      calc
        ‖∑ m ∈ Finset.range N, (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ m / (m.factorial : ℂ)‖ *
            Real.exp (-lam * ‖ξ‖ ^ q)
            ≤ Real.exp (‖x‖ * ‖ξ‖) * Real.exp (-lam * ‖ξ‖ ^ q) := by gcongr
        _ = Real.exp (‖x‖ * ‖ξ‖ - lam * ‖ξ‖ ^ q) := by rw [← Real.exp_add]; congr 1; ring
    · refine Eventually.of_forall fun ξ => ?_
      unfold inversePhase
      have hexp := (Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))).tendsto_sum_nat
      exact hexp.mul_const _
  have hodd : ∀ k : ℕ,
      ∫ ξ : Space n,
        (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ (2 * k + 1) / (((2 * k + 1).factorial : ℂ)) *
          dampedMultiplier q (lam : ℂ) ξ = 0 := by
    intro k
    have hneg := MeasureTheory.integral_neg_eq_self
      (fun ξ : Space n =>
        (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ (2 * k + 1) / (((2 * k + 1).factorial : ℂ)) *
          dampedMultiplier q (lam : ℂ) ξ) volume
    have hflip :
        (fun ξ : Space n =>
          (Complex.I * (⟪x, -ξ⟫_ℝ : ℂ)) ^ (2 * k + 1) / (((2 * k + 1).factorial : ℂ)) *
            dampedMultiplier q (lam : ℂ) (-ξ)) =
        (fun ξ : Space n =>
          -((Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ (2 * k + 1) / (((2 * k + 1).factorial : ℂ)) *
            dampedMultiplier q (lam : ℂ) ξ)) := by
      funext ξ
      unfold dampedMultiplier
      rw [inner_neg_right, norm_neg, Complex.ofReal_neg, mul_neg, Odd.neg_pow ⟨k, rfl⟩,
        neg_div, neg_mul]
    rw [hflip, integral_neg] at hneg
    have h2 : (2 : ℂ) * ∫ ξ : Space n,
        (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ (2 * k + 1) / (((2 * k + 1).factorial : ℂ)) *
          dampedMultiplier q (lam : ℂ) ξ = 0 := by
      linear_combination -hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have heven : ∀ k : ℕ,
      (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : Space n,
          (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ (2 * k) / (((2 * k).factorial : ℂ)) *
            dampedMultiplier q (lam : ℂ) ξ =
        radialTermAbove n q (lam : ℂ) ‖x‖ k := by
    intro k
    have hrot := integral_radial_inner_eq hn x
      (fun r ip => (Complex.I * (ip : ℂ)) ^ (2 * k) / (((2 * k).factorial : ℂ)) *
        Complex.exp (-(lam : ℂ) * (r ^ q : ℝ)))
    change (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : Space n, (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ (2 * k) / (((2 * k).factorial : ℂ)) *
          Complex.exp (-(lam : ℂ) * (‖ξ‖ ^ q : ℝ)) = _
    rw [hrot]
    have hrew_int :
        (fun ξ : Space n =>
          (Complex.I * ((‖x‖ * ξ ⟨0, hn⟩ : ℝ) : ℂ)) ^ (2 * k) / (((2 * k).factorial : ℂ)) *
            Complex.exp (-(lam : ℂ) * (‖ξ‖ ^ q : ℝ))) =
        (fun ξ : Space n =>
          (((-1 : ℝ) ^ k * ‖x‖ ^ (2 * k) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) *
            (((ξ ⟨0, hn⟩) ^ (2 * k) * Real.exp (-lam * ‖ξ‖ ^ q) : ℝ) : ℂ)) := by
      funext ξ
      have hI : Complex.I ^ (2 * k) = ((-1 : ℝ) ^ k : ℂ) := by
        rw [pow_mul, Complex.I_sq]; norm_cast
      rw [mul_pow, hI, Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
      have hexp : Complex.exp (-(lam : ℂ) * (‖ξ‖ ^ q : ℝ)) =
          ((Real.exp (-lam * ‖ξ‖ ^ q) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hexp]; push_cast; ring
    rw [hrew_int, integral_const_mul, integral_complex_ofReal,
      integral_space_coord_pow_mul_exp_neg_rpow hn k hlam hq0]
    unfold radialTermAbove
    dsimp only
    have hcp : (lam : ℂ) ^ (-((((n : ℝ) + 2 * (k : ℝ)) / q : ℝ) : ℂ)) =
        ((lam ^ (-(((n : ℝ) + 2 * (k : ℝ)) / q)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hlam.le, Complex.ofReal_neg]
    rw [hcp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hdup := gamma_half_add_nat_div_factorial k
    have hpi_comb : Real.pi ^ (((n : ℝ) - 1) / 2) * √Real.pi = Real.pi ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
      congr 1; ring
    have hpi_split : Real.pi ^ n = Real.pi ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_add Real.pi_pos, show (n : ℝ) / 2 + (n : ℝ) / 2 = (n : ℝ) by ring,
        Real.rpow_natCast]
    have hneg_r : (-‖x‖ ^ 2 / 4) ^ k = (-1 : ℝ) ^ k * ‖x‖ ^ (2 * k) / (4 : ℝ) ^ k := by
      rw [show -‖x‖ ^ 2 / 4 = (-1) * ‖x‖ ^ 2 / 4 by ring, div_pow, mul_pow, ← pow_mul, mul_comm 2 k]
    rw [hneg_r]
    have hfac_k_ne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have h4_ne : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hgam_ne : Real.Gamma ((n : ℝ) / 2 + (k : ℝ)) ≠ 0 :=
      ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
    have hpi_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos Real.pi_pos _)
    have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hmul_eq :
        (1 / (2 * Real.pi) ^ n) * ((-1 : ℝ) ^ k * ‖x‖ ^ (2 * k) / ((2 * k).factorial : ℝ) *
          (2 / q * lam ^ (-(((n : ℝ) + 2 * (k : ℝ)) / q)) * Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / q) *
            Real.Gamma ((k : ℝ) + 1 / 2) * Real.pi ^ (((n : ℝ) - 1) / 2) /
            Real.Gamma ((n : ℝ) / 2 + (k : ℝ)))) =
        (1 / ((2 : ℝ) ^ n * (Real.pi ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2)))) *
          ((-1 : ℝ) ^ k * ‖x‖ ^ (2 * k)) * (Real.Gamma ((k : ℝ) + 1 / 2) / ((2 * k).factorial : ℝ)) *
          (2 / q * lam ^ (-(((n : ℝ) + 2 * (k : ℝ)) / q)) * Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / q) *
            Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma ((n : ℝ) / 2 + (k : ℝ))) := by
      rw [mul_pow, hpi_split]; ring
    rw [hmul_eq, hdup]
    calc
      1 / ((2 : ℝ) ^ n * (Real.pi ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2))) *
          ((-1 : ℝ) ^ k * ‖x‖ ^ (2 * k)) * (√Real.pi / (4 ^ k * (k.factorial : ℝ))) *
          (2 / q * lam ^ (-(((n : ℝ) + 2 * (k : ℝ)) / q)) * Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / q) *
            Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma ((n : ℝ) / 2 + (k : ℝ)))
          = (2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) *
              ((-1 : ℝ) ^ k * ‖x‖ ^ (2 * k) / 4 ^ k) * Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / q) /
              ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ)))) *
            lam ^ (-(((n : ℝ) + 2 * (k : ℝ)) / q)) *
            ((Real.pi ^ (((n : ℝ) - 1) / 2) * √Real.pi) / Real.pi ^ ((n : ℝ) / 2)) := by
            field_simp [h2n_ne, hpi_ne, h4_ne, hfac_k_ne, hq0.ne', hgam_ne]
      _ = 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q) *
            ((-1 : ℝ) ^ k * ‖x‖ ^ (2 * k) / 4 ^ k) * Real.Gamma (((n : ℝ) + 2 * (k : ℝ)) / q) /
            ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + (k : ℝ))) *
            lam ^ (-(((n : ℝ) + 2 * (k : ℝ)) / q)) := by
            rw [hpi_comb, div_self hpi_ne, mul_one]
  have hsum_above := (summable_radialTermAbove hn hq1 (Complex.ofReal_ne_zero.mpr hlam.ne')
    (norm_nonneg x)).hasSum.tendsto_sum_nat
  have h2N : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun N hN => by omega⟩
  have hsubseq :
      Tendsto (fun N : ℕ =>
        (1 / (2 * Real.pi) ^ n : ℝ) *
          ∑ m ∈ Finset.range (2 * N),
            ∫ ξ : Space n,
              (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ m / (m.factorial : ℂ) * dampedMultiplier q (lam : ℂ) ξ)
        atTop (𝓝 ((1 / (2 * Real.pi) ^ n : ℝ) *
          ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q (lam : ℂ) ξ)) :=
    (htend_int.comp h2N).const_mul _
  have heq_sums : ∀ N : ℕ,
      (1 / (2 * Real.pi) ^ n : ℝ) *
        ∑ m ∈ Finset.range (2 * N),
          ∫ ξ : Space n,
            (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) ^ m / (m.factorial : ℂ) * dampedMultiplier q (lam : ℂ) ξ =
      ∑ k ∈ Finset.range N, radialTermAbove n q (lam : ℂ) ‖x‖ k := by
    intro N
    induction N with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        hodd M, add_zero, mul_add, ih, heven M, Finset.sum_range_succ]
  simp_rw [heq_sums] at hsubseq
  exact tendsto_nhds_unique hsum_above hsubseq

/-! ### Real-λ kernel identity for `q = 1` (Glasser subordination & Poisson kernel) -/

lemma exp_neg_mul_eq_integral_gaussian {lam a : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a) :
    Real.exp (-lam * a) =
      (lam / √(4 * Real.pi)) *
        ∫ s in Ioi (0 : ℝ), s ^ (-(3 : ℝ) / 2) * Real.exp (-lam ^ 2 / (4 * s) - s * a ^ 2) := by
  have hs_to_t :
      ∫ s in Ioi (0 : ℝ), s ^ (-(3 : ℝ) / 2) * Real.exp (-lam ^ 2 / (4 * s) - s * a ^ 2) =
        2 * ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-lam ^ 2 / (4 * t ^ 2) - t ^ 2 * a ^ 2) := by
    have hcomp := MeasureTheory.integral_comp_rpow_Ioi
      (g := fun s : ℝ => s ^ (-(3 : ℝ) / 2) * Real.exp (-lam ^ 2 / (4 * s) - s * a ^ 2))
      (p := (2 : ℝ)) (by norm_num)
    rw [← hcomp, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [mem_Ioi] at ht
    simp only [smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsq : t ^ (2 : ℝ) = t ^ 2 := by exact_mod_cast Real.rpow_natCast t 2
    have hpow1 : (t ^ (2 : ℝ)) ^ (-(3 : ℝ) / 2) = t ^ (-3 : ℝ) := by
      rw [← Real.rpow_mul ht.le]; congr 1; ring
    have hpow2 : t ^ ((2 : ℝ) - 1) * t ^ (-3 : ℝ) = t ^ (-2 : ℝ) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    rw [hpow1, hsq]
    calc
      2 * t ^ ((2 : ℝ) - 1) * (t ^ (-3 : ℝ) * Real.exp (-lam ^ 2 / (4 * t ^ 2) - t ^ 2 * a ^ 2))
          = 2 * ((t ^ ((2 : ℝ) - 1) * t ^ (-3 : ℝ)) * Real.exp (-lam ^ 2 / (4 * t ^ 2) - t ^ 2 * a ^ 2)) := by ring
      _ = 2 * (t ^ (-2 : ℝ) * Real.exp (-lam ^ 2 / (4 * t ^ 2) - t ^ 2 * a ^ 2)) := by rw [hpow2]
  rw [hs_to_t]
  have hcomplete :
      ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-lam ^ 2 / (4 * t ^ 2) - t ^ 2 * a ^ 2) =
        Real.exp (-lam * a) *
          ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-(lam / (2 * t) - a * t) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [mem_Ioi] at ht
    have harg : -lam ^ 2 / (4 * t ^ 2) - t ^ 2 * a ^ 2 = -lam * a + -(lam / (2 * t) - a * t) ^ 2 := by
      field_simp [ht.ne']; ring
    rw [harg, Real.exp_add]; ring
  rw [hcomplete]
  have hsqrt4 : √(4 * Real.pi) = 2 * √Real.pi := by
    rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by norm_num]
  suffices hmain : ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-(lam / (2 * t) - a * t) ^ 2) =
      √Real.pi / lam by
    rw [hmain, hsqrt4]
    field_simp [hlam.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ioi (0 : ℝ)) (f := fun t : ℝ => (lam / 2) / t) (f' := fun t : ℝ => -((lam / 2) / t ^ 2))
      measurableSet_Ioi
      (fun t ht => (hasDerivAt_const_div (lam / 2) (mem_Ioi.mp ht).ne').hasDerivWithinAt)
      (fun x hx y hy hxy => by
        simp only [mem_Ioi] at hx hy
        dsimp at hxy
        have h1 := congr_arg (fun z => z * x * y) hxy
        field_simp [hx.ne', hy.ne'] at h1
        exact h1.symm)
      (fun u : ℝ => Real.exp (-u ^ 2))
    have himg : (fun t : ℝ => (lam / 2) / t) '' Ioi 0 = Ioi 0 := by
      ext u; simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨t, ht, rfl⟩; positivity
      · intro hu; exact ⟨(lam / 2) / u, by positivity, by field_simp [hlam.ne', hu.ne']⟩
    rw [himg] at hch
    have hIoi : ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2) = √Real.pi / 2 := by
      simpa using integral_gaussian_Ioi (1 : ℝ)
    rw [hIoi] at hch
    have h2 : ∫ t in Ioi (0 : ℝ), |-((lam / 2) / t ^ 2)| • Real.exp (-((lam / 2) / t) ^ 2) =
        (lam / 2) * ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-(lam / (2 * t) - 0 * t) ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [mem_Ioi] at ht
      simp only [smul_eq_mul, abs_neg, abs_of_pos (by positivity : 0 < (lam / 2) / t ^ 2),
        zero_mul, sub_zero]
      have ht2 : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
        rw [Real.rpow_neg ht.le]; congr 1; exact_mod_cast Real.rpow_natCast t 2
      rw [ht2, show (lam / 2) / t = lam / (2 * t) by ring]
      ring
    rw [h2] at hch
    have hcancel : (2 / lam) * (lam / 2) = 1 := by field_simp [hlam.ne']
    calc
      ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-(lam / (2 * t) - 0 * t) ^ 2)
          = (2 / lam) * ((lam / 2) * ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-(lam / (2 * t) - 0 * t) ^ 2)) := by
            rw [← mul_assoc, hcancel, one_mul]
      _ = (2 / lam) * (√Real.pi / 2) := by rw [← hch]
      _ = √Real.pi / lam := by field_simp [hlam.ne']
  · set I1 : ℝ := ∫ t in Ioi (0 : ℝ), (lam / (2 * t ^ 2)) * Real.exp (-(lam / (2 * t) - a * t) ^ 2)
    set I2 : ℝ := ∫ t in Ioi (0 : ℝ), a * Real.exp (-(lam / (2 * t) - a * t) ^ 2)
    have hI1_eq_I2 : I1 = I2 := by
      have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (s := Ioi (0 : ℝ)) (f := fun v : ℝ => (lam / (2 * a)) / v)
        (f' := fun v : ℝ => -((lam / (2 * a)) / v ^ 2))
        measurableSet_Ioi
        (fun v hv => (hasDerivAt_const_div (lam / (2 * a)) (mem_Ioi.mp hv).ne').hasDerivWithinAt)
        (fun x hx y hy hxy => by
          simp only [mem_Ioi] at hx hy
          dsimp at hxy
          have h1 := congr_arg (fun z => z * x * y) hxy
          field_simp [hx.ne', hy.ne'] at h1
          exact h1.symm)
        (fun t : ℝ => a * Real.exp (-(lam / (2 * t) - a * t) ^ 2))
      have himg : (fun v : ℝ => (lam / (2 * a)) / v) '' Ioi 0 = Ioi 0 := by
        ext t; simp only [mem_image, mem_Ioi]
        constructor
        · rintro ⟨v, hv, rfl⟩; positivity
        · intro ht; exact ⟨(lam / (2 * a)) / t, by positivity, by field_simp [hlam.ne', ha_pos.ne', ht.ne']⟩
      rw [himg] at hch
      dsimp [I1, I2]
      rw [hch]
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      simp only [mem_Ioi] at hv
      simp only [smul_eq_mul, abs_neg, abs_of_pos (by positivity : 0 < (lam / (2 * a)) / v ^ 2)]
      have hsq : (lam / (2 * ((lam / (2 * a)) / v)) - a * ((lam / (2 * a)) / v)) ^ 2 =
          (lam / (2 * v) - a * v) ^ 2 := by
        have h1 : lam / (2 * ((lam / (2 * a)) / v)) - a * ((lam / (2 * a)) / v) =
            -(lam / (2 * v) - a * v) := by
          field_simp [hlam.ne', ha_pos.ne', hv.ne']; ring
        rw [h1, neg_sq]
      rw [hsq]
      field_simp [ha_pos.ne', hv.ne']
    have hderiv_u : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivWithinAt (fun s : ℝ => a * s - (lam / 2) / s) (a + (lam / 2) / t ^ 2) (Ioi 0) t := by
      intro t ht
      have hd1 := (hasDerivAt_id t).const_mul a
      have hd2 := hasDerivAt_const_div (lam / 2) (mem_Ioi.mp ht).ne'
      have hd := hd1.sub hd2
      have hval : a * 1 - -((lam / 2) / t ^ 2) = a + (lam / 2) / t ^ 2 := by ring
      rw [hval] at hd
      exact hd.hasDerivWithinAt
    have hinj_u : InjOn (fun s : ℝ => a * s - (lam / 2) / s) (Ioi 0) := by
      intro x hx y hy hxy
      simp only [mem_Ioi] at hx hy
      dsimp at hxy
      have hfac : (x - y) * (a + lam / (2 * x * y)) = 0 := by
        have h0 : a * x - (lam / 2) / x - (a * y - (lam / 2) / y) = 0 := sub_eq_zero.mpr hxy
        field_simp [hx.ne', hy.ne'] at h0 ⊢
        linarith
      have hpos : 0 < a + lam / (2 * x * y) := by positivity
      linarith [(mul_eq_zero.mp hfac).resolve_right hpos.ne']
    have himg_u : (fun s : ℝ => a * s - (lam / 2) / s) '' Ioi 0 = univ := by
      ext u; simp only [mem_image, mem_Ioi, mem_univ, iff_true]
      let t : ℝ := (u + √(u ^ 2 + 2 * a * lam)) / (2 * a)
      have hdisc : 0 < u ^ 2 + 2 * a * lam := by positivity
      have hsqrt_gt : |u| < √(u ^ 2 + 2 * a * lam) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith [mul_pos ha_pos hlam])
      have ht_pos : 0 < t := by
        dsimp [t]
        refine div_pos ?_ (by positivity)
        linarith [neg_abs_le u]
      refine ⟨t, ht_pos, ?_⟩
      have hquad : 2 * a * t ^ 2 - 2 * u * t - lam = 0 := by
        dsimp [t]
        have hsq : √(u ^ 2 + 2 * a * lam) ^ 2 = u ^ 2 + 2 * a * lam := Real.sq_sqrt hdisc.le
        field_simp [ha_pos.ne']
        nlinarith [hsq]
      field_simp [ht_pos.ne']
      linarith
    have hsum : I1 + I2 = √Real.pi := by
      have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioi hderiv_u hinj_u (fun u : ℝ => Real.exp (-u ^ 2))
      rw [himg_u, Measure.restrict_univ] at hch
      have hgauss : ∫ u : ℝ, Real.exp (-u ^ 2) = √Real.pi := by
        simpa using integral_gaussian (1 : ℝ)
      rw [hgauss] at hch
      have hsum_int : IntegrableOn
          (fun t : ℝ => (lam / (2 * t ^ 2) + a) * Real.exp (-(lam / (2 * t) - a * t) ^ 2))
          (Ioi 0) volume := by
        have hg_int : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) volume := by
          simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
        have hch_int : IntegrableOn
            (fun t : ℝ => |a + (lam / 2) / t ^ 2| • Real.exp (-(a * t - (lam / 2) / t) ^ 2))
            (Ioi 0) volume :=
          (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
            measurableSet_Ioi hderiv_u hinj_u (fun u : ℝ => Real.exp (-u ^ 2))).mp
            (by rw [himg_u, integrableOn_univ]; exact hg_int)
        refine hch_int.congr_fun (fun t ht => ?_) measurableSet_Ioi
        simp only [mem_Ioi] at ht
        simp only [smul_eq_mul, abs_of_pos (by positivity : 0 < a + (lam / 2) / t ^ 2)]
        rw [show (a * t - (lam / 2) / t) ^ 2 = (lam / (2 * t) - a * t) ^ 2 by ring]
        ring
      have hI1_int : IntegrableOn
          (fun t : ℝ => (lam / (2 * t ^ 2)) * Real.exp (-(lam / (2 * t) - a * t) ^ 2))
          (Ioi 0) volume := by
        refine Integrable.mono' hsum_int
          (by fun_prop : Measurable fun t : ℝ =>
            (lam / (2 * t ^ 2)) * Real.exp (-(lam / (2 * t) - a * t) ^ 2)).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
        simp only [mem_Ioi] at ht
        rw [Real.norm_of_nonneg (by positivity)]
        have : lam / (2 * t ^ 2) ≤ lam / (2 * t ^ 2) + a := by linarith
        exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      have hI2_int : IntegrableOn
          (fun t : ℝ => a * Real.exp (-(lam / (2 * t) - a * t) ^ 2))
          (Ioi 0) volume := by
        refine Integrable.mono' hsum_int
          (by fun_prop : Measurable fun t : ℝ =>
            a * Real.exp (-(lam / (2 * t) - a * t) ^ 2)).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
        simp only [mem_Ioi] at ht
        rw [Real.norm_of_nonneg (by positivity)]
        have : a ≤ lam / (2 * t ^ 2) + a := by linarith [show 0 ≤ lam / (2 * t ^ 2) by positivity]
        exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      dsimp [I1, I2]
      rw [← integral_add hI1_int hI2_int, hch]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [mem_Ioi] at ht
      simp only [smul_eq_mul, abs_of_pos (by positivity : 0 < a + (lam / 2) / t ^ 2)]
      rw [show (a * t - (lam / 2) / t) ^ 2 = (lam / (2 * t) - a * t) ^ 2 by ring]
      ring
    have hI1_val : I1 = √Real.pi / 2 := by linarith
    have hI1_rew : I1 = (lam / 2) * ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-(lam / (2 * t) - a * t) ^ 2) := by
      dsimp [I1]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [mem_Ioi] at ht
      have ht2 : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
        rw [Real.rpow_neg ht.le]; congr 1; exact_mod_cast Real.rpow_natCast t 2
      rw [ht2]; ring
    rw [hI1_rew] at hI1_val
    have hcancel : (2 / lam) * (lam / 2) = 1 := by field_simp [hlam.ne']
    calc
      ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-(lam / (2 * t) - a * t) ^ 2)
          = (2 / lam) * ((lam / 2) * ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-(lam / (2 * t) - a * t) ^ 2)) := by
            rw [← mul_assoc, hcancel, one_mul]
      _ = (2 / lam) * (√Real.pi / 2) := by rw [hI1_val]
      _ = √Real.pi / lam := by field_simp [hlam.ne']

lemma explicitKernel_eq_integral_one_real {n : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam)
    (x : Space n) :
    explicitKernel n 1 (lam : ℂ) ‖x‖ =
      (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier 1 (lam : ℂ) ξ := by
  simp only [explicitKernel, lt_irrefl, ite_false, ite_true]
  have hsub : ∀ ξ : Space n,
      inversePhase x ξ * dampedMultiplier 1 (lam : ℂ) ξ =
        ((lam / √(4 * Real.pi) : ℝ) : ℂ) *
          ∫ s in Ioi (0 : ℝ),
            ((s ^ (-(3 : ℝ) / 2) * Real.exp (-lam ^ 2 / (4 * s)) : ℝ) : ℂ) *
              (inversePhase x ξ * Complex.exp (-(s : ℂ) * (‖ξ‖ ^ 2 : ℝ))) := by
    intro ξ
    unfold dampedMultiplier
    have h1 : Complex.exp (-(lam : ℂ) * (‖ξ‖ ^ (1 : ℝ) : ℝ)) =
        ((Real.exp (-lam * ‖ξ‖) : ℝ) : ℂ) := by
      rw [Real.rpow_one, Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [h1, exp_neg_mul_eq_integral_gaussian hlam (norm_nonneg ξ), Complex.ofReal_mul,
      ← integral_complex_ofReal, ← mul_assoc, mul_comm (inversePhase x ξ), mul_assoc,
      ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [mem_Ioi] at hs
    have hexp : ((Real.exp (-lam ^ 2 / (4 * s) - s * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
        ((Real.exp (-lam ^ 2 / (4 * s)) : ℝ) : ℂ) * Complex.exp (-(s : ℂ) * (‖ξ‖ ^ 2 : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2; push_cast; ring
    rw [Complex.ofReal_mul, hexp, Complex.ofReal_mul]; ring
  have hprod_int : Integrable
      (Function.uncurry fun (ξ : Space n) (s : ℝ) =>
        ((s ^ (-(3 : ℝ) / 2) * Real.exp (-lam ^ 2 / (4 * s)) : ℝ) : ℂ) *
          (inversePhase x ξ * Complex.exp (-(s : ℂ) * (‖ξ‖ ^ 2 : ℝ))))
      ((volume : Measure (Space n)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun (ξ : Space n) (s : ℝ) =>
          ((s ^ (-(3 : ℝ) / 2) * Real.exp (-lam ^ 2 / (4 * s)) : ℝ) : ℂ) *
            (inversePhase x ξ * Complex.exp (-(s : ℂ) * (‖ξ‖ ^ 2 : ℝ))))
        ((volume : Measure (Space n)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hinner : Measurable (fun p : Space n × ℝ => ⟪x, p.1⟫_ℝ) :=
        (continuous_const.inner continuous_fst).measurable
      unfold Function.uncurry inversePhase
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hmeas.enorm]
    have hinner : ∀ ξ : Space n,
        ∫⁻ s in Ioi (0 : ℝ),
          ‖((s ^ (-(3 : ℝ) / 2) * Real.exp (-lam ^ 2 / (4 * s)) : ℝ) : ℂ) *
            (inversePhase x ξ * Complex.exp (-(s : ℂ) * (‖ξ‖ ^ 2 : ℝ)))‖ₑ =
        ENNReal.ofReal ((√(4 * Real.pi) / lam) * Real.exp (-lam * ‖ξ‖)) := by
      intro ξ
      have heq_int :
          ∫ s in Ioi (0 : ℝ), s ^ (-(3 : ℝ) / 2) * Real.exp (-lam ^ 2 / (4 * s) - s * ‖ξ‖ ^ 2) =
            (√(4 * Real.pi) / lam) * Real.exp (-lam * ‖ξ‖) := by
        have h := exp_neg_mul_eq_integral_gaussian hlam (norm_nonneg ξ)
        have hsq_ne : √(4 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hcancel : (√(4 * Real.pi) / lam) * (lam / √(4 * Real.pi)) = 1 := by
          field_simp [hlam.ne', hsq_ne]
        calc
          ∫ s in Ioi (0 : ℝ), s ^ (-(3 : ℝ) / 2) * Real.exp (-lam ^ 2 / (4 * s) - s * ‖ξ‖ ^ 2)
              = (√(4 * Real.pi) / lam) * ((lam / √(4 * Real.pi)) *
                  ∫ s in Ioi (0 : ℝ), s ^ (-(3 : ℝ) / 2) * Real.exp (-lam ^ 2 / (4 * s) - s * ‖ξ‖ ^ 2)) := by
                rw [← mul_assoc, hcancel, one_mul]
          _ = (√(4 * Real.pi) / lam) * Real.exp (-lam * ‖ξ‖) := by rw [← h]
      have hint_s : IntegrableOn (fun s : ℝ =>
          s ^ (-(3 : ℝ) / 2) * Real.exp (-lam ^ 2 / (4 * s) - s * ‖ξ‖ ^ 2)) (Ioi 0) volume := by
        have h0 : IntegrableOn (fun s : ℝ => s ^ (-(3 : ℝ) / 2) * Real.exp (-lam ^ 2 / (4 * s))) (Ioi 0) volume := by
          have himg : (fun s : ℝ => (lam ^ 2 / 4) / s) '' Ioi 0 = Ioi 0 := by
            ext u; simp only [mem_image, mem_Ioi]
            constructor
            · rintro ⟨s, hs, rfl⟩; positivity
            · intro hu; exact ⟨(lam ^ 2 / 4) / u, by positivity, by field_simp [hlam.ne', hu.ne']⟩
          have hch : IntegrableOn
              (fun s : ℝ => |-((lam ^ 2 / 4) / s ^ 2)| •
                (((lam ^ 2 / 4) / s) ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((lam ^ 2 / 4) / s))))
              (Ioi 0) volume :=
            (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
              (s := Ioi (0 : ℝ)) (f := fun s : ℝ => (lam ^ 2 / 4) / s)
              (f' := fun s : ℝ => -((lam ^ 2 / 4) / s ^ 2))
              measurableSet_Ioi
              (fun s hs => (hasDerivAt_const_div (lam ^ 2 / 4) (mem_Ioi.mp hs).ne').hasDerivWithinAt)
              (fun x1 hx1 x2 hx2 hxy => by
                simp only [mem_Ioi] at hx1 hx2
                dsimp at hxy
                have h1 := congr_arg (fun z => z * x1 * x2) hxy
                field_simp [hx1.ne', hx2.ne'] at h1
                exact h1.symm)
              (g := fun u : ℝ => u ^ ((1 / 2 : ℝ) - 1) * Real.exp (-u))).mp
              (by rw [himg]; simpa [mul_comm] using gamma_integrand_integrable (by norm_num : (0 : ℝ) < 1 / 2))
          have hsm : IntegrableOn
              (fun s : ℝ => (2 / lam) * (|-((lam ^ 2 / 4) / s ^ 2)| •
                (((lam ^ 2 / 4) / s) ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((lam ^ 2 / 4) / s)))))
              (Ioi 0) volume :=
            hch.const_mul (2 / lam)
          refine hsm.congr_fun (fun s hs => ?_) measurableSet_Ioi
          simp only [mem_Ioi] at hs
          simp only [smul_eq_mul, abs_neg, abs_of_pos (by positivity : 0 < (lam ^ 2 / 4) / s ^ 2)]
          have hp : ((lam ^ 2 / 4) / s) ^ ((1 / 2 : ℝ) - 1) = (2 / lam) * s ^ (1 / 2 : ℝ) := by
            rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
              ← Real.inv_rpow (by positivity), inv_div,
              show s / (lam ^ 2 / 4) = (4 / lam ^ 2) * s by ring,
              Real.mul_rpow (by positivity) hs.le]
            congr 1
            rw [show (4 : ℝ) / lam ^ 2 = (2 / lam) ^ 2 by ring, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (by positivity)]
            norm_num
          rw [hp]
          have hs_pow : (s ^ 2)⁻¹ * s ^ (1 / 2 : ℝ) = s ^ (-(3 : ℝ) / 2) := by
            rw [← Real.rpow_natCast s 2, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
            congr 1; norm_num
          have harg_eq : -((lam ^ 2 / 4) / s) = -lam ^ 2 / (4 * s) := by ring
          rw [harg_eq]
          calc
            2 / lam * ((lam ^ 2 / 4) / s ^ 2 * (2 / lam * s ^ (1 / 2 : ℝ) * Real.exp (-lam ^ 2 / (4 * s))))
                = ((s ^ 2)⁻¹ * s ^ (1 / 2 : ℝ)) * Real.exp (-lam ^ 2 / (4 * s)) := by
                  field_simp [hlam.ne', hs.ne']; ring
            _ = s ^ (-(3 : ℝ) / 2) * Real.exp (-lam ^ 2 / (4 * s)) := by rw [hs_pow]
        refine Integrable.mono' h0
          (by fun_prop : Measurable fun s : ℝ =>
            s ^ (-(3 : ℝ) / 2) * Real.exp (-lam ^ 2 / (4 * s) - s * ‖ξ‖ ^ 2)).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_))
        simp only [mem_Ioi] at hs
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hs.le _)
        linarith [mul_nonneg hs.le (sq_nonneg ‖ξ‖)]
      rw [← heq_int, ofReal_integral_eq_lintegral_ofReal hint_s
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs =>
          mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      simp only [mem_Ioi] at hs
      rw [← ofReal_norm]
      congr 1
      unfold inversePhase
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le),
        Complex.norm_exp, Complex.norm_exp]
      have hre1 : (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)).re = 0 := by
        rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      have hre2 : (-(s : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)).re = -s * ‖ξ‖ ^ 2 := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hre1, hre2, Real.exp_zero, one_mul, mul_assoc, ← Real.exp_add]
      congr 2; ring
    dsimp only [Function.uncurry]
    simp_rw [hinner]
    have hint_outer := (integrable_exp_neg_rpow_space hn hlam zero_lt_one).const_mul (√(4 * Real.pi) / lam)
    have heq_outer :
        ∫⁻ ξ : Space n, ENNReal.ofReal (√(4 * Real.pi) / lam * Real.exp (-lam * ‖ξ‖)) =
          ∫⁻ ξ : Space n, ‖√(4 * Real.pi) / lam * Real.exp (-lam * ‖ξ‖ ^ (1 : ℝ))‖ₑ := by
      refine lintegral_congr fun ξ => ?_
      rw [Real.rpow_one, Real.enorm_eq_ofReal (by positivity)]
    rw [heq_outer]
    exact hint_outer.hasFiniteIntegral
  have hswap :
      (1 / (2 * Real.pi) ^ n : ℝ) *
          ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier 1 (lam : ℂ) ξ =
        ((lam / √(4 * Real.pi) : ℝ) : ℂ) *
          ∫ s in Ioi (0 : ℝ),
            (((s ^ (-(3 : ℝ) / 2) * Real.exp (-lam ^ 2 / (4 * s)) *
              ((4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * s)))) : ℝ) : ℂ) := by
    simp_rw [hsub]
    rw [integral_const_mul, MeasureTheory.integral_integral_swap hprod_int,
      ← mul_assoc, mul_comm ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ), mul_assoc, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [mem_Ioi] at hs
    rw [integral_const_mul, ← mul_assoc, mul_comm ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ), mul_assoc,
      integral_space_gaussian_fourier hs x, ← Complex.ofReal_mul]
  rw [hswap, integral_complex_ofReal, ← Complex.ofReal_mul]
  unfold OMA.S_mo_109443.poissonKernel
  dsimp only
  have hden_pos : 0 < lam ^ 2 + ‖x‖ ^ 2 := by positivity
  have hcpow : (((lam : ℂ) ^ (2 : ℕ) + ((‖x‖ ^ 2 : ℝ) : ℂ)) ^ ((((n : ℝ) + 1) / 2 : ℝ) : ℂ)) =
      (((lam ^ 2 + ‖x‖ ^ 2) ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_cpow hden_pos.le]
  rw [hcpow, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  set R2 : ℝ := lam ^ 2 + ‖x‖ ^ 2
  have hR2_pos : 0 < R2 := hden_pos
  have himg : (fun s : ℝ => (R2 / 4) / s) '' Ioi 0 = Ioi 0 := by
    ext u; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩; positivity
    · intro hu; exact ⟨(R2 / 4) / u, by positivity, by field_simp [hR2_pos.ne', hu.ne']⟩
  have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0 : ℝ)) (f := fun s : ℝ => (R2 / 4) / s) (f' := fun s : ℝ => -((R2 / 4) / s ^ 2))
    measurableSet_Ioi
    (fun s hs => (hasDerivAt_const_div (R2 / 4) (mem_Ioi.mp hs).ne').hasDerivWithinAt)
    (fun s1 hs1 s2 hs2 hxy => by
      simp only [mem_Ioi] at hs1 hs2
      dsimp at hxy
      have h1 := congr_arg (fun z => z * s1 * s2) hxy
      field_simp [hs1.ne', hs2.ne'] at h1
      exact h1.symm)
    (fun u : ℝ => Real.exp (-u) * u ^ ((((n : ℝ) + 1) / 2) - 1))
  rw [himg, ← Real.Gamma_eq_integral (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / 2)] at hch
  have hrew_s :
      ∫ s in Ioi (0 : ℝ),
          s ^ (-(3 : ℝ) / 2) * Real.exp (-lam ^ 2 / (4 * s)) *
            ((4 * Real.pi * s) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * s))) =
        (4 / R2) ^ (((n : ℝ) + 1) / 2) * (4 * Real.pi) ^ (-(n : ℝ) / 2) *
          Real.Gamma (((n : ℝ) + 1) / 2) := by
    rw [hch, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [mem_Ioi] at hs
    simp only [smul_eq_mul, abs_neg, abs_of_pos (by positivity : 0 < (R2 / 4) / s ^ 2)]
    have hexp_eq : Real.exp (-lam ^ 2 / (4 * s)) * Real.exp (-‖x‖ ^ 2 / (4 * s)) =
        Real.exp (-((R2 / 4) / s)) := by
      rw [← Real.exp_add]; congr 1; dsimp [R2]; ring
    have h4pis : (4 * Real.pi * s) ^ (-(n : ℝ) / 2) =
        (4 * Real.pi) ^ (-(n : ℝ) / 2) * s ^ (-(n : ℝ) / 2) := by
      rw [Real.mul_rpow (by positivity) hs.le]
    have hR2_pow : ((R2 / 4) / s) ^ (((n : ℝ) + 1) / 2 - 1) =
        (R2 / 4) ^ (((n : ℝ) + 1) / 2 - 1) * s ^ (1 - ((n : ℝ) + 1) / 2) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hs.le),
        Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
      congr 2; ring
    have hs_combine : (s ^ 2)⁻¹ * s ^ (1 - ((n : ℝ) + 1) / 2) =
        s ^ (-(3 : ℝ) / 2) * s ^ (-(n : ℝ) / 2) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_neg hs.le, ← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1; norm_num; ring
    have hR2_cancel : (4 / R2) ^ (((n : ℝ) + 1) / 2) * (R2 / 4) * (R2 / 4) ^ (((n : ℝ) + 1) / 2 - 1) = 1 := by
      have h1 : (4 / R2) ^ (((n : ℝ) + 1) / 2) = ((R2 / 4) ^ (((n : ℝ) + 1) / 2))⁻¹ := by
        rw [← Real.inv_rpow (by positivity), inv_div]
      have h2 : (R2 / 4) * (R2 / 4) ^ (((n : ℝ) + 1) / 2 - 1) = (R2 / 4) ^ (((n : ℝ) + 1) / 2) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (R2 / 4)]
        rw [← Real.rpow_add (by positivity)]
        congr 1; ring
      rw [h1, mul_assoc, h2, inv_mul_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne']
    rw [h4pis, hR2_pow]
    calc
      s ^ (-(3 : ℝ) / 2) * Real.exp (-lam ^ 2 / (4 * s)) *
          ((4 * Real.pi) ^ (-(n : ℝ) / 2) * s ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * s)))
          = (4 * Real.pi) ^ (-(n : ℝ) / 2) * (s ^ (-(3 : ℝ) / 2) * s ^ (-(n : ℝ) / 2)) *
              (Real.exp (-lam ^ 2 / (4 * s)) * Real.exp (-‖x‖ ^ 2 / (4 * s))) := by ring
      _ = (4 * Real.pi) ^ (-(n : ℝ) / 2) * ((s ^ 2)⁻¹ * s ^ (1 - ((n : ℝ) + 1) / 2)) *
              Real.exp (-((R2 / 4) / s)) := by rw [← hs_combine, hexp_eq]
      _ = ((4 / R2) ^ (((n : ℝ) + 1) / 2) * (R2 / 4) * (R2 / 4) ^ (((n : ℝ) + 1) / 2 - 1)) *
            (4 * Real.pi) ^ (-(n : ℝ) / 2) * ((s ^ 2)⁻¹ * s ^ (1 - ((n : ℝ) + 1) / 2)) *
            Real.exp (-((R2 / 4) / s)) := by rw [hR2_cancel, one_mul]
      _ = (4 / R2) ^ (((n : ℝ) + 1) / 2) * (4 * Real.pi) ^ (-(n : ℝ) / 2) *
            ((R2 / 4) / s ^ 2 * (Real.exp (-((R2 / 4) / s)) *
              ((R2 / 4) ^ (((n : ℝ) + 1) / 2 - 1) * s ^ (1 - ((n : ℝ) + 1) / 2)))) := by ring
  rw [hrew_s]
  have hpi4 :
      (1 / √(4 * Real.pi)) * (4 / R2) ^ (((n : ℝ) + 1) / 2) * (4 * Real.pi) ^ (-(n : ℝ) / 2) =
        1 / (Real.pi ^ (((n : ℝ) + 1) / 2) * R2 ^ (((n : ℝ) + 1) / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow (by norm_num) hR2_pos.le,
      Real.mul_rpow (by norm_num) Real.pi_pos.le, Real.mul_rpow (by norm_num) Real.pi_pos.le]
    have h4_cancel :
        ((4 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (4 : ℝ) ^ (((n : ℝ) + 1) / 2) * (4 : ℝ) ^ (-(n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      have : -(1 / 2 : ℝ) + ((n : ℝ) + 1) / 2 + -(n : ℝ) / 2 = 0 := by ring
      rw [this, Real.rpow_zero]
    have hpi_comb :
        (Real.pi ^ (1 / 2 : ℝ))⁻¹ * Real.pi ^ (-(n : ℝ) / 2) = (Real.pi ^ (((n : ℝ) + 1) / 2))⁻¹ := by
      rw [← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_add Real.pi_pos]
      congr 1; ring
    have hrew_l :
        1 / ((4 : ℝ) ^ (1 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ)) *
            ((4 : ℝ) ^ (((n : ℝ) + 1) / 2) / R2 ^ (((n : ℝ) + 1) / 2)) *
            ((4 : ℝ) ^ (-(n : ℝ) / 2) * Real.pi ^ (-(n : ℝ) / 2)) =
          (((4 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (4 : ℝ) ^ (((n : ℝ) + 1) / 2) * (4 : ℝ) ^ (-(n : ℝ) / 2)) *
            ((Real.pi ^ (1 / 2 : ℝ))⁻¹ * Real.pi ^ (-(n : ℝ) / 2)) *
            (R2 ^ (((n : ℝ) + 1) / 2))⁻¹ := by
      field_simp
    rw [hrew_l, h4_cancel, one_mul, hpi_comb]
    field_simp
  calc
    Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * lam / R2 ^ (((n : ℝ) + 1) / 2)
        = lam * Real.Gamma (((n : ℝ) + 1) / 2) *
            (1 / (Real.pi ^ (((n : ℝ) + 1) / 2) * R2 ^ (((n : ℝ) + 1) / 2))) := by ring
    _ = lam * Real.Gamma (((n : ℝ) + 1) / 2) *
            ((1 / √(4 * Real.pi)) * (4 / R2) ^ (((n : ℝ) + 1) / 2) * (4 * Real.pi) ^ (-(n : ℝ) / 2)) := by
          rw [hpi4]
    _ = lam / √(4 * Real.pi) *
            ((4 / R2) ^ (((n : ℝ) + 1) / 2) * (4 * Real.pi) ^ (-(n : ℝ) / 2) *
              Real.Gamma (((n : ℝ) + 1) / 2)) := by ring

end RadialMoments

section SubcriticalContour

open Filter MeasureTheory Set OMA.S_mo_109443
open scoped Topology InnerProductSpace Pointwise

/-! ### Complex branch-cut geometry and uniform UHP decay bounds -/

noncomputable def contourIntegrand (q lam r a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (r : ℂ) * z) *
    Complex.exp (-(lam : ℂ) * (z ^ 2 + (a : ℂ) ^ 2) ^ ((q / 2 : ℝ) : ℂ))

lemma sq_add_sq_re_im (z : ℂ) (a : ℝ) :
    (z ^ 2 + (a : ℂ) ^ 2).re = z.re ^ 2 - z.im ^ 2 + a ^ 2 ∧
    (z ^ 2 + (a : ℂ) ^ 2).im = 2 * z.re * z.im := by
  constructor
  · simp [sq, Complex.mul_re]
  · simp [sq, Complex.mul_im]; ring

lemma sq_add_sq_mem_slitPlane {z : ℂ} (hre : z.re ≠ 0) (him : 0 ≤ z.im) (a : ℝ) :
    z ^ 2 + (a : ℂ) ^ 2 ∈ Complex.slitPlane := by
  have ⟨h1, h2⟩ := sq_add_sq_re_im z a
  rw [Complex.mem_slitPlane_iff]
  rcases eq_or_lt_of_le him with h0 | hpos
  · left
    rw [h1, ← h0]
    have : 0 < z.re ^ 2 := sq_pos_of_ne_zero hre
    nlinarith [sq_nonneg a]
  · right
    rw [h2]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hre) hpos.ne'

lemma re_cpow_rpow_ge {w : ℂ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    Real.cos (Real.pi * p) * ‖w‖ ^ p ≤ (w ^ (p : ℂ)).re := by
  by_cases hw : w = 0
  · subst hw
    rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hp0.ne')]
    simp [Real.zero_rpow hp0.ne']
  · rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re]
    have hre : (Complex.log w * (p : ℂ)).re = Real.log ‖w‖ * p := by
      simp [Complex.mul_re, Complex.log_re]
    have him : (Complex.log w * (p : ℂ)).im = w.arg * p := by
      simp [Complex.mul_im, Complex.log_im]
    rw [hre, him, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]
    have hcos_ge : Real.cos (Real.pi * p) ≤ Real.cos (w.arg * p) := by
      have habs : |w.arg| ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩
      have harg_p : |w.arg * p| ≤ Real.pi * p := by
        rw [abs_mul, abs_of_pos hp0]
        exact mul_le_mul_of_nonneg_right habs hp0.le
      have hpi_le : Real.pi * p ≤ Real.pi := by
        have : p ≤ 1 := by linarith
        nlinarith [Real.pi_pos]
      rw [← Real.cos_abs (w.arg * p)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpi_le harg_p
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hcos_ge (Real.rpow_nonneg (norm_nonneg w) p)

lemma norm_contourIntegrand_le {q lam r a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (z : ℂ) :
    ‖contourIntegrand q lam r a z‖ ≤ Real.exp (-r * z.im) := by
  unfold contourIntegrand
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
  have hre1 : (Complex.I * (r : ℂ) * z).re = -r * z.im := by
    simp [Complex.mul_re, Complex.mul_im]
  have hre2 : (-(lam : ℂ) * (z ^ 2 + (a : ℂ) ^ 2) ^ ((q / 2 : ℝ) : ℂ)).re =
      -lam * ((z ^ 2 + (a : ℂ) ^ 2) ^ ((q / 2 : ℝ) : ℂ)).re := by
    simp [Complex.mul_re]
  rw [hre1, hre2]
  have hcos_pos : 0 < Real.cos (Real.pi * (q / 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hge := re_cpow_rpow_ge (w := z ^ 2 + (a : ℂ) ^ 2) (p := q / 2)
    (by linarith) (by linarith)
  have hnn : 0 ≤ ((z ^ 2 + (a : ℂ) ^ 2) ^ ((q / 2 : ℝ) : ℂ)).re :=
    le_trans (mul_nonneg hcos_pos.le (Real.rpow_nonneg (norm_nonneg _) _)) hge
  have hexp_le : Real.exp (-lam * ((z ^ 2 + (a : ℂ) ^ 2) ^ ((q / 2 : ℝ) : ℂ)).re) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  calc
    Real.exp (-r * z.im) * Real.exp (-lam * ((z ^ 2 + (a : ℂ) ^ 2) ^ ((q / 2 : ℝ) : ℂ)).re)
        ≤ Real.exp (-r * z.im) * 1 := mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
    _ = Real.exp (-r * z.im) := mul_one _

lemma norm_contourIntegrand_side_le {q lam r a R v : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (hR : 0 < R) (hv : 0 ≤ v) (s : ℝ) (hs : |s| = R) :
    ‖contourIntegrand q lam r a ((s : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      if v ≤ R / 2 then
        Real.exp (-r * v) * Real.exp (-lam * Real.cos (Real.pi * (q / 2)) * (R ^ 2 / 2) ^ (q / 2))
      else
        Real.exp (-r * v) := by
  have hz_im : ((s : ℂ) + (v : ℂ) * Complex.I).im = v := by simp
  have hz_re : ((s : ℂ) + (v : ℂ) * Complex.I).re = s := by simp
  by_cases hvR : v ≤ R / 2
  · simp only [hvR, ite_true]
    unfold contourIntegrand
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (Complex.I * (r : ℂ) * ((s : ℂ) + (v : ℂ) * Complex.I)).re = -r * v := by
      simp [Complex.mul_re, Complex.mul_im]
    have hre2 : (-(lam : ℂ) * (((s : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2) ^ ((q / 2 : ℝ) : ℂ)).re =
        -lam * ((((s : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2) ^ ((q / 2 : ℝ) : ℂ)).re := by
      simp [Complex.mul_re]
    rw [hre1, hre2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have hcos_pos : 0 < Real.cos (Real.pi * (q / 2)) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hge := re_cpow_rpow_ge (w := ((s : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2) (p := q / 2)
      (by linarith) (by linarith)
    have hnorm_ge : R ^ 2 / 2 ≤ ‖((s : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2‖ := by
      have hre_sq := (sq_add_sq_re_im ((s : ℂ) + (v : ℂ) * Complex.I) a).1
      rw [hz_re, hz_im] at hre_sq
      have hs2 : s ^ 2 = R ^ 2 := by rw [← sq_abs s, hs]
      have hle_norm := Complex.re_le_norm (((s : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2)
      nlinarith [sq_nonneg a, sq_nonneg (R / 2 - v)]
    have hrpow_ge : (R ^ 2 / 2) ^ (q / 2) ≤
        ‖((s : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2‖ ^ (q / 2) :=
      Real.rpow_le_rpow (by positivity) hnorm_ge (by linarith)
    have hmul_ge : Real.cos (Real.pi * (q / 2)) * (R ^ 2 / 2) ^ (q / 2) ≤
        ((((s : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2) ^ ((q / 2 : ℝ) : ℂ)).re :=
      le_trans (mul_le_mul_of_nonneg_left hrpow_ge hcos_pos.le) hge
    nlinarith
  · simp only [hvR, ite_false]
    simpa [hz_im] using norm_contourIntegrand_le hq0 hq1 hlam ((s : ℂ) + (v : ℂ) * Complex.I)

lemma differentiableAt_contourIntegrand {q lam r a : ℝ} {z : ℂ}
    (hre : z.re ≠ 0) (him : 0 ≤ z.im) :
    DifferentiableAt ℂ (contourIntegrand q lam r a) z := by
  unfold contourIntegrand
  have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (Complex.I * (r : ℂ) * w)) z :=
    ((differentiableAt_id.const_mul (Complex.I * (r : ℂ)))).cexp
  have hpoly : DifferentiableAt ℂ (fun w : ℂ => w ^ 2 + (a : ℂ) ^ 2) z :=
    (differentiableAt_pow 2).add (differentiableAt_const _)
  have hcpow : DifferentiableAt ℂ (fun w : ℂ => (w ^ 2 + (a : ℂ) ^ 2) ^ ((q / 2 : ℝ) : ℂ)) z :=
    hpoly.cpow_const (sq_add_sq_mem_slitPlane hre him a)
  exact h1.mul (hcpow.const_mul (-(lam : ℂ))).cexp

/-! ### Boundary limits along `±ε + i v` as `ε → 0⁺` -/

lemma tendsto_arg_upper_neg_real {a v : ℝ} (ha : 0 ≤ a) (hv : a < v) :
    Tendsto (fun ε : ℝ => (((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2).arg)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 Real.pi) := by
  have hv0 : 0 < v := lt_of_le_of_lt ha hv
  have hdiff_pos : 0 < v ^ 2 - a ^ 2 := by nlinarith
  have hw_tend : Tendsto (fun ε : ℝ => ((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2)
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 ((-(v ^ 2 - a ^ 2) : ℝ) : ℂ)) := by
    have hcont : Continuous (fun ε : ℝ => ((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2) := by
      fun_prop
    have hval : (((0 : ℝ) : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2 =
        ((-(v ^ 2 - a ^ 2) : ℝ) : ℂ) := by
      simp [sq]; ring_nf; simp [Complex.I_sq]
    rw [← hval]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcos_tend : Tendsto
      (fun ε : ℝ => Real.cos ((((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2).arg))
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (-1 : ℝ)) := by
    have hre_tend : Tendsto (fun ε : ℝ => (((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2).re)
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (-(v ^ 2 - a ^ 2))) := by
      have h1 := Complex.continuous_re.continuousAt.tendsto.comp hw_tend
      rw [Complex.ofReal_re] at h1
      exact h1
    have hnorm_tend : Tendsto (fun ε : ℝ => ‖((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2‖)
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (v ^ 2 - a ^ 2)) := by
      have h1 := continuous_norm.continuousAt.tendsto.comp hw_tend
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hdiff_pos] at h1
      exact h1
    have hdiv : Tendsto (fun ε : ℝ =>
        (((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2).re /
          ‖((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2‖)
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (-(v ^ 2 - a ^ 2) / (v ^ 2 - a ^ 2))) :=
      hre_tend.div hnorm_tend hdiff_pos.ne'
    rw [neg_div, div_self hdiff_pos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have him : 0 < (((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2).im := by
      rw [(sq_add_sq_re_im ((ε : ℂ) + (v : ℂ) * Complex.I) a).2]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      exact mul_pos (mul_pos zero_lt_two hε) hv0
    have hne : ((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2 ≠ 0 := by
      intro h; rw [h, Complex.zero_im] at him; exact lt_irrefl 0 him
    exact (Complex.cos_arg hne).symm
  have harccos := Real.continuous_arccos.continuousAt.tendsto.comp hcos_tend
  rw [Real.arccos_neg_one] at harccos
  refine harccos.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Function.comp_apply]
  have him : 0 < (((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2).im := by
    rw [(sq_add_sq_re_im ((ε : ℂ) + (v : ℂ) * Complex.I) a).2]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]
    exact mul_pos (mul_pos zero_lt_two hε) hv0
  exact Real.arccos_cos (Complex.arg_nonneg_iff.mpr him.le) (Complex.arg_le_pi _)

lemma tendsto_contourIntegrand_diff {q lam r a v : ℝ} (_hq0 : 0 < q) (ha : 0 ≤ a)
    (hv0 : 0 < v) (hva : v ≠ a) :
    Tendsto (fun ε : ℝ =>
      contourIntegrand q lam r a ((ε : ℂ) + (v : ℂ) * Complex.I) -
        contourIntegrand q lam r a (-(ε : ℂ) + (v : ℂ) * Complex.I))
      (𝓝[Ioi (0 : ℝ)] 0)
      (𝓝 (if a < v then
        Complex.exp (-(r * v : ℝ)) *
          (Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
              Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) -
           Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
              Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ))))
      else 0)) := by
  have hexp_pos : Tendsto (fun ε : ℝ => Complex.exp (Complex.I * (r : ℂ) * ((ε : ℂ) + (v : ℂ) * Complex.I)))
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (Complex.exp (-(r * v : ℝ)))) := by
    have hcont : Continuous (fun ε : ℝ => Complex.exp (Complex.I * (r : ℂ) * ((ε : ℂ) + (v : ℂ) * Complex.I))) := by
      fun_prop
    have hval : Complex.exp (Complex.I * (r : ℂ) * (((0 : ℝ) : ℂ) + (v : ℂ) * Complex.I)) =
        Complex.exp (-(r * v : ℝ)) := by
      congr 1; push_cast; ring_nf; simp [Complex.I_sq]
    rw [← hval]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hexp_neg : Tendsto (fun ε : ℝ => Complex.exp (Complex.I * (r : ℂ) * (-(ε : ℂ) + (v : ℂ) * Complex.I)))
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (Complex.exp (-(r * v : ℝ)))) := by
    have hcont : Continuous (fun ε : ℝ => Complex.exp (Complex.I * (r : ℂ) * (-(ε : ℂ) + (v : ℂ) * Complex.I))) := by
      fun_prop
    have hval : Complex.exp (Complex.I * (r : ℂ) * (-((0 : ℝ) : ℂ) + (v : ℂ) * Complex.I)) =
        Complex.exp (-(r * v : ℝ)) := by
      congr 1; push_cast; ring_nf; simp [Complex.I_sq]
    rw [← hval]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rcases lt_or_gt_of_ne hva with hv_lt | hv_gt
  · -- Case 0 < v < a: both sides converge to the same limit, difference → 0
    have hnot : ¬ a < v := not_lt.mpr hv_lt.le
    simp only [hnot, ite_false]
    have hslit : ((a ^ 2 - v ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left
      rw [Complex.ofReal_re]; nlinarith
    have hw_pos : Tendsto (fun ε : ℝ => ((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2)
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 ((a ^ 2 - v ^ 2 : ℝ) : ℂ)) := by
      have hcont : Continuous (fun ε : ℝ => ((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2) := by fun_prop
      have hval : (((0 : ℝ) : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2 = ((a ^ 2 - v ^ 2 : ℝ) : ℂ) := by
        simp [sq]; ring_nf; simp [Complex.I_sq]
      rw [← hval]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hw_neg : Tendsto (fun ε : ℝ => (-(ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2)
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 ((a ^ 2 - v ^ 2 : ℝ) : ℂ)) := by
      have hcont : Continuous (fun ε : ℝ => (-(ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2) := by fun_prop
      have hval : (-((0 : ℝ) : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2 = ((a ^ 2 - v ^ 2 : ℝ) : ℂ) := by
        simp [sq]; ring_nf; simp [Complex.I_sq]
      rw [← hval]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hcp_cont : ContinuousAt (fun w : ℂ => Complex.exp (-(lam : ℂ) * w ^ ((q / 2 : ℝ) : ℂ)))
        ((a ^ 2 - v ^ 2 : ℝ) : ℂ) :=
      ((differentiableAt_id.cpow_const hslit).continuousAt.const_mul (-(lam : ℂ))).cexp
    have hL1 := hexp_pos.mul (hcp_cont.tendsto.comp hw_pos)
    have hL2 := hexp_neg.mul (hcp_cont.tendsto.comp hw_neg)
    simpa [contourIntegrand] using hL1.sub hL2
  · -- Case v > a: upper side arg → π, lower side arg → -π
    simp only [hv_gt, ite_true]
    have hdiff_pos : 0 < v ^ 2 - a ^ 2 := by nlinarith
    have hw_pos : Tendsto (fun ε : ℝ => ((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2)
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 ((-(v ^ 2 - a ^ 2) : ℝ) : ℂ)) := by
      have hcont : Continuous (fun ε : ℝ => ((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2) := by fun_prop
      have hval : (((0 : ℝ) : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2 = ((-(v ^ 2 - a ^ 2) : ℝ) : ℂ) := by
        simp [sq]; ring_nf; simp [Complex.I_sq]
      rw [← hval]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hnorm_pos : Tendsto (fun ε : ℝ => ‖((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2‖)
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (v ^ 2 - a ^ 2)) := by
      have h1 := continuous_norm.continuousAt.tendsto.comp hw_pos
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hdiff_pos] at h1
      exact h1
    have harg_pos := tendsto_arg_upper_neg_real ha hv_gt
    have hcp_pos : Tendsto
        (fun ε : ℝ => (((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2) ^ ((q / 2 : ℝ) : ℂ))
        (𝓝[Ioi (0 : ℝ)] 0)
        (𝓝 ((((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ)))) := by
      have hrp : Tendsto (fun ε : ℝ =>
          ((‖((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2‖ ^ (q / 2) : ℝ) : ℂ))
          (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          ((Real.continuousAt_rpow_const _ _ (Or.inl hdiff_pos.ne')).tendsto.comp hnorm_pos)
      have hearg : Tendsto (fun ε : ℝ =>
          Complex.exp (Complex.I * ((((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2).arg * (q / 2) : ℝ)))
          (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ)))) := by
        have hmul := harg_pos.mul_const (q / 2)
        exact Complex.continuous_exp.continuousAt.tendsto.comp
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hmul).const_mul Complex.I)
      refine (hrp.mul hearg).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      set w : ℂ := ((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2
      have him : 0 < w.im := by
        change 0 < (((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2).im
        rw [(sq_add_sq_re_im ((ε : ℂ) + (v : ℂ) * Complex.I) a).2]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.add_im, Complex.mul_im, zero_add]
        exact mul_pos (mul_pos zero_lt_two hε) hv0
      have hne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at him; exact lt_irrefl 0 him
      rw [Complex.cpow_def_of_ne_zero hne, Real.rpow_def_of_pos (norm_pos_iff.mpr hne),
        Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      have hlog : Complex.log w = ((Real.log ‖w‖ : ℝ) : ℂ) + ((w.arg : ℝ) : ℂ) * Complex.I := by
        rw [← Complex.log_re w, ← Complex.log_im w, Complex.re_add_im]
      rw [hlog]
      push_cast; ring
    have hcp_neg : Tendsto
        (fun ε : ℝ => ((-(ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2) ^ ((q / 2 : ℝ) : ℂ))
        (𝓝[Ioi (0 : ℝ)] 0)
        (𝓝 ((((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ)))) := by
      have hconj := (Complex.continuous_conj.continuousAt.tendsto.comp hcp_pos)
      have hconj_lim :
          starRingEnd ℂ ((((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) =
            ((((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ))) := by
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [hconj_lim] at hconj
      refine hconj.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Function.comp_apply]
      have hε0 : 0 < ε := mem_Ioi.mp hε
      have hconj_w :
          starRingEnd ℂ (((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2) =
            (-(ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2 := by
        simp only [map_add, map_pow, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      have him_pos : 0 < (((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2).im := by
        rw [(sq_add_sq_re_im ((ε : ℂ) + (v : ℂ) * Complex.I) a).2]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.add_im, Complex.mul_im, zero_add]
        exact mul_pos (mul_pos zero_lt_two hε0) hv0
      have harg_ne : (((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2).arg ≠ Real.pi := by
        intro hpi
        have hsin := Complex.sin_arg (((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2)
        rw [hpi, Real.sin_pi] at hsin
        have hne : ((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2 ≠ 0 := by
          intro h; rw [h, Complex.zero_im] at him_pos; exact lt_irrefl 0 him_pos
        have hpos : 0 < (((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2).im /
            ‖((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2‖ :=
          div_pos him_pos (norm_pos_iff.mpr hne)
        linarith
      have hcp_conj := Complex.cpow_conj (((ε : ℂ) + (v : ℂ) * Complex.I) ^ 2 + (a : ℂ) ^ 2)
        ((q / 2 : ℝ) : ℂ) harg_ne
      rw [Complex.conj_ofReal, hconj_w] at hcp_conj
      have hcp_conj' := congr_arg (starRingEnd ℂ) hcp_conj
      rw [Complex.conj_conj] at hcp_conj'
      exact hcp_conj'
    have hL1 : Tendsto (fun ε : ℝ => contourIntegrand q lam r a ((ε : ℂ) + (v : ℂ) * Complex.I))
        (𝓝[Ioi (0 : ℝ)] 0)
        (𝓝 (Complex.exp (-(r * v : ℝ)) *
          Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
            Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))))) := by
      have h2 := Complex.continuous_exp.continuousAt.tendsto.comp (hcp_pos.const_mul (-(lam : ℂ)))
      have heq : (-(lam : ℂ) * ((((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ)))) =
          -(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
          Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ)) := by ring
      rw [heq] at h2
      exact hexp_pos.mul h2
    have hL2 : Tendsto (fun ε : ℝ => contourIntegrand q lam r a (-(ε : ℂ) + (v : ℂ) * Complex.I))
        (𝓝[Ioi (0 : ℝ)] 0)
        (𝓝 (Complex.exp (-(r * v : ℝ)) *
          Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
            Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ))))) := by
      have h2 := Complex.continuous_exp.continuousAt.tendsto.comp (hcp_neg.const_mul (-(lam : ℂ)))
      have heq : (-(lam : ℂ) * ((((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ)))) =
          -(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
          Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ)) := by ring
      rw [heq] at h2
      exact hexp_neg.mul h2
    have hsub := hL1.sub hL2
    rwa [← mul_sub] at hsub

/-! ### 1D rectangular contour deformation identity -/

lemma contour_1d_identity {q lam r a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (hr : 0 < r) (ha : 0 ≤ a) :
    ∫ t : ℝ, Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)) *
        Complex.exp (-(lam : ℂ) * ((t ^ 2 + a ^ 2) ^ (q / 2) : ℝ)) =
      Complex.I * ∫ v in Ioi a, Complex.exp (-(r * v : ℝ)) *
        (Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
            Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) -
         Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
            Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ)))) := by
  let F : ℂ → ℂ := contourIntegrand q lam r a
  -- Step 1: On the real axis, F t equals the LHS integrand
  have hF_real : ∀ t : ℝ, F (t : ℂ) =
      Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)) *
        Complex.exp (-(lam : ℂ) * ((t ^ 2 + a ^ 2) ^ (q / 2) : ℝ)) := by
    intro t
    dsimp [F, contourIntegrand]
    congr 2
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Complex.ofReal_cpow (by positivity)]
  -- Step 2: Vertical integrability for any fixed x
  have hF_vert_int : ∀ s : ℝ, IntegrableOn (fun v : ℝ => F ((s : ℂ) + (v : ℂ) * Complex.I)) (Ioi 0) volume := by
    intro s
    have hdom : IntegrableOn (fun v : ℝ => Real.exp (-r * v)) (Ioi 0) volume := by
      have h1 := integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow zero_lt_one hr zero_lt_one
      refine h1.congr_fun (fun v hv => ?_) measurableSet_Ioi
      simp only [mem_Ioi] at hv
      dsimp only
      rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
    have hmeas : Measurable (fun v : ℝ => F ((s : ℂ) + (v : ℂ) * Complex.I)) := by
      dsimp [F, contourIntegrand]; fun_prop
    refine Integrable.mono' hdom hmeas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ => ?_))
    simpa using norm_contourIntegrand_le hq0 hq1 hlam ((s : ℂ) + (v : ℂ) * Complex.I)
  -- Step 3: Horizontal real integrability on ℝ
  have hF_real_int : Integrable (fun t : ℝ => F (t : ℂ)) volume := by
    have hdom : Integrable (fun t : ℝ => Real.exp (-lam * |t| ^ q)) volume := by
      have heven : ∀ t : ℝ, Real.exp (-lam * |-t| ^ q) = Real.exp (-lam * |t| ^ q) := fun t => by rw [abs_neg]
      have hpos : IntegrableOn (fun t : ℝ => Real.exp (-lam * |t| ^ q)) (Ioi 0) volume := by
        have h1 := integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow zero_lt_one hlam hq0
        refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
        simp only [mem_Ioi] at ht
        dsimp only
        rw [sub_self, Real.rpow_zero, one_mul, abs_of_pos ht]
      have hneg := integrableOn_Iic_zero_of_Ioi_neg
        (f := fun t : ℝ => Real.exp (-lam * |t| ^ q))
        (hpos.congr_fun (fun t _ => (heven t).symm) measurableSet_Ioi)
      simpa [Iic_union_Ioi, integrableOn_univ] using hneg.union hpos
    have hmeas : Measurable (fun t : ℝ => F (t : ℂ)) := by
      dsimp [F, contourIntegrand]; fun_prop
    refine Integrable.mono' hdom hmeas.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [hF_real t, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (Complex.I * (r : ℂ) * (t : ℂ)).re = 0 := by simp [Complex.mul_re, Complex.mul_im]
    have hre2 : (-(lam : ℂ) * (((t ^ 2 + a ^ 2) ^ (q / 2) : ℝ) : ℂ)).re = -lam * (t ^ 2 + a ^ 2) ^ (q / 2) := by
      simp [Complex.mul_re]
    rw [hre1, hre2, Real.exp_zero, one_mul]
    refine Real.exp_le_exp.mpr ?_
    have h1 : |t| ^ q ≤ (t ^ 2 + a ^ 2) ^ (q / 2) := by
      have ht2 : |t| ^ q = (t ^ 2) ^ (q / 2) := by
        rw [← sq_abs t, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]
        congr 1; ring
      rw [ht2]
      exact Real.rpow_le_rpow (sq_nonneg t) (by linarith [sq_nonneg a]) (by linarith)
    nlinarith
  -- Step 4: For fixed 0 < ε < R, let H → ∞ in the sum of the two Cauchy rectangles
  have hrect_inf : ∀ {ε R : ℝ}, 0 < ε → ε < R →
      (∫ x in (-R)..(-ε), F (x : ℂ)) + (∫ x in ε..R, F (x : ℂ)) =
        Complex.I * (∫ y in Ioi (0 : ℝ), (F ((ε : ℂ) + (y : ℂ) * Complex.I) - F (-(ε : ℂ) + (y : ℂ) * Complex.I))) +
        Complex.I * (∫ y in Ioi (0 : ℝ), (F (-(R : ℂ) + (y : ℂ) * Complex.I) - F ((R : ℂ) + (y : ℂ) * Complex.I))) := by
    intro ε R hε hεR
    have hR : 0 < R := lt_trans hε hεR
    have hrect_H : ∀ H : ℝ, 0 < H →
        (∫ x in (-R)..(-ε), F (x : ℂ)) + (∫ x in ε..R, F (x : ℂ)) =
          Complex.I * (∫ y in (0 : ℝ)..H, (F ((ε : ℂ) + (y : ℂ) * Complex.I) - F (-(ε : ℂ) + (y : ℂ) * Complex.I))) +
          Complex.I * (∫ y in (0 : ℝ)..H, (F (-(R : ℂ) + (y : ℂ) * Complex.I) - F ((R : ℂ) + (y : ℂ) * Complex.I))) +
          ((∫ x in (-R)..(-ε), F ((x : ℂ) + (H : ℂ) * Complex.I)) + (∫ x in ε..R, F ((x : ℂ) + (H : ℂ) * Complex.I))) := by
      intro H hH
      have hright := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
        (ε : ℂ) ((R : ℂ) + (H : ℂ) * Complex.I) (by
          intro z hz
          simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero,
            Complex.add_im, Complex.mul_im, zero_add, Set.uIcc_of_le hεR.le,
            Set.uIcc_of_le hH.le, Complex.mem_reProdIm, Set.mem_Icc] at hz
          exact (differentiableAt_contourIntegrand (by linarith [hz.1.1]) hz.2.1).differentiableWithinAt)
      have hleft := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
        (-(R : ℂ)) (-(ε : ℂ) + (H : ℂ) * Complex.I) (by
          intro z hz
          simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
            Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one,
            sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add,
            Set.uIcc_of_le (neg_le_neg hεR.le), Set.uIcc_of_le hH.le, Complex.mem_reProdIm,
            Set.mem_Icc] at hz
          exact (differentiableAt_contourIntegrand (by linarith [hz.1.2]) hz.2.1).differentiableWithinAt)
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, neg_zero,
        Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero,
        add_zero, Complex.add_im, Complex.mul_im, zero_add, Complex.ofReal_zero, zero_mul,
        smul_eq_mul, Complex.ofReal_neg] at hright hleft
      have hint_v : ∀ s : ℝ, IntervalIntegrable (fun y : ℝ => F ((s : ℂ) + (y : ℂ) * Complex.I)) volume 0 H := by
        intro s
        exact ⟨(hF_vert_int s).mono_set Ioc_subset_Ioi_self,
          by rw [Set.Ioc_eq_empty (not_lt.mpr hH.le)]; exact integrableOn_empty⟩
      have hsub1 : (∫ y in (0 : ℝ)..H, F ((ε : ℂ) + (y : ℂ) * Complex.I) - F (-(ε : ℂ) + (y : ℂ) * Complex.I)) =
          (∫ y in (0 : ℝ)..H, F ((ε : ℂ) + (y : ℂ) * Complex.I)) -
            (∫ y in (0 : ℝ)..H, F (-(ε : ℂ) + (y : ℂ) * Complex.I)) := by
        simpa [Complex.ofReal_neg] using intervalIntegral.integral_sub (hint_v ε) (hint_v (-ε))
      have hsub2 : (∫ y in (0 : ℝ)..H, F (-(R : ℂ) + (y : ℂ) * Complex.I) - F ((R : ℂ) + (y : ℂ) * Complex.I)) =
          (∫ y in (0 : ℝ)..H, F (-(R : ℂ) + (y : ℂ) * Complex.I)) -
            (∫ y in (0 : ℝ)..H, F ((R : ℂ) + (y : ℂ) * Complex.I)) := by
        simpa [Complex.ofReal_neg] using intervalIntegral.integral_sub (hint_v (-R)) (hint_v R)
      rw [hsub1, hsub2]
      linear_combination hleft + hright
    -- Take H → ∞
    have htop_tend : ∀ u v : ℝ, u ≤ v →
        Tendsto (fun H : ℝ => ∫ x in u..v, F ((x : ℂ) + (H : ℂ) * Complex.I)) atTop (𝓝 0) := by
      intro u v huv
      refine squeeze_zero_norm (a := fun H : ℝ => (v - u) * Real.exp (-r * H)) (fun H => ?_) ?_
      · have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v)
          (C := Real.exp (-r * H)) (f := fun x : ℝ => F ((x : ℂ) + (H : ℂ) * Complex.I))
          (fun x _ => by simpa using norm_contourIntegrand_le hq0 hq1 hlam ((x : ℂ) + (H : ℂ) * Complex.I))
        simpa [abs_of_nonneg (sub_nonneg.mpr huv), mul_comm] using hle
      · have hexp : Tendsto (fun H : ℝ => Real.exp (-r * H)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
        simpa using hexp.const_mul (v - u)
    have hvert_tend : ∀ s : ℝ,
        Tendsto (fun H : ℝ => ∫ y in (0 : ℝ)..H, F ((s : ℂ) + (y : ℂ) * Complex.I))
          atTop (𝓝 (∫ y in Ioi (0 : ℝ), F ((s : ℂ) + (y : ℂ) * Complex.I))) := fun s =>
      intervalIntegral_tendsto_integral_Ioi (0 : ℝ) (hF_vert_int s) tendsto_id
    have hdiff_tend : ∀ s1 s2 : ℝ,
        Tendsto (fun H : ℝ => ∫ y in (0 : ℝ)..H, (F ((s1 : ℂ) + (y : ℂ) * Complex.I) - F ((s2 : ℂ) + (y : ℂ) * Complex.I)))
          atTop (𝓝 (∫ y in Ioi (0 : ℝ), (F ((s1 : ℂ) + (y : ℂ) * Complex.I) - F ((s2 : ℂ) + (y : ℂ) * Complex.I)))) := by
      intro s1 s2
      exact intervalIntegral_tendsto_integral_Ioi (0 : ℝ) ((hF_vert_int s1).sub (hF_vert_int s2)) tendsto_id
    have hRHS_tend :
        Tendsto (fun H : ℝ =>
          Complex.I * (∫ y in (0 : ℝ)..H, (F ((ε : ℂ) + (y : ℂ) * Complex.I) - F (-(ε : ℂ) + (y : ℂ) * Complex.I))) +
          Complex.I * (∫ y in (0 : ℝ)..H, (F (-(R : ℂ) + (y : ℂ) * Complex.I) - F ((R : ℂ) + (y : ℂ) * Complex.I))) +
          ((∫ x in (-R)..(-ε), F ((x : ℂ) + (H : ℂ) * Complex.I)) + (∫ x in ε..R, F ((x : ℂ) + (H : ℂ) * Complex.I))))
          atTop
          (𝓝 (Complex.I * (∫ y in Ioi (0 : ℝ), (F ((ε : ℂ) + (y : ℂ) * Complex.I) - F (-(ε : ℂ) + (y : ℂ) * Complex.I))) +
            Complex.I * (∫ y in Ioi (0 : ℝ), (F (-(R : ℂ) + (y : ℂ) * Complex.I) - F ((R : ℂ) + (y : ℂ) * Complex.I))))) := by
      have h1 := ((hdiff_tend ε (-ε)).const_mul Complex.I).add ((hdiff_tend (-R) R).const_mul Complex.I)
      have h2 := (htop_tend (-R) (-ε) (neg_le_neg hεR.le)).add (htop_tend ε R hεR.le)
      simpa [Complex.ofReal_neg] using h1.add h2
    have hconst_tend :
        Tendsto (fun H : ℝ =>
          Complex.I * (∫ y in (0 : ℝ)..H, (F ((ε : ℂ) + (y : ℂ) * Complex.I) - F (-(ε : ℂ) + (y : ℂ) * Complex.I))) +
          Complex.I * (∫ y in (0 : ℝ)..H, (F (-(R : ℂ) + (y : ℂ) * Complex.I) - F ((R : ℂ) + (y : ℂ) * Complex.I))) +
          ((∫ x in (-R)..(-ε), F ((x : ℂ) + (H : ℂ) * Complex.I)) + (∫ x in ε..R, F ((x : ℂ) + (H : ℂ) * Complex.I))))
          atTop (𝓝 ((∫ x in (-R)..(-ε), F (x : ℂ)) + (∫ x in ε..R, F (x : ℂ)))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
      exact hrect_H H hH
    exact tendsto_nhds_unique hconst_tend hRHS_tend
  -- Step 5: Side vertical integrals vanish as R → ∞
  have hside_tend : ∀ sign : ℝ, |sign| = 1 →
      Tendsto (fun R : ℝ => ∫ y in Ioi (0 : ℝ), F (((sign * R : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro sign hsign
    set c0 : ℝ := lam * Real.cos (Real.pi * (q / 2))
    have hc0 : 0 < c0 := mul_pos hlam
      (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
    refine squeeze_zero_norm' (a := fun R : ℝ =>
      (1 / r) * Real.exp (-c0 * (R ^ 2 / 2) ^ (q / 2)) + (1 / r) * Real.exp (-r * (R / 2))) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have habs_sR : |sign * R| = R := by rw [abs_mul, hsign, one_mul, abs_of_pos hR]
      have hint_exp : IntegrableOn (fun y : ℝ => Real.exp (-r * y)) (Ioi 0) volume := by
        have h1 := integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow zero_lt_one hr zero_lt_one
        refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioi
        simp only [mem_Ioi] at hy; dsimp only
        rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
      have hIoi_val : ∫ y in Ioi (0 : ℝ), Real.exp (-r * y) = 1 / r := by
        have h1 := integral_Ioi_rpow_mul_exp_neg_mul_rpow zero_lt_one hr zero_lt_one
        rw [div_one, Real.Gamma_one, mul_one, one_mul, Real.rpow_neg_one] at h1
        rw [one_div, ← h1]
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
        simp only [mem_Ioi] at hy
        rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
      have hIoi_tail : ∫ y in Ioi (R / 2), Real.exp (-r * y) = (1 / r) * Real.exp (-r * (R / 2)) := by
        have hcomp := (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) (R / 2)).setIntegral_preimage_emb
          (measurableEmbedding_addLeft (R / 2)) (fun y : ℝ => Real.exp (-r * y)) (Ioi (R / 2))
        have hpre : (fun x : ℝ => R / 2 + x) ⁻¹' Ioi (R / 2) = Ioi (0 : ℝ) := by
          ext x; simp
        rw [hpre] at hcomp
        rw [← hcomp]
        have hrew : ∫ x in Ioi (0 : ℝ), Real.exp (-r * (R / 2 + x)) =
            Real.exp (-r * (R / 2)) * ∫ x in Ioi (0 : ℝ), Real.exp (-r * x) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by
            rw [← Real.exp_add]; congr 1; ring
        rw [hrew, hIoi_val, mul_comm]
      -- Split norm integral into Ioc 0 (R/2) and Ioi (R/2)
      have hbound_pt : ∀ y ∈ Ioi (0 : ℝ),
          ‖F (((sign * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            Real.exp (-c0 * (R ^ 2 / 2) ^ (q / 2)) * Real.exp (-r * y) +
            (Ioi (R / 2)).indicator (fun y : ℝ => Real.exp (-r * y)) y := by
        intro y hy
        have h1 := norm_contourIntegrand_side_le (a := a) (r := r) hq0 hq1 hlam hR (mem_Ioi.mp hy).le
          (sign * R) habs_sR
        by_cases hyR : y ≤ R / 2
        · simp only [hyR, ite_true] at h1
          have hnn : 0 ≤ (Ioi (R / 2)).indicator (fun y : ℝ => Real.exp (-r * y)) y :=
            indicator_nonneg (fun _ _ => (Real.exp_pos _).le) y
          have hmul : -lam * Real.cos (Real.pi * (q / 2)) * (R ^ 2 / 2) ^ (q / 2) =
              -c0 * (R ^ 2 / 2) ^ (q / 2) := by dsimp [c0]; ring
          rw [hmul] at h1
          dsimp [F]
          linarith [show Real.exp (-r * y) * Real.exp (-c0 * (R ^ 2 / 2) ^ (q / 2)) =
            Real.exp (-c0 * (R ^ 2 / 2) ^ (q / 2)) * Real.exp (-r * y) by ring]
        · simp only [hyR, ite_false] at h1
          have hmem : y ∈ Ioi (R / 2) := lt_of_not_ge hyR
          rw [indicator_of_mem hmem]
          have hnn : 0 ≤ Real.exp (-c0 * (R ^ 2 / 2) ^ (q / 2)) * Real.exp (-r * y) := by positivity
          linarith
      have hdom_int : IntegrableOn
          (fun y : ℝ => Real.exp (-c0 * (R ^ 2 / 2) ^ (q / 2)) * Real.exp (-r * y) +
            (Ioi (R / 2)).indicator (fun y : ℝ => Real.exp (-r * y)) y) (Ioi 0) volume :=
        (hint_exp.const_mul _).add (hint_exp.indicator measurableSet_Ioi)
      calc
        ‖∫ y in Ioi (0 : ℝ), F (((sign * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖
            ≤ ∫ y in Ioi (0 : ℝ), ‖F (((sign * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ y in Ioi (0 : ℝ),
              (Real.exp (-c0 * (R ^ 2 / 2) ^ (q / 2)) * Real.exp (-r * y) +
                (Ioi (R / 2)).indicator (fun y : ℝ => Real.exp (-r * y)) y) :=
              setIntegral_mono_on (hF_vert_int (sign * R)).norm hdom_int measurableSet_Ioi hbound_pt
        _ = (∫ y in Ioi (0 : ℝ), Real.exp (-c0 * (R ^ 2 / 2) ^ (q / 2)) * Real.exp (-r * y)) +
              (∫ y in Ioi (0 : ℝ), (Ioi (R / 2)).indicator (fun y : ℝ => Real.exp (-r * y)) y) :=
              integral_add (hint_exp.const_mul _) (hint_exp.indicator measurableSet_Ioi)
        _ = (1 / r) * Real.exp (-c0 * (R ^ 2 / 2) ^ (q / 2)) + (1 / r) * Real.exp (-r * (R / 2)) := by
              rw [integral_const_mul, hIoi_val, setIntegral_indicator measurableSet_Ioi,
                inter_eq_right.mpr (Ioi_subset_Ioi (by linarith)), hIoi_tail]
              ring
    · have ht1 : Tendsto (fun R : ℝ => (1 / r) * Real.exp (-c0 * (R ^ 2 / 2) ^ (q / 2))) atTop (𝓝 0) := by
        have hinner : Tendsto (fun R : ℝ => (R ^ 2 / 2) ^ (q / 2)) atTop atTop := by
          have hsq : Tendsto (fun R : ℝ => R ^ 2 / 2) atTop atTop := by
            have h1 : Tendsto (fun R : ℝ => (1 / 2 : ℝ) * (R ^ (2 : ℝ))) atTop atTop :=
              (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).const_mul_atTop (by norm_num)
            refine h1.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
            have h2 : R ^ (2 : ℝ) = R ^ 2 := by exact_mod_cast Real.rpow_natCast R 2
            rw [h2]; ring
          exact (tendsto_rpow_atTop (by linarith : 0 < q / 2)).comp hsq
        have hexp := Real.tendsto_exp_atBot.comp (hinner.const_mul_atTop_of_neg (neg_lt_zero.mpr hc0))
        simpa using hexp.const_mul (1 / r)
      have ht2 : Tendsto (fun R : ℝ => (1 / r) * Real.exp (-r * (R / 2))) atTop (𝓝 0) := by
        have hlin : Tendsto (fun R : ℝ => (-r / 2) * R) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (by linarith)
        have hexp : Tendsto (fun R : ℝ => Real.exp (-r * (R / 2))) atTop (𝓝 0) := by
          refine (Real.tendsto_exp_atBot.comp hlin).congr fun R => by
            simp only [Function.comp_apply]; congr 1; ring
        simpa using hexp.const_mul (1 / r)
      simpa using ht1.add ht2
  -- Step 6: Take R → ∞ for fixed ε > 0
  have hfixed_eps : ∀ {ε : ℝ}, 0 < ε →
      (∫ x in Iic (-ε), F (x : ℂ)) + (∫ x in Ioi ε, F (x : ℂ)) =
        Complex.I * ∫ y in Ioi (0 : ℝ),
          (F ((ε : ℂ) + (y : ℂ) * Complex.I) - F (-(ε : ℂ) + (y : ℂ) * Complex.I)) := by
    intro ε hε
    have hLHS_tend : Tendsto (fun R : ℝ => (∫ x in (-R)..(-ε), F (x : ℂ)) + (∫ x in ε..R, F (x : ℂ)))
        atTop (𝓝 ((∫ x in Iic (-ε), F (x : ℂ)) + (∫ x in Ioi ε, F (x : ℂ)))) := by
      have h1 : Tendsto (fun R : ℝ => ∫ x in (-R)..(-ε), F (x : ℂ)) atTop (𝓝 (∫ x in Iic (-ε), F (x : ℂ))) :=
        intervalIntegral_tendsto_integral_Iic (-ε) hF_real_int.integrableOn tendsto_neg_atTop_atBot
      have h2 : Tendsto (fun R : ℝ => ∫ x in ε..R, F (x : ℂ)) atTop (𝓝 (∫ x in Ioi ε, F (x : ℂ))) :=
        intervalIntegral_tendsto_integral_Ioi ε hF_real_int.integrableOn tendsto_id
      exact h1.add h2
    have hRHS_tend : Tendsto (fun R : ℝ =>
        Complex.I * (∫ y in Ioi (0 : ℝ), (F ((ε : ℂ) + (y : ℂ) * Complex.I) - F (-(ε : ℂ) + (y : ℂ) * Complex.I))) +
        Complex.I * (∫ y in Ioi (0 : ℝ), (F (-(R : ℂ) + (y : ℂ) * Complex.I) - F ((R : ℂ) + (y : ℂ) * Complex.I))))
        atTop (𝓝 (Complex.I * ∫ y in Ioi (0 : ℝ),
          (F ((ε : ℂ) + (y : ℂ) * Complex.I) - F (-(ε : ℂ) + (y : ℂ) * Complex.I)))) := by
      have hside_diff : Tendsto (fun R : ℝ =>
          ∫ y in Ioi (0 : ℝ), (F (-(R : ℂ) + (y : ℂ) * Complex.I) - F ((R : ℂ) + (y : ℂ) * Complex.I)))
          atTop (𝓝 0) := by
        have hneg := hside_tend (-1) (by norm_num)
        have hpos := hside_tend 1 (by norm_num)
        have hsub := hneg.sub hpos
        rw [sub_zero] at hsub
        refine hsub.congr fun R => ?_
        simp only [neg_one_mul, one_mul]
        rw [← integral_sub (hF_vert_int (-R)) (hF_vert_int R)]
        simp only [Complex.ofReal_neg]
      simpa using tendsto_const_nhds.add (hside_diff.const_mul Complex.I)
    have hev : ∀ᶠ R : ℝ in atTop,
        (∫ x in (-R)..(-ε), F (x : ℂ)) + (∫ x in ε..R, F (x : ℂ)) =
          Complex.I * (∫ y in Ioi (0 : ℝ), (F ((ε : ℂ) + (y : ℂ) * Complex.I) - F (-(ε : ℂ) + (y : ℂ) * Complex.I))) +
          Complex.I * (∫ y in Ioi (0 : ℝ), (F (-(R : ℂ) + (y : ℂ) * Complex.I) - F ((R : ℂ) + (y : ℂ) * Complex.I))) := by
      filter_upwards [eventually_gt_atTop ε] with R hR
      exact hrect_inf hε hR
    exact tendsto_nhds_unique (hLHS_tend.congr' hev) hRHS_tend
  -- Step 7: Send ε → 0⁺ along 𝓝[Ioi 0] 0
  have hLHS_zero :
      Tendsto (fun ε : ℝ => (∫ x in Iic (-ε), F (x : ℂ)) + (∫ x in Ioi ε, F (x : ℂ)))
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (∫ t : ℝ, F (t : ℂ))) := by
    have hdiff : Tendsto (fun ε : ℝ => ∫ x in Ioc (-ε) ε, F (x : ℂ)) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun ε : ℝ => 2 * ε) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : 0 < ε := mem_Ioi.mp hε
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -ε) (b := ε) (C := 1)
          (f := fun x : ℝ => F (x : ℂ)) (fun x _ => by
            simpa using norm_contourIntegrand_le hq0 hq1 hlam (x : ℂ))
        rw [intervalIntegral.integral_of_le (by linarith)] at h1
        have h2 : |ε - -ε| = 2 * ε := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
        rw [h2, one_mul] at h1
        exact h1
      · have hid : Tendsto (fun ε : ℝ => ε) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        simpa using hid.const_mul (2 : ℝ)
    have heq_sub : ∀ᶠ ε : ℝ in 𝓝[Ioi (0 : ℝ)] 0,
        (∫ x in Iic (-ε), F (x : ℂ)) + (∫ x in Ioi ε, F (x : ℂ)) =
          (∫ t : ℝ, F (t : ℂ)) - ∫ x in Ioc (-ε) ε, F (x : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := mem_Ioi.mp hε
      have h1 := MeasureTheory.integral_add_compl (s := Iic (-ε)) measurableSet_Iic hF_real_int
      have h2 : (Iic (-ε))ᶜ = Ioc (-ε) ε ∪ Ioi ε := by
        ext t; simp only [mem_compl_iff, mem_Iic, not_le, mem_union, mem_Ioc, mem_Ioi]
        constructor
        · intro ht; by_cases hle : t ≤ ε; exact Or.inl ⟨ht, hle⟩; exact Or.inr (lt_of_not_ge hle)
        · rintro (⟨ht, _⟩ | ht); exact ht; linarith
      have hdisj : Disjoint (Ioc (-ε) ε) (Ioi ε) :=
        Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr ht1.2 ht2
      rw [h2, setIntegral_union hdisj measurableSet_Ioi hF_real_int.integrableOn hF_real_int.integrableOn] at h1
      linear_combination h1
    rw [tendsto_congr' heq_sub]
    simpa using tendsto_const_nhds.sub hdiff
  have hRHS_zero :
      Tendsto (fun ε : ℝ => Complex.I * ∫ y in Ioi (0 : ℝ),
        (F ((ε : ℂ) + (y : ℂ) * Complex.I) - F (-(ε : ℂ) + (y : ℂ) * Complex.I)))
        (𝓝[Ioi (0 : ℝ)] 0)
        (𝓝 (Complex.I * ∫ v in Ioi a, Complex.exp (-(r * v : ℝ)) *
          (Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
              Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) -
           Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
              Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ)))))) := by
    let g_lim : ℝ → ℂ := fun v =>
      if a < v then
        Complex.exp (-(r * v : ℝ)) *
          (Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
              Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) -
           Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
              Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ))))
      else 0
    have hdom : IntegrableOn (fun v : ℝ => 2 * Real.exp (-r * v)) (Ioi 0) volume := by
      have h1 := integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow zero_lt_one hr zero_lt_one
      refine MeasureTheory.IntegrableOn.congr_fun (h1.const_mul 2) (fun v hv => ?_) measurableSet_Ioi
      simp only [mem_Ioi] at hv
      rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
    have hdct : Tendsto (fun ε : ℝ => ∫ y in Ioi (0 : ℝ),
        (F ((ε : ℂ) + (y : ℂ) * Complex.I) - F (-(ε : ℂ) + (y : ℂ) * Complex.I)))
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (∫ v in Ioi (0 : ℝ), g_lim v)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun v : ℝ => 2 * Real.exp (-r * v))
        ?_ ?_ hdom ?_
      · exact Eventually.of_forall fun ε =>
          ((hF_vert_int ε).sub (hF_vert_int (-ε))).aestronglyMeasurable.congr
            (Eventually.of_forall fun y => by simp [Complex.ofReal_neg])
      · refine Eventually.of_forall fun ε => (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ => ?_)
        have h1 := norm_contourIntegrand_le (r := r) (a := a) hq0 hq1 hlam ((ε : ℂ) + (v : ℂ) * Complex.I)
        have h2 := norm_contourIntegrand_le (r := r) (a := a) hq0 hq1 hlam (-(ε : ℂ) + (v : ℂ) * Complex.I)
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
          Complex.I_re, mul_zero, add_zero, zero_add, Complex.neg_im, neg_zero] at h1 h2
        calc
          ‖F ((ε : ℂ) + (v : ℂ) * Complex.I) - F (-(ε : ℂ) + (v : ℂ) * Complex.I)‖
              ≤ ‖F ((ε : ℂ) + (v : ℂ) * Complex.I)‖ + ‖F (-(ε : ℂ) + (v : ℂ) * Complex.I)‖ := norm_sub_le _ _
          _ ≤ Real.exp (-r * v) + Real.exp (-r * v) := add_le_add h1 h2
          _ = 2 * Real.exp (-r * v) := by ring
      · have hae_ne : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))), v ≠ a := by
          rw [ae_restrict_iff' measurableSet_Ioi]
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with v hv _
          exact hv
        filter_upwards [hae_ne, ae_restrict_mem measurableSet_Ioi] with v hva hv0
        exact tendsto_contourIntegrand_diff hq0 ha hv0 hva
    have hIoi_a : ∫ v in Ioi (0 : ℝ), g_lim v =
        ∫ v in Ioi a, Complex.exp (-(r * v : ℝ)) *
          (Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
              Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) -
           Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
              Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ)))) := by
      have hind : g_lim = (Ioi a).indicator (fun v : ℝ => Complex.exp (-(r * v : ℝ)) *
          (Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
              Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) -
           Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
              Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ))))) := by
        funext v; simp [g_lim, indicator, mem_Ioi]
      rw [hind, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi ha)]
    rw [hIoi_a] at hdct
    exact hdct.const_mul Complex.I
  have heq_real : ∫ t : ℝ, F (t : ℂ) =
      Complex.I * ∫ v in Ioi a, Complex.exp (-(r * v : ℝ)) *
        (Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
            Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) -
         Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
            Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ)))) := by
    have hev : ∀ᶠ ε : ℝ in 𝓝[Ioi (0 : ℝ)] 0,
        (∫ x in Iic (-ε), F (x : ℂ)) + (∫ x in Ioi ε, F (x : ℂ)) =
          Complex.I * ∫ y in Ioi (0 : ℝ),
            (F ((ε : ℂ) + (y : ℂ) * Complex.I) - F (-(ε : ℂ) + (y : ℂ) * Complex.I)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hfixed_eps hε
    exact tendsto_nhds_unique (hLHS_zero.congr' hev) hRHS_zero
  simpa [hF_real] using heq_real

/-! ### Series expansion of the cut integral and `Space n` evaluation for `0 < q < 1` -/

lemma subcritical_series_term_eq (q lam : ℝ) (s : ℝ) (k : ℕ) :
    Complex.I *
        (((-(lam : ℂ) * (s : ℂ) * Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) ^ k / (k.factorial : ℂ)) -
         ((-(lam : ℂ) * (s : ℂ) * Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ))) ^ k / (k.factorial : ℂ))) =
      ((-2 * Real.sin (Real.pi * (q * (k : ℝ) / 2)) * s ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * (-(lam : ℂ)) ^ k := by
  rw [← sub_div, mul_pow, mul_pow, mul_pow, mul_pow, ← mul_sub, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  set S : ℝ := Real.sin (Real.pi * (q * (k : ℝ) / 2))
  have hexp_diff :
      Complex.exp ((k : ℂ) * (Complex.I * (Real.pi * (q / 2) : ℝ))) -
        Complex.exp ((k : ℂ) * (-Complex.I * (Real.pi * (q / 2) : ℝ))) =
        2 * Complex.I * (S : ℂ) := by
    set θ : ℝ := Real.pi * (q * (k : ℝ) / 2)
    have harg1 : (k : ℂ) * (Complex.I * (Real.pi * (q / 2) : ℝ)) = (θ : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; ring
    have harg2 : (k : ℂ) * (-Complex.I * (Real.pi * (q / 2) : ℝ)) = (-(θ : ℝ) : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; ring
    rw [harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
    dsimp [S, θ]
    ring
  rw [hexp_diff]
  push_cast
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hfac_ne]
  ring_nf; simp [Complex.I_sq]

lemma exp_sub_lam_rpow_integrableOn {q lam r : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (_hlam : 0 < lam) (hr : 0 < r) (m : ℕ) :
    IntegrableOn (fun v : ℝ => v ^ m * Real.exp (-r * v + lam * v ^ q)) (Ioi 0) volume := by
  have hbd : ∃ C : ℝ, ∀ v : ℝ, 0 ≤ v → lam * v ^ q - (r / 2) * v ≤ C := by
    have hpow_top : Tendsto (fun v : ℝ => (r / 2) * v ^ (1 - q)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < 1 - q)).const_mul_atTop (half_pos hr)
    obtain ⟨M, hM⟩ := (hpow_top.eventually_ge_atTop lam).exists_forall_of_atTop
    have hcont : ContinuousOn (fun v : ℝ => lam * v ^ q - (r / 2) * v) (Icc 0 (max M 1)) :=
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr hq0.le)).sub
        (continuousOn_const.mul continuousOn_id)
    obtain ⟨C0, hC0⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    refine ⟨max C0 0, fun v hv => ?_⟩
    rcases le_or_gt v (max M 1) with hle | hgt
    · exact le_trans (hC0 ⟨v, ⟨hv, hle⟩, rfl⟩) (le_max_left _ _)
    · have hv_pos : 0 < v := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) hgt.le
      have hM_v : lam ≤ (r / 2) * v ^ (1 - q) := hM v (le_trans (le_max_left M 1) hgt.le)
      have hvq : v ^ q * v ^ (1 - q) = v := by
        rw [← Real.rpow_add hv_pos, show q + (1 - q) = 1 by ring, Real.rpow_one]
      have hneg : lam * v ^ q - (r / 2) * v ≤ 0 := by
        have := mul_le_mul_of_nonneg_right hM_v (Real.rpow_nonneg hv_pos.le q)
        nlinarith [hvq]
      exact le_trans hneg (le_max_right _ _)
  obtain ⟨C, hC⟩ := hbd
  have hint_g : IntegrableOn (fun v : ℝ => v ^ ((m : ℝ) + 1 - 1) * Real.exp (-(r / 2) * v ^ (1 : ℝ)))
      (Ioi 0) volume :=
    integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow (by positivity) (half_pos hr) zero_lt_one
  refine Integrable.mono' (hint_g.const_mul (Real.exp C))
    (by fun_prop : Measurable fun v : ℝ => v ^ m * Real.exp (-r * v + lam * v ^ q)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_))
  simp only [mem_Ioi] at hv
  rw [Real.norm_of_nonneg (by positivity), add_sub_cancel_right, Real.rpow_natCast, Real.rpow_one]
  have h1 := hC v hv.le
  have hexp_le : Real.exp (-r * v + lam * v ^ q) ≤ Real.exp C * Real.exp (-(r / 2) * v) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    v ^ m * Real.exp (-r * v + lam * v ^ q)
        ≤ v ^ m * (Real.exp C * Real.exp (-(r / 2) * v)) :=
          mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hv.le m)
    _ = Real.exp C * (v ^ m * Real.exp (-(r / 2) * v)) := by ring

private lemma tendsto_subcritical_exp_diff (z1 z2 c : ℂ) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,
        c * (Complex.I * (z1 ^ j / (j.factorial : ℂ) - z2 ^ j / (j.factorial : ℂ))))
      atTop (𝓝 (Complex.I * (c * (Complex.exp z1 - Complex.exp z2)))) := by
  have hexp1 := (NormedSpace.expSeries_div_hasSum_exp z1).tendsto_sum_nat
  have hexp2 := (NormedSpace.expSeries_div_hasSum_exp z2).tendsto_sum_nat
  rw [← Complex.exp_eq_exp_ℂ] at hexp1 hexp2
  have hcomb := ((hexp1.sub hexp2).const_mul Complex.I).const_mul c
  have heq_f : ∀ N : ℕ,
      c * (Complex.I * ((∑ j ∈ Finset.range N, z1 ^ j / (j.factorial : ℂ)) -
        (∑ j ∈ Finset.range N, z2 ^ j / (j.factorial : ℂ)))) =
      ∑ j ∈ Finset.range N,
        c * (Complex.I * (z1 ^ j / (j.factorial : ℂ) - z2 ^ j / (j.factorial : ℂ))) := by
    intro N; rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  have hcomb' := hcomb.congr heq_f
  have hlim_eq : c * (Complex.I * (Complex.exp z1 - Complex.exp z2)) =
      Complex.I * (c * (Complex.exp z1 - Complex.exp z2)) := by ring
  rwa [hlim_eq] at hcomb'

private lemma summable_exp_rpow_gamma {q lam r : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (hr : 0 < r) :
    Summable (fun m : ℕ =>
      2 * lam ^ m / (m.factorial : ℝ) * (r ^ (-(q * (m : ℝ) + 1)) * Real.Gamma (q * (m : ℝ) + 1))) := by
  have hbase := summable_poly_mul_superexp hq0.le hq1
    (C := 4 * r ^ (-1 : ℝ)) (D := (2 : ℝ)) (A := Real.exp 1 * lam * (1 / min r 1) ^ q)
    (by positivity) (by positivity) (by have : 0 < min r 1 := lt_min hr zero_lt_one; positivity) 2
  refine Summable.of_norm_bounded_eventually hbase ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmin_pos : (0 : ℝ) < min r 1 := lt_min hr zero_lt_one
  have hgam_pos : 0 < Real.Gamma (q * (m : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [Real.norm_of_nonneg (by positivity)]
  set N : ℕ := Nat.ceil (q * (m : ℝ) + 1)
  have hN_ge : q * (m : ℝ) + 1 ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ q * (m : ℝ) + 2 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ q * (m : ℝ) + 1)
    linarith
  have hN_le_m2 : (N : ℝ) ≤ (m : ℝ) + 2 := by
    have : q * (m : ℝ) ≤ 1 * (m : ℝ) := by gcongr
    linarith
  have hg_le : Real.Gamma (q * (m : ℝ) + 1) ≤ 2 * ((m : ℝ) + 2) ^ 2 * (((m : ℝ) + 2) ^ q) ^ m := by
    have h1 := gamma_le_two_mul_pow (by linarith [mul_nonneg hq0.le (Nat.cast_nonneg m)] : 1 ≤ q * (m : ℝ) + 1) hN_ge
    have h2 : (N : ℝ) ^ N ≤ ((m : ℝ) + 2) ^ (q * (m : ℝ) + 2) := by
      rw [← Real.rpow_natCast]
      exact le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le_m2 (Nat.cast_nonneg _))
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hN_le)
    have h3 : ((m : ℝ) + 2) ^ (q * (m : ℝ) + 2) =
        ((m : ℝ) + 2) ^ 2 * (((m : ℝ) + 2) ^ q) ^ m := by
      rw [Real.rpow_add (by linarith), Real.rpow_two,
        ← Real.rpow_natCast (((m : ℝ) + 2) ^ q) m, ← Real.rpow_mul (by linarith)]
      ring
    linarith
  have hr_le : r ^ (-(q * (m : ℝ) + 1)) ≤ r ^ (-1 : ℝ) * ((1 / min r 1) ^ q) ^ m := by
    rw [show -(q * (m : ℝ) + 1) = -1 + -(q * (m : ℝ)) by ring, Real.rpow_add hr]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
    rw [Real.rpow_neg hr.le, ← Real.inv_rpow hr.le]
    have h1 : r⁻¹ ≤ 1 / min r 1 := by rw [one_div]; exact inv_anti₀ hmin_pos (min_le_left _ _)
    have h2 : (r⁻¹) ^ (q * (m : ℝ)) ≤ (1 / min r 1) ^ (q * (m : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have h3 : (1 / min r 1) ^ (q * (m : ℝ)) = ((1 / min r 1) ^ q) ^ m := by
      rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    rwa [h3] at h2
  have hfac_inv : ((m.factorial : ℝ))⁻¹ ≤ (Real.exp 1 / (m : ℝ)) ^ m := by
    have h1 := inv_anti₀ (by positivity : 0 < ((m : ℝ) / Real.exp 1) ^ m) (div_exp_pow_le_factorial m)
    rwa [← inv_pow, inv_div] at h1
  calc
    2 * lam ^ m / (m.factorial : ℝ) * (r ^ (-(q * (m : ℝ) + 1)) * Real.Gamma (q * (m : ℝ) + 1))
        = 2 * lam ^ m * ((m.factorial : ℝ))⁻¹ * r ^ (-(q * (m : ℝ) + 1)) * Real.Gamma (q * (m : ℝ) + 1) := by
          ring
    _ ≤ 2 * lam ^ m * ((Real.exp 1 / (m : ℝ)) ^ m) *
          (r ^ (-1 : ℝ) * ((1 / min r 1) ^ q) ^ m) *
          (2 * ((m : ℝ) + 2) ^ 2 * (((m : ℝ) + 2) ^ q) ^ m) := by gcongr
    _ = 4 * r ^ (-1 : ℝ) * ((m : ℝ) + 2) ^ 2 *
          (Real.exp 1 * lam * (1 / min r 1) ^ q * ((m : ℝ) + 2) ^ q / (m : ℝ)) ^ m := by
          have hpow : lam ^ m * (Real.exp 1 / (m : ℝ)) ^ m * ((1 / min r 1) ^ q) ^ m *
              (((m : ℝ) + 2) ^ q) ^ m =
              (Real.exp 1 * lam * (1 / min r 1) ^ q * ((m : ℝ) + 2) ^ q / (m : ℝ)) ^ m := by
            rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
          calc
            2 * lam ^ m * (Real.exp 1 / (m : ℝ)) ^ m * (r ^ (-1 : ℝ) * ((1 / min r 1) ^ q) ^ m) *
                (2 * ((m : ℝ) + 2) ^ 2 * (((m : ℝ) + 2) ^ q) ^ m)
                = 4 * r ^ (-1 : ℝ) * ((m : ℝ) + 2) ^ 2 *
                    (lam ^ m * (Real.exp 1 / (m : ℝ)) ^ m * ((1 / min r 1) ^ q) ^ m *
                      (((m : ℝ) + 2) ^ q) ^ m) := by ring
            _ = 4 * r ^ (-1 : ℝ) * ((m : ℝ) + 2) ^ 2 *
                  (Real.exp 1 * lam * (1 / min r 1) ^ q * ((m : ℝ) + 2) ^ q / (m : ℝ)) ^ m := by
                  rw [hpow]

lemma contour_1d_series_eq {q lam r a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (hr : 0 < r) (ha : 0 ≤ a) :
    Complex.I * ∫ v in Ioi a, Complex.exp (-(r * v : ℝ)) *
        (Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
            Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) -
         Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
            Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ)))) =
      ∑' k : ℕ,
        ((-2 * Real.sin (Real.pi * (q * ((k + 1 : ℕ) : ℝ) / 2)) / (((k + 1).factorial : ℝ)) : ℝ) : ℂ) *
          (-(lam : ℂ)) ^ (k + 1) *
          ((∫ v in Ioi a, Real.exp (-r * v) * (v ^ 2 - a ^ 2) ^ (q * ((k + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
  let term : ℕ → ℝ → ℂ := fun m v =>
    Complex.exp (-(r * v : ℝ)) *
      (Complex.I *
        (((-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
            Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) ^ m / (m.factorial : ℂ)) -
         ((-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
            Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ))) ^ m / (m.factorial : ℂ))))
  have hterm_val : ∀ m : ℕ, ∀ v ∈ Ioi a,
      term m v =
        ((-2 * Real.sin (Real.pi * (q * (m : ℝ) / 2)) / (m.factorial : ℝ) : ℝ) : ℂ) *
          (-(lam : ℂ)) ^ m *
          ((Real.exp (-r * v) * (v ^ 2 - a ^ 2) ^ (q * (m : ℝ) / 2) : ℝ) : ℂ) := by
    intro m v hv
    have hv_gt : a < v := mem_Ioi.mp hv
    have hdiff_nn : 0 ≤ v ^ 2 - a ^ 2 := by nlinarith
    dsimp [term]
    rw [subcritical_series_term_eq]
    have hpow : ((v ^ 2 - a ^ 2) ^ (q / 2)) ^ m = (v ^ 2 - a ^ 2) ^ (q * (m : ℝ) / 2) := by
      rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hdiff_nn]
      congr 1; ring
    rw [hpow, ← Complex.ofReal_neg, ← Complex.ofReal_exp, show -(r * v) = -r * v by ring]
    push_cast; ring
  have hterm0 : ∀ v ∈ Ioi a, term 0 v = 0 := by
    intro v _; simp [term]
  have hdom : IntegrableOn (fun v : ℝ => 2 * Real.exp (-r * v + lam * v ^ q)) (Ioi a) volume := by
    have h0 := (exp_sub_lam_rpow_integrableOn hq0 hq1 hlam hr 0).mono_set (Ioi_subset_Ioi ha)
    refine MeasureTheory.IntegrableOn.congr_fun (h0.const_mul 2) (fun v _ => by simp) measurableSet_Ioi
  have hterm_int : ∀ m : ℕ, IntegrableOn (term m) (Ioi a) volume := by
    intro m
    have hmeas : Measurable (term m) := by dsimp [term]; fun_prop
    refine Integrable.mono' hdom hmeas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_))
    have hv_gt : a < v := mem_Ioi.mp hv
    have hv_pos : 0 < v := lt_of_le_of_lt ha hv_gt
    have hdiff_le : (v ^ 2 - a ^ 2) ^ (q / 2) ≤ v ^ q := by
      have h1 : v ^ 2 - a ^ 2 ≤ v ^ 2 := by nlinarith
      have h2 := Real.rpow_le_rpow (by nlinarith) h1 (by linarith : 0 ≤ q / 2)
      have h3 : (v ^ 2) ^ (q / 2) = v ^ q := by
        rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hv_pos.le]
        congr 1; ring
      rwa [h3] at h2
    rw [hterm_val m v hv]
    rw [norm_mul, norm_mul, Complex.norm_real, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real]
    have hsin : |Real.sin (Real.pi * (q * (m : ℝ) / 2))| ≤ 1 := Real.abs_sin_le_one _
    have hpow_le : (v ^ 2 - a ^ 2) ^ (q * (m : ℝ) / 2) ≤ (v ^ q) ^ m := by
      rw [← Real.rpow_natCast (v ^ q) m, ← Real.rpow_mul hv_pos.le,
        show q * (m : ℝ) / 2 = (q / 2) * (m : ℝ) by ring, Real.rpow_mul (by nlinarith : 0 ≤ v ^ 2 - a ^ 2),
        Real.rpow_natCast]
      have h3 : (v ^ 2 - a ^ 2) ^ (q / 2) ≤ v ^ q := hdiff_le
      have h4 : ((v ^ 2 - a ^ 2) ^ (q / 2)) ^ m ≤ (v ^ q) ^ m :=
        pow_le_pow_left₀ (Real.rpow_nonneg (by nlinarith) _) h3 m
      rw [← Real.rpow_natCast (v ^ q) m, ← Real.rpow_mul hv_pos.le] at h4
      exact h4
    have hterm_exp : (lam * v ^ q) ^ m / (m.factorial : ℝ) ≤ Real.exp (lam * v ^ q) := by
      have h1 := Real.sum_le_exp_of_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg hv_pos.le q)) (m + 1)
      have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
      exact le_trans (Finset.single_le_sum (f := fun i => (lam * v ^ q) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) hmem) h1
    have hdiff_nn : 0 ≤ v ^ 2 - a ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlam,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hdiff_nn _)),
      abs_div, abs_mul, abs_neg, abs_of_pos two_pos,
      abs_of_pos (a := (m.factorial : ℝ)) (by exact_mod_cast Nat.factorial_pos m)]
    calc
      2 * |Real.sin (Real.pi * (q * (m : ℝ) / 2))| / (m.factorial : ℝ) * lam ^ m *
          (Real.exp (-r * v) * (v ^ 2 - a ^ 2) ^ (q * (m : ℝ) / 2))
          ≤ 2 * 1 / (m.factorial : ℝ) * lam ^ m * (Real.exp (-r * v) * (v ^ q) ^ m) := by gcongr
      _ = 2 * Real.exp (-r * v) * ((lam * v ^ q) ^ m / (m.factorial : ℝ)) := by
            rw [mul_pow]; ring
      _ ≤ 2 * Real.exp (-r * v) * Real.exp (lam * v ^ q) := by gcongr
      _ = 2 * Real.exp (-r * v + lam * v ^ q) := by rw [mul_assoc, ← Real.exp_add]
  -- Dominated convergence for partial sums ∑_{m < N} term m v
  have hdct : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, ∫ v in Ioi a, term m v) atTop
      (𝓝 (Complex.I * ∫ v in Ioi a, Complex.exp (-(r * v : ℝ)) *
        (Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
            Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) -
         Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
            Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ)))))) := by
    rw [← integral_const_mul]
    have hrew : ∀ N : ℕ, ∑ m ∈ Finset.range N, ∫ v in Ioi a, term m v =
        ∫ v in Ioi a, ∑ m ∈ Finset.range N, term m v := fun N =>
      (MeasureTheory.integral_finsetSum _ fun m _ => hterm_int m).symm
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (bound := fun v : ℝ => 2 * Real.exp (-r * v + lam * v ^ q))
      ?_ hdom ?_ ?_
    · intro N
      exact (MeasureTheory.integrable_finsetSum _ fun m _ => hterm_int m).aestronglyMeasurable
    · intro N
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
      have hv_gt : a < v := mem_Ioi.mp hv
      have hv_pos : 0 < v := lt_of_le_of_lt ha hv_gt
      have hdiff_le : (v ^ 2 - a ^ 2) ^ (q / 2) ≤ v ^ q := by
        have h1 : v ^ 2 - a ^ 2 ≤ v ^ 2 := by nlinarith
        have h2 := Real.rpow_le_rpow (by nlinarith) h1 (by linarith : 0 ≤ q / 2)
        have h3 : (v ^ 2) ^ (q / 2) = v ^ q := by
          rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hv_pos.le]; congr 1; ring
        rwa [h3] at h2
      calc
        ‖∑ m ∈ Finset.range N, term m v‖
            ≤ ∑ m ∈ Finset.range N, ‖term m v‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range N, 2 * Real.exp (-r * v) * ((lam * v ^ q) ^ m / (m.factorial : ℝ)) := by
              refine Finset.sum_le_sum fun m _ => ?_
              have hdiff_nn : 0 ≤ v ^ 2 - a ^ 2 := by nlinarith
              rw [hterm_val m v hv, norm_mul, norm_mul, Complex.norm_real, norm_pow, norm_neg,
                Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos hlam, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hdiff_nn _)),
                abs_div, abs_mul, abs_neg, abs_of_pos two_pos,
                abs_of_pos (a := (m.factorial : ℝ)) (by exact_mod_cast Nat.factorial_pos m)]
              have hsin : |Real.sin (Real.pi * (q * (m : ℝ) / 2))| ≤ 1 := Real.abs_sin_le_one _
              have hpow_le : (v ^ 2 - a ^ 2) ^ (q * (m : ℝ) / 2) ≤ (v ^ q) ^ m := by
                rw [show q * (m : ℝ) / 2 = (q / 2) * (m : ℝ) by ring,
                  Real.rpow_mul (by nlinarith : 0 ≤ v ^ 2 - a ^ 2), Real.rpow_natCast]
                exact pow_le_pow_left₀ (Real.rpow_nonneg (by nlinarith) _) hdiff_le m
              calc
                2 * |Real.sin (Real.pi * (q * (m : ℝ) / 2))| / (m.factorial : ℝ) * lam ^ m *
                    (Real.exp (-r * v) * (v ^ 2 - a ^ 2) ^ (q * (m : ℝ) / 2))
                    ≤ 2 * 1 / (m.factorial : ℝ) * lam ^ m * (Real.exp (-r * v) * (v ^ q) ^ m) := by gcongr
                _ = 2 * Real.exp (-r * v) * ((lam * v ^ q) ^ m / (m.factorial : ℝ)) := by
                      rw [mul_pow]; ring
        _ = 2 * Real.exp (-r * v) * ∑ m ∈ Finset.range N, (lam * v ^ q) ^ m / (m.factorial : ℝ) := by
              rw [← Finset.mul_sum]
        _ ≤ 2 * Real.exp (-r * v) * Real.exp (lam * v ^ q) := by
              gcongr
              exact Real.sum_le_exp_of_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg hv_pos.le q)) N
        _ = 2 * Real.exp (-r * v + lam * v ^ q) := by rw [mul_assoc, ← Real.exp_add]
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ => ?_)
      exact tendsto_subcritical_exp_diff
        (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) * Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ)))
        (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) * Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ)))
        (Complex.exp (-(r * v : ℝ)))
  -- Drop the m = 0 term (which is 0) and identify each m = k + 1 term
  have hterm_int_eq : ∀ m : ℕ,
      ∫ v in Ioi a, term m v =
        ((-2 * Real.sin (Real.pi * (q * (m : ℝ) / 2)) / (m.factorial : ℝ) : ℝ) : ℂ) *
          (-(lam : ℂ)) ^ m *
          ((∫ v in Ioi a, Real.exp (-r * v) * (v ^ 2 - a ^ 2) ^ (q * (m : ℝ) / 2) : ℝ) : ℂ) := by
    intro m
    rw [setIntegral_congr_fun measurableSet_Ioi (hterm_val m), integral_const_mul, integral_complex_ofReal]
  have hterm0_int : ∫ v in Ioi a, term 0 v = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hterm0, integral_zero]
  have hhasSum_full : HasSum (fun m : ℕ => ∫ v in Ioi a, term m v)
      (Complex.I * ∫ v in Ioi a, Complex.exp (-(r * v : ℝ)) *
        (Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
            Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) -
         Complex.exp (-(lam : ℂ) * ((v ^ 2 - a ^ 2) ^ (q / 2) : ℝ) *
            Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ))))) := by
    have hsumm : Summable (fun m : ℕ => ∫ v in Ioi a, term m v) := by
      have hsumm_m := summable_exp_rpow_gamma hq0 hq1 hlam hr
      refine Summable.of_norm_bounded hsumm_m fun m => ?_
      have hInt_m : ∫ v in Ioi (0 : ℝ), Real.exp (-r * v) * v ^ (q * (m : ℝ)) =
          r ^ (-(q * (m : ℝ) + 1)) * Real.Gamma (q * (m : ℝ) + 1) := by
        have h1 := integral_Ioi_rpow_mul_exp_neg_mul_rpow (a := q * (m : ℝ) + 1) (lam := r) (q := 1)
          (by positivity) hr zero_lt_one
        rw [div_one, div_one, one_mul] at h1
        rw [← h1]
        refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
        simp only [mem_Ioi] at hv
        rw [add_sub_cancel_right, Real.rpow_one, mul_comm]
      have hInt_m_i : IntegrableOn (fun v : ℝ => Real.exp (-r * v) * v ^ (q * (m : ℝ))) (Ioi 0) volume := by
        have h1 := integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow (a := q * (m : ℝ) + 1) (lam := r) (q := 1)
          (by positivity) hr zero_lt_one
        refine h1.congr_fun (fun v hv => ?_) measurableSet_Ioi
        simp only [mem_Ioi] at hv; dsimp only
        rw [add_sub_cancel_right, Real.rpow_one, mul_comm]
      calc
        ‖∫ v in Ioi a, term m v‖
            ≤ ∫ v in Ioi a, ‖term m v‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ v in Ioi a, (2 * lam ^ m / (m.factorial : ℝ)) * (Real.exp (-r * v) * v ^ (q * (m : ℝ))) := by
              refine setIntegral_mono_on (hterm_int m).norm
                ((hInt_m_i.mono_set (Ioi_subset_Ioi ha)).const_mul _) measurableSet_Ioi fun v hv => ?_
              have hv_gt : a < v := mem_Ioi.mp hv
              have hv_pos : 0 < v := lt_of_le_of_lt ha hv_gt
              have hdiff_nn : 0 ≤ v ^ 2 - a ^ 2 := by nlinarith
              rw [hterm_val m v hv, norm_mul, norm_mul, Complex.norm_real, norm_pow, norm_neg,
                Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos hlam, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hdiff_nn _)),
                abs_div, abs_mul, abs_neg, abs_of_pos two_pos,
                abs_of_pos (a := (m.factorial : ℝ)) (by exact_mod_cast Nat.factorial_pos m)]
              have hsin : |Real.sin (Real.pi * (q * (m : ℝ) / 2))| ≤ 1 := Real.abs_sin_le_one _
              have hpow_le : (v ^ 2 - a ^ 2) ^ (q * (m : ℝ) / 2) ≤ v ^ (q * (m : ℝ)) := by
                have h1 := Real.rpow_le_rpow hdiff_nn (by nlinarith : v ^ 2 - a ^ 2 ≤ v ^ 2)
                  (by positivity : 0 ≤ q * (m : ℝ) / 2)
                have h2 : (v ^ 2) ^ (q * (m : ℝ) / 2) = v ^ (q * (m : ℝ)) := by
                  rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hv_pos.le]; congr 1; ring
                rwa [h2] at h1
              calc
                2 * |Real.sin (Real.pi * (q * (m : ℝ) / 2))| / (m.factorial : ℝ) * lam ^ m *
                    (Real.exp (-r * v) * (v ^ 2 - a ^ 2) ^ (q * (m : ℝ) / 2))
                    ≤ 2 * 1 / (m.factorial : ℝ) * lam ^ m * (Real.exp (-r * v) * v ^ (q * (m : ℝ))) := by gcongr
                _ = 2 * lam ^ m / (m.factorial : ℝ) * (Real.exp (-r * v) * v ^ (q * (m : ℝ))) := by ring
        _ ≤ ∫ v in Ioi (0 : ℝ), (2 * lam ^ m / (m.factorial : ℝ)) * (Real.exp (-r * v) * v ^ (q * (m : ℝ))) := by
              refine setIntegral_mono_set (hInt_m_i.const_mul _)
                ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => by
                  have hv0 : 0 < v := mem_Ioi.mp hv
                  positivity))
                (Eventually.of_forall (Ioi_subset_Ioi ha))
        _ = 2 * lam ^ m / (m.factorial : ℝ) * (r ^ (-(q * (m : ℝ) + 1)) * Real.Gamma (q * (m : ℝ) + 1)) := by
              rw [integral_const_mul, hInt_m]
    have hts := hsumm.hasSum
    have heq_lim := tendsto_nhds_unique hts.tendsto_sum_nat hdct
    rwa [heq_lim] at hts
  have hshift := (hasSum_nat_add_iff' 1).mpr hhasSum_full
  simp only [Finset.sum_range_one, hterm0_int, sub_zero] at hshift
  rw [← hshift.tsum_eq]
  congr 1; funext k
  exact hterm_int_eq (k + 1)

/-! ### Full n-dimensional real-λ kernel identity for `0 < q < 1`, `x ≠ 0` -/

lemma radialTermBelow_from_duplication {n : ℕ} (hn : 0 < n) {q lam r : ℝ}
    (hq0 : 0 < q) (hr : 0 < r) (k : ℕ) :
    (1 / (2 * Real.pi) ^ n : ℝ) *
      ((-2 * Real.sin (Real.pi * (q * ((k + 1 : ℕ) : ℝ) / 2)) / (((k + 1).factorial : ℝ)) : ℝ) : ℂ) *
      (-(lam : ℂ)) ^ (k + 1) *
      ((r ^ (-((n : ℝ) + q * ((k + 1 : ℕ) : ℝ))) * Real.Gamma ((n : ℝ) + q * ((k + 1 : ℕ) : ℝ)) *
        (Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma (q * ((k + 1 : ℕ) : ℝ) / 2 + 1) /
          Real.Gamma (((n : ℝ) - 1) / 2 + (q * ((k + 1 : ℕ) : ℝ) / 2 + 1))) : ℝ) : ℂ) =
    radialTermBelow n q (lam : ℂ) r (k + 1) := by
  unfold radialTermBelow
  dsimp only
  set b : ℝ := q * ((k + 1 : ℕ) : ℝ) / 2
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hs_pos : 0 < (n : ℝ) / 2 + b := by positivity
  have hdup := Real.Gamma_mul_Gamma_add_half ((n : ℝ) / 2 + b)
  have h2s : 2 * ((n : ℝ) / 2 + b) = (n : ℝ) + q * ((k + 1 : ℕ) : ℝ) := by dsimp [b]; ring
  have hs_half : (n : ℝ) / 2 + b + 1 / 2 = ((n : ℝ) - 1) / 2 + (b + 1) := by ring
  rw [h2s, hs_half] at hdup
  have hgam_eq :
      Real.Gamma ((n : ℝ) + q * ((k + 1 : ℕ) : ℝ)) / Real.Gamma (((n : ℝ) - 1) / 2 + (b + 1)) =
        Real.Gamma ((n : ℝ) / 2 + b) * (2 : ℝ) ^ ((n : ℝ) + 2 * b - 1) / √Real.pi := by
    have hden1 : Real.Gamma (((n : ℝ) - 1) / 2 + (b + 1)) ≠ 0 := by
      rw [← hs_half]; exact ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
    have hsqrt_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpow_2 : (2 : ℝ) ^ (1 - ((n : ℝ) + q * ((k + 1 : ℕ) : ℝ))) * (2 : ℝ) ^ ((n : ℝ) + 2 * b - 1) = 1 := by
      rw [← Real.rpow_add two_pos, show 1 - ((n : ℝ) + q * ((k + 1 : ℕ) : ℝ)) + ((n : ℝ) + 2 * b - 1) = 0 by
        dsimp [b]; ring, Real.rpow_zero]
    rw [div_eq_div_iff hden1 hsqrt_ne]
    calc
      Real.Gamma ((n : ℝ) + q * ((k + 1 : ℕ) : ℝ)) * √Real.pi
          = Real.Gamma ((n : ℝ) + q * ((k + 1 : ℕ) : ℝ)) * √Real.pi *
              ((2 : ℝ) ^ (1 - ((n : ℝ) + q * ((k + 1 : ℕ) : ℝ))) * (2 : ℝ) ^ ((n : ℝ) + 2 * b - 1)) := by
            rw [hpow_2, mul_one]
      _ = (Real.Gamma ((n : ℝ) + q * ((k + 1 : ℕ) : ℝ)) *
            (2 : ℝ) ^ (1 - ((n : ℝ) + q * ((k + 1 : ℕ) : ℝ))) * √Real.pi) *
            (2 : ℝ) ^ ((n : ℝ) + 2 * b - 1) := by ring
      _ = Real.Gamma ((n : ℝ) / 2 + b) * Real.Gamma (((n : ℝ) - 1) / 2 + (b + 1)) *
            (2 : ℝ) ^ ((n : ℝ) + 2 * b - 1) := by rw [← hdup]
      _ = Real.Gamma ((n : ℝ) / 2 + b) * (2 : ℝ) ^ ((n : ℝ) + 2 * b - 1) *
            Real.Gamma (((n : ℝ) - 1) / 2 + (b + 1)) := by ring
  -- Reassociate complex factors to isolate (-(lam : ℂ)) ^ (k + 1)
  have hlhs_rew :
      ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
        ((-2 * Real.sin (Real.pi * b) / (((k + 1).factorial : ℝ)) : ℝ) : ℂ) *
        (-(lam : ℂ)) ^ (k + 1) *
        ((r ^ (-((n : ℝ) + q * ((k + 1 : ℕ) : ℝ))) * Real.Gamma ((n : ℝ) + q * ((k + 1 : ℕ) : ℝ)) *
          (Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma (b + 1) /
            Real.Gamma (((n : ℝ) - 1) / 2 + (b + 1))) : ℝ) : ℂ) =
      (((1 / (2 * Real.pi) ^ n) * (-2 * Real.sin (Real.pi * b) / (((k + 1).factorial : ℝ))) *
          (r ^ (-((n : ℝ) + q * ((k + 1 : ℕ) : ℝ))) * Real.Gamma ((n : ℝ) + q * ((k + 1 : ℕ) : ℝ)) *
            (Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma (b + 1) /
              Real.Gamma (((n : ℝ) - 1) / 2 + (b + 1)))) : ℝ) : ℂ) * (-(lam : ℂ)) ^ (k + 1) := by
    push_cast; ring
  rw [hlhs_rew]
  congr 2
  have h2b : q * ((k + 1 : ℕ) : ℝ) = 2 * b := by dsimp [b]; ring
  rw [h2b] at hgam_eq ⊢
  rw [Real.rpow_neg hr.le]
  have hrew_gam :
      (1 / (2 * Real.pi) ^ n) * (-2 * Real.sin (Real.pi * b) / (((k + 1).factorial : ℝ))) *
        ((r ^ ((n : ℝ) + 2 * b))⁻¹ * Real.Gamma ((n : ℝ) + 2 * b) *
          (Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma (b + 1) /
            Real.Gamma (((n : ℝ) - 1) / 2 + (b + 1)))) =
      (1 / (2 * Real.pi) ^ n) * (-2 * Real.sin (Real.pi * b) / (((k + 1).factorial : ℝ))) *
        (r ^ ((n : ℝ) + 2 * b))⁻¹ * Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma (1 + b) *
        (Real.Gamma ((n : ℝ) + 2 * b) / Real.Gamma (((n : ℝ) - 1) / 2 + (b + 1))) := by
    rw [add_comm (1 : ℝ) b]; ring
  rw [hrew_gam, hgam_eq]
  have h2_pow : (2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) + 2 * b - 1) = (2 : ℝ) ^ n * (4 : ℝ) ^ b := by
    conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add two_pos, show (1 : ℝ) + ((n : ℝ) + 2 * b - 1) = (n : ℝ) + 2 * b by ring,
      Real.rpow_add two_pos, Real.rpow_natCast]
    congr 1
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul two_pos.le]
    norm_num
  have hpi_pow : Real.pi ^ (((n : ℝ) - 1) / 2) / (Real.pi ^ n * √Real.pi) =
      (Real.pi ^ ((n : ℝ) / 2 + 1))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast Real.pi n, ← Real.rpow_add Real.pi_pos,
      ← Real.rpow_sub Real.pi_pos, ← Real.rpow_neg Real.pi_pos.le]
    congr 1; ring
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hpin_ne : Real.pi ^ n ≠ 0 := by positivity
  have hpi_ne : Real.pi ^ ((n : ℝ) / 2 + 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos Real.pi_pos _)
  have hsqrt_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfac_ne : (((k + 1).factorial : ℝ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + 1)
  have hr_ne : r ^ ((n : ℝ) + 2 * b) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  calc
    (1 / (2 * Real.pi) ^ n) * (-2 * Real.sin (Real.pi * b) / (((k + 1).factorial : ℝ))) *
        (r ^ ((n : ℝ) + 2 * b))⁻¹ * Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma (1 + b) *
        (Real.Gamma ((n : ℝ) / 2 + b) * (2 : ℝ) ^ ((n : ℝ) + 2 * b - 1) / √Real.pi)
        = (-Real.sin (Real.pi * b) * Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b)) *
            ((2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) + 2 * b - 1)) / (2 : ℝ) ^ n *
            (Real.pi ^ (((n : ℝ) - 1) / 2) / (Real.pi ^ n * √Real.pi)) /
            ((((k + 1).factorial : ℝ)) * r ^ ((n : ℝ) + 2 * b)) := by
          rw [mul_pow]; field_simp [h2n_ne, hpin_ne, hsqrt_ne, hfac_ne, hr_ne]
    _ = (-Real.sin (Real.pi * b) * Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b)) *
            ((2 : ℝ) ^ n * (4 : ℝ) ^ b) / (2 : ℝ) ^ n *
            (Real.pi ^ ((n : ℝ) / 2 + 1))⁻¹ /
            ((((k + 1).factorial : ℝ)) * r ^ ((n : ℝ) + 2 * b)) := by
          rw [h2_pow, hpi_pow]
    _ = -Real.sin (Real.pi * b) * Real.Gamma (1 + b) * Real.Gamma ((n : ℝ) / 2 + b) * 4 ^ b /
          (Real.pi ^ ((n : ℝ) / 2 + 1) * (((k + 1).factorial : ℝ)) * r ^ ((n : ℝ) + 2 * b)) := by
          field_simp [h2n_ne, hpi_ne, hfac_ne, hr_ne]

lemma explicitKernel_eq_integral_below_real {n : ℕ} (hn : 0 < n) {q lam : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hlam : 0 < lam) {x : Space n} (hx : x ≠ 0) :
    explicitKernel n q (lam : ℂ) ‖x‖ =
      (1 / (2 * Real.pi) ^ n : ℝ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q (lam : ℂ) ξ := by
  simp only [explicitKernel, hq1, ite_true]
  set r : ℝ := ‖x‖ with hr_def
  have hr : 0 < r := norm_pos_iff.mpr hx
  -- Rotate x to r • e₀
  have hrot :
      ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q (lam : ℂ) ξ =
        ∫ ξ : Space n,
          Complex.exp (Complex.I * (r : ℂ) * ((ξ ⟨0, hn⟩ : ℝ) : ℂ)) *
            Complex.exp (-(lam : ℂ) * (‖ξ‖ ^ q : ℝ)) := by
    have h1 := integral_radial_inner_eq hn x
      (fun rho ip => Complex.exp (Complex.I * (ip : ℂ)) * Complex.exp (-(lam : ℂ) * (rho ^ q : ℝ)))
    simpa [inversePhase, dampedMultiplier, hr_def, Complex.ofReal_mul, mul_assoc] using h1
  rw [hrot]
  -- Split n = m + 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- Case n = 1 (m = 0): direct 1D contour identity!
    have h1d_eq :
        ∫ ξ : Space 1, Complex.exp (Complex.I * (r : ℂ) * ((ξ ⟨0, hn⟩ : ℝ) : ℂ)) *
            Complex.exp (-(lam : ℂ) * (‖ξ‖ ^ q : ℝ)) =
          ∫ t : ℝ, Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)) *
            Complex.exp (-(lam : ℂ) * ((t ^ 2 + 0 ^ 2) ^ (q / 2) : ℝ)) := by
      rw [integral_space_eq_pi]
      have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
      have hcomp := hmp.integral_comp'
        (g := fun t : ℝ => Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)) *
          Complex.exp (-(lam : ℂ) * ((t ^ 2 + 0 ^ 2) ^ (q / 2) : ℝ)))
      rw [← hcomp]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have hnorm : ‖WithLp.toLp 2 y‖ ^ q = ((y 0) ^ 2 + 0 ^ 2) ^ (q / 2) := by
        have hsq : ‖WithLp.toLp 2 y‖ ^ 2 = (y 0) ^ 2 := by
          rw [norm_sq_toLp_fin]; simp
        rw [zero_pow two_ne_zero, add_zero]
        rw [← hsq, ← Real.rpow_natCast ‖WithLp.toLp 2 y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      change Complex.exp (Complex.I * (r : ℂ) * ((y 0 : ℝ) : ℂ)) *
          Complex.exp (-(lam : ℂ) * (‖WithLp.toLp 2 y‖ ^ q : ℝ)) = _
      rw [hnorm]
      rfl
    rw [h1d_eq, contour_1d_identity hq0 hq1 hlam hr le_rfl, contour_1d_series_eq hq0 hq1 hlam hr le_rfl]
    rw [← tsum_mul_left]
    congr 1; funext k
    have hint_v : ∫ v in Ioi (0 : ℝ), Real.exp (-r * v) * (v ^ 2 - 0 ^ 2) ^ (q * ((k + 1 : ℕ) : ℝ) / 2) =
        r ^ (-((1 : ℝ) + q * ((k + 1 : ℕ) : ℝ))) * Real.Gamma ((1 : ℝ) + q * ((k + 1 : ℕ) : ℝ)) := by
      have h1 := integral_Ioi_rpow_mul_exp_neg_mul_rpow
        (a := (1 : ℝ) + q * ((k + 1 : ℕ) : ℝ)) (lam := r) (q := 1) (by positivity) hr zero_lt_one
      rw [div_one, div_one, one_mul] at h1
      rw [← h1]
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      simp only [mem_Ioi] at hv
      rw [zero_pow two_ne_zero, sub_zero, ← Real.rpow_natCast v 2, ← Real.rpow_mul hv.le,
        Real.rpow_one, mul_comm]
      congr 2; ring
    rw [hint_v]
    have hdup := radialTermBelow_from_duplication (n := 1) (lam := lam) hn hq0 hr k
    have hpi1 : Real.pi ^ (((1 : ℝ) - 1) / 2) * Real.Gamma (q * ((k + 1 : ℕ) : ℝ) / 2 + 1) /
        Real.Gamma (((1 : ℝ) - 1) / 2 + (q * ((k + 1 : ℕ) : ℝ) / 2 + 1)) = 1 := by
      have hgam_ne : Real.Gamma (q * ((k + 1 : ℕ) : ℝ) / 2 + 1) ≠ 0 :=
        ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
      rw [sub_self, zero_div, Real.rpow_zero, one_mul, zero_add, div_self hgam_ne]
    simp only [Nat.cast_one] at hdup
    rw [hpi1, mul_one] at hdup
    rw [← hdup]
    ring
  · -- Case n = m + 1 with m > 0: Fubini split ℝ × Space m, apply 1D contour, swap & integrate!
    have hsplit :
        ∫ ξ : Space (m + 1),
            Complex.exp (Complex.I * (r : ℂ) * ((ξ ⟨0, hn⟩ : ℝ) : ℂ)) *
              Complex.exp (-(lam : ℂ) * (‖ξ‖ ^ q : ℝ)) =
          ∫ ξ' : Space m, ∫ t : ℝ,
            Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)) *
              Complex.exp (-(lam : ℂ) * ((t ^ 2 + ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ)) := by
      rw [integral_space_eq_pi]
      have hmp1 : MeasurePreserving
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
          volume ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      have hmp2 := volume_preserving_toLp_fin m
      have hmp := (MeasurePreserving.id volume).prod hmp2 |>.comp hmp1
      have heq1 := hmp.integral_comp'
        (f := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).trans
          ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ))))
        (g := fun p : ℝ × Space m =>
          Complex.exp (Complex.I * (r : ℂ) * (p.1 : ℂ)) *
            Complex.exp (-(lam : ℂ) * ((p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (q / 2) : ℝ)))
      have hprod_int_orig : Integrable
          (fun p : ℝ × Space m =>
            Complex.exp (Complex.I * (r : ℂ) * (p.1 : ℂ)) *
              Complex.exp (-(lam : ℂ) * ((p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (q / 2) : ℝ)))
          ((volume : Measure ℝ).prod (volume : Measure (Space m))) := by
        have hint_sp : Integrable (fun ξ : Space (m + 1) => Real.exp (-lam * ‖ξ‖ ^ q)) volume :=
          integrable_exp_neg_rpow_space hn hlam hq0
        have hint_pi := (volume_preserving_toLp_fin (m + 1)).integrable_comp_emb
          (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).measurableEmbedding |>.mpr hint_sp
        have hint_prod : Integrable
            (fun p : ℝ × Space m => Real.exp (-lam * (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (q / 2)))
            ((volume : Measure ℝ).prod (volume : Measure (Space m))) :=
          (hmp.integrable_comp_emb
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).trans
              ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ)))).measurableEmbedding
            (g := fun p : ℝ × Space m => Real.exp (-lam * (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (q / 2)))).mp
            (hint_pi.congr (Eventually.of_forall fun y => by
              have hnorm_sq : ‖WithLp.toLp 2 y‖ ^ 2 = (y 0) ^ 2 + ‖WithLp.toLp 2 (Fin.tail y)‖ ^ 2 := by
                rw [norm_sq_toLp_fin, norm_sq_toLp_fin, Fin.sum_univ_succ]
                rfl
              have hnorm_q : ‖WithLp.toLp 2 y‖ ^ q = ((y 0) ^ 2 + ‖WithLp.toLp 2 (Fin.tail y)‖ ^ 2) ^ (q / 2) := by
                rw [← hnorm_sq, ← Real.rpow_natCast ‖WithLp.toLp 2 y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
                congr 1; ring
              change Real.exp (-lam * ‖WithLp.toLp 2 y‖ ^ q) =
                Real.exp (-lam * ((y 0) ^ 2 + ‖WithLp.toLp 2 (Fin.tail y)‖ ^ 2) ^ (q / 2))
              rw [hnorm_q]))
        refine Integrable.mono' hint_prod (by fun_prop : Measurable _).aestronglyMeasurable
          (Eventually.of_forall fun p => ?_)
        rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
        have hre1 : (Complex.I * (r : ℂ) * (p.1 : ℂ)).re = 0 := by simp [Complex.mul_re, Complex.mul_im]
        have hre2 : (-(lam : ℂ) * (((p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (q / 2) : ℝ) : ℂ)).re =
            -lam * (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ (q / 2) := by simp [Complex.mul_re]
        rw [hre1, hre2, Real.exp_zero, one_mul]
      rw [← MeasureTheory.integral_prod_symm _ hprod_int_orig, ← heq1]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have hnorm_sq : ‖WithLp.toLp 2 y‖ ^ 2 = (y 0) ^ 2 + ‖WithLp.toLp 2 (Fin.tail y)‖ ^ 2 := by
        rw [norm_sq_toLp_fin, norm_sq_toLp_fin, Fin.sum_univ_succ]; rfl
      have hnorm_q : ‖WithLp.toLp 2 y‖ ^ q = ((y 0) ^ 2 + ‖WithLp.toLp 2 (Fin.tail y)‖ ^ 2) ^ (q / 2) := by
        rw [← hnorm_sq, ← Real.rpow_natCast ‖WithLp.toLp 2 y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      change Complex.exp (Complex.I * (r : ℂ) * ((y 0 : ℝ) : ℂ)) *
          Complex.exp (-(lam : ℂ) * (‖WithLp.toLp 2 y‖ ^ q : ℝ)) =
        Complex.exp (Complex.I * (r : ℂ) * ((y 0 : ℝ) : ℂ)) *
          Complex.exp (-(lam : ℂ) * (((y 0) ^ 2 + ‖WithLp.toLp 2 (Fin.tail y)‖ ^ 2) ^ (q / 2) : ℝ))
      rw [hnorm_q]
    rw [hsplit]
    -- Apply 1D contour identity for each ξ' : Space m
    have hcontour : ∀ ξ' : Space m,
        ∫ t : ℝ, Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)) *
            Complex.exp (-(lam : ℂ) * ((t ^ 2 + ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ)) =
          Complex.I * ∫ v in Ioi ‖ξ'‖, Complex.exp (-(r * v : ℝ)) *
            (Complex.exp (-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
                Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) -
             Complex.exp (-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
                Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ)))) :=
      fun ξ' => contour_1d_identity hq0 hq1 hlam hr (norm_nonneg ξ')
    simp_rw [hcontour]
    -- Also express each inner integral via contour_1d_series_eq AND justify swapping ∫_{ξ'} with ∑'_k!
    -- Even cleaner: swap ∫_{ξ'} with ∫_{v ∈ Ioi 0} of indicator {‖ξ'‖ < v} FIRST via Fubini!
    let K : Space m → ℝ → ℂ := fun ξ' v =>
      if ‖ξ'‖ < v then
        Complex.I * (Complex.exp (-(r * v : ℝ)) *
          (Complex.exp (-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
              Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) -
           Complex.exp (-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
              Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ)))))
      else 0
    have hK_inner : ∀ ξ' : Space m,
        Complex.I * ∫ v in Ioi ‖ξ'‖, Complex.exp (-(r * v : ℝ)) *
          (Complex.exp (-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
              Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) -
           Complex.exp (-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
              Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ)))) =
        ∫ v in Ioi (0 : ℝ), K ξ' v := by
      intro ξ'
      rw [← integral_const_mul]
      have hind : K ξ' = (Ioi ‖ξ'‖).indicator (fun v : ℝ =>
          Complex.I * (Complex.exp (-(r * v : ℝ)) *
            (Complex.exp (-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
                Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) -
             Complex.exp (-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
                Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ)))))) := by
        funext v; simp [K, indicator, mem_Ioi]
      rw [hind, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi (norm_nonneg ξ'))]
    simp_rw [hK_inner]
    -- Joint integrability of K on (Space m) × (Ioi 0) bounded by 2 * 1_{‖ξ'‖ < v} * exp(-r*v + lam*v^q)!
    have hvol_ball : ∫ u in {u : Space m | ‖u‖ < 1}, (1 : ℝ) =
        Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1) := by
      have h0 := integral_ball_one_sub_sq_rpow hm (le_refl (0 : ℝ))
      simp only [Real.rpow_zero, zero_add, Real.Gamma_one, mul_one] at h0
      exact h0
    have hvol_ball_v : ∀ v : ℝ, 0 < v →
        volume {ξ' : Space m | ‖ξ'‖ < v} =
          ENNReal.ofReal (v ^ m * (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1))) := by
      intro v hv
      have hset : {ξ' : Space m | ‖ξ'‖ < v} = v • {u : Space m | ‖u‖ < 1} := by
        ext ξ'; simp only [mem_ofPred_eq, mem_smul_set]
        constructor
        · intro hξ'
          refine ⟨v⁻¹ • ξ', ?_, by rw [smul_smul, mul_inv_cancel₀ hv.ne', one_smul]⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv)]
          exact (inv_mul_lt_one₀ hv).mpr hξ'
        · rintro ⟨u, hu, rfl⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hv]
          nlinarith
      rw [hset, Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hv m)]
      have hunit : volume {u : Space m | ‖u‖ < 1} =
          ENNReal.ofReal (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1)) := by
        have h1 : ∫ u in {u : Space m | ‖u‖ < 1}, (1 : ℝ) = (volume {u : Space m | ‖u‖ < 1}).toReal := by
          simp [Measure.real]
        rw [hvol_ball] at h1
        have hfin : volume {u : Space m | ‖u‖ < 1} < ⊤ := by
          have hsub : {u : Space m | ‖u‖ < 1} ⊆ Metric.closedBall (0 : Space m) 1 := by
            intro u hu; simp [Metric.mem_closedBall, dist_zero_right, le_of_lt (show ‖u‖ < 1 from hu)]
          exact lt_of_le_of_lt (measure_mono hsub) (isCompact_closedBall (0 : Space m) 1).measure_lt_top
        rw [← ENNReal.ofReal_toReal hfin.ne, ← h1]
      rw [hunit, ← ENNReal.ofReal_mul (pow_nonneg hv.le m)]
    have hK_dom_int : Integrable
        (Function.uncurry fun (ξ' : Space m) (v : ℝ) =>
          if ‖ξ'‖ < v then 2 * Real.exp (-r * v + lam * v ^ q) else 0)
        ((volume : Measure (Space m)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hmeas : Measurable (Function.uncurry fun (ξ' : Space m) (v : ℝ) =>
          if ‖ξ'‖ < v then 2 * Real.exp (-r * v + lam * v ^ q) else 0) := by
        unfold Function.uncurry
        exact Measurable.ite (measurableSet_lt (measurable_norm.comp measurable_fst) measurable_snd)
          (by fun_prop) measurable_const
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.enorm.aemeasurable]
      have hinner : ∀ v ∈ Ioi (0 : ℝ),
          ∫⁻ ξ' : Space m, ‖(if ‖ξ'‖ < v then 2 * Real.exp (-r * v + lam * v ^ q) else 0)‖ₑ =
            ENNReal.ofReal ((2 * (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1))) *
              (v ^ m * Real.exp (-r * v + lam * v ^ q))) := by
        intro v hv
        have hv0 : 0 < v := mem_Ioi.mp hv
        have hmeas_s : MeasurableSet {ξ' : Space m | ‖ξ'‖ < v} :=
          measurableSet_lt measurable_norm measurable_const
        have heq : (fun ξ' : Space m => ‖(if ‖ξ'‖ < v then 2 * Real.exp (-r * v + lam * v ^ q) else 0)‖ₑ) =
            {ξ' : Space m | ‖ξ'‖ < v}.indicator (fun _ => ENNReal.ofReal (2 * Real.exp (-r * v + lam * v ^ q))) := by
          funext ξ'
          by_cases hlt : ‖ξ'‖ < v
          · simp only [hlt, ite_true, indicator_of_mem (show ξ' ∈ {ξ' : Space m | ‖ξ'‖ < v} from hlt)]
            rw [Real.enorm_eq_ofReal (by positivity)]
          · simp [hlt]
        rw [heq, lintegral_indicator hmeas_s, setLIntegral_const, hvol_ball_v v hv0,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      have heq_l : ∫⁻ v in Ioi (0 : ℝ), ∫⁻ ξ' : Space m,
            ‖Function.uncurry (fun (ξ' : Space m) (v : ℝ) =>
              if ‖ξ'‖ < v then 2 * Real.exp (-r * v + lam * v ^ q) else 0) (ξ', v)‖ₑ =
          ∫⁻ v in Ioi (0 : ℝ), ‖(2 * (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1))) *
            (v ^ m * Real.exp (-r * v + lam * v ^ q))‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
        dsimp only [Function.uncurry]
        rw [hinner v hv]
        have hgam_pos : 0 < Real.Gamma ((m : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
        rw [Real.enorm_eq_ofReal (by have := mem_Ioi.mp hv; positivity)]
      rw [heq_l]
      exact ((exp_sub_lam_rpow_integrableOn hq0 hq1 hlam hr m).const_mul _).hasFiniteIntegral
    have hK_int : Integrable (Function.uncurry K)
        ((volume : Measure (Space m)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hmeas : Measurable (Function.uncurry K) := by
        unfold Function.uncurry K
        exact Measurable.ite (measurableSet_lt (measurable_norm.comp measurable_fst) measurable_snd)
          (by fun_prop) measurable_const
      refine Integrable.mono' hK_dom_int hmeas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      dsimp only [Function.uncurry, K]
      by_cases hlt : ‖p.1‖ < p.2
      · simp only [hlt, ite_true]
        have hv0 : 0 < p.2 := lt_of_le_of_lt (norm_nonneg p.1) hlt
        have hdiff_le : (p.2 ^ 2 - ‖p.1‖ ^ 2) ^ (q / 2) ≤ p.2 ^ q := by
          have h1 := Real.rpow_le_rpow (by nlinarith [norm_nonneg p.1]) (by nlinarith : p.2 ^ 2 - ‖p.1‖ ^ 2 ≤ p.2 ^ 2)
            (by linarith : 0 ≤ q / 2)
          have h2 : (p.2 ^ 2) ^ (q / 2) = p.2 ^ q := by
            rw [← Real.rpow_natCast p.2 2, ← Real.rpow_mul hv0.le]; congr 1; ring
          rwa [h2] at h1
        rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_exp,
          show (-(r * p.2 : ℝ) : ℂ).re = -r * p.2 by simp]
        have hnorm_e1 : ‖Complex.exp (-(lam : ℂ) * ((p.2 ^ 2 - ‖p.1‖ ^ 2) ^ (q / 2) : ℝ) *
            Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ)))‖ ≤ Real.exp (lam * p.2 ^ q) := by
          rw [Complex.norm_exp]
          refine Real.exp_le_exp.mpr ?_
          have hre := Complex.re_le_norm (-(lam : ℂ) * ((p.2 ^ 2 - ‖p.1‖ ^ 2) ^ (q / 2) : ℝ) *
            Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ)))
          have hnorm : ‖-(lam : ℂ) * ((p.2 ^ 2 - ‖p.1‖ ^ 2) ^ (q / 2) : ℝ) *
              Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))‖ = lam * (p.2 ^ 2 - ‖p.1‖ ^ 2) ^ (q / 2) := by
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Complex.norm_exp]
            have hreI : (Complex.I * ((Real.pi * (q / 2) : ℝ) : ℂ)).re = 0 := by
              rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
            rw [hreI, Real.exp_zero, mul_one, Real.norm_of_nonneg hlam.le,
              Real.norm_of_nonneg (Real.rpow_nonneg (by nlinarith [norm_nonneg p.1]) _)]
          rw [hnorm] at hre
          nlinarith
        have hnorm_e2 : ‖Complex.exp (-(lam : ℂ) * ((p.2 ^ 2 - ‖p.1‖ ^ 2) ^ (q / 2) : ℝ) *
            Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ)))‖ ≤ Real.exp (lam * p.2 ^ q) := by
          rw [Complex.norm_exp]
          refine Real.exp_le_exp.mpr ?_
          have hre := Complex.re_le_norm (-(lam : ℂ) * ((p.2 ^ 2 - ‖p.1‖ ^ 2) ^ (q / 2) : ℝ) *
            Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ)))
          have hnorm : ‖-(lam : ℂ) * ((p.2 ^ 2 - ‖p.1‖ ^ 2) ^ (q / 2) : ℝ) *
              Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ))‖ = lam * (p.2 ^ 2 - ‖p.1‖ ^ 2) ^ (q / 2) := by
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Complex.norm_exp]
            have hreI : (-Complex.I * ((Real.pi * (q / 2) : ℝ) : ℂ)).re = 0 := by
              rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
                Complex.ofReal_re, Complex.ofReal_im]; ring
            rw [hreI, Real.exp_zero, mul_one, Real.norm_of_nonneg hlam.le,
              Real.norm_of_nonneg (Real.rpow_nonneg (by nlinarith [norm_nonneg p.1]) _)]
          rw [hnorm] at hre
          nlinarith
        calc
          Real.exp (-r * p.2) *
              ‖Complex.exp (-(lam : ℂ) * ((p.2 ^ 2 - ‖p.1‖ ^ 2) ^ (q / 2) : ℝ) *
                  Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) -
               Complex.exp (-(lam : ℂ) * ((p.2 ^ 2 - ‖p.1‖ ^ 2) ^ (q / 2) : ℝ) *
                  Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ)))‖
              ≤ Real.exp (-r * p.2) * (Real.exp (lam * p.2 ^ q) + Real.exp (lam * p.2 ^ q)) :=
                mul_le_mul_of_nonneg_left (le_trans (norm_sub_le _ _) (add_le_add hnorm_e1 hnorm_e2))
                  (Real.exp_pos _).le
          _ = 2 * Real.exp (-r * p.2 + lam * p.2 ^ q) := by
                rw [Real.exp_add]; ring
      · simp [hlt]
    -- Swap ∫_{ξ'} and ∫_{v ∈ Ioi 0}!
    rw [MeasureTheory.integral_integral_swap hK_int]
    -- Expand K as ∑_{j=1}^∞ on the product space (Space m) × (Ioi 0) via DCT!
    let K_term : ℕ → ℝ → ℂ := fun j v =>
      ∫ ξ' : Space m, if ‖ξ'‖ < v then
        Complex.exp (-(r * v : ℝ)) *
          (Complex.I *
            (((-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
                Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) ^ j / (j.factorial : ℂ)) -
             ((-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
                Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ))) ^ j / (j.factorial : ℂ))))
      else 0
    -- Evaluate K_term j v explicitly by scaling ξ' = v • u!
    have hK_term_eval : ∀ j : ℕ, ∀ v ∈ Ioi (0 : ℝ),
        K_term j v =
          ((-2 * Real.sin (Real.pi * (q * (j : ℝ) / 2)) / (j.factorial : ℝ) : ℝ) : ℂ) *
            (-(lam : ℂ)) ^ j *
            ((Real.exp (-r * v) * v ^ ((m : ℝ) + q * (j : ℝ)) *
              (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (q * (j : ℝ) / 2 + 1) /
                Real.Gamma ((m : ℝ) / 2 + (q * (j : ℝ) / 2 + 1))) : ℝ) : ℂ) := by
      intro j v hv
      have hv0 : 0 < v := mem_Ioi.mp hv
      dsimp [K_term]
      have hinner_eq : ∀ ξ' : Space m,
          (if ‖ξ'‖ < v then
            Complex.exp (-(r * v : ℝ)) *
              (Complex.I *
                (((-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
                    Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) ^ j / (j.factorial : ℂ)) -
                 ((-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
                    Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ))) ^ j / (j.factorial : ℂ))))
          else 0) =
          ((-2 * Real.sin (Real.pi * (q * (j : ℝ) / 2)) / (j.factorial : ℝ) : ℝ) : ℂ) *
            (-(lam : ℂ)) ^ j * ((Real.exp (-r * v) : ℝ) : ℂ) *
            (({ξ' : Space m | ‖ξ'‖ < v}.indicator
              (fun ξ' : Space m => ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q * (j : ℝ) / 2))) ξ' : ℝ) : ℂ) := by
        intro ξ'
        by_cases hlt : ‖ξ'‖ < v
        · simp only [hlt, ite_true, indicator_of_mem (show ξ' ∈ {ξ' : Space m | ‖ξ'‖ < v} from hlt)]
          rw [subcritical_series_term_eq]
          have hpow : ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2)) ^ j = (v ^ 2 - ‖ξ'‖ ^ 2) ^ (q * (j : ℝ) / 2) := by
            rw [← Real.rpow_natCast _ j, ← Real.rpow_mul (by nlinarith [norm_nonneg ξ'])]
            congr 1; ring
          rw [hpow, ← Complex.ofReal_neg, ← Complex.ofReal_exp, show -(r * v) = -r * v by ring]
          push_cast; ring
        · simp [hlt]
      simp_rw [hinner_eq]
      rw [integral_const_mul, integral_complex_ofReal]
      -- Evaluate ∫ ξ' in {‖ξ'‖ < v}, (v^2 - ‖ξ'‖^2)^(qj/2) by scaling ξ' = v • u!
      have hscale_ball :
          ∫ ξ' : Space m, {ξ' : Space m | ‖ξ'‖ < v}.indicator
              (fun ξ' : Space m => (v ^ 2 - ‖ξ'‖ ^ 2) ^ (q * (j : ℝ) / 2)) ξ' =
            v ^ ((m : ℝ) + q * (j : ℝ)) *
              (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (q * (j : ℝ) / 2 + 1) /
                Real.Gamma ((m : ℝ) / 2 + (q * (j : ℝ) / 2 + 1))) := by
        have hcomp := Measure.integral_comp_smul (volume : Measure (Space m))
          (fun ξ' : Space m => {ξ' : Space m | ‖ξ'‖ < v}.indicator
            (fun ξ' : Space m => (v ^ 2 - ‖ξ'‖ ^ 2) ^ (q * (j : ℝ) / 2)) ξ') v
        rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hv0 m)), smul_eq_mul] at hcomp
        have hrew_u :
            ∫ u : Space m, {ξ' : Space m | ‖ξ'‖ < v}.indicator
                (fun ξ' : Space m => (v ^ 2 - ‖ξ'‖ ^ 2) ^ (q * (j : ℝ) / 2)) (v • u) =
              v ^ (q * (j : ℝ)) * ∫ u in {u : Space m | ‖u‖ < 1}, (1 - ‖u‖ ^ 2) ^ (q * (j : ℝ) / 2) := by
          rw [← integral_indicator (measurableSet_lt measurable_norm measurable_const), ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          have hnorm_vu : ‖v • u‖ = v * ‖u‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hv0]
          by_cases hu : ‖u‖ < 1
          · have hvu : ‖v • u‖ < v := by rw [hnorm_vu]; nlinarith
            simp only [indicator_of_mem (show v • u ∈ {ξ' : Space m | ‖ξ'‖ < v} from hvu),
              indicator_of_mem (show u ∈ {u : Space m | ‖u‖ < 1} from hu), hnorm_vu]
            have hfac : v ^ 2 - (v * ‖u‖) ^ 2 = v ^ 2 * (1 - ‖u‖ ^ 2) := by ring
            rw [hfac, Real.mul_rpow (sq_nonneg v) (by nlinarith [norm_nonneg u]),
              ← Real.rpow_natCast v 2, ← Real.rpow_mul hv0.le]
            congr 2; ring
          · have hvu : ¬ ‖v • u‖ < v := by rw [hnorm_vu]; intro h; exact hu (by nlinarith)
            simp [indicator_of_notMem (show v • u ∉ {ξ' : Space m | ‖ξ'‖ < v} from hvu),
              indicator_of_notMem (show u ∉ {u : Space m | ‖u‖ < 1} from hu)]
        rw [hrew_u, integral_ball_one_sub_sq_rpow hm (by positivity)] at hcomp
        have hv_ne : (v ^ m) ≠ 0 := (pow_pos hv0 m).ne'
        have hmul := congr_arg (fun z => (v ^ m) * z) hcomp.symm
        rw [← mul_assoc, mul_inv_cancel₀ hv_ne, one_mul] at hmul
        rw [hmul, ← mul_assoc, ← Real.rpow_natCast v m, ← Real.rpow_add hv0]
      rw [hscale_ball]
      push_cast; ring
    -- Apply DCT on v ∈ Ioi 0 to interchange ∑_j and ∫_v!
    have hK_term_int : ∀ j : ℕ, IntegrableOn (K_term j) (Ioi 0) volume := by
      intro j
      have hmeas : Measurable (fun v : ℝ =>
          ((-2 * Real.sin (Real.pi * (q * (j : ℝ) / 2)) / (j.factorial : ℝ) : ℝ) : ℂ) *
            (-(lam : ℂ)) ^ j *
            ((Real.exp (-r * v) * v ^ ((m : ℝ) + q * (j : ℝ)) *
              (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (q * (j : ℝ) / 2 + 1) /
                Real.Gamma ((m : ℝ) / 2 + (q * (j : ℝ) / 2 + 1))) : ℝ) : ℂ)) := by fun_prop
      have h1 := integrableOn_Ioi_rpow_mul_exp_neg_mul_rpow
        (a := (m : ℝ) + 1 + q * (j : ℝ)) (lam := r) (q := 1) (by positivity) hr zero_lt_one
      have hint_real : IntegrableOn (fun v : ℝ => Real.exp (-r * v) * v ^ ((m : ℝ) + q * (j : ℝ)))
          (Ioi 0) volume := by
        refine h1.congr_fun (fun v hv => ?_) measurableSet_Ioi
        simp only [mem_Ioi] at hv; dsimp only
        rw [show (m : ℝ) + 1 + q * (j : ℝ) - 1 = (m : ℝ) + q * (j : ℝ) by ring, Real.rpow_one, mul_comm]
      have hint_c : IntegrableOn (fun v : ℝ =>
          ((-2 * Real.sin (Real.pi * (q * (j : ℝ) / 2)) / (j.factorial : ℝ) : ℝ) : ℂ) *
            (-(lam : ℂ)) ^ j *
            ((Real.exp (-r * v) * v ^ ((m : ℝ) + q * (j : ℝ)) *
              (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (q * (j : ℝ) / 2 + 1) /
                Real.Gamma ((m : ℝ) / 2 + (q * (j : ℝ) / 2 + 1))) : ℝ) : ℂ)) (Ioi 0) volume := by
        have h2 := (hint_real.mul_const (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (q * (j : ℝ) / 2 + 1) /
          Real.Gamma ((m : ℝ) / 2 + (q * (j : ℝ) / 2 + 1)))).ofReal (𝕜 := ℂ)
        exact h2.const_mul _
      exact hint_c.congr_fun (fun v hv => (hK_term_eval j v hv).symm) measurableSet_Ioi
    -- Pointwise convergence ∑_{j < N} K_term j v → ∫ ξ', K ξ' v on Ioi 0
    have hpt_v : ∀ v ∈ Ioi (0 : ℝ),
        Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, K_term j v) atTop
          (𝓝 (∫ ξ' : Space m, K ξ' v)) := by
      intro v hv
      have hv0 : 0 < v := mem_Ioi.mp hv
      have hdom_ξ : Integrable (fun ξ' : Space m =>
          if ‖ξ'‖ < v then 2 * Real.exp (-r * v + lam * v ^ q) else 0) volume := by
        have hmeas_s : MeasurableSet {ξ' : Space m | ‖ξ'‖ < v} :=
          measurableSet_lt measurable_norm measurable_const
        have hfin : volume {ξ' : Space m | ‖ξ'‖ < v} < ⊤ := by
          rw [hvol_ball_v v hv0]; exact ENNReal.ofReal_lt_top
        have hind : Integrable ({ξ' : Space m | ‖ξ'‖ < v}.indicator
            (fun _ : Space m => 2 * Real.exp (-r * v + lam * v ^ q))) volume :=
          (integrableOn_const (hs := hfin.ne)).integrable_indicator hmeas_s
        refine hind.congr (Eventually.of_forall fun ξ' => ?_)
        by_cases hlt : ‖ξ'‖ < v <;> simp [indicator, hlt]
      have hterm_ξ_int : ∀ j : ℕ, Integrable (fun ξ' : Space m =>
          if ‖ξ'‖ < v then
            Complex.exp (-(r * v : ℝ)) *
              (Complex.I *
                (((-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
                    Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) ^ j / (j.factorial : ℂ)) -
                 ((-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
                    Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ))) ^ j / (j.factorial : ℂ))))
          else 0) volume := by
        intro j
        have hmeas : Measurable (fun ξ' : Space m =>
            if ‖ξ'‖ < v then
              Complex.exp (-(r * v : ℝ)) *
                (Complex.I *
                  (((-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
                      Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) ^ j / (j.factorial : ℂ)) -
                   ((-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
                      Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ))) ^ j / (j.factorial : ℂ))))
            else 0) :=
          Measurable.ite (measurableSet_lt measurable_norm measurable_const) (by fun_prop) measurable_const
        refine Integrable.mono' hdom_ξ hmeas.aestronglyMeasurable (Eventually.of_forall fun ξ' => ?_)
        by_cases hlt : ‖ξ'‖ < v
        · simp only [hlt, ite_true]
          rw [subcritical_series_term_eq]
          have hdiff_le : (v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) ≤ v ^ q := by
            have h1 := Real.rpow_le_rpow (by nlinarith [norm_nonneg ξ']) (by nlinarith : v ^ 2 - ‖ξ'‖ ^ 2 ≤ v ^ 2)
              (by linarith : 0 ≤ q / 2)
            have h2 : (v ^ 2) ^ (q / 2) = v ^ q := by
              rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hv0.le]; congr 1; ring
            rwa [h2] at h1
          have hdiff_nn : 0 ≤ v ^ 2 - ‖ξ'‖ ^ 2 := by nlinarith [norm_nonneg ξ']
          rw [norm_mul, norm_mul, Complex.norm_exp, show (-(r * v : ℝ) : ℂ).re = -r * v by simp,
            Complex.norm_real, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hlam, abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
            abs_of_nonneg (pow_nonneg (Real.rpow_nonneg hdiff_nn _) j),
            abs_of_pos (a := (j.factorial : ℝ)) (by exact_mod_cast Nat.factorial_pos j)]
          have hsin : |Real.sin (Real.pi * (q * (j : ℝ) / 2))| ≤ 1 := Real.abs_sin_le_one _
          have hpow_le : ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2)) ^ j ≤ (v ^ q) ^ j :=
            pow_le_pow_left₀ (Real.rpow_nonneg hdiff_nn _) hdiff_le j
          have hterm_exp : (lam * v ^ q) ^ j / (j.factorial : ℝ) ≤ Real.exp (lam * v ^ q) := by
            have h1 := Real.sum_le_exp_of_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg hv0.le q)) (j + 1)
            have hmem : j ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_self j)
            exact le_trans (Finset.single_le_sum (f := fun i => (lam * v ^ q) ^ i / (i.factorial : ℝ))
              (fun i _ => by positivity) hmem) h1
          have hpow_nn : 0 ≤ ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2)) ^ j := pow_nonneg (Real.rpow_nonneg hdiff_nn _) j
          calc
            Real.exp (-r * v) * (2 * |Real.sin (Real.pi * (q * (j : ℝ) / 2))| *
                ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2)) ^ j / (j.factorial : ℝ) * lam ^ j)
                ≤ Real.exp (-r * v) * (2 * 1 * (v ^ q) ^ j / (j.factorial : ℝ) * lam ^ j) := by gcongr
            _ = 2 * Real.exp (-r * v) * ((lam * v ^ q) ^ j / (j.factorial : ℝ)) := by
                  rw [mul_pow]; ring
            _ ≤ 2 * Real.exp (-r * v) * Real.exp (lam * v ^ q) := by gcongr
            _ = 2 * Real.exp (-r * v + lam * v ^ q) := by rw [mul_assoc, ← Real.exp_add]
        · simp [hlt]
      have hrew_N : ∀ N : ℕ, ∑ j ∈ Finset.range N, K_term j v =
          ∫ ξ' : Space m, ∑ j ∈ Finset.range N,
            if ‖ξ'‖ < v then
              Complex.exp (-(r * v : ℝ)) *
                (Complex.I *
                  (((-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
                      Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) ^ j / (j.factorial : ℂ)) -
                   ((-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
                      Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ))) ^ j / (j.factorial : ℂ))))
            else 0 := fun N => (MeasureTheory.integral_finsetSum _ fun j _ => hterm_ξ_int j).symm
      simp_rw [hrew_N]
      refine tendsto_integral_of_dominated_convergence (bound := fun ξ' : Space m =>
          if ‖ξ'‖ < v then 2 * Real.exp (-r * v + lam * v ^ q) else 0) ?_ hdom_ξ ?_ ?_
      · intro N
        exact (MeasureTheory.integrable_finsetSum _ fun j _ => hterm_ξ_int j).aestronglyMeasurable
      · intro N
        refine Eventually.of_forall fun ξ' => ?_
        by_cases hlt : ‖ξ'‖ < v
        · simp only [hlt, ite_true]
          have hdiff_le : (v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) ≤ v ^ q := by
            have h1 := Real.rpow_le_rpow (by nlinarith [norm_nonneg ξ']) (by nlinarith : v ^ 2 - ‖ξ'‖ ^ 2 ≤ v ^ 2)
              (by linarith : 0 ≤ q / 2)
            have h2 : (v ^ 2) ^ (q / 2) = v ^ q := by
              rw [← Real.rpow_natCast v 2, ← Real.rpow_mul hv0.le]; congr 1; ring
            rwa [h2] at h1
          calc
            ‖∑ j ∈ Finset.range N, Complex.exp (-(r * v : ℝ)) *
                (Complex.I *
                  (((-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
                      Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ))) ^ j / (j.factorial : ℂ)) -
                   ((-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) *
                      Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ))) ^ j / (j.factorial : ℂ))))‖
                ≤ ∑ j ∈ Finset.range N, 2 * Real.exp (-r * v) * ((lam * v ^ q) ^ j / (j.factorial : ℝ)) := by
                  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
                  have hdiff_nn : 0 ≤ v ^ 2 - ‖ξ'‖ ^ 2 := by nlinarith [norm_nonneg ξ']
                  have hpow_nn : 0 ≤ ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2)) ^ j := pow_nonneg (Real.rpow_nonneg hdiff_nn _) j
                  rw [subcritical_series_term_eq, norm_mul, norm_mul, Complex.norm_exp,
                    show (-(r * v : ℝ) : ℂ).re = -r * v by simp,
                    Complex.norm_real, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
                    abs_of_pos hlam, abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
                    abs_of_nonneg hpow_nn,
                    abs_of_pos (a := (j.factorial : ℝ)) (by exact_mod_cast Nat.factorial_pos j)]
                  have hsin : |Real.sin (Real.pi * (q * (j : ℝ) / 2))| ≤ 1 := Real.abs_sin_le_one _
                  have hpow_le : ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2)) ^ j ≤ (v ^ q) ^ j :=
                    pow_le_pow_left₀ (Real.rpow_nonneg (by nlinarith [norm_nonneg ξ']) _) hdiff_le j
                  calc
                    Real.exp (-r * v) * (2 * |Real.sin (Real.pi * (q * (j : ℝ) / 2))| *
                        ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2)) ^ j / (j.factorial : ℝ) * lam ^ j)
                        ≤ Real.exp (-r * v) * (2 * 1 * (v ^ q) ^ j / (j.factorial : ℝ) * lam ^ j) := by gcongr
                    _ = 2 * Real.exp (-r * v) * ((lam * v ^ q) ^ j / (j.factorial : ℝ)) := by
                          rw [mul_pow]; ring
            _ = 2 * Real.exp (-r * v) * ∑ j ∈ Finset.range N, (lam * v ^ q) ^ j / (j.factorial : ℝ) := by
                  rw [← Finset.mul_sum]
            _ ≤ 2 * Real.exp (-r * v) * Real.exp (lam * v ^ q) := by
                  gcongr; exact Real.sum_le_exp_of_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg hv0.le q)) N
            _ = 2 * Real.exp (-r * v + lam * v ^ q) := by rw [mul_assoc, ← Real.exp_add]
        · simp [hlt]
      · refine Eventually.of_forall fun ξ' => ?_
        by_cases hlt : ‖ξ'‖ < v
        · simp only [hlt, ite_true, K]
          exact tendsto_subcritical_exp_diff
            (-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) * Complex.exp (Complex.I * (Real.pi * (q / 2) : ℝ)))
            (-(lam : ℂ) * ((v ^ 2 - ‖ξ'‖ ^ 2) ^ (q / 2) : ℝ) * Complex.exp (-Complex.I * (Real.pi * (q / 2) : ℝ)))
            (Complex.exp (-(r * v : ℝ)))
        · simp [hlt, K]
    -- Outer DCT on v ∈ Ioi 0!
    have hdom_v : IntegrableOn
        (fun v : ℝ => (2 * (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1))) *
          (v ^ m * Real.exp (-r * v + lam * v ^ q))) (Ioi 0) volume :=
      (exp_sub_lam_rpow_integrableOn hq0 hq1 hlam hr m).const_mul _
    have hdct_outer :
        Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, ∫ v in Ioi (0 : ℝ), K_term j v) atTop
          (𝓝 (∫ v in Ioi (0 : ℝ), ∫ ξ' : Space m, K ξ' v)) := by
      have hrew : ∀ N : ℕ, ∑ j ∈ Finset.range N, ∫ v in Ioi (0 : ℝ), K_term j v =
          ∫ v in Ioi (0 : ℝ), ∑ j ∈ Finset.range N, K_term j v := fun N =>
        (MeasureTheory.integral_finsetSum _ fun j _ => hK_term_int j).symm
      simp_rw [hrew]
      refine tendsto_integral_of_dominated_convergence
        (bound := fun v : ℝ => (2 * (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1))) *
          (v ^ m * Real.exp (-r * v + lam * v ^ q))) ?_ hdom_v ?_ ?_
      · intro N
        exact (MeasureTheory.integrable_finsetSum _ fun j _ => hK_term_int j).aestronglyMeasurable
      · intro N
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
        have hv0 : 0 < v := mem_Ioi.mp hv
        calc
          ‖∑ j ∈ Finset.range N, K_term j v‖
              ≤ ∑ j ∈ Finset.range N, ‖K_term j v‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range N,
                (2 * (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1))) *
                  (v ^ m * Real.exp (-r * v) * ((lam * v ^ q) ^ j / (j.factorial : ℝ))) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [hK_term_eval j v hv]
                -- Note: Real.Gamma (b + 1) / Real.Gamma (m/2 + b + 1) ≤ 1 / Real.Gamma (m/2 + 1)
                -- Wait: even simpler, bound K_term j v directly using the integral of the norm over {‖ξ'‖ < v}!
                have hball_le :
                    Real.Gamma (q * (j : ℝ) / 2 + 1) / Real.Gamma ((m : ℝ) / 2 + (q * (j : ℝ) / 2 + 1)) ≤
                      1 / Real.Gamma ((m : ℝ) / 2 + 1) := by
                  have h1 := integral_ball_one_sub_sq_rpow hm (by positivity : 0 ≤ q * (j : ℝ) / 2)
                  have hle_int : ∫ u in {u : Space m | ‖u‖ < 1}, (1 - ‖u‖ ^ 2) ^ (q * (j : ℝ) / 2) ≤
                      ∫ u in {u : Space m | ‖u‖ < 1}, (1 : ℝ) := by
                    have hmeas_b : MeasurableSet {u : Space m | ‖u‖ < 1} :=
                      measurableSet_lt measurable_norm measurable_const
                    have hfin_b : volume {u : Space m | ‖u‖ < 1} < ⊤ := by
                      rw [hvol_ball_v 1 zero_lt_one]; exact ENNReal.ofReal_lt_top
                    have hint1 : IntegrableOn (fun _ : Space m => (1 : ℝ)) {u : Space m | ‖u‖ < 1} volume :=
                      integrableOn_const (hs := hfin_b.ne)
                    have hint_l : IntegrableOn (fun u : Space m => (1 - ‖u‖ ^ 2) ^ (q * (j : ℝ) / 2))
                        {u : Space m | ‖u‖ < 1} volume := by
                      refine Integrable.mono' hint1
                        (by fun_prop : Measurable fun u : Space m => (1 - ‖u‖ ^ 2) ^ (q * (j : ℝ) / 2)).aestronglyMeasurable
                        ((ae_restrict_iff' hmeas_b).mpr (Eventually.of_forall fun u hu => ?_))
                      have hnn : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u, show ‖u‖ < 1 from hu]
                      rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)]
                      exact Real.rpow_le_one hnn (by nlinarith [norm_nonneg u]) (by positivity)
                    refine setIntegral_mono_on hint_l hint1 hmeas_b fun u hu => ?_
                    exact Real.rpow_le_one (by nlinarith [norm_nonneg u, show ‖u‖ < 1 from hu])
                      (by nlinarith [norm_nonneg u]) (by positivity)
                  rw [h1, hvol_ball] at hle_int
                  have hpi_pos : 0 < Real.pi ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
                  have hmul_le : Real.pi ^ ((m : ℝ) / 2) *
                      (Real.Gamma (q * (j : ℝ) / 2 + 1) / Real.Gamma ((m : ℝ) / 2 + (q * (j : ℝ) / 2 + 1))) ≤
                      Real.pi ^ ((m : ℝ) / 2) * (1 / Real.Gamma ((m : ℝ) / 2 + 1)) := by
                    simpa [mul_div_assoc, mul_one, div_eq_mul_inv, mul_assoc] using hle_int
                  exact le_of_mul_le_mul_left hmul_le hpi_pos
                have hgam_pos1 : 0 < Real.Gamma (q * (j : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
                have hgam_pos2 : 0 < Real.Gamma ((m : ℝ) / 2 + (q * (j : ℝ) / 2 + 1)) :=
                  Real.Gamma_pos_of_pos (by positivity)
                have hgam_pos3 : 0 < Real.Gamma ((m : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
                have hrest_nn : 0 ≤ Real.exp (-r * v) * v ^ ((m : ℝ) + q * (j : ℝ)) *
                    (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (q * (j : ℝ) / 2 + 1) /
                      Real.Gamma ((m : ℝ) / 2 + (q * (j : ℝ) / 2 + 1))) := by positivity
                rw [norm_mul, norm_mul, Complex.norm_real, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlam,
                  abs_div, abs_mul, abs_neg, abs_of_pos two_pos,
                  abs_of_pos (a := (j.factorial : ℝ)) (by exact_mod_cast Nat.factorial_pos j),
                  abs_of_nonneg hrest_nn]
                have hsin : |Real.sin (Real.pi * (q * (j : ℝ) / 2))| ≤ 1 := Real.abs_sin_le_one _
                have hv_split : v ^ ((m : ℝ) + q * (j : ℝ)) = v ^ m * (v ^ q) ^ j := by
                  rw [Real.rpow_add hv0, Real.rpow_natCast, Real.rpow_mul hv0.le, Real.rpow_natCast]
                rw [hv_split]
                calc
                  2 * |Real.sin (Real.pi * (q * (j : ℝ) / 2))| / (j.factorial : ℝ) * lam ^ j *
                      (Real.exp (-r * v) * (v ^ m * (v ^ q) ^ j) *
                        (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (q * (j : ℝ) / 2 + 1) /
                          Real.Gamma ((m : ℝ) / 2 + (q * (j : ℝ) / 2 + 1))))
                      = 2 * |Real.sin (Real.pi * (q * (j : ℝ) / 2))| * Real.pi ^ ((m : ℝ) / 2) *
                          (Real.Gamma (q * (j : ℝ) / 2 + 1) / Real.Gamma ((m : ℝ) / 2 + (q * (j : ℝ) / 2 + 1))) *
                          (v ^ m * Real.exp (-r * v) * ((lam * v ^ q) ^ j / (j.factorial : ℝ))) := by
                        rw [mul_pow]; ring
                  _ ≤ 2 * 1 * Real.pi ^ ((m : ℝ) / 2) * (1 / Real.Gamma ((m : ℝ) / 2 + 1)) *
                        (v ^ m * Real.exp (-r * v) * ((lam * v ^ q) ^ j / (j.factorial : ℝ))) := by gcongr
                  _ = 2 * (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1)) *
                        (v ^ m * Real.exp (-r * v) * ((lam * v ^ q) ^ j / (j.factorial : ℝ))) := by ring
          _ = (2 * (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1))) *
                (v ^ m * Real.exp (-r * v)) * ∑ j ∈ Finset.range N, (lam * v ^ q) ^ j / (j.factorial : ℝ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ (2 * (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1))) *
                (v ^ m * Real.exp (-r * v)) * Real.exp (lam * v ^ q) := by
                have hgam_pos3 : 0 < Real.Gamma ((m : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
                gcongr
                exact Real.sum_le_exp_of_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg hv0.le q)) N
          _ = 2 * (Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2 + 1)) *
                (v ^ m * Real.exp (-r * v + lam * v ^ q)) := by
                rw [Real.exp_add]; ring
      · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt_v)
    -- Evaluate each term (1 / (2π)^(m+1)) * ∫ v in Ioi 0, K_term j v!
    have hK_term0 : ∫ v in Ioi (0 : ℝ), K_term 0 v = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (hK_term_eval 0)]
      simp
    have hK_term_succ : ∀ k : ℕ,
        ((1 / (2 * Real.pi) ^ (m + 1) : ℝ) : ℂ) * ∫ v in Ioi (0 : ℝ), K_term (k + 1) v =
          radialTermBelow (m + 1) q (lam : ℂ) r (k + 1) := by
      intro k
      rw [setIntegral_congr_fun measurableSet_Ioi (hK_term_eval (k + 1)), integral_const_mul,
        integral_complex_ofReal, integral_mul_const]
      have hint_v : ∫ v in Ioi (0 : ℝ), Real.exp (-r * v) * v ^ ((m : ℝ) + q * ((k + 1 : ℕ) : ℝ)) =
          r ^ (-(((m + 1 : ℕ) : ℝ) + q * ((k + 1 : ℕ) : ℝ))) *
            Real.Gamma (((m + 1 : ℕ) : ℝ) + q * ((k + 1 : ℕ) : ℝ)) := by
        have h1 := integral_Ioi_rpow_mul_exp_neg_mul_rpow
          (a := ((m + 1 : ℕ) : ℝ) + q * ((k + 1 : ℕ) : ℝ)) (lam := r) (q := 1) (by positivity) hr zero_lt_one
        rw [div_one, div_one, one_mul] at h1
        rw [← h1]
        refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
        simp only [mem_Ioi] at hv
        rw [show ((m + 1 : ℕ) : ℝ) + q * ((k + 1 : ℕ) : ℝ) - 1 = (m : ℝ) + q * ((k + 1 : ℕ) : ℝ) by
          push_cast; ring, Real.rpow_one, mul_comm]
      rw [hint_v]
      have hdup := radialTermBelow_from_duplication (n := m + 1) (lam := lam) hn hq0 hr k
      have hm_eq : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by push_cast; ring
      rw [hm_eq] at hdup
      rw [← hdup]
      ring
    -- Conclude by uniqueness of limits on partial sums!
    have hsum_below := (summable_radialTermBelow hn hq0 hq1 (lam : ℂ) hr).hasSum.tendsto_sum_nat
    have hshift :
        Tendsto (fun N : ℕ =>
          ((1 / (2 * Real.pi) ^ (m + 1) : ℝ) : ℂ) *
            ∑ j ∈ Finset.range (N + 1), ∫ v in Ioi (0 : ℝ), K_term j v)
          atTop (𝓝 (((1 / (2 * Real.pi) ^ (m + 1) : ℝ) : ℂ) *
            ∫ v in Ioi (0 : ℝ), ∫ ξ' : Space m, K ξ' v)) :=
      (hdct_outer.comp (tendsto_add_atTop_nat 1)).const_mul _
    have heq_partial : ∀ N : ℕ,
        ((1 / (2 * Real.pi) ^ (m + 1) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range (N + 1), ∫ v in Ioi (0 : ℝ), K_term j v =
        ∑ k ∈ Finset.range N, radialTermBelow (m + 1) q (lam : ℂ) r (k + 1) := by
      intro N
      rw [Finset.sum_range_succ', hK_term0, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => hK_term_succ k
    simp_rw [heq_partial] at hshift
    exact tendsto_nhds_unique hsum_below hshift

end SubcriticalContour

section MainProof

open Filter MeasureTheory Set OMA.S_mo_109443
open scoped SchwartzMap Topology InnerProductSpace

/-! ### Analytic continuation to the open right half-plane (Conjunct 3) -/

private def rightHalfPlane : Set ℂ := {z : ℂ | 0 < z.re}

private lemma isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma isPreconnected_rightHalfPlane : IsPreconnected rightHalfPlane := by
  have hconv : Convex ℝ rightHalfPlane := by
    intro z hz w hw a b ha hb hab
    have hz' : 0 < z.re := hz
    have hw' : 0 < w.re := hw
    show 0 < (a • z + b • w).re
    rw [Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [zero_mul, sub_zero]
    by_cases ha0 : a = 0
    · subst ha0; rw [zero_add] at hab; subst hab; simp [hw']
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  exact hconv.isPreconnected

lemma norm_inversePhase_mul_dampedMultiplier {n : ℕ} (q : ℝ) (z : ℂ) (x ξ : Space n) :
    ‖inversePhase x ξ * dampedMultiplier q z ξ‖ = Real.exp (-z.re * ‖ξ‖ ^ q) := by
  unfold inversePhase dampedMultiplier
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
  have h1 : (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)).re = 0 := by
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have h2 : (-z * ((‖ξ‖ ^ q : ℝ) : ℂ)).re = -z.re * ‖ξ‖ ^ q := by
    rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [h1, h2, Real.exp_zero, one_mul]

lemma differentiableOn_fourier_rhs {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q) (x : Space n) :
    DifferentiableOn ℂ
      (fun z : ℂ => ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ)
      rightHalfPlane := by
  intro z₀ hz₀
  have hz₀_re : 0 < z₀.re := hz₀
  set δ : ℝ := z₀.re / 2
  have hδ : 0 < δ := half_pos hz₀_re
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun ξ : Space n => inversePhase x ξ * dampedMultiplier q z ξ) volume :=
    Eventually.of_forall fun z =>
      (by unfold inversePhase dampedMultiplier; fun_prop :
        Measurable fun ξ : Space n => inversePhase x ξ * dampedMultiplier q z ξ).aestronglyMeasurable
  have hF_int : Integrable (fun ξ : Space n => inversePhase x ξ * dampedMultiplier q z₀ ξ) volume := by
    refine Integrable.mono' (integrable_exp_neg_rpow_space hn hz₀_re hq0)
      (by unfold inversePhase dampedMultiplier; fun_prop :
        Measurable fun ξ : Space n => inversePhase x ξ * dampedMultiplier q z₀ ξ).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_inversePhase_mul_dampedMultiplier]
  have hF'_meas : AEStronglyMeasurable
      (fun ξ : Space n => inversePhase x ξ * (dampedMultiplier q z₀ ξ * -((‖ξ‖ ^ q : ℝ) : ℂ))) volume :=
    (by unfold inversePhase dampedMultiplier; fun_prop :
      Measurable fun ξ : Space n =>
        inversePhase x ξ * (dampedMultiplier q z₀ ξ * -((‖ξ‖ ^ q : ℝ) : ℂ))).aestronglyMeasurable
  have h_bound : ∀ᵐ ξ : Space n ∂volume, ∀ z ∈ Metric.ball z₀ δ,
      ‖inversePhase x ξ * (dampedMultiplier q z ξ * -((‖ξ‖ ^ q : ℝ) : ℂ))‖ ≤
        ‖ξ‖ ^ q * Real.exp (-δ * ‖ξ‖ ^ q) := by
    refine Eventually.of_forall fun ξ z hz => ?_
    have hz_re : δ ≤ z.re := by
      have hdist : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hre : z₀.re - z.re ≤ ‖z₀ - z‖ := by
        rw [← Complex.sub_re]; exact Complex.re_le_norm _
      rw [norm_sub_rev] at hre
      dsimp [δ] at hdist ⊢
      linarith
    rw [← mul_assoc, norm_mul, norm_inversePhase_mul_dampedMultiplier, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) q), mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (norm_nonneg ξ) q)
    have hnn : 0 ≤ ‖ξ‖ ^ q := Real.rpow_nonneg (norm_nonneg ξ) q
    nlinarith
  have h_bound_int : Integrable (fun ξ : Space n => ‖ξ‖ ^ q * Real.exp (-δ * ‖ξ‖ ^ q)) volume :=
    integrable_rpow_mul_exp_neg_rpow_space hn hq0.le hδ hq0
  have h_diff : ∀ᵐ ξ : Space n ∂volume, ∀ z ∈ Metric.ball z₀ δ,
      HasDerivAt (fun w : ℂ => inversePhase x ξ * dampedMultiplier q w ξ)
        (inversePhase x ξ * (dampedMultiplier q z ξ * -((‖ξ‖ ^ q : ℝ) : ℂ))) z := by
    refine Eventually.of_forall fun ξ z _ => ?_
    have hlin : HasDerivAt (fun w : ℂ => -w * ((‖ξ‖ ^ q : ℝ) : ℂ)) (-((‖ξ‖ ^ q : ℝ) : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg).mul_const ((‖ξ‖ ^ q : ℝ) : ℂ)
    have hexp : HasDerivAt (fun w : ℂ => dampedMultiplier q w ξ)
        (dampedMultiplier q z ξ * -((‖ξ‖ ^ q : ℝ) : ℂ)) z := hlin.cexp
    exact hexp.const_mul (inversePhase x ξ)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hδ) hF_meas hF_int hF'_meas h_bound h_bound_int h_diff).2
  exact (hderiv.const_mul ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ)).differentiableAt.differentiableWithinAt

lemma differentiableOn_explicitKernel {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q)
    {r : ℝ} (hr0 : 0 ≤ r) (hr_cond : 1 ≤ q ∨ 0 < r) :
    DifferentiableOn ℂ (fun z : ℂ => explicitKernel n q z r) rightHalfPlane := by
  by_cases hq1 : q < 1
  · -- Case 0 < q < 1: differentiate radialTermBelow termwise on Metric.ball z₀ 1
    have hr : 0 < r := hr_cond.resolve_left (not_le.mpr hq1)
    have hrew : (fun z : ℂ => explicitKernel n q z r) =
        (fun z : ℂ => ∑' k : ℕ, radialTermBelow n q z r (k + 1)) := by
      funext z; simp [explicitKernel, hq1]
    rw [hrew]
    intro z₀ _
    set M : ℝ := ‖z₀‖ + 2
    have hM1 : (1 : ℝ) ≤ M := by dsimp [M]; linarith [norm_nonneg z₀]
    have hM_pos : 0 < M := by linarith
    let c : ℕ → ℝ := fun k =>
      let b : ℝ := q * ((k + 1 : ℕ) : ℝ) / 2;
      (-Real.sin (Real.pi * b)) * Real.Gamma (1 + b) *
        Real.Gamma ((n : ℝ) / 2 + b) * 4 ^ b /
        (Real.pi ^ ((n : ℝ) / 2 + 1) * (((k + 1).factorial : ℝ)) * r ^ ((n : ℝ) + 2 * b))
    let g' : ℕ → ℂ → ℂ := fun k z =>
      (c k : ℂ) * ((((k + 1 : ℕ) : ℂ) * (-z) ^ k) * (-1))
    have hderiv := hasDerivAt_tsum_of_isPreconnected
      (u := fun k : ℕ => ((k + 1 : ℕ) : ℝ) * radialBelowMajorant n q M r 0 (k + 1))
      (g := fun k z => radialTermBelow n q z r (k + 1))
      (g' := g')
      (t := Metric.ball z₀ 1)
      (y₀ := z₀) (y := z₀)
      (summable_radialBelow_deriv_majorant hn M hq0 hq1 hr)
      Metric.isOpen_ball
      (convex_ball z₀ 1).isPreconnected
      (fun k z _ => by
        have hfun : (fun w : ℂ => radialTermBelow n q w r (k + 1)) =
            (fun w : ℂ => (c k : ℂ) * (-w) ^ (k + 1)) := by
          funext w
          unfold radialTermBelow
          dsimp only [c]
        rw [hfun]
        have h1 : HasDerivAt (fun w : ℂ => -w) (-1) z := (hasDerivAt_id z).neg
        have h2 : HasDerivAt (fun w : ℂ => (-w) ^ (k + 1))
            ((((k + 1 : ℕ) : ℂ) * (-z) ^ k) * (-1)) z :=
          (hasDerivAt_pow (k + 1) (-z)).comp z h1
        exact h2.const_mul (c k : ℂ))
      (fun k z hz => by
        have hzM : ‖z‖ ≤ M := by
          have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
            simpa [sub_add_cancel] using norm_add_le (z - z₀) z₀
          dsimp [M]; linarith
        have hpow_le : ‖z‖ ^ k ≤ M ^ (k + 1) := by
          calc
            ‖z‖ ^ k ≤ M ^ k := pow_le_pow_left₀ (norm_nonneg z) hzM k
            _ = M ^ k * 1 := (mul_one _).symm
            _ ≤ M ^ k * M := mul_le_mul_of_nonneg_left hM1 (pow_nonneg hM_pos.le k)
            _ = M ^ (k + 1) := (pow_succ M k).symm
        have hnorm_M : ‖radialTermBelow n q (M : ℂ) r (k + 1)‖ = |c k| * M ^ (k + 1) := by
          have hterm_eq : radialTermBelow n q (M : ℂ) r (k + 1) = (c k : ℂ) * (-(M : ℂ)) ^ (k + 1) := by
            unfold radialTermBelow; dsimp only [c]
          rw [hterm_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_neg,
            Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
        have hmaj := norm_radialTermBelow_le hn hq0 hq1 hr le_rfl
          (z := (M : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg hM_pos.le])
          (k + 1) (Nat.succ_pos k)
        rw [hnorm_M] at hmaj
        dsimp [g']
        rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_one, mul_one,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, norm_pow, norm_neg]
        calc
          |c k| * (((k + 1 : ℕ) : ℝ) * ‖z‖ ^ k)
              = ((k + 1 : ℕ) : ℝ) * (|c k| * ‖z‖ ^ k) := by ring
          _ ≤ ((k + 1 : ℕ) : ℝ) * (|c k| * M ^ (k + 1)) := by gcongr
          _ ≤ ((k + 1 : ℕ) : ℝ) * radialBelowMajorant n q M r 0 (k + 1) := by gcongr)
      (Metric.mem_ball_self zero_lt_one)
      (summable_radialTermBelow hn hq0 hq1 z₀ hr)
      (Metric.mem_ball_self zero_lt_one)
    exact hderiv.differentiableAt.differentiableWithinAt
  · by_cases hq_eq : q = 1
    · -- Case q = 1: Poisson kernel is explicitly holomorphic on {0 < z.re}
      have hrew : (fun z : ℂ => explicitKernel n q z r) = (fun z : ℂ => OMA.S_mo_109443.poissonKernel n z r) := by
        funext z; simp [explicitKernel, hq_eq]
      rw [hrew]
      intro z hz
      have hz_re : 0 < z.re := hz
      have hslit : z ^ 2 + ((r ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane := by
        have hre : (z ^ 2 + ((r ^ 2 : ℝ) : ℂ)).re = z.re ^ 2 - z.im ^ 2 + r ^ 2 := by
          simp [sq, Complex.mul_re]
        have him : (z ^ 2 + ((r ^ 2 : ℝ) : ℂ)).im = 2 * z.re * z.im := by
          simp [sq, Complex.mul_im]; ring
        rw [Complex.mem_slitPlane_iff]
        by_cases hzim : z.im = 0
        · left; rw [hre, hzim]; nlinarith [sq_pos_of_pos hz_re, sq_nonneg r]
        · right; rw [him]; exact mul_ne_zero (mul_ne_zero two_ne_zero hz_re.ne') hzim
      have hne0 : z ^ 2 + ((r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hslit
      have hcpow_ne0 : (z ^ 2 + ((r ^ 2 : ℝ) : ℂ)) ^ ((((n : ℝ) + 1) / 2 : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hne0]
        exact Complex.exp_ne_zero _
      unfold OMA.S_mo_109443.poissonKernel
      dsimp only
      have hnum : DifferentiableAt ℂ
          (fun w : ℂ => ((Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) * w) z :=
        differentiableAt_id.const_mul _
      have hpoly : DifferentiableAt ℂ (fun w : ℂ => w ^ (2 : ℕ) + ((r ^ 2 : ℝ) : ℂ)) z :=
        (differentiableAt_pow 2).add (differentiableAt_const _)
      have hden : DifferentiableAt ℂ
          (fun w : ℂ => (w ^ (2 : ℕ) + ((r ^ 2 : ℝ) : ℂ)) ^ ((((n : ℝ) + 1) / 2 : ℝ) : ℂ)) z :=
        hpoly.cpow_const hslit
      exact (hnum.div hden hcpow_ne0).differentiableWithinAt
    · -- Case 1 < q: differentiate radialTermAbove termwise on Metric.ball z₀ (z₀.re / 2)
      have hq_gt : 1 < q := lt_of_le_of_ne (not_lt.mp hq1) (Ne.symm hq_eq)
      have hrew : (fun z : ℂ => explicitKernel n q z r) =
          (fun z : ℂ => ∑' k : ℕ, radialTermAbove n q z r k) := by
        funext z; simp [explicitKernel, hq1, hq_eq]
      rw [hrew]
      intro z₀ hz₀
      have hz₀_re : 0 < z₀.re := hz₀
      set δ : ℝ := z₀.re / 2
      have hδ : 0 < δ := half_pos hz₀_re
      let a : ℕ → ℝ := fun k => ((n : ℝ) + 2 * (k : ℝ)) / q
      let C : ℕ → ℝ := fun k =>
        let c : ℝ := 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q)
        c * (-r ^ 2 / 4) ^ k * Real.Gamma (a k) /
          ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k))
      let g' : ℕ → ℂ → ℂ := fun k z =>
        (C k : ℂ) * (-(a k : ℂ) * z ^ (-(a k : ℂ) - 1) * 1)
      have hball_re : ∀ z ∈ Metric.ball z₀ δ, δ ≤ z.re := by
        intro z hz
        have hdist : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hre : z₀.re - z.re ≤ ‖z₀ - z‖ := by
          rw [← Complex.sub_re]; exact Complex.re_le_norm _
        rw [norm_sub_rev] at hre
        dsimp [δ] at hdist ⊢
        linarith
      have hderiv := hasDerivAt_tsum_of_isPreconnected
        (u := fun k : ℕ => (((n : ℝ) + 2 * (k : ℝ)) / q / δ) * radialAboveUniformMajorant n q δ r k)
        (g := fun k z => radialTermAbove n q z r k)
        (g' := g')
        (t := Metric.ball z₀ δ)
        (y₀ := z₀) (y := z₀)
        (summable_radialAbove_deriv_majorant n r hq_gt hδ)
        Metric.isOpen_ball
        (convex_ball z₀ δ).isPreconnected
        (fun k z hz => by
          have hz_re : 0 < z.re := lt_of_lt_of_le hδ (hball_re z hz)
          have hslit : z ∈ Complex.slitPlane := Or.inl hz_re
          have hfun : (fun w : ℂ => radialTermAbove n q w r k) =
              (fun w : ℂ => (C k : ℂ) * w ^ (-(a k : ℂ))) := by
            funext w; rfl
          rw [hfun]
          exact ((hasDerivAt_id z).cpow_const hslit).const_mul (C k : ℂ))
        (fun k z hz => by
          have hz_re : δ ≤ z.re := hball_re z hz
          have hz_norm : δ ≤ ‖z‖ := le_trans hz_re (Complex.re_le_norm z)
          have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hδ hz_norm
          have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
          have ha_pos : 0 < a k := by dsimp [a]; positivity
          have hcpow_sub : z ^ (-(a k : ℂ) - 1) = z ^ (-(a k : ℂ)) / z := by
            rw [Complex.cpow_sub _ _ hz_ne, Complex.cpow_one]
          have hrew_g : g' k z = -(a k : ℂ) / z * radialTermAbove n q z r k := by
            change (C k : ℂ) * (-(a k : ℂ) * z ^ (-(a k : ℂ) - 1) * 1) =
              -(a k : ℂ) / z * ((C k : ℂ) * z ^ (-(a k : ℂ)))
            rw [hcpow_sub]
            ring
          rw [hrew_g, norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
          have hmaj := norm_radialTermAbove_le hn hq_gt hδ hr0 le_rfl hz_norm k
          have hdiv_le : a k / ‖z‖ ≤ a k / δ := div_le_div_of_nonneg_left ha_pos.le hδ hz_norm
          have h1 : a k / ‖z‖ * ‖radialTermAbove n q z r k‖ ≤
              a k / δ * radialAboveUniformMajorant n q δ r k := by gcongr
          exact h1)
        (Metric.mem_ball_self hδ)
        (summable_radialTermAbove hn hq_gt
          (by intro h; rw [h, Complex.zero_re] at hz₀_re; exact lt_irrefl 0 hz₀_re) hr0)
        (Metric.mem_ball_self hδ)
      exact hderiv.differentiableAt.differentiableWithinAt

theorem explicitKernel_eq_integral {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q)
    {z : ℂ} (hz : 0 < z.re) {x : Space n} (hx : 1 ≤ q ∨ x ≠ 0) :
    explicitKernel n q z ‖x‖ =
      ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ := by
  have hr_cond : 1 ≤ q ∨ 0 < ‖x‖ := hx.imp id (fun h => norm_pos_iff.mpr h)
  have hG_ana : AnalyticOnNhd ℂ (fun w : ℂ => explicitKernel n q w ‖x‖) rightHalfPlane :=
    (differentiableOn_explicitKernel hn hq0 (norm_nonneg x) hr_cond).analyticOnNhd isOpen_rightHalfPlane
  have hF_ana : AnalyticOnNhd ℂ
      (fun w : ℂ => ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q w ξ) rightHalfPlane :=
    (differentiableOn_fourier_rhs hn hq0 x).analyticOnNhd isOpen_rightHalfPlane
  have h1_mem : (1 : ℂ) ∈ rightHalfPlane := by
    change 0 < (1 : ℂ).re; norm_num
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ),
      explicitKernel n q w ‖x‖ =
        ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
          ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q w ξ := by
    let u : ℕ → ℂ := fun k => ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ)
    have hu_tend_nhds : Tendsto u atTop (𝓝 (1 : ℂ)) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h1
      have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp h1
      rw [Complex.ofReal_one] at h2
      exact h2
    have hu_ne : ∀ k : ℕ, u k ≠ 1 := by
      intro k h
      have hre := congr_arg Complex.re h
      simp only [u, Complex.ofReal_re, Complex.one_re] at hre
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hu_tend : Tendsto u atTop (𝓝[≠] (1 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tend_nhds
        (Eventually.of_forall hu_ne)
    rw [Filter.frequently_iff]
    intro s hs
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hu_tend hs)
    refine ⟨u N, hN N le_rfl, ?_⟩
    set lam : ℝ := 1 + 1 / ((N : ℝ) + 1)
    have hlam : 0 < lam := by dsimp [lam]; positivity
    change explicitKernel n q (lam : ℂ) ‖x‖ =
      ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
        ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q (lam : ℂ) ξ
    by_cases hq1 : q < 1
    · exact explicitKernel_eq_integral_below_real hn hq0 hq1 hlam (hx.resolve_left (not_le.mpr hq1))
    · by_cases hq_eq : q = 1
      · subst hq_eq
        exact explicitKernel_eq_integral_one_real hn hlam x
      · exact explicitKernel_eq_integral_above_real hn (lt_of_le_of_ne (not_lt.mp hq1) (Ne.symm hq_eq)) hlam x
  exact hG_ana.eqOn_of_preconnected_of_frequently_eq hF_ana isPreconnected_rightHalfPlane h1_mem hfreq hz

/-! ### Distributional Abel boundary limit (Conjunct 4) -/

lemma integrable_inversePhase_mul_schwartz {n : ℕ} (φ : 𝓢(Space n, ℂ)) :
    Integrable (fun ξ : Space n => ∫ x : Space n, inversePhase x ξ * φ x) volume := by
  have hft_int : Integrable (fun w : Space n => (FourierTransform.fourier φ : Space n → ℂ) w) volume :=
    SchwartzMap.integrable (FourierTransform.fourier φ)
  have hR_ne : -(1 / (2 * Real.pi)) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hscaled := hft_int.comp_smul hR_ne
  refine hscaled.congr (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (Real.fourierChar (-⟪x, (-(1 / (2 * Real.pi))) • ξ⟫_ℝ) : ℂ) * φ x = inversePhase x ξ * φ x
  congr 1
  rw [Real.fourierChar_apply, inner_smul_right, neg_mul, neg_neg]
  unfold inversePhase
  congr 1
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hreal : 2 * Real.pi * (1 / (2 * Real.pi) * ⟪x, ξ⟫_ℝ) = ⟪x, ξ⟫_ℝ := by
    field_simp [h2pi]
  rw [hreal, mul_comm]

theorem tendsto_boundaryPair {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q)
    (t : ℝ) (φ : 𝓢(Space n, ℂ)) :
    Tendsto (fun ε : ℝ => ∫ x : Space n,
      explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x)
      (𝓝[Ioi 0] 0) (𝓝 (boundaryPair q t φ)) := by
  have hphi_int : Integrable (fun x : Space n => φ x) volume := SchwartzMap.integrable φ
  have hft_int : Integrable (fun ξ : Space n => ∫ x : Space n, inversePhase x ξ * φ x) volume :=
    integrable_inversePhase_mul_schwartz φ
  -- For every ε > 0, rewrite the x-integral via Conjunct 3 and Fubini swap!
  have heq_eps : ∀ ε ∈ Ioi (0 : ℝ),
      (∫ x : Space n, explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x) =
        ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
          ∫ ξ : Space n, dampedMultiplier q ((ε : ℂ) - Complex.I * (t : ℂ)) ξ *
            ∫ x : Space n, inversePhase x ξ * φ x := by
    intro ε hε
    have hε0 : 0 < ε := mem_Ioi.mp hε
    set z : ℂ := (ε : ℂ) - Complex.I * (t : ℂ)
    have hz_re : z.re = ε := by
      simp [z, Complex.sub_re, Complex.mul_re]
    have hz_pos : 0 < z.re := by rw [hz_re]; exact hε0
    have hae_ne : ∀ᵐ x : Space n ∂volume, x ≠ 0 :=
      compl_mem_ae_iff.mpr (volume_singleton_zero_space hn)
    have hstep1 :
        (∫ x : Space n, explicitKernel n q z ‖x‖ * φ x) =
          ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
            ∫ x : Space n, ∫ ξ : Space n,
              dampedMultiplier q z ξ * (inversePhase x ξ * φ x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hae_ne] with x hx
      rw [explicitKernel_eq_integral hn hq0 hz_pos (Or.inr hx)]
      rw [mul_assoc, ← integral_mul_const]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ξ => by ring)
    rw [hstep1]
    congr 1
    have hjoint_int : Integrable
        (Function.uncurry fun (x : Space n) (ξ : Space n) =>
          dampedMultiplier q z ξ * (inversePhase x ξ * φ x))
        ((volume : Measure (Space n)).prod (volume : Measure (Space n))) := by
      have hdom : Integrable
          (fun p : Space n × Space n => ‖φ p.1‖ * Real.exp (-ε * ‖p.2‖ ^ q))
          ((volume : Measure (Space n)).prod (volume : Measure (Space n))) :=
        hphi_int.norm.mul_prod (integrable_exp_neg_rpow_space hn hε0 hq0)
      have hmeas : Measurable
          (Function.uncurry fun (x : Space n) (ξ : Space n) =>
            dampedMultiplier q z ξ * (inversePhase x ξ * φ x)) := by
        unfold Function.uncurry dampedMultiplier inversePhase
        have hphi_m : Measurable (fun x : Space n => φ x) := φ.continuous.measurable
        fun_prop
      refine Integrable.mono' hdom hmeas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      dsimp only [Function.uncurry]
      have hrew : dampedMultiplier q z p.2 * (inversePhase p.1 p.2 * φ p.1) =
          (inversePhase p.1 p.2 * dampedMultiplier q z p.2) * φ p.1 := by ring
      rw [hrew, norm_mul, norm_inversePhase_mul_dampedMultiplier, hz_re, mul_comm]
    rw [MeasureTheory.integral_integral_swap hjoint_int]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [integral_const_mul]
  -- Now apply DCT as ε → 0⁺ on the ξ-integral!
  have hdct : Tendsto
      (fun ε : ℝ => ∫ ξ : Space n,
        dampedMultiplier q ((ε : ℂ) - Complex.I * (t : ℂ)) ξ *
          ∫ x : Space n, inversePhase x ξ * φ x)
      (𝓝[Ioi 0] 0)
      (𝓝 (∫ ξ : Space n, dampedMultiplier q (-Complex.I * (t : ℂ)) ξ *
        ∫ x : Space n, inversePhase x ξ * φ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun ξ : Space n => ‖∫ x : Space n, inversePhase x ξ * φ x‖)
      ?_ ?_ hft_int.norm ?_
    · refine Eventually.of_forall fun ε => ?_
      have h1 : Measurable (fun ξ : Space n => dampedMultiplier q ((ε : ℂ) - Complex.I * (t : ℂ)) ξ) := by
        unfold dampedMultiplier; fun_prop
      exact h1.aestronglyMeasurable.mul hft_int.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := mem_Ioi.mp hε
      refine Eventually.of_forall fun ξ => ?_
      rw [norm_mul]
      have hdamp_le : ‖dampedMultiplier q ((ε : ℂ) - Complex.I * (t : ℂ)) ξ‖ ≤ 1 := by
        unfold dampedMultiplier
        rw [Complex.norm_exp]
        have hre : (-((ε : ℂ) - Complex.I * (t : ℂ)) * ((‖ξ‖ ^ q : ℝ) : ℂ)).re = -ε * ‖ξ‖ ^ q := by
          simp [Complex.mul_re]
        rw [hre]
        exact Real.exp_le_one_iff.mpr (by have := Real.rpow_nonneg (norm_nonneg ξ) q; nlinarith)
      calc
        ‖dampedMultiplier q ((ε : ℂ) - Complex.I * (t : ℂ)) ξ‖ * ‖∫ x : Space n, inversePhase x ξ * φ x‖
            ≤ 1 * ‖∫ x : Space n, inversePhase x ξ * φ x‖ :=
              mul_le_mul_of_nonneg_right hdamp_le (norm_nonneg _)
        _ = ‖∫ x : Space n, inversePhase x ξ * φ x‖ := one_mul _
    · refine Eventually.of_forall fun ξ => ?_
      have hcont : Continuous (fun ε : ℝ =>
          dampedMultiplier q ((ε : ℂ) - Complex.I * (t : ℂ)) ξ *
            ∫ x : Space n, inversePhase x ξ * φ x) := by
        unfold dampedMultiplier; fun_prop
      have hval : dampedMultiplier q (((0 : ℝ) : ℂ) - Complex.I * (t : ℂ)) ξ =
          dampedMultiplier q (-Complex.I * (t : ℂ)) ξ := by
        simp [dampedMultiplier]
      have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [hval] at h0
  have hmul := hdct.const_mul ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ)
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (heq_eps ε hε).symm

/-! ### Identification on compactly supported test functions (Conjunct 5) -/

theorem boundaryPair_eq_integral_of_compactSupport {n : ℕ} (hn : 0 < n) {q : ℝ} (hq0 : 0 < q)
    {t : ℝ} (ht : t ≠ 0) (φ : 𝓢(Space n, ℂ)) (hcomp : HasCompactSupport φ)
    (hq_ne : q ≠ 1) (h0 : q < 1 → (0 : Space n) ∉ tsupport φ) :
    boundaryPair q t φ =
      ∫ x : Space n, explicitKernel n q (-Complex.I * (t : ℂ)) ‖x‖ * φ x := by
  have hphi_int : Integrable (fun x : Space n => φ x) volume := SchwartzMap.integrable φ
  have hlim1 := tendsto_boundaryPair hn hq0 t φ
  have hlim2 : Tendsto
      (fun ε : ℝ => ∫ x : Space n,
        explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x)
      (𝓝[Ioi 0] 0)
      (𝓝 (∫ x : Space n, explicitKernel n q (-Complex.I * (t : ℂ)) ‖x‖ * φ x)) := by
    by_cases hq1 : q < 1
    · -- Case 0 < q < 1: 0 ∉ tsupport φ gives r₀ > 0 with r₀ ≤ ‖x‖ on tsupport φ
      have hnot0 : (0 : Space n) ∉ tsupport (φ : Space n → ℂ) := h0 hq1
      obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp (isClosed_tsupport (φ : Space n → ℂ)).isOpen_compl 0 hnot0
      have hr₀_le : ∀ x ∈ tsupport (φ : Space n → ℂ), r₀ ≤ ‖x‖ := by
        intro x hx
        by_contra hlt
        push Not at hlt
        have hmem : x ∈ Metric.ball (0 : Space n) r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hlt
        exact hball hmem hx
      set M_z : ℝ := 1 + |t|
      have hsumm_maj := summable_radialBelowMajorant n M_z hq0 hq1 hr₀ 0
      set C_bound : ℝ := ∑' k : ℕ, radialBelowMajorant n q M_z r₀ 0 (k + 1)
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun x : Space n => C_bound * ‖φ x‖) ?_ ?_ (hphi_int.norm.const_mul C_bound) ?_
      · -- Measurability for each ε ∈ Ioi 0
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : 0 < ε := mem_Ioi.mp hε
        have hz_re : 0 < ((ε : ℂ) - Complex.I * (t : ℂ)).re := by
          simp [Complex.sub_re, Complex.mul_re, hε0]
        have hae : ∀ᵐ x : Space n ∂volume,
            explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x =
              (((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
                ∫ ξ : Space n, inversePhase x ξ *
                  dampedMultiplier q ((ε : ℂ) - Complex.I * (t : ℂ)) ξ) * φ x := by
          filter_upwards [compl_mem_ae_iff.mpr (volume_singleton_zero_space hn)] with x hx
          rw [explicitKernel_eq_integral hn hq0 hz_re (Or.inr hx)]
        have hmeas_rhs : StronglyMeasurable
            (fun x : Space n =>
              (((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
                ∫ ξ : Space n, inversePhase x ξ *
                  dampedMultiplier q ((ε : ℂ) - Complex.I * (t : ℂ)) ξ) * φ x) := by
          have h1 : StronglyMeasurable
              (fun p : Space n × Space n =>
                inversePhase p.1 p.2 * dampedMultiplier q ((ε : ℂ) - Complex.I * (t : ℂ)) p.2) :=
            (by unfold inversePhase dampedMultiplier; fun_prop : Measurable _).stronglyMeasurable
          exact (h1.integral_prod_right.const_mul _).mul φ.continuous.stronglyMeasurable
        exact hmeas_rhs.aestronglyMeasurable.congr (hae.mono fun _ h => h.symm)
      · -- Uniform domination for ε ∈ Ioo 0 1
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        have hnorm_z : ‖(ε : ℂ) - Complex.I * (t : ℂ)‖ ≤ M_z := by
          calc
            ‖(ε : ℂ) - Complex.I * (t : ℂ)‖
                ≤ ‖(ε : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_sub_le _ _
            _ = ε + |t| := by
                  rw [Complex.norm_real, Real.norm_of_nonneg hε.1.le, norm_mul, Complex.norm_I, one_mul,
                    Complex.norm_real, Real.norm_eq_abs]
            _ ≤ 1 + |t| := by linarith [hε.2]
        refine Eventually.of_forall fun x => ?_
        by_cases hxK : x ∈ tsupport (φ : Space n → ℂ)
        · have hx_ge : r₀ ≤ ‖x‖ := hr₀_le x hxK
          have hker_le : ‖explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖‖ ≤ C_bound := by
            simp only [explicitKernel, hq1, ite_true]
            have hterm_le : ∀ k : ℕ,
                ‖radialTermBelow n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ (k + 1)‖ ≤
                  radialBelowMajorant n q M_z r₀ 0 (k + 1) := fun k =>
              norm_radialTermBelow_le hn hq0 hq1 hr₀ hx_ge hnorm_z (k + 1) (Nat.succ_pos k)
            have hsumm_n : Summable (fun k : ℕ =>
                ‖radialTermBelow n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ (k + 1)‖) :=
              Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsumm_maj
            exact le_trans (norm_tsum_le_tsum_norm hsumm_n) (hsumm_n.tsum_le_tsum hterm_le hsumm_maj)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hker_le (norm_nonneg _)
        · have hphi0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxK
          simp [hphi0]
      · -- Pointwise convergence for all x : Space n
        refine Eventually.of_forall fun x => ?_
        by_cases hxK : x ∈ tsupport (φ : Space n → ℂ)
        · have hx_ge : r₀ ≤ ‖x‖ := hr₀_le x hxK
          have hker_tend : Tendsto
              (fun ε : ℝ => explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖)
              (𝓝[Ioi 0] 0) (𝓝 (explicitKernel n q (-Complex.I * (t : ℂ)) ‖x‖)) := by
            simp only [explicitKernel, hq1, ite_true]
            refine tendsto_tsum_of_dominated_convergence hsumm_maj (fun k => ?_) ?_
            · have hcont : Continuous (fun ε : ℝ =>
                  radialTermBelow n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ (k + 1)) := by
                unfold radialTermBelow; fun_prop
              have hval : radialTermBelow n q (((0 : ℝ) : ℂ) - Complex.I * (t : ℂ)) ‖x‖ (k + 1) =
                  radialTermBelow n q (-Complex.I * (t : ℂ)) ‖x‖ (k + 1) := by
                simp [radialTermBelow]
              have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
              rwa [hval] at h0
            · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε k
              have hnorm_z : ‖(ε : ℂ) - Complex.I * (t : ℂ)‖ ≤ M_z := by
                calc
                  ‖(ε : ℂ) - Complex.I * (t : ℂ)‖
                      ≤ ‖(ε : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_sub_le _ _
                  _ = ε + |t| := by
                        rw [Complex.norm_real, Real.norm_of_nonneg hε.1.le, norm_mul, Complex.norm_I, one_mul,
                          Complex.norm_real, Real.norm_eq_abs]
                  _ ≤ 1 + |t| := by linarith [hε.2]
              exact norm_radialTermBelow_le hn hq0 hq1 hr₀ hx_ge hnorm_z (k + 1) (Nat.succ_pos k)
          exact hker_tend.mul_const (φ x)
        · have hphi0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxK
          simp [hphi0]
    · -- Case 1 < q: compact tsupport φ gives R ≥ 0 with ‖x‖ ≤ R on tsupport φ
      have hq_gt : 1 < q := lt_of_le_of_ne (not_lt.mp hq1) (Ne.symm hq_ne)
      obtain ⟨R0, hR0⟩ := hcomp.isBounded.subset_closedBall (0 : Space n)
      set R : ℝ := max R0 0
      have hR_le : ∀ x ∈ tsupport (φ : Space n → ℂ), ‖x‖ ≤ R := fun x hx => by
        have h1 : ‖x‖ ≤ R0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hR0 hx
        exact le_trans h1 (le_max_left R0 0)
      set δ : ℝ := |t|
      have hδ : 0 < δ := abs_pos.mpr ht
      have hnorm_z_ge : ∀ ε : ℝ, δ ≤ ‖(ε : ℂ) - Complex.I * (t : ℂ)‖ := fun ε => by
        have him : ((ε : ℂ) - Complex.I * (t : ℂ)).im = -t := by simp [Complex.sub_im, Complex.mul_im]
        have hle := Complex.abs_im_le_norm ((ε : ℂ) - Complex.I * (t : ℂ))
        rwa [him, abs_neg] at hle
      have hsumm_maj := summable_radialAboveUniformMajorant n R hq_gt hδ
      set C_bound : ℝ := ∑' k : ℕ, radialAboveUniformMajorant n q δ R k
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun x : Space n => C_bound * ‖φ x‖) ?_ ?_ (hphi_int.norm.const_mul C_bound) ?_
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : 0 < ε := mem_Ioi.mp hε
        have hz_re : 0 < ((ε : ℂ) - Complex.I * (t : ℂ)).re := by
          simp [Complex.sub_re, Complex.mul_re, hε0]
        have hae : ∀ x : Space n,
            explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x =
              (((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
                ∫ ξ : Space n, inversePhase x ξ *
                  dampedMultiplier q ((ε : ℂ) - Complex.I * (t : ℂ)) ξ) * φ x := fun x => by
          rw [explicitKernel_eq_integral hn hq0 hz_re (Or.inl hq_gt.le)]
        have hmeas_rhs : StronglyMeasurable
            (fun x : Space n =>
              (((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
                ∫ ξ : Space n, inversePhase x ξ *
                  dampedMultiplier q ((ε : ℂ) - Complex.I * (t : ℂ)) ξ) * φ x) := by
          have h1 : StronglyMeasurable
              (fun p : Space n × Space n =>
                inversePhase p.1 p.2 * dampedMultiplier q ((ε : ℂ) - Complex.I * (t : ℂ)) p.2) :=
            (by unfold inversePhase dampedMultiplier; fun_prop : Measurable _).stronglyMeasurable
          exact (h1.integral_prod_right.const_mul _).mul φ.continuous.stronglyMeasurable
        exact hmeas_rhs.aestronglyMeasurable.congr (Eventually.of_forall fun x => (hae x).symm)
      · filter_upwards [self_mem_nhdsWithin] with ε _
        refine Eventually.of_forall fun x => ?_
        by_cases hxK : x ∈ tsupport (φ : Space n → ℂ)
        · have hx_le : ‖x‖ ≤ R := hR_le x hxK
          have hker_le : ‖explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖‖ ≤ C_bound := by
            simp only [explicitKernel, hq1, hq_ne, ite_false]
            have hterm_le : ∀ k : ℕ,
                ‖radialTermAbove n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ k‖ ≤
                  radialAboveUniformMajorant n q δ R k := fun k =>
              norm_radialTermAbove_le hn hq_gt hδ (norm_nonneg x) hx_le (hnorm_z_ge ε) k
            have hsumm_n : Summable (fun k : ℕ =>
                ‖radialTermAbove n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ k‖) :=
              Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsumm_maj
            exact le_trans (norm_tsum_le_tsum_norm hsumm_n) (hsumm_n.tsum_le_tsum hterm_le hsumm_maj)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hker_le (norm_nonneg _)
        · have hphi0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxK
          simp [hphi0]
      · refine Eventually.of_forall fun x => ?_
        have hslit : -Complex.I * (t : ℂ) ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]
          right
          simp [Complex.mul_im, ht]
        have hker_tend : Tendsto
            (fun ε : ℝ => explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖)
            (𝓝[Ioi 0] 0) (𝓝 (explicitKernel n q (-Complex.I * (t : ℂ)) ‖x‖)) := by
          simp only [explicitKernel, hq1, hq_ne, ite_false]
          refine tendsto_tsum_of_dominated_convergence (summable_radialAboveUniformMajorant n ‖x‖ hq_gt hδ)
            (fun k => ?_) ?_
          · unfold radialTermAbove
            dsimp only
            have hlin : Tendsto (fun ε : ℝ => (ε : ℂ) - Complex.I * (t : ℂ))
                (𝓝[Ioi 0] 0) (𝓝 (-Complex.I * (t : ℂ))) := by
              have hcont : Continuous (fun ε : ℝ => (ε : ℂ) - Complex.I * (t : ℂ)) := by fun_prop
              have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
              simpa using h0
            have hcpow : ContinuousAt
                (fun w : ℂ => w ^ (-((((n : ℝ) + 2 * (k : ℝ)) / q : ℝ) : ℂ))) (-Complex.I * (t : ℂ)) :=
              (differentiableAt_id.cpow_const hslit).continuousAt
            exact (hcpow.tendsto.comp hlin).const_mul _
          · exact Eventually.of_forall fun ε k =>
              norm_radialTermAbove_le hn hq_gt hδ (norm_nonneg x) le_rfl (hnorm_z_ge ε) k
        exact hker_tend.mul_const (φ x)
  exact tendsto_nhds_unique hlim1 hlim2

/-! ### Final assembly of all five conjuncts -/

theorem main_proof : type_of% @OMA.S_mo_109443.main := by
  intro n hn α hα
  dsimp only
  set q : ℝ := 2 * α
  have hq0 : 0 < q := by dsimp [q]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z _ x hq1 hx
    exact summable_radialTermBelow hn hq0 hq1 z (norm_pos_iff.mpr hx)
  · intro z hz x hq1
    have hz_ne : z ≠ 0 := by intro h; rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
    exact summable_radialTermAbove hn hq1 hz_ne (norm_nonneg x)
  · intro z hz x hx
    exact explicitKernel_eq_integral hn hq0 hz hx
  · intro t φ
    exact tendsto_boundaryPair hn hq0 t φ
  · intro t ht φ hcomp hq_ne h0
    exact boundaryPair_eq_integral_of_compactSupport hn hq0 ht φ hcomp hq_ne h0

end MainProof

end MO109443Proof

theorem OMA.solution : type_of% @OMA.S_mo_109443.main :=
  MO109443Proof.main_proof
