import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
This closed atomic reduction tree proves the open Extended Riemann Hypothesis leaf (`H1`)
of the landed Artin primitive root reduction by partitioning the 1,005-module (~7.06 MB)
pure-Mathlib ERH proof into 14 reductions and 15 leaf proofs (29 files, each <= 490 KB).
All `scl`, `pulse_bound`, and `generic_point` calls were replaced with direct pure Mathlib
proofs, and all disallowed `set_option`, `attribute`, `notation`, and `@[...]` directives
were replaced with plain Lean 4.33.1.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.EndpointStable ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Momentum
theorem Momentum.stable_clockHoriz : Stable ClockHoriz :=
  (stableObs_s.ge _).and (stableObs_s.le _)
theorem ClockSector.stable_core (I : ClockSector) : Stable I.core :=
  ((stableObs_coord _).gt _).and ((stableObs_coord _).lt _)
theorem ClockSector.stable_endpoint (I : ClockSector) : Stable I.Endpoint :=
  stable_clockHoriz.and I.stable_core
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Locate ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)
public def aff (i : ℕ) (P : Plane) : ℝ :=
  l.A * P 0 + i * l.C - p.kappa * (2 * p.T * P 0 + P 1)
public def dev (i : ℕ) (P : Plane) : ℝ := |P 0 / i - l.t0|
public def zone (i : ℕ) : Set Plane :=
  {P | l.dev i P < p.w0 ∧ -(2 * p.T) * P 0 ≤ P 1 ∧ P 1 < p.U * P 0}
public def strip (i : ℕ) : Set Plane :=
  {P | l.dev i P ≤ (p.B ^ 3)⁻¹ / 2}
public def penalty (i : ℕ) (P : Plane) : ℝ :=
  p.B ^ 20 * (l.dev i P - (p.B ^ 3)⁻¹)
theorem aff_add (i j : ℕ) (P Q : Plane) :
    l.aff (i + j) (P + Q) = l.aff i P + l.aff j Q := by
  unfold aff
  push_cast
  simp only [PiLp.add_apply]
  ring
variable {l} {i j : ℕ} {P Q : Plane}
private theorem dev_eq (hi : 1 ≤ i) :
    l.dev i P = |P 0 - i * l.t0| / i := by
  have h : 0 < (i : ℝ) := by positivity
  unfold dev
  rw [← abs_of_pos h, ← abs_div]
  rw [abs_of_pos h, sub_div, mul_div_cancel_left₀ _ h.ne']
theorem add_mem_zone (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hP : P ∈ l.zone i) (hQ : Q ∈ l.zone j) :
    P + Q ∈ l.zone (i + j) := by
  rcases hP with ⟨hP, h₁, h₂⟩
  rcases hQ with ⟨hQ, h₃, h₄⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [dev_eq (by omega), div_lt_iff₀ (by positivity)]
    rw [dev_eq hi, div_lt_iff₀ (by positivity)] at hP
    rw [dev_eq hj, div_lt_iff₀ (by positivity)] at hQ
    rw [PiLp.add_apply, Nat.cast_add, add_mul, add_sub_add_comm, mul_add]
    exact (abs_add_le ..).trans_lt (add_lt_add hP hQ)
  · simp only [PiLp.add_apply]; linarith
  · simp only [PiLp.add_apply]; linarith
private theorem three_w0_le : 3 * p.w0 ≤ (p.B ^ 3)⁻¹ / 2 := by
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  rw [Params.w0, ← div_eq_mul_inv, inv_eq_one_div, div_div,
    div_le_div_iff₀ (pow_pos p.B_pos _) (by positivity), one_mul]
  calc 3 * (p.B ^ 3 * 2) = 6 * p.B ^ 3 := by ring
    _ ≤ p.B ^ 12 * p.B ^ 3 :=
      mul_le_mul_of_nonneg_right
        (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
    _ = p.B ^ 15 := by rw [← pow_add]
private theorem in_band (h : l.dev i P < 2 * (p.B ^ 3)⁻¹) :
    P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2) := by
  have hle : 2 * (p.B ^ 3)⁻¹ ≤ p.eta / 2 := by
    rw [Params.eta, ← div_eq_mul_inv, inv_eq_one_div, div_div,
      div_le_div_iff₀ (pow_pos p.B_pos _) (mul_pos (pow_pos p.B_pos _) two_pos)]
    calc 2 * (p.B ^ 2 * 2) = 4 * p.B ^ 2 := by ring
      _ ≤ p.B * p.B ^ 2 := mul_le_mul_of_nonneg_right (by linarith [p.B_ge]) (by positivity)
      _ = 1 * p.B ^ 3 := by ring
  have hd : |P 0 / i - l.t0| < p.eta / 2 := h.trans_le hle
  obtain ⟨lo, hi⟩ := abs_lt.mp hd
  exact ⟨by linarith [l.t0_mem.1], by linarith [l.t0_mem.2]⟩
theorem zone_strip : l.zone i ⊆ l.strip i := by
  rintro P ⟨h, -⟩
  exact le_trans h.le (by linarith [three_w0_le (p := p), p.w0_pos])
theorem zone_band (h : P ∈ l.zone i) : P 0 / i ∈ Set.Icc 1 (q : ℝ) := by
  obtain ⟨_, _⟩ := in_band (h.1.trans_le
    (by linarith [three_w0_le (p := p), p.w0_pos, inv_pos.mpr (pow_pos p.B_pos 3)]))
  exact ⟨by linarith [p.eta_pos], by linarith [p.eta_pos]⟩
theorem strip_penalty (h : P ∈ l.strip i) : p.B ^ 4 ≤ -l.penalty i P := by
  unfold penalty
  change l.dev i P ≤ _ at h
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have h1 : (p.B ^ 3)⁻¹ / 2 ≤ -(l.dev i P - (p.B ^ 3)⁻¹) := by linarith
  have h2 : p.B ^ 20 * (p.B ^ 3)⁻¹ = p.B ^ 17 := by
    rw [show p.B ^ 20 = p.B ^ 17 * p.B ^ 3 by ring,
      mul_inv_cancel_right₀ (pow_ne_zero _ p.B_pos.ne')]
  have h3 : 2 * p.B ^ 4 ≤ p.B ^ 17 := calc
    2 * p.B ^ 4 ≤ p.B ^ 13 * p.B ^ 4 :=
      mul_le_mul_of_nonneg_right
        (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
    _ = p.B ^ 17 := by rw [← pow_add]
  have h4 : p.B ^ 20 * ((p.B ^ 3)⁻¹ / 2) ≤ p.B ^ 20 * -(l.dev i P - (p.B ^ 3)⁻¹) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith [show p.B ^ 20 * ((p.B ^ 3)⁻¹ / 2) = p.B ^ 17 / 2 by rw [← mul_div_assoc, h2],
    show -(p.B ^ 20 * (l.dev i P - (p.B ^ 3)⁻¹)) = p.B ^ 20 * -(l.dev i P - (p.B ^ 3)⁻¹) by ring]
theorem hz_one {x : ℝ} (hi : 1 ≤ i) (hx : 1 ≤ x / i) : 1 ≤ x :=
  le_trans (by simpa using (show (1 : ℝ) ≤ i from by exact_mod_cast hi))
    ((le_div_iff₀ (by positivity)).mp hx)
theorem zone_one (hi : 1 ≤ i) (h : P ∈ l.zone i) : 1 ≤ P 0 :=
  hz_one hi (zone_band h).1
theorem slope_decomp (hi : 1 ≤ i) :
    l.aff i P = i * (l.A * (P 0 / i) + l.C) -
      p.kappa * (2 * p.T * P 0 + P 1) := by
  have h : 0 < (i : ℝ) := by positivity
  unfold aff
  field_simp
private theorem aff_support (hi : 1 ≤ i) (hin : P 0 / i ∈ Set.Icc 1 (q : ℝ)) :
    l.aff i P + p.kappa * (2 * p.T * P 0 + P 1) ≤ i * p.psi (P 0 / i) := by
  rw [slope_decomp hi, sub_add_cancel]
  exact mul_le_mul_of_nonneg_left (l.support _ hin) (by positivity)
theorem zone_aff (hi : 1 ≤ i) (hik : i ≤ p.k) (h : P ∈ l.zone i) :
    l.aff i P ≤ p.B ^ 2 := by
  have hin := zone_band h
  have htilt : 0 ≤ p.kappa * (2 * p.T * P 0 + P 1) :=
    mul_nonneg p.kappa_pos.le (by linarith [h.2.1])
  apply le_trans ((le_add_of_nonneg_right htilt).trans (aff_support hi hin))
  have hψ : p.psi (P 0 / i) ≤ q := p.psi_cover.1 _ hin
  calc (i : ℝ) * p.psi (P 0 / i)
      ≤ i * q := mul_le_mul_of_nonneg_left hψ (by positivity)
    _ ≤ p.B * p.B :=
      mul_le_mul (le_trans (by exact_mod_cast hik) p.k_le) p.q_le (by positivity) p.B_pos.le
    _ = p.B ^ 2 := by ring
private theorem tilt_horiz : p.kappa * p.T = p.sigma :=
  div_mul_cancel₀ _ p.T_pos.ne'
private theorem aff_global :
    l.aff i P ≤ |P 0| + p.kappa * max 0 (-p.T * P 0 - P 1) := by
  have hs : |l.A - p.sigma| ≤ 1 := by
    have : p.sigma ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [p.B_ge]))
    rw [abs_le]
    exact ⟨by linarith [l.A_mem.1], by linarith [l.A_mem.2, p.sigma_pos]⟩
  calc
    _ = (l.A - p.sigma) * P 0 + i * l.C + p.kappa * (-p.T * P 0 - P 1) := by
      unfold aff
      rw [← tilt_horiz]
      ring
    _ ≤ _ := by
      apply add_le_add _ (mul_le_mul_of_nonneg_left (le_max_right ..) p.kappa_pos.le)
      apply le_trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) l.C_nonpos))
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hs
private theorem penalty_far (hi : 1 ≤ i) (hik : i ≤ p.k)
    (h : 2 * (p.B ^ 3)⁻¹ ≤ l.dev i P) :
    |P 0| + p.zeta ≤ l.penalty i P := by
  have hx : |P 0| ≤ i * (l.dev i P + q) := by
    have ht : |l.t0| ≤ q := by
      rw [abs_of_pos (by linarith [l.t0_mem.1, p.eta_pos])]
      linarith [l.t0_mem.2, p.eta_pos]
    rw [dev_eq hi, mul_add, mul_div_cancel₀ _ (by positivity)]
    have := abs_add_le (P 0 - i * l.t0) (i * l.t0)
    rw [sub_add_cancel, abs_mul, Nat.abs_cast] at this
    exact this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity)))
  unfold penalty
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have hi_le : (i : ℝ) ≤ p.B := le_trans (by exact_mod_cast hik) p.k_le
  have hdev0 : 0 ≤ l.dev i P := abs_nonneg _
  have hx' : |P 0| ≤ p.B * l.dev i P + p.B ^ 2 := calc
    |P 0| ≤ i * (l.dev i P + q) := hx
    _ = i * l.dev i P + i * q := mul_add _ _ _
    _ ≤ p.B * l.dev i P + p.B * p.B :=
      add_le_add (mul_le_mul_of_nonneg_right hi_le hdev0)
        (mul_le_mul hi_le p.q_le (by positivity) p.B_pos.le)
    _ = p.B * l.dev i P + p.B ^ 2 := by ring
  have hz : p.zeta ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
  have h4B : 4 * p.B ≤ p.B ^ 20 := calc
    4 * p.B ≤ p.B ^ 19 * p.B :=
      mul_le_mul_of_nonneg_right
        (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) p.B_pos.le
    _ = p.B ^ 20 := by ring
  have hB20 : p.B ^ 20 * (p.B ^ 3)⁻¹ = p.B ^ 17 := by
    rw [show p.B ^ 20 = p.B ^ 17 * p.B ^ 3 by ring,
      mul_inv_cancel_right₀ (pow_ne_zero _ p.B_pos.ne')]
  have hconst : 2 * (p.B ^ 2 + 1) ≤ p.B ^ 17 := by
    have h2le : 2 ≤ p.B ^ 2 := le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
    have h4 : 4 * p.B ^ 2 ≤ p.B ^ 17 := calc
      4 * p.B ^ 2 ≤ p.B ^ 15 * p.B ^ 2 :=
        mul_le_mul_of_nonneg_right
          (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
      _ = p.B ^ 17 := by rw [← pow_add]
    linarith
  have hd1 : p.B ^ 20 / 2 * (l.dev i P / 2) ≤ p.B ^ 20 / 2 * (l.dev i P - (p.B ^ 3)⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hd2 : p.B ^ 20 / 2 * (p.B ^ 3)⁻¹ ≤ p.B ^ 20 / 2 * (l.dev i P - (p.B ^ 3)⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hd3 : p.B * l.dev i P ≤ p.B ^ 20 / 2 * (l.dev i P / 2) := by
    have := mul_le_mul_of_nonneg_right h4B hdev0
    linarith
  linarith [show p.B ^ 20 / 2 * (p.B ^ 3)⁻¹ = p.B ^ 17 / 2 by rw [div_mul_eq_mul_div, hB20]]
theorem locate (hi : 1 ≤ i) (hik : i ≤ p.k) {d : ℝ}
    (hwall : p.W * max 0 (-p.T * P 0 - P 1) ≤ d)
    (hband : P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2) →
      i * p.psi (P 0 / i) ≤ d)
    (hshallow : d + max 0 (l.penalty i P) < l.aff i P + p.zeta) :
    l.aff i P ≤ d + max 0 (l.penalty i P) ∧ P ∈ l.zone i := by
  have hnear : l.dev i P < 2 * (p.B ^ 3)⁻¹ := by
    by_contra! h
    have hpaid := (penalty_far hi hik h).trans (le_max_right 0 _)
    have hpaid' : p.kappa * max 0 (-p.T * P 0 - P 1) ≤ d := by
      have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
      have hkW : p.kappa ≤ p.W :=
        ((div_le_one p.T_pos).mpr
          ((inv_le_one_of_one_le₀ (one_le_pow₀ hB1)).trans (one_le_pow₀ hB1))).trans
          (one_le_pow₀ hB1)
      exact le_trans (mul_le_mul_of_nonneg_right hkW (le_max_left ..)) hwall
    linarith [aff_global (l := l) (i := i) (P := P)]
  have hs : d < l.aff i P + p.zeta :=
    lt_of_le_of_lt (le_add_of_nonneg_right (le_max_left ..)) hshallow
  have hin := in_band hnear
  specialize hband hin
  have hin' : P 0 / i ∈ Set.Icc 1 (q : ℝ) :=
    ⟨by linarith [hin.1, p.eta_pos], by linarith [hin.2, p.eta_pos]⟩
  have hone := hz_one hi hin'.1
  have hlo : -(2 * p.T) * P 0 ≤ P 1 := by
    by_contra! h
    have hwall' : p.T * P 0 ≤ max 0 (-p.T * P 0 - P 1) :=
      le_trans (by linarith) (le_max_right ..)
    refine (not_le_of_gt hs) (le_trans ?_ hwall)
    refine le_trans (add_le_add aff_global le_rfl) ?_
    rw [abs_of_pos (by linarith : 0 < P 0)]
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have hM : 0 ≤ max 0 (-p.T * P 0 - P 1) := le_max_left ..
    have hP : P 0 ≤ max 0 (-p.T * P 0 - P 1) :=
      (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hB1)).trans hwall'
    have hz : p.zeta ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
    have hk : p.kappa ≤ 1 :=
      (div_le_one p.T_pos).mpr ((inv_le_one_of_one_le₀ (one_le_pow₀ hB1)).trans (one_le_pow₀ hB1))
    have h3W : 3 ≤ p.W := le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
    linarith [mul_le_mul_of_nonneg_right hk hM, mul_le_mul_of_nonneg_right h3W hM]
  have htn : 0 ≤ p.kappa * (2 * p.T * P 0 + P 1) :=
    mul_nonneg p.kappa_pos.le (by linarith)
  have htilt := (aff_support (l := l) hi hin').trans hband
  constructor
  · linarith [le_max_left (0 : ℝ) (l.penalty i P)]
  refine ⟨?_, hlo, ?_⟩
  · by_contra! h
    have hgap := l.gap _ hin' h
    have hbad : l.aff i P + p.zeta ≤ i * p.psi (P 0 / i) := by
      have hζ := p.zeta_pos
      have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
      rw [slope_decomp hi]
      linear_combination (i : ℝ) * hgap + p.zeta * hi' + htn
    exact (not_le_of_gt hs) (hbad.trans hband)
  · have hr : P 1 < p.zeta / p.kappa := by
      rw [lt_div_iff₀ p.kappa_pos]
      have : 0 ≤ p.kappa * (2 * p.T * P 0) := by
        have := p.kappa_pos
        have := p.T_pos
        positivity
      linarith
    refine hr.trans_le ?_
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have hzk : p.zeta / p.kappa = p.B ^ 125 := by
      rw [Params.zeta, Params.kappa, Params.sigma, Params.T]
      have hB0 : p.B ≠ 0 := p.B_pos.ne'
      field_simp
    rw [hzk]
    exact (pow_le_pow_right₀ hB1 (by decide) : p.B ^ 125 ≤ p.U).trans
      (le_mul_of_one_le_right p.U_pos.le hone)
public def ctrl (p : Params q) (P : Plane) := p.B ^ 6000 * (|P 0| + max (-P 1) 0)
public def ctrlZone (p : Params q) : Set Plane :=
  {P | ctrl p P < p.B ^ 4}
private theorem aff_ctrl :
    l.aff 0 P ≤ 2 * (|P 0| + max (-P 1) 0) := by
  calc
    _ ≤ _ := aff_global
    _ ≤ |P 0| + p.kappa * (p.T * |P 0| + max (-P 1) 0) := by
      apply add_le_add le_rfl (mul_le_mul_of_nonneg_left _ p.kappa_pos.le)
      have hT := p.T_pos
      refine max_le (add_nonneg (mul_nonneg hT.le (abs_nonneg _)) (le_max_right ..)) ?_
      rw [neg_mul, ← mul_neg, sub_eq_add_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left (neg_le_abs _) hT.le) (le_max_left ..)
    _ ≤ _ := by
      rw [mul_add, ← mul_assoc, tilt_horiz]
      have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
      have hσ : p.sigma ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
      have hκ : p.kappa ≤ 2 :=
        ((div_le_one p.T_pos).mpr (hσ.trans (one_le_pow₀ hB1))).trans (by norm_num)
      linear_combination |P 0| * hσ + (max (-P 1) 0) * hκ
theorem ctrl_dominates : l.aff 0 P ≤ ctrl p P :=
  le_trans aff_ctrl (mul_le_mul_of_nonneg_right
    (le_trans (by linarith [p.B_ge]) (le_self_pow₀ (by linarith [p.B_ge]) (by decide)))
    (by positivity))
theorem ctrl_dominates' (h : P ∉ ctrlZone p) :
    l.aff 0 P + p.zeta ≤ ctrl p P := by
  apply le_trans (add_le_add aff_ctrl le_rfl)
  have hc : p.B ^ 4 ≤ ctrl p P := le_of_not_gt h
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have hnn : 0 ≤ |P 0| + max (-P 1) 0 := by positivity
  have h1 : 4 ≤ p.B ^ 6000 := le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
  have h2 : 2 * (|P 0| + max (-P 1) 0) ≤ ctrl p P / 2 := by
    have := mul_le_mul_of_nonneg_right h1 hnn
    unfold ctrl
    linarith
  have hz : p.zeta ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
  have h4 : 2 ≤ p.B ^ 4 := le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
  linarith
private theorem ctrl_small (h : P ∈ ctrlZone p) : |P 0| ≤ p.w0 := by
  change ctrl p P < _ at h
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have h1 : p.B ^ 19 * |P 0| ≤ p.B ^ 4 := calc
    p.B ^ 19 * |P 0| ≤ p.B ^ 6000 * |P 0| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (by decide)) (abs_nonneg _)
    _ ≤ p.B ^ 6000 * (|P 0| + max (-P 1) 0) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right ..)) (by positivity)
    _ ≤ p.B ^ 4 := h.le
  rw [Params.w0, ← one_div, le_div_iff₀ (pow_pos p.B_pos _)]
  have hmul : |P 0| * p.B ^ 15 * p.B ^ 4 ≤ 1 * p.B ^ 4 := by
    linarith [show p.B ^ 19 * |P 0| = |P 0| * p.B ^ 15 * p.B ^ 4 by ring]
  exact le_of_mul_le_mul_right hmul (pow_pos p.B_pos 4)
private theorem ctrl_aff (h : P ∈ ctrlZone p) : l.aff 0 P ≤ 1 := by
  apply le_trans aff_ctrl
  change ctrl p P < _ at h
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have h2 : 2 * p.B ^ 4 ≤ p.B ^ 6000 := calc
    2 * p.B ^ 4 ≤ p.B ^ 5996 * p.B ^ 4 :=
      mul_le_mul_of_nonneg_right
        (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
    _ = p.B ^ 6000 := by rw [← pow_add]
  have hmul : 2 * (|P 0| + max (-P 1) 0) * p.B ^ 4 ≤ 1 * p.B ^ 4 := calc
    2 * (|P 0| + max (-P 1) 0) * p.B ^ 4 = 2 * p.B ^ 4 * (|P 0| + max (-P 1) 0) := by ring
    _ ≤ p.B ^ 6000 * (|P 0| + max (-P 1) 0) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ 1 * p.B ^ 4 := by simpa [ctrl] using h.le
  exact le_of_mul_le_mul_right hmul (pow_pos p.B_pos 4)
public def buffer (l : Tangent p p.psi) (i : ℕ) : Set Plane :=
  {P | l.dev i P ≤ 2 * p.w0 ∧ l.aff i P ≤ 1 + p.B ^ 2}
private theorem dev_shift (hi : 1 ≤ i) :
    |l.dev i (P + Q) - l.dev i Q| ≤ |P 0| := by
  apply (abs_abs_sub_abs_le_abs_sub ..).trans
  rw [sub_sub_sub_cancel_right, PiLp.add_apply, add_div, add_sub_cancel_right, abs_div,
    Nat.abs_cast]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast hi)
theorem ctrl_add_buffer (hi : 1 ≤ i) (hik : i ≤ p.k)
    (hc : P ∈ ctrlZone p) (hQ : Q ∈ l.zone i) : P + Q ∈ l.buffer i := by
  constructor
  · have := (dev_shift (l := l) (Q := Q) hi).trans (ctrl_small hc)
    linarith [hQ.1, (abs_le.mp this).2]
  · have he := aff_add l 0 i P Q
    rw [zero_add] at he
    rw [he]
    exact add_le_add (ctrl_aff hc) (zone_aff hi hik hQ)
private theorem zero_ctrlZone : (0 : Plane) ∈ ctrlZone p := by
  have := p.B_pos
  simp [ctrlZone, ctrl, pow_pos this]
theorem zone_buffer (hi : 1 ≤ i) (hik : i ≤ p.k) : l.zone i ⊆ l.buffer i :=
  fun P h => zero_add P ▸ ctrl_add_buffer hi hik zero_ctrlZone h
theorem buffer_shift (hi : 1 ≤ i) (hc : P ∈ ctrlZone p)
    (h : P + Q ∈ l.buffer i) : Q ∈ l.strip i := by
  have := (dev_shift (l := l) (Q := Q) hi).trans (ctrl_small hc)
  have hQ : l.dev i Q ≤ 3 * p.w0 := by
    linarith [h.1, (abs_le.mp this).1]
  exact hQ.trans three_w0_le
theorem buffer_strip : l.buffer i ⊆ l.strip i :=
  fun _ h => h.1.trans (by linarith [three_w0_le (p := p), p.w0_pos])
theorem buffer_paid (h : P ∈ l.buffer i) : l.aff i P + p.zeta ≤ p.B ^ 4 := by
  refine le_trans (add_le_add h.2 le_rfl) ?_
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have hz : p.zeta ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB1)
  have h2 : 2 ≤ p.B ^ 2 := le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
  have h4 : 2 * p.B ^ 2 ≤ p.B ^ 4 := calc
    2 * p.B ^ 2 ≤ p.B ^ 2 * p.B ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = p.B ^ 4 := by ring
  linarith
theorem zone_paid (hi : 1 ≤ i) (hik : i ≤ p.k) (h : P ∈ l.zone i) :
    l.aff i P + p.zeta ≤ p.B ^ 4 :=
  buffer_paid (zone_buffer hi hik h)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Grades ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}
public abbrev Vec (D : Depth q E) (n : ℕ) := Fin n → D.A
public def Deep (p : Params q) (x : Vec D n) (f : Plane → ℝ) : Prop :=
  ∀ a, D.Has (x a) (fun P => p.c * f P)
variable {x y z : Vec D n} {f g : Plane → ℝ}
namespace Deep
theorem zero : Deep p (0 : Vec D n) f :=
  fun _ => D.zero _
theorem bot : Deep p x 0 := by
  simpa only [Deep, Pi.zero_apply, mul_zero] using! fun a => D.bottom (x a)
theorem mono (hx : Deep p x f) (h : ∀ P, g P ≤ f P) : Deep p x g :=
  fun a => (hx a).mono fun P => mul_le_mul_of_nonneg_left (h P) p.c_pos.le
theorem sup (hx : Deep p x f) (hx' : Deep p x g) :
    Deep p x (fun P => max (f P) (g P)) :=
  fun a => ((hx a).sup (hx' a)).mono fun _ =>
    (mul_max_of_nonneg _ _ p.c_pos.le).le
theorem neg (hx : Deep p x f) : Deep p (-x) f :=
  fun a => (hx a).neg
theorem add (hx : Deep p x f) (hy : Deep p y f) : Deep p (x + y) f :=
  fun a => (hx a).add_same (hy a)
theorem sub (hx : Deep p x f) (hy : Deep p y f) : Deep p (x - y) f :=
  fun a => (hx a).sub_same (hy a)
theorem sum {ι : Type*} {s : Finset ι} {x : ι → Vec D n}
    (h : ∀ i ∈ s, Deep p (x i) f) : Deep p (∑ i ∈ s, x i) f := by
  intro a
  rw [Finset.sum_apply]
  exact Depth.sum fun i hi => h i hi a
theorem conv {e : Plane → ℝ} (hx : Deep p x f) (hy : Deep p y g)
    (h : ∀ P Q, e (P + Q) ≤ f P + g Q) : Deep p (x * y) e := by
  intro a
  refine (hx a).mul (hy a) fun P Q => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h P Q) p.c_pos.le
end Deep
public def cap (p : Params q) (S : Set Plane) : Plane → ℝ :=
  S.indicator fun _ => p.B ^ 4
public abbrev High (p : Params q) (x : Vec D n) (S : Set Plane) : Prop :=
  Deep p x (cap p S)
variable {S T U : Set Plane} {P : Plane}
theorem cap_on (h : P ∈ S) : cap p S P = p.B ^ 4 :=
  Set.indicator_of_mem h _
theorem cap_off (h : P ∉ S) : cap p S P = 0 :=
  Set.indicator_of_notMem h _
theorem cap_nonneg : 0 ≤ cap p S P := by
  by_cases h : P ∈ S
  · rw [cap_on h]; positivity
  · exact (cap_off h).ge
theorem Deep.high (hx : Deep p x f) (h : ∀ P ∈ S, p.B ^ 4 ≤ f P) : High p x S := by
  refine (hx.sup bot).mono fun P => ?_
  by_cases hs : P ∈ S
  · rw [cap_on hs]
    exact le_max_of_le_left (h P hs)
  · rw [cap_off hs]
    exact le_max_right _ _
namespace High
theorem restrict (hx : High p x S) (h : T ⊆ S) : High p x T :=
  hx.high fun _ ht => (cap_on (h ht)).ge
theorem union (hx : High p x S) (hx' : High p x T) : High p x (S ∪ T) :=
  (hx.sup hx').high fun _ h =>
    h.elim (fun hs => le_max_of_le_left (cap_on hs).ge)
      (fun ht => le_max_of_le_right (cap_on ht).ge)
theorem mul (hx : High p x S) (hy : High p y T)
    (h : ∀ P Q, P + Q ∈ U → P ∈ S ∨ Q ∈ T) : High p (x * y) U := by
  refine hx.conv hy fun P Q => ?_
  by_cases hu : P + Q ∈ U
  · rw [cap_on hu]
    rcases h P Q hu with hs | ht
    · rw [cap_on hs]
      exact le_add_of_nonneg_right cap_nonneg
    · rw [cap_on ht]
      exact le_add_of_nonneg_left cap_nonneg
  · rw [cap_off hu]
    exact add_nonneg cap_nonneg cap_nonneg
end High
open scoped Classical in
public def ask (l : Tangent p p.psi) (i : ℕ) (S : Set Plane) (P : Plane) : ℝ :=
  if P ∈ S then l.aff i P else l.aff i P + p.zeta
public abbrev Tight (l : Tangent p p.psi) (i : ℕ) (x : Vec D n) (S : Set Plane) : Prop :=
  Deep p x (l.ask i S)
variable {i j : ℕ}
theorem ask_on (h : P ∈ S) : l.ask i S P = l.aff i P := if_pos h
theorem ask_off (h : P ∉ S) : l.ask i S P = l.aff i P + p.zeta := if_neg h
theorem aff_le_ask : l.aff i P ≤ l.ask i S P := by
  unfold ask
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right p.zeta_pos.le
theorem ask_le : l.ask i S P ≤ l.aff i P + p.zeta := by
  unfold ask
  split
  · exact le_add_of_nonneg_right p.zeta_pos.le
  · exact le_rfl
namespace Tight
theorem enlarge (hx : l.Tight i x S) (h : S ⊆ T) : l.Tight i x T := by
  refine hx.mono fun P => ?_
  by_cases ht : P ∈ T
  · rw [ask_on ht]
    exact aff_le_ask
  · rw [ask_off (mt (@h P) ht)]
    exact ask_le
theorem univ (hx : l.Tight i x S) : l.Tight i x Set.univ :=
  hx.enlarge (Set.subset_univ _)
theorem inter (hx : l.Tight i x S) (hx' : l.Tight i x T) : l.Tight i x (S ∩ T) := by
  refine (hx.sup hx').mono fun P => ?_
  by_cases hs : P ∈ S
  · apply le_max_of_le_right
    by_cases ht : P ∈ T
    · rw [ask_on (Set.mem_inter hs ht)]
      exact aff_le_ask
    · rw [ask_off ht]
      exact ask_le
  · rw [ask_off hs]
    exact le_max_of_le_left ask_le
theorem add (hx : l.Tight i x S) (hy : l.Tight i y S) : l.Tight i (x + y) S :=
  Deep.add hx hy
theorem sub (hx : l.Tight i x S) (hy : l.Tight i y S) : l.Tight i (x - y) S :=
  Deep.sub hx hy
theorem sum {ι : Type*} {s : Finset ι} {x : ι → Vec D n}
    (h : ∀ a ∈ s, l.Tight i (x a) S) : l.Tight i (∑ a ∈ s, x a) S :=
  Deep.sum h
theorem mul (hx : l.Tight i x S) (hy : l.Tight j y T)
    (h : ∀ P ∈ S, ∀ Q ∈ T, P + Q ∈ U) : l.Tight (i + j) (x * y) U := by
  refine hx.conv hy fun P Q => ?_
  by_cases hs : P ∈ S
  · by_cases ht : Q ∈ T
    · rw [ask_on (h _ hs _ ht), aff_add]
      exact add_le_add aff_le_ask aff_le_ask
    · refine ask_le.trans ?_
      rw [ask_off ht, aff_add, add_assoc]
      exact add_le_add aff_le_ask le_rfl
  · refine ask_le.trans ?_
    rw [ask_off hs, aff_add, add_right_comm]
    exact add_le_add le_rfl aff_le_ask
theorem cut (hx : l.Tight i x S) (hx' : High p x T)
    (h : ∀ P ∈ S, P ∉ U → P ∈ T ∧ l.aff i P + p.zeta ≤ p.B ^ 4) :
    l.Tight i x U := by
  refine (hx.sup hx').mono fun P => ?_
  by_cases hs : P ∈ S
  · by_cases hu : P ∈ U
    · rw [ask_on hu]
      exact le_max_of_le_left aff_le_ask
    obtain ⟨ht, hle⟩ := h P hs hu
    rw [cap_on ht]
    exact le_max_of_le_right (ask_le.trans hle)
  · rw [ask_off hs]
    exact le_max_of_le_left ask_le
end Tight
public structure Cong (l : Tangent p p.psi) (i : ℕ) (x y : Vec D n) : Prop where
  grade : l.Tight i x Set.univ
  err : l.Tight i (x - y) ∅
theorem Tight.reflCong (hx : l.Tight i x S) : l.Cong i x x :=
  ⟨hx.univ, by rw [sub_self]; exact Deep.zero⟩
theorem Tight.patch (hx : l.Tight i x S) (hy : l.Tight i y S)
    (h : ∀ P ∈ S, l.aff i P + p.zeta ≤ p.B ^ 4) (hdiff : High p (x - y) S) :
    l.Cong i x y :=
  ⟨hx.univ, (hx.sub hy).cut hdiff fun P hs _ => ⟨hs, h P hs⟩⟩
namespace Cong
theorem tight (h : l.Cong i x y) (hx : l.Tight i x S) : l.Tight i y S := by
  simpa only [sub_sub_cancel] using hx.sub (h.err.enlarge (Set.empty_subset S))
theorem symm (h : l.Cong i x y) : l.Cong i y x :=
  ⟨h.tight h.grade, by simpa only [neg_sub] using h.err.neg⟩
theorem trans (h : l.Cong i x y) (h' : l.Cong i y z) : l.Cong i x z :=
  ⟨h.grade, by simpa only [sub_add_sub_cancel] using h.err.add h'.err⟩
variable {x' y' : Vec D n}
theorem sub (h : l.Cong i x x') (h' : l.Cong i y y') : l.Cong i (x - y) (x' - y') :=
  ⟨h.grade.sub h'.grade, by rw [sub_sub_sub_comm]; exact h.err.sub h'.err⟩
theorem mul (h : l.Cong i x x') (h' : l.Cong j y y') :
    l.Cong (i + j) (x * y) (x' * y') := by
  refine ⟨h.grade.mul h'.grade (by simp), ?_⟩
  rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by
    rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  exact Tight.add (h.err.mul h'.grade (by simp)) (h.symm.grade.mul h'.err (by simp))
theorem sum {ι : Type*} {s : Finset ι} {x y : ι → Vec D n}
    (h : ∀ a ∈ s, l.Cong i (x a) (y a)) :
    l.Cong i (∑ a ∈ s, x a) (∑ a ∈ s, y a) := by
  refine ⟨Tight.sum fun a ha => (h a ha).grade, ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact Tight.sum fun a ha => (h a ha).err
end Cong
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.PsiPL ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {q : ℕ} (p : Params q)
lemma psi_isPL {f : Plane → ℝ} (hf : IsPL f) :
    IsPL (fun P => p.psi (f P)) := by
  obtain ⟨s, hs, a, b, eq⟩ := p.psi_isMax
  let F : PL := ⟨f, hf⟩
  let g := s.sup' hs (fun i => a i • F + PL.const (b i))
  convert g.isPL using 1
  ext
  simp [g, eq, F]
public def psiPL (f : PL) : PL :=
  ⟨fun P => p.psi (f P), p.psi_isPL f.isPL⟩
@[simp] lemma psiPL_apply (f : PL) (P : Plane) :
    p.psiPL f P = p.psi (f P) := rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Split ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}
public def lift (D : Depth q E) : Sig n E (ZMod q) →+* Vec D n :=
  D.ι.toRingHom.compLeft (Fin n)
public structure Ready (p : Params q) (D : Depth q E) (i : ℕ) (x : Sig n E (ZMod q)) : Prop where
  pos : 1 ≤ i
  le : i ≤ p.k
  profile : ∃ f, Deep p (lift D x) f ∧
    (∀ P : Plane, p.W * max 0 (-p.T * P 0 - P 1) ≤ f P) ∧
    ∀ P : Plane, P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2) →
      i * p.psi (P 0 / i) ≤ f P
public def off (b : p.Bin) : Set Plane :=
  {P | P ∉ b.sector ∧ p.B ^ 4 ≤ p.W * ‖P‖}
variable (l) {i : ℕ} {x : Sig n E (ZMod q)}
theorem penalty_isPL (i : ℕ) : IsPL (l.penalty i) := by
  have hx : IsPL (fun P => P 0) := by
    convert IsPL.pair ⟨PiLp.single 2 0 1, 0⟩ using 1
    ext
    simp [EuclideanSpace.inner_single_left]
  let t := (i : ℝ)⁻¹ • PL.mk _ hx - PL.const l.t0
  let f := (p.B ^ 20) • ((t ⊔ -t) - PL.const ((p.B ^ 3)⁻¹))
  convert f.isPL using 1
  ext
  simp [f, t, penalty, dev, div_eq_inv_mul, abs_eq_max_neg]
private theorem split {f : Plane → ℝ} (hx : Deep p (lift D x) f) (i : ℕ) :
    ∃ y, Deep p y (fun P => f P + max 0 (l.penalty i P)) ∧
         Deep p (lift D x - y) (fun P => f P + max 0 (-l.penalty i P)) := by
  let g := PL.mk _ (l.penalty_isPL i)
  let L := p.c • (0 ⊔ g)
  let R := p.c • (0 ⊔ -g)
  have h : ∀ P : Plane, min (L P) (R P) ≤ 0 := by
    intro P
    rcases le_total (g P) 0 with h | h
    · exact min_le_of_left_le (by simp [L, h])
    · exact min_le_of_right_le (by simp [R, h])
  choose y hy hy' using fun a => D.split (x := x a) (hx a) L R h
  exact ⟨y, fun a => (hy a).mono fun _ => (mul_add ..).le,
    fun a => (hy' a).mono fun _ => (mul_add ..).le⟩
private theorem combine (p : Params q) (x : Vec D n) :
    ∃ S, High p x S ∧ ∀ b : p.Bin, High p x (off b) → off b ⊆ S := by
  classical
  suffices ∀ s : Finset p.Bin, ∃ S, High p x S ∧ ∀ b ∈ s, High p x (off b) → off b ⊆ S from
    by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Deep.bot.high (by simp), by simp⟩
  | @insert b s _ ih =>
    obtain ⟨S, hS, hb⟩ := ih
    by_cases h : High p x (off b)
    · refine ⟨_, h.union hS, fun b' hb' h' => ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl | hb'
      · exact Set.subset_union_left
      · exact (hb b' hb' h').trans Set.subset_union_right
    · refine ⟨S, hS, fun b' hb' h' => ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl | hb'
      · exact (h h').elim
      · exact hb b' hb' h'
private theorem exists_rep (D : Depth q E) (i : ℕ) (x : Sig n E (ZMod q)) :
    ∃ y, Ready p D i x →
      l.Tight i y (l.zone i) ∧
      High p (lift D x - y) (l.strip i) ∧
      ∀ b : p.Bin, High p (lift D x) (off b) → High p y (off b) := by
  by_cases hx : Ready p D i x
  swap
  · exact ⟨0, fun h => (hx h).elim⟩
  obtain ⟨f, hf, hwall, hband⟩ := hx.profile
  obtain ⟨S, hS, hall⟩ := combine p (lift D x)
  obtain ⟨y, hy, hy'⟩ := split l (hf.sup hS) i
  refine ⟨y, fun _ => ⟨hy.mono fun P => ?_, hy'.high fun P hP => ?_, fun b hb => ?_⟩⟩
  · refine le_trans ?_ (add_le_add (le_max_left ..) le_rfl)
    rcases lt_or_ge (f P + max 0 (l.penalty i P)) (l.aff i P + p.zeta) with h | h
    · obtain ⟨ha, hP⟩ := locate hx.pos hx.le (hwall P) (hband P) h
      exact (ask_on hP).le.trans ha
    · exact ask_le.trans h
  · apply (le_max_of_le_right (strip_penalty hP)).trans
    exact le_add_of_nonneg_left (le_max_of_le_right cap_nonneg)
  · exact hy.high fun P hP =>
      (le_max_of_le_right (cap_on (hall b hb hP)).ge).trans
        (le_add_of_nonneg_right (le_max_left ..))
variable (D)
public def rep (i : ℕ) (x : Sig n E (ZMod q)) : Vec D n :=
  (exists_rep l D i x).choose
public def rem (i : ℕ) (x : Sig n E (ZMod q)) : Vec D n :=
  lift D x - l.rep D i x
variable {D}
namespace Ready
theorem tight (hx : Ready p D i x) : l.Tight i (l.rep D i x) (l.zone i) :=
  ((exists_rep l D i x).choose_spec hx).1
theorem rem_high (hx : Ready p D i x) : High p (l.rem D i x) (l.strip i) :=
  ((exists_rep l D i x).choose_spec hx).2.1
theorem high_off (hx : Ready p D i x) {b : p.Bin} (hoff : High p (lift D x) (off b)) :
    High p (l.rep D i x) (off b) :=
  ((exists_rep l D i x).choose_spec hx).2.2 b hoff
theorem rem_off (hx : Ready p D i x) {b : p.Bin} (hoff : High p (lift D x) (off b)) :
    High p (l.rem D i x) (off b) :=
  hoff.sub (hx.high_off l hoff)
theorem tighten (hx : Ready p D i x) {S : Set Plane}
    (h : High p (lift D x) (l.zone i \ S)) : l.Tight i (l.rep D i x) (l.zone i ∩ S) := by
  have hr := (hx.rem_high l).restrict (show l.zone i \ S ⊆ l.strip i from
    Set.sdiff_subset.trans zone_strip)
  have hs : High p (l.rep D i x) (l.zone i \ S) := by
    simpa only [rem, sub_sub_cancel] using h.sub hr
  exact (hx.tight l).cut hs fun P hP hne =>
    ⟨⟨hP, fun hm => hne ⟨hP, hm⟩⟩, zone_paid hx.pos hx.le hP⟩
end Ready
public structure Models (i : ℕ) (x : Sig n E (ZMod q)) (y : Vec D n) : Prop where
  tight : l.Tight i y (l.zone i)
  high : High p (lift D x - y) (l.zone i)
theorem Ready.models (hx : Ready p D i x) : l.Models i x (l.rep D i x) :=
  ⟨hx.tight l, (hx.rem_high l).restrict zone_strip⟩
variable {l} {y : Vec D n}
theorem Models.sub {x' : Sig n E (ZMod q)} {y' : Vec D n}
    (h : l.Models i x y) (h' : l.Models i x' y') : l.Models i (x - x') (y - y') := by
  refine ⟨h.tight.sub h'.tight, ?_⟩
  rw [map_sub, sub_sub_sub_comm]
  exact h.high.sub h'.high
theorem Models.sum {ι : Type*} {s : Finset ι} {x : ι → Sig n E (ZMod q)}
    {y : ι → Vec D n} (h : ∀ a ∈ s, l.Models i (x a) (y a)) :
    l.Models i (∑ a ∈ s, x a) (∑ a ∈ s, y a) := by
  refine ⟨Tight.sum fun a ha => (h a ha).tight, ?_⟩
  rw [map_sum, ← Finset.sum_sub_distrib]
  exact Deep.sum fun a ha => (h a ha).high
theorem Ready.cong (hx : Ready p D i x) (h : l.Models i x y) :
    l.Cong i (l.rep D i x) y := by
  refine (hx.tight l).patch h.tight (fun _ => zone_paid hx.pos hx.le) ?_
  simpa only [sub_sub_sub_cancel_left] using h.high.sub (hx.models l).high
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Action ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}
public def act (D : Depth q E) (π : E → Equiv.Perm (Fin n)) : Vec D n ≃+* Vec D n :=
  scrambleOver D.ι.toRingHom π
theorem act_inv (D : Depth q E) (π : E → Equiv.Perm (Fin n)) :
    act D π⁻¹ = (act D π).symm := scrambleOver_inv ..
theorem act_lift (π : E → Equiv.Perm (Fin n)) (x : Sig n E (ZMod q)) :
    act D π (lift D x) = lift D (scramble π x) :=
  (map_scramble ..).symm
public def col (D : Depth q E) (π : E → Equiv.Perm (Fin n)) (j : Fin n) : Vec D n :=
  fun a => D.ι (permEntry (ZMod q) π a j)
public def PermWall (p : Params q) (D : Depth q E) (π : E → Equiv.Perm (Fin n)) : Prop :=
  ∀ j, Deep p (col D π j) (ctrl p)
variable {π : E → Equiv.Perm (Fin n)} {i : ℕ} {x y : Vec D n}
namespace PermWall
theorem inv (h : PermWall p D π) : PermWall p D π⁻¹ := by
  intro j a
  unfold col
  rw [permEntry_inv]
  exact h a j
theorem tight (h : PermWall p D π) (j : Fin n) :
    l.Tight 0 (col D π j) (ctrlZone p) := by
  refine (h j).mono fun P => ?_
  by_cases hc : P ∈ ctrlZone p
  · rw [ask_on hc]
    exact ctrl_dominates
  · rw [ask_off hc]
    exact ctrl_dominates' hc
theorem high (h : PermWall p D π) (j : Fin n) : High p (col D π j) (ctrlZone p)ᶜ :=
  (h j).high fun _ hP => le_of_not_gt hP
end PermWall
private theorem act_eq :
    act D π x = ∑ j, col D π j * (fun _ => x j) := by
  funext a
  rw [Finset.sum_apply]
  exact scrambleOver_apply ..
theorem Tight.action {S T : Set Plane} (hx : l.Tight i x S)
    (h : PermWall p D π) (hadd : ∀ P ∈ ctrlZone p, ∀ Q ∈ S, P + Q ∈ T) :
    l.Tight i (act D π x) T := by
  rw [act_eq, ← zero_add i]
  exact Tight.sum fun j _ => (h.tight j).mul (fun _ => hx j) hadd
theorem Cong.action (hxy : l.Cong i x y) (h : PermWall p D π) :
    l.Cong i (act D π x) (act D π y) := by
  refine ⟨hxy.grade.action h (by simp), ?_⟩
  rw [← map_sub]
  exact hxy.err.action h (by simp)
private theorem high_buffer (hi : 1 ≤ i) (hx : High p x (l.strip i))
    (h : PermWall p D π) : High p (act D π x) (l.buffer i) := by
  rw [act_eq]
  refine Deep.sum fun j _ =>
    (h.high j).mul (T := l.strip i) (fun _ => hx j) fun P Q hm => ?_
  by_cases hc : P ∈ ctrlZone p
  · exact Or.inr (buffer_shift hi hc hm)
  · exact Or.inl hc
theorem Ready.action (l : Tangent p p.psi) {x : Sig n E (ZMod q)}
    (hx : Ready p D i x) (hy : Ready p D i (scramble π x)) (h : PermWall p D π) :
    l.Cong i (l.rep D i (scramble π x)) (act D π (l.rep D i x)) := by
  refine ((hy.tight l).enlarge (zone_buffer hx.pos hx.le)).patch
    ((hx.tight l).action h fun _ hc _ => ctrl_add_buffer hx.pos hx.le hc)
    (fun _ => buffer_paid) ?_
  simpa only [rem, map_sub, act_lift, sub_sub_sub_cancel_left] using
    (high_buffer hx.pos (hx.rem_high l) h).sub ((hy.rem_high l).restrict buffer_strip)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Target ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {q : ℕ} (p : Params q)
public def boostRegion : Set Plane :=
  {P | P 0 / p.k ∈ Set.Icc (1 + 2 * p.eta) (q - 2 * p.eta) ∧
       slope P ∈ Set.Icc 1 p.T}
public def boostDep : Plane → ℝ :=
  p.boostRegion.indicator fun P => p.c * (1 + p.sigma) * p.k * p.psi (P 0 / p.k)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Zones ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)
variable {l} {i j : ℕ} {P Q : Plane}
theorem zone_pos (hi : 1 ≤ i) (h : P ∈ l.zone i) : 0 < P 0 :=
  lt_of_lt_of_le zero_lt_one (zone_one hi h)
theorem zone_upper (hi : 1 ≤ i) (hik : i ≤ p.k) (h : P ∈ l.zone i) : P 0 ≤ p.B ^ 2 := by
  have := (div_le_iff₀ (by positivity : 0 < (i : ℝ))).mp (zone_band h).2
  exact this.trans <| by
    rw [sq]
    exact mul_le_mul p.q_le (le_trans (by exact_mod_cast hik) p.k_le) (by positivity) p.B_pos.le
theorem zone_slope (hi : 1 ≤ i) (h : P ∈ l.zone i) : |slope P| < p.U := by
  have hp := zone_pos hi h
  rw [abs_lt, slope, lt_div_iff₀ hp, div_lt_iff₀ hp]
  have h2T : 2 * p.T < p.U := by
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have h2 : (2 : ℝ) < p.B ^ 10 :=
      lt_of_lt_of_le (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))
    calc 2 * p.T < p.B ^ 10 * p.B ^ 120 := mul_lt_mul_of_pos_right h2 p.T_pos
      _ = p.U := by rw [Params.U, ← pow_add]
  exact ⟨lt_of_lt_of_le
    (mul_lt_mul_of_pos_right (neg_lt_neg h2T) hp)
    h.2.1, h.2.2⟩
theorem zone_ratio (hi : 1 ≤ i) (hP : P ∈ l.zone i) (hQ : Q ∈ l.zone 1) :
    |Q 0 / P 0 - 1 / i| ≤ p.chi := by
  have hp := zone_pos hi hP
  have hp' := zone_one hi hP
  have ht : |Q 0 - P 0 / i| ≤ 2 * p.w0 := by
    have hq : |Q 0 - l.t0| ≤ p.w0 := by simpa [dev] using hQ.1.le
    have hpp : |l.t0 - P 0 / i| ≤ p.w0 := by rw [abs_sub_comm]; exact hP.1.le
    rw [two_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add hq hpp)
  calc
    _ = |(Q 0 - P 0 / i) / P 0| := by congr 1; field_simp
    _ ≤ 2 * p.w0 := by
      rw [abs_div, abs_of_pos hp]
      exact (div_le_self (abs_nonneg _) hp').trans ht
    _ ≤ _ := by
      have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
      rw [Params.w0, Params.chi, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (pow_pos p.B_pos _) (pow_pos p.B_pos _), one_mul]
      calc 2 * p.B ^ 12 ≤ p.B ^ 3 * p.B ^ 12 :=
          mul_le_mul_of_nonneg_right
            (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
        _ = p.B ^ 15 := by rw [← pow_add]
theorem strip_of_pin (hP : P ∈ l.zone i)
    (h : |Q 0 / j - P 0 / i| ≤ (p.B ^ 8)⁻¹) : Q ∈ l.strip j := by
  apply le_trans (abs_sub_le _ (P 0 / i) _)
  refine le_trans (add_le_add h hP.1.le) ?_
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  have hw : p.w0 ≤ (p.B ^ 8)⁻¹ :=
    inv_anti₀ (pow_pos p.B_pos _) (pow_le_pow_right₀ hB1 (by decide))
  have h4 : 4 * p.B ^ 3 ≤ p.B ^ 8 := calc
    4 * p.B ^ 3 ≤ p.B ^ 5 * p.B ^ 3 :=
      mul_le_mul_of_nonneg_right
        (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
    _ = p.B ^ 8 := by rw [← pow_add]
  have h2 : 2 * (p.B ^ 8)⁻¹ ≤ (p.B ^ 3)⁻¹ / 2 := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_div,
      div_le_div_iff₀ (pow_pos p.B_pos _) (by positivity)]
    linarith
  linarith
public def contact (l : Tangent p p.psi) : Set Plane :=
  {P ∈ p.boostRegion | l.A * (P 0 / p.k) + l.C = p.psi (P 0 / p.k)}
theorem cover (p : Params q) :
    ∃ S : Finset (Tangent p p.psi), ∀ P ∈ p.boostRegion, ∃ l ∈ S, P ∈ l.contact := by
  obtain ⟨S, hS⟩ := p.psi_cover.2
  refine ⟨S, fun P hP => ?_⟩
  obtain ⟨l, hl, h⟩ := hS _ hP.1
  exact ⟨l, hl, hP, h⟩
theorem contact_zone : l.contact ⊆ l.zone p.k := by
  rintro P ⟨⟨⟨hl, hu⟩, hs⟩, he⟩
  have hin : P 0 / p.k ∈ Set.Icc 1 (q : ℝ) :=
    ⟨by linarith [p.eta_pos], by linarith [p.eta_pos]⟩
  have hp : 0 < P 0 := lt_of_lt_of_le zero_lt_one (hz_one p.k_pos hin.1)
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    linarith [l.gap _ hin h, p.zeta_pos]
  · rw [← le_div_iff₀ hp]
    exact le_trans (by linarith [p.T_pos]) hs.1
  · rw [← div_lt_iff₀ hp]
    exact hs.2.trans_lt (pow_lt_pow_right₀ (by linarith [p.B_ge]) (by decide))
theorem contact_strip_unit (h : P ∈ l.contact) : (p.k : ℝ)⁻¹ • P ∈ l.strip 1 := by
  have hs := zone_strip (contact_zone h)
  change |P 0 / p.k - l.t0| ≤ _ at hs
  simpa [strip, dev, div_eq_inv_mul] using hs
public def goal (p : Params q) (P : Plane) : ℝ := (1 + p.sigma) * p.k * p.psi (P 0 / p.k)
theorem goal_bound (h : P ∈ l.contact) : goal p P ≤ l.aff p.k P + p.zeta := by
  rw [slope_decomp p.k_pos, h.2]
  have hZ := contact_zone h
  have hx := zone_upper p.k_pos le_rfl hZ
  have hy : P 1 ≤ p.T * P 0 :=
    (div_le_iff₀ (zone_pos p.k_pos hZ)).mp h.1.2.2
  have hz : p.psi (P 0 / p.k) ≤ q := p.psi_cover.1 _ (zone_band hZ)
  have hsum :
      p.sigma * p.k * p.psi (P 0 / p.k) +
        p.kappa * (2 * p.T * P 0 + P 1) ≤ p.zeta := by
    have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
    have h1 : p.sigma * p.k * p.psi (P 0 / p.k) ≤ p.sigma * p.B ^ 2 := calc
      p.sigma * p.k * p.psi (P 0 / p.k)
          ≤ p.sigma * p.k * q := mul_le_mul_of_nonneg_left hz (mul_nonneg p.sigma_pos.le (Nat.cast_nonneg _))
      _ ≤ p.sigma * p.B * p.B := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul p.k_le p.q_le (by positivity) p.B_pos.le) p.sigma_pos.le
      _ = p.sigma * p.B ^ 2 := by ring
    have h2 : p.kappa * (2 * p.T * P 0 + P 1) ≤ 3 * p.sigma * p.B ^ 2 := calc
      p.kappa * (2 * p.T * P 0 + P 1)
          ≤ p.kappa * (3 * p.T * P 0) :=
            mul_le_mul_of_nonneg_left (by linarith) p.kappa_pos.le
      _ = 3 * p.sigma * P 0 := by rw [Params.kappa]; field_simp [p.T_pos.ne']
      _ ≤ 3 * p.sigma * p.B ^ 2 := mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num) p.sigma_pos.le)
    have h4 : 4 * p.sigma * p.B ^ 2 ≤ p.zeta := by
      rw [Params.sigma, Params.zeta, ← div_eq_mul_inv, div_mul_eq_mul_div, inv_eq_one_div,
        div_le_div_iff₀ (pow_pos p.B_pos _) (pow_pos p.B_pos _), one_mul]
      calc 4 * p.B ^ 2 * p.B ^ 40 = 4 * p.B ^ 42 := by ring
        _ ≤ p.B ^ 3 * p.B ^ 42 :=
          mul_le_mul_of_nonneg_right
            (le_trans (by linarith [p.B_ge]) (le_self_pow₀ hB1 (by decide))) (by positivity)
        _ = p.B ^ 45 := by ring
    linarith
  unfold goal
  linear_combination hsum
theorem goal_small (h : P ∈ l.contact) : goal p P ≤ p.B ^ 4 :=
  (goal_bound h).trans (zone_paid p.k_pos le_rfl (contact_zone h))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Multiply ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)
variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}
public def down (p : Params q) : Set Plane := {P | slope P ≤ -(2 * p.g)}
public def up (p : Params q) : Set Plane := {P | 2 * p.g ≤ slope P}
public def routed (l : Tangent p p.psi) (i : ℕ) (b c : p.Bin) : Set Plane :=
  {P ∈ l.zone (i + 1) | ∃ w, b.Retain c w (i + 1) ∧ slope P ∈ w.I}
open Params (Bin)
variable {i : ℕ} {b c w : p.Bin} {P Q : Plane}
theorem off_zone (hi : 1 ≤ i) (hz : P ∈ l.zone i) (h : P ∉ b.sector) : P ∈ off b := by
  have : 1 ≤ ‖P‖ :=
    (zone_one hi hz).trans ((le_abs_self _).trans (PiLp.norm_apply_le P 0))
  have hB1 : 1 ≤ p.B := by linarith [p.B_ge]
  exact ⟨h, (pow_le_pow_right₀ hB1 (by decide) : p.B ^ 4 ≤ p.W).trans
    (le_mul_of_one_le_right p.W_pos.le this)⟩
theorem Ready.sector (l : Tangent p p.psi) {x : Sig n E (ZMod q)}
    (hx : Ready p D i x) (ho : High p (lift D x) (off b)) :
    l.Tight i (l.rep D i x) (l.zone i ∩ b.sector) :=
  hx.tighten l (ho.restrict fun _ h => off_zone hx.pos h.1 h.2)
private theorem add_routed (hi : 1 ≤ i)
    (hP : P ∈ (l.zone 1 ∩ b.sector) ∩ down p)
    (hQ : Q ∈ (l.zone i ∩ c.sector) ∩ up p) : P + Q ∈ l.routed i b c := by
  rcases hP with ⟨⟨hzP, hsP⟩, hd⟩
  rcases hQ with ⟨⟨hzQ, hsQ⟩, hu⟩
  have hz : P + Q ∈ l.zone (i + 1) := add_comm 1 i ▸ add_mem_zone le_rfl hi hzP hzQ
  have hp := zone_pos le_rfl hzP
  have hq := zone_pos hi hzQ
  have rb := Bin.reg_of_mem hsP hp (zone_slope le_rfl hzP).le
  have rc := Bin.reg_of_mem hsQ hq (zone_slope hi hzQ).le
  have hb := (rb.sector hsP).2
  have hc := (rc.sector hsQ).2
  exact ⟨hz, Bin.exists_retain (Bin.acceptX rb hb hd) (Bin.acceptY rc hc hu)
    hp hq rfl hb hc (zone_ratio (Nat.succ_pos _) hz hzP)⟩
private theorem sector_routed (h : b.Retain c w (i + 1)) :
    l.zone (i + 1) ∩ w.sector ⊆ l.routed i b c :=
  fun _ hp => ⟨hp.1, w, h, (h.regW.sector hp.2).2⟩
private theorem off_routed (h : ¬b.Retain c w (i + 1)) :
    l.routed i b c ⊆ off w := by
  rintro P ⟨hz, w', h', hs⟩
  have hi := Nat.succ_pos i
  refine off_zone hi hz fun hw => ?_
  have e : w = w' := p.fan.unique hw (h'.regW.cover (zone_pos hi hz) hs)
  exact h (e.symm ▸ h')
private theorem pin (hi : 1 ≤ i) (hik : i + 1 ≤ p.k)
    (h : P + Q ∈ l.routed i b c) (hp : P ∉ off b) (hq : Q ∉ off c) :
    P ∈ l.strip 1 ∧ Q ∈ l.strip i := by
  have near {u : p.Bin} {X : Plane} (hx : X ∉ off u) :
      X ∈ u.sector ∨ p.W * ‖X‖ ≤ p.B ^ 4 :=
    or_iff_not_imp_left.mpr fun hn => le_of_not_ge fun h' => hx ⟨hn, h'⟩
  rcases h with ⟨hz, w, hr, hs⟩
  have hi' := Nat.succ_pos i
  obtain ⟨hP, hQ⟩ := hr.pin_of_near hi (near hp) (near hq) rfl
    (zone_pos hi' hz) (zone_upper hi' hik hz) hs
  exact ⟨strip_of_pin hz (by simpa using hP), strip_of_pin hz hQ⟩
variable {x y : Sig n E (ZMod q)} {z : p.Bin → Sig n E (ZMod q)} {s : Finset p.Bin}
private theorem product_high
    (hik : i + 1 ≤ p.k) (hx : Ready p D 1 x) (hy : Ready p D i y)
    (hb : High p (lift D x) (off b)) (hc : High p (lift D y) (off c)) :
    High p (lift D (x * y) - l.rep D 1 x * l.rep D i y) (l.routed i b c) := by
  rw [map_mul, show lift D x * lift D y - l.rep D 1 x * l.rep D i y =
    l.rem D 1 x * lift D y + l.rep D 1 x * l.rem D i y by
      unfold rem; rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  refine Deep.add
    (((hx.rem_off l hb).union (hx.rem_high l)).mul hc fun P Q h => ?_)
    ((hx.high_off l hb).mul ((hy.rem_off l hc).union (hy.rem_high l)) fun P Q h => ?_)
  · by_cases hp : P ∈ off b
    · exact Or.inl (Or.inl hp)
    by_cases hq : Q ∈ off c
    · exact Or.inr hq
    exact Or.inl (Or.inr (pin hy.pos hik h hp hq).1)
  · by_cases hp : P ∈ off b
    · exact Or.inl hp
    by_cases hq : Q ∈ off c
    · exact Or.inr (Or.inl hq)
    exact Or.inr (Or.inr (pin hy.pos hik h hp hq).2)
private theorem sum_high
    (hs : ∀ w, w ∈ s ↔ b.Retain c w (i + 1))
    (hz : ∀ w ∈ s, Ready p D (i + 1) (z w))
    (hw : ∀ w, High p (lift D (z w)) (off w)) :
    High p (lift D (∑ w, z w) - ∑ w ∈ s, l.rep D (i + 1) (z w)) (l.routed i b c) := by
  classical
  rw [map_sum, ← Finset.sum_sdiff (Finset.subset_univ s), add_sub_assoc,
    ← Finset.sum_sub_distrib]
  exact Deep.add
    (Deep.sum fun w h => (hw w).restrict (off_routed fun hr =>
      (Finset.mem_sdiff.mp h).2 ((hs w).mpr hr)))
    (Deep.sum fun w h => ((hz w h).rem_high l).restrict fun _ hp => zone_strip hp.1)
theorem multiply
    (hik : i + 1 ≤ p.k) (hx : Ready p D 1 x) (hy : Ready p D i y)
    (hb : High p (lift D x) (off b)) (hc : High p (lift D y) (off c))
    (hd : l.Tight 1 (l.rep D 1 x) (down p)) (hu : l.Tight i (l.rep D i y) (up p))
    (hs : ∀ w, w ∈ s ↔ b.Retain c w (i + 1))
    (hz : ∀ w ∈ s, Ready p D (i + 1) (z w))
    (hw : ∀ w, High p (lift D (z w)) (off w)) (he : ∑ w, z w = x * y) :
    l.Cong (i + 1) (∑ w ∈ s, l.rep D (i + 1) (z w)) (l.rep D 1 x * l.rep D i y) := by
  refine Tight.patch (S := l.routed i b c) ?_ ?_
    (fun _ hp => zone_paid (Nat.succ_pos _) hik hp.1) ?_
  · exact Tight.sum fun w h =>
      ((hz w h).sector l (hw w)).enlarge (sector_routed ((hs w).mp h))
  · rw [add_comm i 1]
    exact ((hx.sector l hb).inter hd).mul ((hy.sector l hc).inter hu) fun _ hp _ =>
      add_routed hy.pos hp
  · simpa only [he, sub_sub_sub_cancel_left] using
      (product_high (l := l) hik hx hy hb hc).sub (sum_high hs hz hw)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S S' X Y Z : Type}
theorem bits_nonneg (X : Type) : 0 ≤ bits X := by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
theorem bits_congr (e : X ≃ Y) : bits X = bits Y := by
  rw [bits,bits,Nat.card_congr e]
theorem bits_eq (X : Type) [Fintype X] :
    bits X = Real.logb 2 (Fintype.card X) := by rw [bits, Nat.card_eq_fintype_card]
theorem bits_le_iff (X : Type) [Fintype X] [Nonempty X] (r : ℝ) :
    bits X ≤ r ↔ (Fintype.card X : ℝ) ≤ (2 : ℝ)^r := by
  rw [bits_eq, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
theorem rpow_bits (X : Type) [Fintype X] [Nonempty X] :
    (2 : ℝ)^(bits X) = Fintype.card X := by
  rw [bits_eq, Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
theorem card_le_rpow_bits (X : Type) [Fintype X] :
    (Fintype.card X : ℝ) ≤ (2 : ℝ)^(bits X) := by
  rcases isEmpty_or_nonempty X with h|h
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  rw [rpow_bits]
theorem bits_subsingleton (X : Type) [Subsingleton X] : bits X = 0 := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]
@[simp] theorem bits_bool : bits Bool = 1 := by norm_num [bits_eq]
theorem bits_fun (X Y : Type) [Finite X] :
    bits (X → Y) = Nat.card X * bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]
theorem bits_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X + bits Y := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
theorem bits_pi {I : Type} [Fintype I] (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    bits (∀ i, X i) = ∑ i, bits (X i) := by
  rw [bits,Nat.card_pi,Nat.cast_prod,Real.logb_prod _ _
    (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
namespace Wires
public def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet
theorem layout_map (W : Wires S) (f : S → S') :
    (W.map f).layout = W.layout.map f := by
  simp [map,layout,Layout.wire]
theorem cost_map_le [Dist S] [Dist S'] (W : Wires S) (f : S → S') {c : ℝ}
    (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    (W.map f).cost ≤ c * W.cost := by
  simp only [map,cost,Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hf _ _) (bits_nonneg _)
public def empty (S : Type) : Wires S where
  E := Empty
  src := Empty.elim
  dst := Empty.elim
  alphabet := fun _ => Unit
public def single (s t : S) (X : Type) [Finite X] [Nonempty X] : Wires S where
  E := Unit
  src := fun _ => s
  dst := fun _ => t
  alphabet := fun _ => X
  finA := fun _ => Fintype.ofFinite X
public def append (V W : Wires S) : Wires S where
  E := V.E ⊕ W.E
  src := Sum.elim V.src W.src
  dst := Sum.elim V.dst W.dst
  alphabet := Sum.elim V.alphabet W.alphabet
  finA := Sum.rec V.finA W.finA
  nonempty := Sum.rec V.nonempty W.nonempty
theorem cost_append [Dist S] (V W : Wires S) :
    (V.append W).cost = V.cost + W.cost := by
  exact Fintype.sum_sum_type (fun i : V.E ⊕ W.E =>
    dist ((V.append W).src i) ((V.append W).dst i) * bits ((V.append W).alphabet i))
public def join (V W : Wires S) (p : V.Index × W.Index) : (V.append W).Index :=
  Sum.rec p.1 p.2
theorem tensor_join (V W : Wires S) (p : V.Index × W.Index) (K : Type) [CommSemiring K] :
    (V.append W).tensor K (V.join W p) = tmul (V.tensor K) (W.tensor K) p := by
  exact Fintype.prod_sum_type (fun i : V.E ⊕ W.E =>
    wire ((V.append W).alphabet i) K (V.join W p i))
theorem local_join (V W : Wires S) :
    (V.layout.prod W.layout).Local (V.append W).layout (V.join W) := by
  intro s x y h i
  cases i with
  | inl i => exact h.1 i
  | inr i => exact h.2 i
end Wires
variable [Dist S] {L : Layout S X} {M : Layout S Y}
variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}
theorem Wires.supply (W : Wires S) : Supply W.layout (W.tensor ℂ) W.cost :=
  ⟨W, le_rfl, W.layout.res_refl _⟩
theorem Supply.mono (h : Supply L T p) (hp : p ≤ q) : Supply L T q := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw.trans hp,e⟩
theorem Supply.res [Finite X] (h : Supply L T p) (hr : L.Res T M U) :
    Supply M U p := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw,e.trans hr⟩
theorem Supply.pull [Finite X] (h : Supply L T p)
    {f : Y → X} (hf : M.Local L f) : Supply M (fun y => T (f y)) p :=
  h.res (Layout.res_pull T hf)
theorem Supply.map [Dist S'] (h : Supply L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    Supply (L.map f) T (c * p) := by
  obtain ⟨W,hw,e⟩ := h
  refine ⟨W.map f, (W.cost_map_le f hf).trans (mul_le_mul_of_nonneg_left hw hc), ?_⟩
  rw [W.layout_map f]
  exact e.map f
theorem Supply.tmul (h : Supply L T p) (k : Supply M U q) :
    Supply (L.prod M) (tmul T U) (p + q) := by
  obtain ⟨V,hv,e⟩ := h
  obtain ⟨W,hw,e'⟩ := k
  have z := (V.append W).supply.pull (V.local_join W)
  rw [funext (fun p => V.tensor_join W p ℂ), Wires.cost_append] at z
  exact (z.res (e.tmul e')).mono (add_le_add hv hw)
theorem Layout.Pure.supply (h : L.Pure T) : Supply L T 0 := by
  let W := Wires.empty S
  let a : W.Index := fun i => Empty.elim i
  have hc : W.cost = 0 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.cost]
  have he : W.tensor ℂ a = 1 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.tensor, tpi]
  have z := W.supply.res
    (Layout.res_pull_mul _ (L.local_const W.layout a) h)
  simpa only [hc,he,one_mul] using z
theorem supply_wire (s t : S) (X : Type) [Finite X] :
    Supply (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [bits_subsingleton, mul_zero]
    have e : wire X ℂ = fun _ => 1 := funext fun p => isEmptyElim p.1
    rw [e]
    exact (Layout.pure_const ..).supply
  let W := Wires.single s t X
  let a (p : X × X) : W.Index := fun _ => p
  have ha : (Layout.wire s t X).Local W.layout a := fun _ _ _ h _ => h
  have hc : W.cost = dist s t * bits X := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    simp only [Wires.cost]
    change (∑ _ : W.E, dist s t * bits X) = _
    rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
  have he (p) : W.tensor ℂ (a p) = wire X ℂ p := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    change (∏ _ : W.E, wire X ℂ p) = _
    rw [Finset.prod_const, Finset.card_univ, hcard, pow_one]
  simpa only [hc,he] using W.supply.pull ha
theorem Supply.mul [Finite X] (h : Supply L T p) (k : Supply L T' q) :
    Supply L (fun x => T x * T' x) (p + q) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)
theorem supply_prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Supply L (T i) (p i)) :
    Supply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem supply_tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, Supply (L i) (T i) (p i)) :
    Supply (Layout.pi L) (tpi T) (∑ i, p i) :=
  supply_prod (fun i _ => (h i).pull (Layout.local_eval L i))
theorem Supply.tpow [Finite X] (h : Supply L T p) (n : ℕ) :
    Supply (L.pow n) (tpow T n) (n * p) := by
  simpa using supply_tpi (fun _ : Fin n => h)
theorem Supply.short (h : Supply L T p) : ShortSupply L T p 0 :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩
namespace ShortSupply
theorem zero (L : Layout S X) (p r : ℝ) : ShortSupply L 0 p r :=
  ⟨Empty, inferInstance, Empty.elim,
    by simp only [Fintype.card_empty, Nat.cast_zero]; positivity, fun i => i.elim, by simp⟩
theorem mono (h : ShortSupply L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    ShortSupply L T q d := by
  obtain ⟨I,inst,W,hc,hw,e⟩ := h
  exact ⟨I,inst,W,hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
    fun i => (hw i).mono hp,e⟩
theorem map [Dist S'] (h : ShortSupply L T p r) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    ShortSupply (L.map f) T (c * p) r := by
  obtain ⟨I,inst,W,hI,hw,e⟩ := h
  exact ⟨I,inst,W,hI,fun i => (hw i).map f hc hf,e⟩
theorem res [Finite X] (h : ShortSupply L T p r) (hr : L.Res T M U) :
    ShortSupply M U p r := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at hr
  obtain ⟨f,hf,e⟩ := hr
  obtain ⟨I,inst,W,hI,hw,he⟩ := h
  refine ⟨I,inst,fun i y => ∑ x, W i x * f (x,y), hI,
    fun i => (hw i).res (Layout.res_kernel (W i) hf), ?_⟩
  funext y
  simp only [e,he,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
theorem pull [Finite X] (h : ShortSupply L T p r)
    {f : Y → X} (hf : M.Local L f) : ShortSupply M (fun y => T (f y)) p r :=
  h.res (Layout.res_pull T hf)
theorem tmul (h : ShortSupply L T p r) (k : ShortSupply M U q d) :
    ShortSupply (L.prod M) (tmul T U) (p + q) (r + d) := by
  obtain ⟨I,inst,V,hI,hv,rfl⟩ := h
  obtain ⟨J,inst',W,hJ,hw,rfl⟩ := k
  refine ⟨I × J, inferInstance, fun a => Tensor.tmul (V a.1) (W a.2), ?_,
    fun a => (hv a.1).tmul (hw a.2), ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hI hJ (by positivity) (by positivity)
  · funext a
    simp only [Fintype.sum_prod_type, tmul_apply, Finset.sum_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
theorem mul [Finite X] (h : ShortSupply L T p r) (k : ShortSupply L T' q d) :
    ShortSupply L (fun x => T x * T' x) (p + q) (r + d) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)
end ShortSupply
theorem Supply.tp [Finite X] (h : Supply L T p) : TP L T p :=
  fun ε hε => Filter.Eventually.of_forall fun n =>
    (h.tpow n).short.mono (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n)])
      (mul_nonneg hε.le (Nat.cast_nonneg n))
theorem Layout.Pure.tp [Finite X] (h : L.Pure T) : TP L T 0 := h.supply.tp
theorem Layout.At.tp [Finite X] {s : S} (h : L.At s T) : TP L T 0 := h.pure.tp
theorem Wires.tp (W : Wires S) : TP W.layout (W.tensor ℂ) W.cost := W.supply.tp
theorem tp_wire (s t : S) (X : Type) [Finite X] :
    TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) :=
  (supply_wire ..).tp
namespace TP
theorem mono (h : TP L T p) (hp : p ≤ q) : TP L T q := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl
theorem congr (h : TP L T p) (e : ∀ x, T x = T' x) : TP L T' p := funext e ▸ h
theorem of_forall_lt (h : ∀ q, p < q → TP L T q) : TP L T p := by
  intro ε hε
  filter_upwards [h (p + ε/2) (by linarith) _ (half_pos hε)] with n hn
  exact hn.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
theorem zero (L : Layout S X) (p : ℝ) : TP L 0 p := by
  intro ε _
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have e : tpow (0 : X → ℂ) n = 0 := by funext x; simp [hn.ne']
  rw [e]
  exact ShortSupply.zero ..
theorem const (L : Layout S X) [Finite X] (c : ℂ) : TP L (fun _ => c) 0 :=
  (L.pure_const c).tp
theorem res [Finite X] (h : TP L T p) (hr : L.Res T M U) : TP M U p := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.res (hr.tpow n)
theorem pull [Finite X] (h : TP L T p) {f : Y → X} (hf : M.Local L f) :
    TP M (fun y => T (f y)) p := h.res (Layout.res_pull T hf)
theorem map [Dist S'] (h : TP L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    TP (L.map f) T (c * p) := by
  intro ε hε
  let δ := ε / (c+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : c * δ + δ = ε := by unfold δ; field_simp
  filter_upwards [h δ hδ] with n hn
  replace hn := hn.map f hc hf
  rw [Layout.pow, Layout.map_pi, ← mul_assoc, mul_add] at hn
  exact hn.mono (by gcongr; linarith) (by gcongr; linarith [mul_nonneg hc hδ.le])
theorem mul [Finite X] (h : TP L T p) (k : TP L T' q) :
    TP L (fun x => T x * T' x) (p + q) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hn kn
  have e : tpow (fun x => T x * T' x) n = fun x => tpow T n x * tpow T' n x := by
    funext x; simp [Finset.prod_mul_distrib]
  rw [e]
  exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))
theorem tmul [Finite X] [Finite Y] (h : TP L T p) (k : TP M U q) :
    TP (L.prod M) (tmul T U) (p + q) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
theorem smul [Finite X] (h : TP L T p) (c : ℂ) : TP L (c • T) p :=
  ((const L c).mul h).mono (zero_add p).le
theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, TP L (T i) (p i)) :
    TP L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const L 1
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, TP (L i) (T i) (p i)) :
    TP (Layout.pi L) (tpi T) (∑ i, p i) :=
  prod (fun i _ => (h i).pull (Layout.local_eval L i))
theorem tpow [Finite X] (h : TP L T p) (n : ℕ) :
    TP (L.pow n) (tpow T n) (n * p) := by
  simpa using tpi (fun _ : Fin n => h)
theorem contract [Finite X] [Fintype Y] {V : X × Y → ℂ} (h : TP (L.prod M) V p) :
    TP L (fun x => ∑ y, V (x,y)) p :=
  h.res (L.res_contract M V)
theorem trace [Finite X] [Fintype Y] {s t : S} {V : X × Y × Y → ℂ}
    (h : TP (L.prod (Layout.wire s t Y)) V p) :
    TP L (fun x => ∑ y, V (x,y,y)) (p + dist s t * bits Y) := by
  refine (h.mul ((tp_wire s t Y).pull (L.local_snd _))).contract.congr (fun x => ?_)
  classical
  simp [wire,Fintype.sum_prod_type]
theorem send [Finite X] [Finite Y] {s t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) {g : X → Y} (hg : L.At s g) :
    TP L (fun x => V (x, g x)) (p + dist s t * bits Y) := by
  let := Fintype.ofFinite Y
  have hf : (L.prod (Layout.atom t Y)).Local (Layout.wire s t Y)
      (fun u => (g u.1,u.2)) :=
    (hg.local_atom.comp (L.local_fst _)).prod (L.local_snd _)
  refine (h.mul ((tp_wire s t Y).pull hf)).contract.congr (fun x => ?_)
  classical
  simp [wire]
theorem move [Finite X] [Finite Y] {t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) (s : S) :
    TP (L.prod (Layout.atom s Y)) V (p + dist s t * bits Y) := by
  let M := L.prod (Layout.atom s Y)
  have hf : (M.prod (Layout.atom t Y)).Local (L.prod (Layout.atom t Y))
      (fun u => (u.1.1,u.2)) := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hg : M.At s Prod.snd := fun _ _ h => h.2 rfl
  exact (h.pull hf).send hg
end TP
namespace Width
variable {A B : Set S}
theorem mono (h : Width A p) (hp : p ≤ q) : Width A q where
  nonneg := h.nonneg.trans hp
  tp f hf X := (h.tp f hf X).mono (mul_le_mul_of_nonneg_right hp (bits_nonneg X))
theorem subset (h : Width A p) (hB : B ⊆ A) : Width B p where
  nonneg := h.nonneg
  tp f hf X := h.tp f (fun i => hB (hf i)) X
end Width
theorem TP.sum_res [Finite X] [Finite Y] (h : TP L T p)
    {I : Type} [Fintype I] {U : I → Y → ℂ} {w : ℝ}
    (hw : Width (L.supp ∪ M.supp) w)
    (hr : ∀ i, L.Res T M (U i)) :
    TP M (fun y => ∑ i, U i y) (p + w * bits I) := by
  let s := (L.finite_supp.union M.finite_supp).toFinset
  have he : (s : Set S) = L.supp ∪ M.supp := by simp [s]
  have hw' := hw.tp (fun i : s => (i:S))
    (by rw [← he]; exact fun i => i.property) I
  exact (h.tmul hw').res
    (Layout.res_sum_shared s
      (by rw [he]; exact Set.subset_union_left)
      (by rw [he]; exact Set.subset_union_right) hr)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Local ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor
variable {K : Type} [Field K]
public abbrev LocalIndex (K : Type) [Field K] := Option (K →+* ℂ)
public def DyadicBound (a : ℝ) (x : K) : Prop :=
  ∃ (k : ℤ), k ≤ a ∧ ∃ d : ℕ, Odd d ∧ IsIntegral ℤ (x * 2 ^ k * d)
namespace DyadicBound
variable {x y : K} {a b : ℝ}
lemma mono (hx : DyadicBound a x) (h : a ≤ b) : DyadicBound b x := by
  obtain ⟨k, hk, d⟩ := hx
  exact ⟨k, hk.trans h, d⟩
lemma zero : DyadicBound a (0 : K) :=
  ⟨⌊a⌋, Int.floor_le _, 1, odd_one, by simp [isIntegral_zero]⟩
lemma of_int (h : IsIntegral ℤ x) : DyadicBound 0 x :=
  ⟨0, by simp, 1, odd_one, by simpa⟩
lemma neg (hx : DyadicBound a x) : DyadicBound a (-x) := by
  obtain ⟨k, hk, d, hd, h⟩ := hx
  exact ⟨k, hk, d, hd, by rw [neg_mul, neg_mul]; exact h.neg⟩
variable [CharZero K]
lemma mul (hx : DyadicBound a x) (hy : DyadicBound b y) :
    DyadicBound (a+b) (x*y) := by
  obtain ⟨k, hk, d, hd, h⟩ := hx
  obtain ⟨l, hl, e, he, h'⟩ := hy
  refine ⟨k+l, by rw [Int.cast_add]; exact add_le_add hk hl, d*e, hd.mul he, ?_⟩
  rw [zpow_add₀ (by norm_num), Nat.cast_mul, mul_mul_mul_comm x y,
    mul_mul_mul_comm (x * _) (y * _)]
  exact h.mul h'
lemma at_floor (hx : DyadicBound a x) :
    ∃ d : ℕ, Odd d ∧ IsIntegral ℤ (x * 2 ^ ⌊a⌋ * d) := by
  obtain ⟨k, hk, d, hd, h⟩ := hx
  have := Int.le_floor.mpr hk
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌊a⌋ = k + n := ⟨(⌊a⌋-k).toNat, by omega⟩
  refine ⟨d, hd, ?_⟩
  rw [hn, zpow_add₀ (by norm_num), zpow_natCast, ← mul_assoc, mul_right_comm]
  exact h.mul ((show IsIntegral ℤ (2:K) by simpa using isIntegral_natCast (B:=K) 2).pow _)
lemma add (hx : DyadicBound a x) (hy : DyadicBound a y) : DyadicBound a (x+y) := by
  obtain ⟨d, hd, h⟩ := hx.at_floor
  obtain ⟨e, he, h'⟩ := hy.at_floor
  refine ⟨⌊a⌋, Int.floor_le _, d*e, hd.mul he, ?_⟩
  rw [add_mul, add_mul, Nat.cast_mul, ← mul_assoc, mul_comm (d:K) e, ← mul_assoc (y * _)]
  exact (h.mul (isIntegral_natCast _)).add (h'.mul (isIntegral_natCast _))
lemma sum {I : Type*} (s : Finset I) (f : I → K) (h : ∀ i ∈ s, DyadicBound a (f i)) :
    DyadicBound a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
lemma int_floor (hx : DyadicBound a x) (hi : IsIntegral ℤ x) :
    IsIntegral ℤ (x * 2 ^ ⌊a⌋) := by
  obtain ⟨d, hd, h⟩ := hx.at_floor
  let n := (-⌊a⌋).toNat
  have co := (Nat.coprime_two_right.mpr hd).pow_right n
  have h' : IsIntegral ℤ (x * 2 ^ ⌊a⌋ * (2:K)^n) := by
    rw [mul_assoc, ← zpow_natCast (2:K) n, ← zpow_add₀ (by norm_num)]
    refine hi.mul ?_
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ⌊a⌋ + n by unfold n; omega)
    rw [hm, zpow_natCast]
    simpa using isIntegral_natCast (B:=K) (2^m)
  have e := Nat.gcd_eq_gcd_ab d (2^n)
  rw [co] at e
  have e' := congrArg (Int.cast : ℤ → K) e
  push_cast at e'
  rw [← mul_one (x * _), e', mul_add, ← mul_assoc, ← mul_assoc (x * _) ((2:K)^n)]
  exact (h.mul (isIntegral_intCast _)).add (h'.mul (isIntegral_intCast _))
end DyadicBound
section
variable [NumberField K]
public def tax (u : LocalIndex K → ℝ) : ℝ :=
  (∑ σ : K →+* ℂ, (u (some σ) + u none)) / (2 * Fintype.card (K →+* ℂ))
theorem tax_const (x : ℝ) : tax (K:=K) (fun _ => x) = x := by
  unfold tax
  rw [div_eq_iff (by positivity)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring
theorem tax_add (u v : LocalIndex K → ℝ) :
    tax (fun t => u t + v t) = tax u + tax v := by
  unfold tax
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem tax_scale (c : ℝ) (u : LocalIndex K → ℝ) :
    tax (fun t => c * u t) = c * tax u := by
  unfold tax
  simp only [← mul_add, ← Finset.mul_sum, mul_div_assoc]
theorem tax_neg_iff (u : LocalIndex K → ℝ) :
    tax u < 0 ↔ ∑ σ, (u (some σ) + u none) < 0 := by
  rw [tax, div_lt_iff₀ (by positivity), zero_mul]
private theorem prod_lb (y : K) (hi : IsIntegral ℤ y) (hy : y ≠ 0) :
    1 ≤ ∏ σ : K →+* ℂ, ‖σ y‖ := by
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun σ : K →+* ℂ => ‖σ y‖)
      (fun τ => ‖τ y‖) (fun _ => rfl),
    ← norm_prod, ← Algebra.norm_eq_prod_embeddings]
  let z : NumberField.RingOfIntegers K := ⟨y, hi⟩
  rw [show y = z from rfl, ← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr
    (show z ≠ 0 from fun h => hy (congrArg Subtype.val h)))
theorem exit_zero (u : LocalIndex K → ℝ) (x : K) (hi : IsIntegral ℤ x)
    (hu : tax u < 0)
    (ha : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ (2:ℝ) ^ (u (some σ)))
    (hd : DyadicBound (u none) x) : x = 0 := by
  by_contra hx
  refine lt_irrefl (1:ℝ) <| lt_of_le_of_lt
    (prod_lb _ (hd.int_floor hi) (mul_ne_zero hx (zpow_ne_zero _ (by norm_num)))) ?_
  have h : (2:ℝ) ^ (∑ σ, (u (some σ) + u none)) < 1 := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ((tax_neg_iff _).mp hu)
  rw [Real.rpow_sum_of_pos (by norm_num)] at h
  refine lt_of_le_of_lt (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun σ _ => ?_) h
  rw [map_mul, norm_mul, map_zpow₀, map_ofNat, norm_zpow, Complex.norm_ofNat,
    ← Real.rpow_intCast, Real.rpow_add (by norm_num)]
  exact mul_le_mul (ha σ)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _))
    (by positivity) (by positivity)
end
variable {X Y : Type} [Fintype X] [Fintype Y]
theorem two_add (a b : ℝ) : (2:ℝ) ^ (a+b) = 2 ^ a * 2 ^ b := Real.rpow_add (by norm_num) ..
theorem two_mono {a b : ℝ} (h : a ≤ b) : (2:ℝ) ^ a ≤ 2 ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h
public def LocalBound (t : LocalIndex K) (v : X → K) (a : ℝ) : Prop :=
  match t with
  | none => ∀ x, DyadicBound a (v x)
  | some σ => ∑ x, ‖σ (v x)‖ ^ 2 ≤ ((2:ℝ) ^ a) ^ 2
namespace LocalBound
variable {t : LocalIndex K} {σ : K →+* ℂ} {a b : ℝ} {v w : X → K}
theorem zero : LocalBound t (0 : X → K) a := by
  cases t with
  | none => exact fun x => DyadicBound.zero
  | some => simp [LocalBound, sq_nonneg]
theorem neg (h : LocalBound t v a) : LocalBound t (-v) a := by
  cases t with
  | none => exact fun x => (h x).neg
  | some => simpa [LocalBound] using h
theorem mono (h : LocalBound t v a) (e : a ≤ b) : LocalBound t v b := by
  cases t with
  | none => exact fun x => (h x).mono e
  | some =>
    simp only [LocalBound] at h ⊢
    exact h.trans (pow_le_pow_left₀ (by positivity) (two_mono e) _)
theorem comap (h : LocalBound t v a) (e : Y ≃ X) : LocalBound t (v ∘ e) a := by
  cases t with
  | none => exact fun x => h _
  | some =>
    simp only [LocalBound, Function.comp_apply] at h ⊢
    simpa only [← e.sum_comp] using h
theorem entry (h : LocalBound (some σ) v a) (x) :
    ‖σ (v x)‖ ≤ (2:ℝ) ^ a :=
  le_of_sq_le_sq ((Finset.single_le_sum
    (f := fun y => ‖σ (v y)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans h)
    (by positivity)
variable [CharZero K]
theorem prod {u : Y → K} (h : LocalBound t v a) (k : LocalBound t u b) :
    LocalBound t (tmul v u) (a+b) := by
  cases t with
  | none => exact fun _ => (h _).mul (k _)
  | some =>
    simp only [LocalBound] at h k ⊢
    simp_rw [Fintype.sum_prod_type, tmul_apply, map_mul, norm_mul, mul_pow,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [two_add, mul_pow]
    exact mul_le_mul h k (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
theorem add (h : LocalBound t v a) (k : LocalBound t w a) :
    LocalBound t (v+w) (a+1) := by
  cases t with
  | none => exact fun x => ((h x).add (k x)).mono (by linarith)
  | some σ =>
    simp only [LocalBound, Pi.add_apply, map_add] at h k ⊢
    have p (z u : ℂ) : ‖z+u‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖u‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) _).trans
        (by nlinarith only [sq_nonneg (‖z‖ - ‖u‖)])
    refine (Finset.sum_le_sum fun _ _ => p ..).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, two_add, Real.rpow_one]
    linarith only [h, k]
end LocalBound
public def IntegralEntries (v : X → K) := ∀ x, IsIntegral ℤ (v x)
omit [Fintype X] [Fintype Y] in
lemma IntegralEntries.prod {v : X → K} {u : Y → K} (h : IntegralEntries v) (k : IntegralEntries u) :
    IntegralEntries (tmul v u) := fun _ => (h _).mul (k _)
lemma solid_dot {v w : X → K} (h : IntegralEntries v) (k : IntegralEntries w) :
    IsIntegral ℤ (∑ x, v x * w x) :=
  IsIntegral.sum _ (fun x _ => (h x).mul (k x))
open NumberField in
theorem clear [NumberField K] (v : X → K) :
    ∃ z : K, z ≠ 0 ∧ IntegralEntries (z • v) := by
  obtain ⟨b, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (RingOfIntegers K)) v
  refine ⟨algebraMap (RingOfIntegers K) K b.val, ?_, fun x => ?_⟩
  · intro hb
    exact (nonZeroDivisors.ne_zero b.property) (Subtype.ext hb)
  · rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
    obtain ⟨y, hy⟩ := h x
    rw [← hy]
    exact y.property
omit [Fintype X] in
theorem IntegralEntries.pow {v : X → K} (h : IntegralEntries v) (n) :
    IntegralEntries (tpow v n) := fun _ => IsIntegral.prod _ (fun _ _ => h _)
theorem IntegralEntries.fits [NumberField K] {v : X → K} (h : IntegralEntries v) :
    ∃ a : ℝ, ∀ t, LocalBound t v a := by
  obtain ⟨c, hc⟩ := (Set.finite_range (fun σ : K →+* ℂ => ∑ x, ‖σ (v x)‖ ^ 2)).bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (by norm_num : (1:ℝ)<2)
  refine ⟨n, ?_⟩
  rintro (_|σ)
  · exact fun x => (DyadicBound.of_int (h x)).mono (by positivity)
  · simp only [LocalBound, Real.rpow_natCast]
    refine (hc (Set.mem_range_self σ)).trans (hn.le.trans ?_)
    rw [sq]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
theorem LocalBound.unit [Unique X] (t : LocalIndex K) : LocalBound t (fun _ : X => 1) 0 := by
  cases t with
  | none => exact fun _ => DyadicBound.of_int isIntegral_one
  | some => simp [LocalBound]
theorem LocalBound.pow [CharZero K] {t : LocalIndex K} {v : X → K} {a}
    (h : LocalBound t v a) (n : ℕ) :
    LocalBound t (tpow v n) (n * a) := by
  induction n with
  | zero =>
    rw [show tpow v 0 = (fun _ => 1) by funext; simp, Nat.cast_zero, zero_mul]
    exact unit t
  | succ n ih =>
    let e := (Fin.consEquiv (fun _ : Fin (n+1) => X)).symm
    have eq : tpow v (n+1) = tmul v (tpow v n) ∘ e := by
      funext x
      exact Fin.prod_univ_succ _
    rw [eq, Nat.cast_succ, add_mul, one_mul, add_comm _ a]
    exact (h.prod ih).comap e
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Power ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S X Y I : Type} [Dist S] {L : Layout S X} {T : X → ℂ}
variable {p q r d : ℝ}
namespace ShortSupply
theorem congr (h : ShortSupply L T p r) {U : X → ℂ} (e : ∀ x, T x = U x) :
    ShortSupply L U p r := funext e ▸ h
theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p r : I → ℝ}
    (h : ∀ i ∈ s, ShortSupply L (T i) (p i) (r i)) :
    ShortSupply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply.short
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem sum [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, ShortSupply L (T i) p r) :
    ShortSupply L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold ShortSupply at h
  choose J fin U hc hu he using h
  refine ⟨Σ i, J i, inferInstance, fun a => U a.1 a.2, ?_, fun a => hu a.1 a.2, ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ ∑ _i : I, (2:ℝ)^r := Finset.sum_le_sum (fun i _ => hc i)
      _ = (Fintype.card I : ℝ) * _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits _) (by positivity)
  · funext x
    simp only [Fintype.sum_sigma, he, Finset.sum_apply]
theorem format [Finite X] (L : Layout S X) (T : X → ℂ) :
    ShortSupply L T 0 (bits X) := by
  classical
  let := Fintype.ofFinite X
  let U (i x : X) := T i * (if x = i then (1 : ℂ) else 0)
  refine ⟨X, inferInstance, U, card_le_rpow_bits _, ?_, ?_⟩
  · exact fun i => ((L.pure_const (T i)).mul
      (Layout.pure_eq L.local_id (L.local_const L i))).supply
  · funext x; simp [U]
theorem pow_add [Finite X] {m n : ℕ}
    (h : ShortSupply (L.pow m) (tpow T m) p r)
    (k : ShortSupply (L.pow n) (tpow T n) q d) :
    ShortSupply (L.pow (m+n)) (tpow T (m+n)) (p+q) (r+d) := by
  have hf : (L.pow (m+n)).Local (L.pow m) (fun x i => x (Fin.castAdd n i)) :=
    fun _ _ _ e i => e _
  have hg : (L.pow (m+n)).Local (L.pow n) (fun x i => x (Fin.natAdd m i)) :=
    fun _ _ _ e i => e _
  exact ((h.pull hf).mul (k.pull hg)).congr
    (fun x => (Fin.prod_univ_add (fun i => T (x i))).symm)
theorem pow_mul [Finite X] {m n : ℕ}
    (h : ShortSupply ((L.pow n).pow m) (tpow (tpow T n) m) p r) :
    ShortSupply (L.pow (m*n)) (tpow T (m*n)) p r := by
  have hf : (L.pow (m*n)).Local ((L.pow n).pow m)
      (fun x i j => x (finProdFinEquiv (i,j))) :=
    fun _ _ _ e i j => e _
  refine (h.pull hf).congr (fun x => ?_)
  simpa only [Fintype.prod_prod_type,tpow_apply] using
    (finProdFinEquiv.prod_comp (fun i => T (x i)))
end ShortSupply
public def Rate (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, ShortSupply (L.pow n) (tpow T n) (p*n+c) (r*n+c)
theorem Rate.mono (h : Rate L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    Rate L T q d := by
  obtain ⟨c,h⟩ := h
  exact ⟨c, fun n => (h n).mono (by gcongr) (by gcongr)⟩
theorem shortSupply_initial [Finite X] (L : Layout S X) (T : X → ℂ)
    (p r : ℝ) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i < n,
      ShortSupply (L.pow i) (tpow T i) (p*i+c) (r*i+c) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc,h⟩ := ih
    let x := - (p*n)
    let y := bits (Fin n → X) - r*n
    let z := max c (max x y)
    have hcz : c ≤ z := le_max_left ..
    refine ⟨z,hc.trans hcz,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact (h i hi).mono (by gcongr) (by gcongr)
    · have hx : x ≤ z := le_max_of_le_right (le_max_left ..)
      have hy : y ≤ z := le_max_of_le_right (le_max_right ..)
      unfold x at hx
      unfold y at hy
      exact (ShortSupply.format ..).mono (by linarith) (by linarith)
theorem TP.rate [Finite X] (h : TP L T p) (ε : ℝ) (hε : 0 < ε) :
    Rate L T (p+ε) ε := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (h ε hε)
  obtain ⟨c,hc,h⟩ := shortSupply_initial L T (p+ε) ε n
  refine ⟨c,fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · exact h i hi
  · exact (hn i hi).mono (le_add_of_nonneg_right hc) (le_add_of_nonneg_right hc)
theorem TP.of_rate (h : ∀ ε : ℝ, 0 < ε → Rate L T (p+ε) ε) : TP L T p := by
  intro ε hε
  obtain ⟨c,h⟩ := h _ (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ)
      (Filter.eventually_ge_atTop (c / (ε/2)))] with n hn
  have hcn : c ≤ n * (ε/2) := (div_le_iff₀ (half_pos hε)).mp hn
  exact (h n).mono (by linarith) (by linarith)
theorem Rate.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : Rate (L.pow m) (tpow T m) (p*m) (r*m)) :
    Rate L T p r := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,_,k⟩ := shortSupply_initial L T p r m
  refine ⟨c+d,?_⟩
  intro n
  obtain ⟨a,b,hb,rfl⟩ : ∃ a b, b < m ∧ n = a*m + b :=
    ⟨_,_, Nat.mod_lt n hm, (Nat.div_add_mod' n m).symm⟩
  push_cast
  exact ((h a).pow_mul.pow_add (k b hb)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))
theorem TP.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : TP (L.pow m) (Tensor.tpow T m) (m * p)) : TP L T p := by
  refine TP.of_rate (fun ε hε => Rate.of_tpow hm ?_)
  exact (h.rate (ε * m) (by positivity)).mono (le_of_eq (by ring)) le_rfl
theorem ShortSupply.word [Finite X] [Fintype I]
    {Tp : I → X → ℂ} {p r c : I → ℝ}
    (h : ∀ i (n : ℕ),
      ShortSupply (L.pow n) (tpow (Tp i) n) (p i*n + c i) (r i*n + c i))
    {n : ℕ} (f : Fin n → I) :
    ShortSupply (L.pow n) (tpi fun j => Tp (f j))
      ((∑ j, p (f j)) + ∑ i, c i) ((∑ j, r (f j)) + ∑ i, c i) := by
  classical
  let V (i : I) (x : Fin n → X) := ∏ j : {j // f j = i}, Tp (f j.val) (x j)
  have hi (i : I) :
      ShortSupply (L.pow n) (V i)
        ((∑ j : {j // f j = i}, p (f j.val)) + c i)
        ((∑ j : {j // f j = i}, r (f j.val)) + c i) := by
    let m := Fintype.card {j // f j = i}
    let e : Fin m ≃ {j // f j = i} := (Fintype.equivFin _).symm
    have ha : (L.pow n).Local (L.pow m) (fun x j => x (e j)) :=
      fun _ _ _ k j => k _
    have hz (d : I → ℝ) : ∑ j : {j // f j = i}, d (f j.val) = d i*m := by
      simp [show ∀ j : {j // f j = i}, f j.val = i from Subtype.property, m, mul_comm]
    rw [hz,hz]
    exact ((h i m).pull ha).congr (fun x =>
      Fintype.prod_equiv e _ _ (fun j => by rw [(e j).property]))
  have z := ShortSupply.prod (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => p (f j)),
      Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => r (f j))] at z
  exact z.congr (fun x => Fintype.prod_fiberwise f (fun j => Tp (f j) (x j)))
theorem Rate.sum [Finite X] [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, Rate L (T i) p r) :
    Rate L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold Rate at h
  obtain ⟨c,h⟩ := Classical.axiomOfChoice h
  refine ⟨∑ i, c i, fun n => ?_⟩
  have hw (f : Fin n → I) :
      ShortSupply (L.pow n) (tpi fun j => T (f j)) (p*n + ∑ i, c i) (r*n + ∑ i, c i) := by
    simpa [mul_comm] using
      ShortSupply.word (p := fun _ => p) (r := fun _ => r) (c := c) h f
  have hz := ShortSupply.sum hw
  rw [bits_fun, Nat.card_fin] at hz
  exact (hz.mono le_rfl (le_of_eq (by ring))).congr
    (fun x => (Fintype.prod_sum (fun j i => T i (x j))).symm)
theorem tp_of_blocks [Finite X]
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → ℂ),
        0 < n ∧ bits I ≤ ε * n ∧
        (∀ i, TP (L.pow n) (U i) ((p+ε)*n)) ∧
        (∀ x, tpow T n x = ∑ i, U i x)) :
    TP L T p := by
  refine TP.of_rate (fun ε hε => ?_)
  obtain ⟨n,I,inst,U,hn,hI,hu,e⟩ := h _ (half_pos hε)
  refine Rate.of_tpow hn ?_
  rw [funext e]
  exact (Rate.sum (fun i => (hu i).rate (ε/2*n) (by positivity))).mono
    (le_of_eq (by ring)) (by linarith)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Sums ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {I : Type} {n : ℕ}
public def wordType (f : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Nat.card {j // f j = i}, Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective)⟩
theorem perm_of_wordType_eq {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, g (e j) = f j := by
  classical
  have hc (i : I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_, Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩
open Filter in
theorem eventually_poly_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (↑(n+1 : ℕ) : ℝ)^k ≤ (2:ℝ)^(ε*n) := by
  let r := (2:ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hr0 : 0 < r := zero_lt_one.trans hr
  have he : ∀ᶠ m : ℕ in atTop, (m:ℝ)^k / r^m ≤ 1/r :=
    (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
  have h := (div_le_iff₀ (pow_pos hr0 (n+1))).mp hn
  rwa [pow_succ', ← mul_assoc, one_div, inv_mul_cancel₀ hr0.ne', one_mul,
       show r = (2:ℝ)^ε from rfl, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h
open Filter in
theorem eventually_bits_types (I : Type) [Finite I] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, bits (I → Fin (n+1)) ≤ ε*n := by
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
  rw [bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hn
theorem bits_wordType_fiber [Fintype I] (f : Fin n → I)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1) :
    bits {g // wordType g = wordType f} ≤ ∑ j, ℓ (f j) := by
  classical
  let len (g : Fin n → I) := ∑ j, ℓ (g j)
  let W (g : Fin n → I) := (2:ℝ)^(-len g)
  have hw : ∑ g, W g ≤ 1 := by
    calc
      _ = ∑ g : Fin n → I, ∏ j, (2:ℝ)^(-ℓ (g j)) := by
        simp only [W,len, ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), Finset.sum_neg_distrib]
      _ = (∑ i, (2:ℝ)^(-ℓ i))^n := by
        simpa using (Fintype.prod_sum (fun (_ : Fin n) i => (2:ℝ)^(-ℓ i))).symm
      _ ≤ _ := pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hℓ
  let weight (a : I → Fin (n+1)) := ∑ g : {g // wordType g = a}, W g
  have ha : weight (wordType f) ≤ 1 := by
    have hsum : ∑ a, weight a ≤ 1 :=
      (Fintype.sum_fiberwise wordType W).trans_le hw
    have hnon (a) : 0 ≤ weight a :=
      Finset.sum_nonneg (fun _ _ => by unfold W; positivity)
    exact (Finset.single_le_sum (fun a _ => hnon a) (Finset.mem_univ _)).trans hsum
  have eq (g : {g // wordType g = wordType f}) : W g = W f := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq g.property
    have : len g = len f := Fintype.sum_equiv e _ _ (fun j => congrArg ℓ (he j).symm)
    simp only [W,this]
  simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  dsimp only [W,len] at ha
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at ha
  have : Nonempty {g // wordType g = wordType f} := ⟨⟨f,rfl⟩⟩
  rw [bits_le_iff]
  simpa using (div_le_iff₀ (by positivity)).mp ha
variable {S X : Type} [Dist S] {L : Layout S X}
omit [Dist S] in
theorem res_of_wordType_eq [Finite X] {f g : Fin n → I} (h : wordType f = wordType g)
    (L : Layout S X) (T : I → X → ℂ) :
    (L.pow n).Res (tpi fun j => T (f j)) (L.pow n) (tpi fun j => T (g j)) := by
  obtain ⟨e,he⟩ := perm_of_wordType_eq h
  have ha : (L.pow n).Local (L.pow n) (fun x j => x (e j)) := fun _ _ _ h j => h _
  have eq : (fun x => tpi (fun j => T (f j)) (fun j => x (e j))) =
      tpi (fun j => T (g j)) := by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.res_pull _ ha
variable [Finite X] {w p q : ℝ}
theorem tp_sum_length [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1)
    (h : ∀ i, TP L (T i) (p - w * ℓ i)) :
    TP L (fun x => ∑ i, T i x) p := by
  classical
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n,hn,hcard⟩ :=
    ((Filter.eventually_gt_atTop 0).and (eventually_bits_types I hε)).exists
  let U (f : Fin n → I) := tpi (fun j => T (f j))
  let V (a : I → Fin (n+1)) (x : Fin n → X) :=
    ∑ f : {f // wordType f = a}, U f x
  refine ⟨n, I → Fin (n+1), inferInstance, V, hn, hcard, ?_, ?_⟩
  · intro a
    rcases isEmpty_or_nonempty {f // wordType f = a} with he | hne
    · exact (TP.zero _ _).congr (fun x => by simp [V])
    obtain ⟨⟨f,rfl⟩⟩ := hne
    have hu := TP.tpi (fun j => h (f j))
    have hw' : Width ((L.pow n).supp ∪ (L.pow n).supp) w :=
      hw.subset (Set.union_subset (L.supp_pow n) (L.supp_pow n))
    have hv := hu.sum_res hw' (fun g : {g // wordType g = wordType f} =>
      res_of_wordType_eq g.property.symm L T)
    refine hv.mono ?_
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (bits_wordType_fiber f ℓ hℓ) hw.nonneg,
                   mul_nonneg hε.le (Nat.cast_nonneg n)]
  · intro x
    exact (Fintype.prod_sum (fun j i => T i (x j))).trans
      (Fintype.sum_fiberwise wordType (fun f => U f x)).symm
theorem TP.sum [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i, TP L (T i) p) :
    TP L (fun x => ∑ i, T i x) (p + w * bits I) := by
  refine tp_sum_length hw (fun _ => bits I) ?_ (fun i => (h i).mono (by linarith))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _)
theorem TP.sum_sharp [Fintype I] {T : I → X → ℂ} {p : I → ℝ}
    (hw : Width L.supp w) (hw0 : 0 < w)
    (h : ∀ i, TP L (T i) (p i))
    (hq : ∑ i, (2:ℝ)^(p i/w) ≤ (2:ℝ)^(q/w)) :
    TP L (fun x => ∑ i, T i x) q := by
  refine tp_sum_length hw (fun i => q/w - p i/w) ?_ (fun i => (h i).mono ?_)
  · simp only [neg_sub, Real.rpow_sub (by norm_num : (0:ℝ)<2), ← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hq
  · exact le_of_eq (by field_simp; ring)
theorem TP.sum_finset {s : Finset I} {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i ∈ s, TP L (T i) p) :
    TP L (fun x => ∑ i ∈ s, T i x) (p + w * Real.logb 2 s.card) := by
  have h' := TP.sum hw (fun i : s => h i i.property)
  rw [bits_eq, Fintype.card_coe] at h'
  exact h'.congr (fun x =>
    (s.sum_subtype (p := (· ∈ s)) (fun _ => Iff.rfl) (fun i => T i x)).symm)
theorem TP.add {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T + U) (max p q + w) := by
  let V (i : Bool) := if i then T else U
  have hv : ∀ i, TP L (V i) (max p q) := by
    intro i
    cases i
    · exact k.mono (le_max_right ..)
    · exact h.mono (le_max_left ..)
  have z := TP.sum hw hv
  rw [bits_bool,mul_one] at z
  exact z.congr (fun x => by simp [V])
theorem TP.neg {T : X → ℂ} (h : TP L T p) : TP L (-T) p := by
  simpa using h.smul (-1)
theorem TP.sub {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T - U) (max p q + w) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg hw
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor
variable {S X Y : Type} [Fintype X] [Fintype Y]
public def SignExpansion (L : Layout S X) (n : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (f : I → X → ℂ),
    ∃ c : Fin n → ℤ, ∃ d : Fin n → X → ℤ,
      (∀ x, ∑ j, c j * d j x = 1) ∧
      ∀ j, L.Pure (d j) ∧
        ∑ i, ‖∑ x, d j x * f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2
variable {I : Type} [Fintype I]
omit [Fintype X] in
private theorem tintSign (f : I → X → ℂ) (s : Finset X) :
    ∃ σ : X → ℤ, (∀ x, σ x = 1 ∨ σ x = -1) ∧
      ∑ i, ‖∑ x ∈ s, σ x * f i x‖ ^ 2 ≤ ∑ i, ∑ x ∈ s, ‖f i x‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨σ, hσ, h⟩ := ih
    let z (i) := ∑ y ∈ s, σ y * f i y
    obtain ⟨e, he, h'⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
        ∑ i, ‖z i + e * f i x‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 + ∑ i, ‖f i x‖ ^ 2 := by
      by_contra! bad
      have p := bad 1 (Or.inl rfl)
      have m := bad (-1) (Or.inr rfl)
      simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul, ← sub_eq_add_neg] at p m
      have a := Finset.sum_congr (s₁ := Finset.univ) rfl
        (fun i _ => parallelogram_law_with_norm ℂ (z i) (f i x))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at a
      linarith only [p, m, a]
    let τ (y) := if y = x then e else σ y
    refine ⟨τ, fun y => ?_, ?_⟩
    · unfold τ; split
      · exact he
      · exact hσ y
    have t (i) : ∑ y ∈ insert x s, τ y * f i y = z i + e * f i x := by
      rw [Finset.sum_insert hx, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun y hy => ?_
        have : y ≠ x := by rintro rfl; exact hx hy
        simp [τ, this]
      · simp [τ]
    simp only [t, Finset.sum_insert hx, Finset.sum_add_distrib]
    rw [add_comm]
    exact h'.trans (add_le_add_left h _)
private theorem tintMask [DecidableEq X] (f : I → X → ℂ)
    (n : ℕ) (s : Finset X) (hs : s.card < 2 ^ n) :
    ∃ c : Fin n → ℤ, ∃ d : Fin n → X → ℤ,
      (∀ x, ∑ j, c j * d j x = if x ∈ s then 1 else 0) ∧
      ∀ j, ∑ i, ‖∑ x, d j x * f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  induction n generalizing s with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff, Finset.card_eq_zero] at hs
    exact ⟨0, 0, by simp [hs], fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨σ, hσ, h⟩ := tintSign f s
    let d₀ (x) := if x ∈ s then σ x else 0
    obtain ⟨e, t, ht, ht'⟩ : ∃ (e : ℤ) (t : Finset X), t.card < 2 ^ n ∧ ∀ x,
        e * d₀ x + 2 * (if x ∈ t then 1 else 0) = (if x ∈ s then 1 else 0) := by
      rw [pow_succ] at hs
      have a := Finset.card_filter_add_card_filter_not (s := s) (fun x => σ x = 1)
      by_cases b : (s.filter fun x => σ x = 1).card < 2 ^ n
      · refine ⟨-1, _, b, fun x => ?_⟩
        by_cases hx : x ∈ s <;> rcases hσ x with u|u <;> simp [d₀, hx, u]
      refine ⟨1, s.filter fun x => ¬ σ x = 1, by omega, fun x => ?_⟩
      by_cases hx : x ∈ s <;> rcases hσ x with u|u <;> simp [d₀, hx, u]
    obtain ⟨c, d, hc, hd⟩ := ih t ht
    refine ⟨Fin.cons e (fun j => 2 * c j), Fin.cons d₀ d, fun x => ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum, hc, ht']
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]
        have a (i) : ∑ x, d₀ x * f i x = ∑ x ∈ s, σ x * f i x := by
          simp [d₀, apply_ite Int.cast, ite_mul]
        simp only [a]
        refine h.trans (Finset.sum_le_sum fun i _ => ?_)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => sq_nonneg _
      · simpa only [Fin.cons_succ] using hd j
theorem tint_atom (s : S) (n) (h : Fintype.card X < 2 ^ n) :
    SignExpansion (Layout.atom s X) n := by
  classical
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := tintMask f n Finset.univ h
  exact ⟨c, d, by simpa using hc, fun j => ⟨(Layout.at_atom s _).pure, hd j⟩⟩
variable {L : Layout S X} {M : Layout S Y}
theorem SignExpansion.prod {a b} (h : SignExpansion L a) (k : SignExpansion M b) :
    SignExpansion (L.prod M) (b * a) := by
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := k (I × X) (fun z y => f z.1 (z.2, y))
  let g (j) (i) (x) := ∑ y, d j y * f i (x, y)
  choose u v hu hv using (fun j => h I (g j))
  let C (p : Fin b × Fin a) := c p.1 * u p.1 p.2
  let D (p : Fin b × Fin a) := tmul (v p.1 p.2) (d p.1)
  let e := finProdFinEquiv (m := b) (n := a)
  refine ⟨(fun j => C (e.symm j)), (fun j => D (e.symm j)), ?_, ?_⟩
  · rintro ⟨x, y⟩
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have row (m n) : C (m, n) * D (m, n) (x, y) =
        (c m * d m y) * (u m n * v m n x) := by
      unfold C D tmul
      ring
    simp_rw [row, ← Finset.mul_sum, hu, mul_one]
    exact hc y
  · intro j
    dsimp only
    rcases e.symm j with ⟨m, n⟩
    refine ⟨(hv m n).1.tmul (hd m).1, ?_⟩
    have row (i) : ∑ z, D (m, n) z * f i z = ∑ x, v m n x * g m i x := by
      rw [Fintype.sum_prod_type]
      simp [D, g, Int.cast_mul, mul_assoc, Finset.mul_sum]
    simp_rw [row, Fintype.sum_prod_type]
    refine (hv m n).2.trans ?_
    simpa only [Fintype.sum_prod_type] using (hd m).2
theorem SignExpansion.pull {b} (k : SignExpansion M b) (e : X ≃ Y) (he : L.Local M e) :
    SignExpansion L b := by
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := k I (fun i y => f i (e.symm y))
  refine ⟨c, fun j x => d j (e x), fun x => hc _, fun j => ⟨(hd j).1.pull he, ?_⟩⟩
  simpa only [← e.sum_comp, Equiv.symm_apply_apply] using (hd j).2
theorem tint_subsingleton [Subsingleton X] : SignExpansion L 1 := by
  intro I _ f
  refine ⟨fun _ => 1, fun _ _ => 1, by simp, fun j => ⟨L.pure_const _, ?_⟩⟩
  rcases isEmpty_or_nonempty X with _|_
  · simp
  · let : Unique X := {default := Classical.ofNonempty, uniq := fun _ => Subsingleton.elim ..}
    simp
theorem tint_pi {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I]
    (D : ∀ i, Layout S (A i)) {b} (h : ∀ i, SignExpansion (D i) b) :
    SignExpansion (Layout.pi D) (b ^ Fintype.card I) := by
  generalize hn : Fintype.card I = n
  induction n generalizing I with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    rw [pow_zero]
    exact tint_subsingleton
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    have hc : Fintype.card {j // j ≠ i} = n := by
      change Fintype.card {j // ¬ j = i} = n
      rw [Fintype.card_subtype_compl, hn]
      simp
    apply ((h i).prod (ih (fun j : {j // j ≠ i} => D j.val) (fun j => h _) hc)).pull
      (Equiv.piSplitAt i A)
    exact fun _ _ _ e => ⟨e i, fun j => e j.val⟩
theorem tint [Fintype S] [Nonempty X] (L : Layout S X) (n) (h : Fintype.card X < 2 ^ n) :
    SignExpansion L (n ^ Fintype.card S) := by
  classical
  let (s : S) := Fintype.ofFinite (L.Leg s)
  have h' (s) : Fintype.card (L.Leg s) < 2 ^ n :=
    lt_of_le_of_lt (Fintype.card_le_of_surjective _ (L.coord_surjective s)) h
  exact (tint_pi _ (fun s => tint_atom s n (h' s))).pull L.legEquiv L.local_legEquiv
variable {K : Type} [Field K] [Fintype S]
theorem mask_pow {m : X → K} (hm : L.Pure m) (n : ℕ) :
    ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ (n+1) ^ Fintype.card X ∧
    ∃ c : B → K, ∃ mask : B → (Fin n → X) → ℤ,
      (∀ z, tpow m n z = ∑ i, c i * mask i z) ∧
      (∀ i, (L.pow n).Pure (mask i)) ∧
      (∀ i z, mask i z = 0 ∨ mask i z = 1) := by
  classical
  obtain ⟨r, f, hf, h⟩ := hm.factor Finset.univ (by simp)
  let g (z : Fin n → X) (s : S) := ∏ j, f s (z j)
  have hpow (z) : tpow m n z = r ^ n * ∏ s, g z s := by
    rw [tpow_apply]
    simp_rw [h]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_comm]
  let B : Type := Set.range g
  let := Fintype.ofFinite B
  let hit (z) : B := ⟨g z, z, rfl⟩
  let mask (i : B) (z) : ℤ := if i = hit z then 1 else 0
  refine ⟨B, inferInstance, ?_, fun i => r ^ n * ∏ s, i.val s, mask, fun z => ?_,
    fun i => ?_, by intros; unfold mask; split <;> simp⟩
  · choose p hp using (fun i : B => i.property)
    have inj : Function.Injective (fun i => wordType (p i)) := by
      intro i j e
      obtain ⟨σ, hσ⟩ := perm_of_wordType_eq e
      apply Subtype.ext
      rw [← hp, ← hp]
      funext s
      exact Fintype.prod_equiv σ _ _ fun k => congrArg (f s) (hσ k).symm
    simpa using Fintype.card_le_of_injective _ inj
  · rw [hpow, Finset.sum_eq_single_of_mem (hit z) (Finset.mem_univ _) (by
      intro i _ hi
      simp [mask, hi])]
    simp [mask, hit]
  · let gate (s : S) (z) : ℤ := if i.val s = g z s then 1 else 0
    refine ⟨Finset.univ, 1, gate, ?_, fun z => ?_⟩
    · intro s x y e
      have hxy : g x s = g y s := Finset.prod_congr rfl fun j _ => hf s _ _ (e j)
      simp [gate, hxy]
    · rw [one_mul]
      unfold mask
      split
      · next he => subst i; simp [gate, hit]
      · next hne =>
        have hneq : ¬ ∀ s, i.val s = g z s := fun e => hne (Subtype.ext (funext e))
        obtain ⟨s, hs⟩ := not_forall.mp hneq
        exact (Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)).symm
private theorem tint_pow [Nonempty X] (L : Layout S X) (n : ℕ) :
    SignExpansion (L.pow n) ((n + 1) ^ (Fintype.card X * Fintype.card S)) := by
  rw [pow_mul]
  apply tint
  rw [Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ 2 ^ (Fintype.card X * n) := by rw [pow_mul]; gcongr; exact Nat.lt_two_pow_self.le
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide)
      rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, add_comm _ 1, add_comm n 1]
      exact_mod_cast one_add_mul_le_pow (a := (n : ℤ)) (by omega) (Fintype.card X)
theorem benign_power [Nonempty X] {m : X × Y → K}
    (hm : (L.prod M).Pure m) (n : ℕ) (f : I → (Fin n → X) → ℂ) :
    ∃ (J : Type) (_ : Fintype J),
      Fintype.card J ≤ (n + 1) ^ (Fintype.card (X × Y) + Fintype.card X * Fintype.card S) ∧
      ∃ (c : J → K) (d : J → (Fin n → X) × (Fin n → Y) → ℤ),
        (∀ x y, ∏ j, m (x j, y j) = ∑ b, c b * d b (x, y)) ∧
        ∀ b, ((L.pow n).prod (M.pow n)).Pure (d b) ∧
          ∑ i, ∑ y, ‖∑ x, f i x * d b (x, y)‖ ^ 2 ≤
            Fintype.card (Fin n → Y) * ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  obtain ⟨B, tB, hB, r, mask, hmask, hpur, hd⟩ := mask_pow hm n
  let g (b : B) (z : I × (Fin n → Y)) (x) :=
    f z.1 x * mask b (fun j => (x j, z.2 j))
  choose c d hc h using (fun b => tint_pow L n _ (g b))
  let J := B × Fin ((n + 1) ^ (Fintype.card X * Fintype.card S))
  let D (a : J) (z : (Fin n → X) × (Fin n → Y)) :=
    d a.1 a.2 z.1 * mask a.1 (fun j => (z.1 j, z.2 j))
  refine ⟨J, inferInstance, ?_, (fun a => r a.1 * c a.1 a.2), D,
    fun x y => ?_, fun a => ⟨?_, ?_⟩⟩
  · simpa [J, pow_add] using Nat.mul_le_mul_right
      ((n+1) ^ (Fintype.card X * Fintype.card S)) hB
  · rw [Fintype.sum_prod_type]
    refine (hmask (fun j => (x j, y j))).trans (Finset.sum_congr rfl fun b _ => ?_)
    have one : (1 : K) = ↑(∑ t, c b t * d b t x) := by rw [hc, Int.cast_one]
    rw [← mul_one (r b), one, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [D, Int.cast_mul, mul_assoc]
  · exact ((h a.1 a.2).1.pull ((L.pow n).local_fst (M.pow n))).mul
      ((hpur a.1).pull (fun s _ _ e j => ⟨e.1 j, e.2 j⟩))
  · have act (i y x) : f i x * D a (x, y) = d a.1 a.2 x * g a.1 (i, y) x := by
      simp only [D, g, Int.cast_mul]; ring
    simp_rw [act]
    have cost := (h a.1 a.2).2
    simp only [Fintype.sum_prod_type] at cost
    refine cost.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun y _ =>
      (show ∑ x, ‖g a.1 (i, y) x‖ ^ 2 ≤ ∑ x, ‖f i x‖ ^ 2 from
        Finset.sum_le_sum fun x _ => ?_)).trans (by simp)
    rcases hd a.1 (fun j => (x j, y j)) with e|e
    · simp [g, e]
    · simp [g, e]
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Symmetric ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {I K : Type} {n : ℕ}
public def IsSymmetric (T : (Fin n → I) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), T (w ∘ σ) = T w
theorem isSymmetric_tpow [CommMonoid K] (x : I → K) (n : ℕ) :
    IsSymmetric (tpow x n) :=
  fun σ w => Equiv.prod_comp σ (x ∘ w)
theorem IsSymmetric.factor [Nonempty K] {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    ∃ f, T = f ∘ wordType := by
  apply (Function.factorsThrough_iff T).mp
  intro w w' h
  obtain ⟨σ, hσ⟩ := perm_of_wordType_eq h
  have : w = w' ∘ σ := (funext hσ).symm
  rw [this]
  exact hT σ w'
section Linear
variable [Field K]
public def symmetricSpace (I K : Type) (n : ℕ) [Field K] :
    Submodule K ((Fin n → I) → K) where
  carrier := {T | IsSymmetric T}
  zero_mem' _ _ := rfl
  add_mem' hf hg σ w := congrArg₂ (· + ·) (hf σ w) (hg σ w)
  smul_mem' c _ hf σ w := congrArg (c • ·) (hf σ w)
theorem span_le_symmetricSpace {A : Set ((Fin n → I) → K)} (hA : ∀ T ∈ A, IsSymmetric T) :
    Submodule.span K A ≤ symmetricSpace I K n :=
  Submodule.span_le.mpr fun T => hA T
theorem finrank_symmetricSpace_le [Finite I] :
    Module.finrank K (symmetricSpace I K n) ≤ (n + 1)^Nat.card I := by
  let L := LinearMap.funLeft K K (@wordType I n)
  have h : symmetricSpace I K n ≤ LinearMap.range L := by
    intro T hT
    obtain ⟨f, rfl⟩ := IsSymmetric.factor hT
    exact ⟨f, rfl⟩
  apply (Submodule.finrank_mono h).trans
  apply L.finrank_range_le.trans
  classical
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]
theorem compress_span [Finite I] {A : Set ((Fin n → I) → K)}
    (hA : ∀ T ∈ A, IsSymmetric T) {U} (hU : U ∈ Submodule.span K A) :
    ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
      k ≤ (n + 1)^Nat.card I ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  obtain ⟨T, hT, h, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K A
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K (v := T) (x := U)).mp (h.symm ▸ hU)
  refine ⟨_, T, c, ?_, hT, hc.symm⟩
  exact (Submodule.finrank_mono (span_le_symmetricSpace hA)).trans finrank_symmetricSpace_le
open MvPolynomial
theorem IsSymmetric.mem_span_tpow [Finite I] [Infinite K]
    {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    T ∈ Submodule.span K (Set.range fun x => tpow x n) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨f, rfl⟩ := hT.factor
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  let H := I → Fin (n+1)
  let e (h : H) (w) : K := if h = wordType w then 1 else 0
  have formula (g : H → K) :
      φ (g ∘ wordType) = ∑ h, φ (e h) * g h := by
    rw [show g ∘ wordType = ∑ h, g h • e h by ext; simp [e, H], map_sum]
    simp [mul_comm]
  let d (h : H) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => h i
  have inj : Function.Injective d := by
    intro h h' he
    exact _root_.funext fun i =>
      Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective he) i)
  have eq : ∑ h, monomial (d h) (φ (e h)) = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, eval_monomial, map_zero]
    rw [← formula (fun h => (d h).prod (fun i j => x i ^ j))]
    apply (Submodule.mem_dualAnnihilator φ).mp hφ
    refine Submodule.subset_span ⟨x, ?_⟩
    funext w
    simp only [tpow_apply, Function.comp_apply]
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simpa [d, wordType, Nat.card_eq_fintype_card] using (Fintype.prod_fiberwise' w x).symm
  rw [formula]
  apply Finset.sum_eq_zero
  intro h _
  have hz : φ (e h) = 0 := by
    simpa [MvPolynomial.coeff_sum, coeff_monomial, inj.eq_iff, H] using congrArg (fun p : MvPolynomial I K => p.coeff (d h)) eq
  rw [hz, zero_mul]
end Linear
open Filter
variable [Finite I]
theorem eventually_compress [Field K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set ((Fin n → I) → K)),
      (∀ T ∈ A, IsSymmetric T) → ∀ U ∈ Submodule.span K A,
      ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
        bits (Fin k) ≤ ε*n ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  filter_upwards [eventually_poly_le (Nat.card I) hε] with n hn
  intro A hA U hU
  obtain ⟨k, T, c, hk, hT, heq⟩ := compress_span hA hU
  refine ⟨k, T, c, ?_, hT, heq⟩
  rcases isEmpty_or_nonempty (Fin k) with h | h
  · rw [bits_subsingleton]
    positivity
  · rw [bits_le_iff, Fintype.card_fin]
    apply le_trans _ hn
    exact_mod_cast hk
variable {S : Type} [Dist S]
theorem eventually_tp_span {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Type) [Finite X] (L : Layout S X), Width L.supp w →
      ∀ (f : ((Fin n → I) → ℂ) →ₗ[ℂ] (X → ℂ)) (p : ℝ) (A : Set ((Fin n → I) → ℂ)),
      (∀ T ∈ A, IsSymmetric T) → (∀ T ∈ A, TP L (f T) p) →
      ∀ U ∈ Submodule.span ℂ A, TP L (f U) (p + ε*n) := by
  filter_upwards [eventually_compress (I := I) (K := ℂ)
    (show 0 < ε / (w+1) by positivity)] with n hn
  intro X _ L hL f p A hsym hA U hU
  obtain ⟨k, T, c, hk, hT, rfl⟩ := hn A hsym U hU
  rw [map_sum]
  refine ((TP.sum hL fun i => (hA _ (hT i)).smul (c i)).mono ?_).congr ?_
  · gcongr 1
    calc
      w * bits (Fin k) ≤ (w+1) * (ε / (w+1) * n) :=
        mul_le_mul (by linarith) hk (bits_nonneg _) (by linarith)
      _ = ε * n := by field_simp
  · simp
theorem TP.of_mem_zcl {L : Layout S I} {p : ℝ}
    {A : Set (I → ℂ)} (hA : ∀ T ∈ A, TP L T p)
    {U} (hU : U ∈ zcl A) :
    TP L U p := by
  let := Fintype.ofFinite I
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n, hn, h⟩ :=
    ((eventually_gt_atTop 0).and (eventually_compress (I := I) (K := ℂ) hε)).exists
  obtain ⟨k, T, c, hk, hT, heq⟩ :=
    h _ (by rintro _ ⟨x, -, rfl⟩; exact isSymmetric_tpow x n) _ (tpow_mem_span_of_zcl hU n)
  refine ⟨n, Fin k, inferInstance, fun i => c i • T i, hn, hk, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx, he⟩ := hT i
    beta_reduce
    rw [← he]
    refine (((hA x hx).tpow n).smul (c i)).mono ?_
    rw [mul_comm]
    gcongr
    exact le_add_of_nonneg_right hε.le
  · intro x
    rw [heq, Finset.sum_apply]
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Width ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S X Y I J : Type}
variable [PseudoMetricSpace S]
open scoped Classical
theorem TP.shared_of_subset [Finite I] [Finite J] [Nonempty J] [Finite X]
    {f : I → S} {g : J → S} {p : ℝ}
    (h : TP (Layout.shared f X) (shared I X ℂ) p) (hs : Set.range g ⊆ Set.range f) :
    TP (Layout.shared g X) (shared J X ℂ) p := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply h.res
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : ℂ) else 0)
theorem TP.shared_of_injective [Finite I] [Finite Y] {f : I → S} {p : ℝ}
    (h : TP (Layout.shared f Y) (shared I Y ℂ) p) (e : X ↪ Y) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  exact (h.pull hf).congr (by intro; simp [shared])
theorem TP.shared_of_block [Finite I] [Finite X] {f : I → S} {p : ℝ} {m : ℕ} (hm : 0 < m)
    (h : TP (Layout.shared f (Fin m → X)) (shared I (Fin m → X) ℂ) (m*p)) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : ((Layout.shared f X).pow m).Local (Layout.shared f (Fin m → X))
      (fun a i j => a j i) :=
    fun _ _ _ g i t => funext fun j => g j i t
  refine TP.of_tpow hm ((h.pull hf).congr (fun x => ?_))
  simp only [shared, tpow_apply, funext_iff]
  rw [Finset.prod_boole]
  congr 1
  simp only [Finset.mem_univ, forall_const]
  grind
theorem width_range [Finite I] {f : I → S} {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ X : Type, [Finite X] →
      TP (Layout.shared f X) (shared I X ℂ) (p * bits X)) :
    Width (Set.range f) p where
  nonneg := hp
  tp {J} _ g hg X _ := by
    rcases isEmpty_or_nonempty J with e|e
    · exact ((TP.const _ 1).congr (by simp [shared])).mono
        (mul_nonneg hp (bits_nonneg X))
    · exact (h X).shared_of_subset (by rintro _ ⟨j,rfl⟩; exact hg j)
theorem width_empty : Width (∅ : Set S) 0 := by
  exact (width_range (f := Empty.elim (C := S)) le_rfl
    (by intro X _; rw [zero_mul]; exact (TP.const _ 1).congr (by simp [shared]))).subset (Set.empty_subset _)
theorem TP.initial [Finite X] {L : Layout S X} (T : X → ℂ) (e : X → ℤ)
    (he : ∀ x, T x ≠ 0 → 0 ≤ e x) {p : ℝ}
    (h : ∀ z : ℂ, z ≠ 0 → TP L (fun x => T x * z ^ e x) p) :
    TP L (fun x => if e x = 0 then T x else 0) p := by
  let A := {u | TP L u p}
  let c (x : X) := Polynomial.C (T x) * Polynomial.X ^ (e x).toNat
  have H : TP L (fun x => (c x).eval 0) p := by
    apply TP.of_mem_zcl (A:=A) (fun _ a => a) (polynomialCurve_zero_mem_zcl c _)
    intro z hz
    apply (h z hz).congr
    intro x
    simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hx : T x = 0
    · simp [hx]
    rw [← zpow_natCast, Int.toNat_of_nonneg (he x hx)]
  refine H.congr (fun x => ?_)
  simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hx : T x = 0
  · simp [hx]
  split
  · rename_i h0; simp [h0]
  · have := he x hx
    rw [zero_pow (by omega), mul_zero]
namespace SharingCycle
variable {n q : ℕ}
public abbrev Label (q : ℕ) := Fin q × Fin q
public def atTime (x : Label q) (i : ℕ) : ℕ := x.1.val + i*x.2.val
public abbrev Track (n q : ℕ) := Fin ((n+2)*q)
public def packet (i : Fin n) (x : Label q) : Track n q :=
  ⟨atTime x (i.val+1), by
    unfold atTime
    calc
      _ < q + (n+1)*q := Nat.add_lt_add_of_lt_of_le x.1.isLt
        (Nat.mul_le_mul (by omega) x.2.isLt.le)
      _ = _ := by ring⟩
public abbrev Scene (n q : ℕ) := Fin (n+1) → Label q
public def valid (x : Scene n q) : Prop :=
  (x (Fin.last n)).2 = (x 0).2 ∧
  ∀ i : Fin n, packet i (x i.castSucc) = packet i (x i.succ)
theorem valid.sum {x : Scene n q} (h : valid x) :
    ∑ i, ((x i).2.val : ℤ) =
      atTime (x (Fin.last n)) (n+1) - (atTime (x 0) 0 : ℤ) := by
  let u (i : Fin (n+1)) : ℤ := atTime (x i) i.val
  let v (i : Fin (n+1)) : ℤ := atTime (x i) (i.val+1)
  have link (i : Fin n) : v i.castSucc = u i.succ :=
    congrArg (fun a : Track n q => (a.val : ℤ)) (h.2 i)
  have vel (i : Fin (n+1)) : ((x i).2.val : ℤ) = v i - u i := by
    unfold v u atTime
    push_cast
    ring
  change _ = v (Fin.last n) - u 0
  simp_rw [vel]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc v, Fin.sum_univ_succ u]
  simp_rw [link]
  ring
public def energy (x : Scene n q) : ℤ :=
  (∑ i, ((x i).2.val : ℤ)^2) +
    (2 * (x 0).2.val * (atTime (x 0) 0 : ℤ) + (n+1 : ℤ) * ((x 0).2.val : ℤ)^2) +
    (-2 * (x (Fin.last n)).2.val * (atTime (x (Fin.last n)) (n+1) : ℤ))
theorem valid.energy_eq {x : Scene n q} (h : valid x) :
    energy x = ∑ i, (((x i).2.val : ℤ) - (x 0).2.val)^2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h.sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold energy
  rw [h.1]
  push_cast
  ring
theorem valid.nonneg {x : Scene n q} (h : valid x) : 0 ≤ energy x := by
  rw [h.energy_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem zero_iff (x : Scene n q) : energy x = 0 ∧ valid x ↔ ∀ i j, x i = x j := by
  constructor
  · rintro ⟨e,h⟩
    have vel (i) : (x i).2 = (x 0).2 := by
      rw [h.energy_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at e
      have := e i (Finset.mem_univ _)
      rw [sq_eq_zero_iff, sub_eq_zero] at this
      exact Fin.ext (by exact_mod_cast this)
    have eq (i : Fin n) : x i.castSucc = x i.succ := by
      have hs := congrArg Fin.val (h.2 i)
      simp only [packet, atTime] at hs
      rw [vel i.castSucc, vel i.succ] at hs
      exact Prod.ext (Fin.ext (Nat.add_right_cancel hs))
        ((vel _).trans (vel _).symm)
    have eq0 (i) : x 0 = x i :=
      Fin.induction rfl (fun i e => e.trans (eq i)) i
    exact fun i j => (eq0 _).symm.trans (eq0 _)
  · intro g
    have h : valid x :=
      ⟨congrArg _ (g ..), fun i => congrArg _ (g ..)⟩
    refine ⟨?_,h⟩
    rw [h.energy_eq]
    exact Finset.sum_eq_zero fun i _ => by rw [g i 0]; simp
variable (f : Fin (n+1) → S)
theorem site (a : Label q → ℂ) (i : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => a (x i)) 0 := by
  apply Layout.At.tp (s := f i)
  exact fun _ _ h => congrArg _ (h i rfl)
theorem edge {A : Type} [Finite A] [DecidableEq A] (a : Label q → A) (i j : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => if a (x i) = a (x j) then 1 else 0)
      (dist (f i) (f j) * bits A) := by
  have hf : (Layout.shared f (Label q)).Local (Layout.wire (f i) (f j) A)
      (fun x => (a (x i), a (x j))) :=
    fun _ _ _ h => ⟨fun t => congrArg a (h i t), fun t => congrArg a (h j t)⟩
  refine ((tp_wire _ _ _).pull hf).congr (fun x => ?_)
  by_cases g : a (x i) = a (x j) <;> simp [wire,g]
public def path : ℝ := ∑ i : Fin n, dist (f i.castSucc) (f i.succ)
theorem price_mask :
    TP (Layout.shared f (Label q)) (fun x => if valid x then 1 else 0)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  rw [path, Finset.sum_mul]
  refine ((edge f Prod.snd (Fin.last n) 0).mul
    (TP.prod (fun i _ => edge f (packet i) i.castSucc i.succ))).congr ?_
  intro x
  rw [Finset.prod_boole]
  by_cases e : (x (Fin.last n)).2 = (x 0).2 <;> simp [valid,e]
theorem price_weight {z : ℂ} (hz : z ≠ 0) :
    TP (Layout.shared f (Label q)) (fun x => z ^ energy x) 0 := by
  have core (s : Finset (Fin (n+1))) : TP (Layout.shared f (Label q))
      (fun x => z ^ ∑ i ∈ s, ((x i).2.val : ℤ)^2) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zpow_zero]
      exact TP.const _ _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, zpow_add₀ hz]
      simpa using (site f (fun a => z ^ (a.2.val : ℤ)^2) i).mul ih
  have first := site f (q:=q)
    (fun a => z ^ (2 * a.2.val * (atTime a 0 : ℤ) + (n+1 : ℤ) * (a.2.val : ℤ)^2)) 0
  have last := site f (q:=q)
    (fun a => z ^ (-2 * a.2.val * (atTime a (n+1) : ℤ))) (Fin.last n)
  simpa only [energy, zpow_add₀ hz, add_zero] using ((core Finset.univ).mul first).mul last
theorem price :
    TP (Layout.shared f (Label q)) (shared _ _ _)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  refine (TP.initial (L:=Layout.shared f (Label q))
    (fun x => if valid x then 1 else 0) energy ?_ ?_).congr ?_
  · simpa using (fun x h => valid.nonneg (x:=x) h)
  · intro z hz
    simpa only [add_zero] using (price_mask f (q:=q)).mul (price_weight f hz)
  · intro x
    simp [shared, ← zero_iff, ite_and]
end SharingCycle
variable {n : ℕ}
public def semiPerim (f : Fin (n+1) → S) : ℝ :=
  ((∑ i : Fin n, dist (f i.castSucc) (f i.succ)) + dist (f (Fin.last n)) (f 0)) / 2
theorem semiPerim_nonneg (f : Fin (n+1) → S) : 0 ≤ semiPerim f :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg) (by norm_num)
open SharingCycle in
theorem width_polygon (f : Fin (n+1) → S) : Width (Set.range f) (semiPerim f) := by
  refine width_range (semiPerim_nonneg f) ?_
  intro X _
  rcases isEmpty_or_nonempty X with he|hne
  · exact (TP.zero _ _).congr (fun x => isEmptyElim (x 0))
  refine TP.of_forall_lt ?_
  intro p hp
  let d := path f * bits (Fin (n+2))
  let e := p - semiPerim f * bits X
  have he : 0 < e := sub_pos.mpr hp
  obtain ⟨k,hk⟩ := exists_nat_gt (max (d/(2*e)) 0)
  have hk0 : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) hk)
  have hd : d ≤ k*(2*e) := (div_le_iff₀ (by positivity : 0 < 2*e)).mp
    ((le_max_left (d/(2*e)) _).trans hk.le)
  let q := Nat.card (Fin k → X)
  have hbits : bits (Fin q) = k * bits X := by
    rw [← bits_congr (Finite.equivFin (Fin k → X)), bits_fun, Nat.card_fin]
  have htrack : bits (Track n q) = bits (Fin (n+2)) + k * bits X := by
    have hq : 0 < q := Nat.card_pos
    have : NeZero q := ⟨hq.ne'⟩
    exact (bits_congr (finProdFinEquiv.symm)).trans
      ((bits_prod _ _).trans (by rw [hbits]))
  refine TP.shared_of_block (m:=k+k) (by omega) ?_
  have eq : Nat.card (Fin (k+k) → X) = Nat.card (Label q) := by
    simp [Label, q, Nat.card_fun, pow_add]
  obtain ⟨g⟩ := Finite.card_eq.mp eq
  refine ((price f).shared_of_injective g.toEmbedding).mono ?_
  rw [hbits,htrack]
  push_cast
  unfold d e semiPerim path at hd
  unfold path
  linarith only [hd]
theorem exists_width {A : Set S} (h : A.Finite) : ∃ w, Width A w := by
  rcases A.eq_empty_or_nonempty with e | hne
  · exact e.symm ▸ ⟨_, width_empty⟩
  let := h.fintype
  have : Nonempty A := hne.to_subtype
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.card A ≠ 0 from Nat.card_pos.ne')
  let e := (Finite.equivFinOfCardEq hn).symm
  let f (i : Fin (n+1)) := (e i).val
  refine ⟨_, (width_polygon f).subset (fun a ha => ?_)⟩
  exact ⟨e.symm ⟨a,ha⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
theorem Layout.exists_width [Finite X] (L : Layout S X) : ∃ w, Width L.supp w :=
  Tensor.exists_width L.finite_supp
theorem width_singleton (a : S) : Width ({a} : Set S) 0 := by
  simpa [semiPerim] using width_polygon (n:=0) (fun _ => a)
theorem width_pair (a b : S) : Width ({a,b} : Set S) (dist a b) := by
  refine ((width_polygon (n:=1) ![a,b]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,dist_comm b]
theorem width_triangle (a b c : S) :
    Width ({a,b,c} : Set S) (perim3 a b c) := by
  refine ((width_polygon (n:=2) ![a,b,c]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,perim3,Fin.sum_univ_succ]
theorem width_quad (a b c d : S) :
    Width ({a,b,c,d} : Set S) ((dist a b + dist b c + dist c d + dist d a)/2) := by
  refine ((width_polygon (n:=3) ![a,b,c,d]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,Fin.sum_univ_succ,add_assoc]
theorem tp_triple (a b c : S) (X : Type) [Finite X] :
    TP (Layout.triple a b c X) (triple X ℂ) (perim3 a b c * bits X) := by
  have hf : (Layout.triple a b c X).Local (Layout.shared ![a,b,c] X)
      (fun x => ![x.1,x.2.1,x.2.2]) := by
    intro _ _ _ h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine (((width_triangle a b c).tp _ ?_ X).pull hf).congr ?_
  · intro i; fin_cases i <;> simp
  · intro x
    simp [triple,shared,Fin.forall_fin_succ]
    grind
variable {A B : Type}
public def Band (L : Layout S X) (s : S) (a : X → A) (p : ℝ) : Prop :=
  TP (L.prod (Layout.atom s A)) (fun u => if a u.1 = u.2 then 1 else 0) p
variable {L : Layout S X} {s : S} {a : X → A} {p q : ℝ}
theorem Layout.At.band [Finite X] [Finite A] (h : L.At s a) :
    Band L s a 0 :=
  (Layout.pure_eq (h.local_atom.comp (L.local_fst _)) (L.local_snd _)).tp
theorem Layout.At.band_send [Finite A] (h : L.At s a) (t : S) :
    Band L t a (dist s t * bits A) :=
  (tp_wire s t A).pull ((h.local_atom.comp (L.local_fst _)).prod (L.local_snd _))
namespace Band
theorem mono (h : Band L s a p) (hp : p ≤ q) : Band L s a q := TP.mono h hp
theorem congr (h : Band L s a p) {a' : X → A} (he : ∀ x, a x = a' x) :
    Band L s a' p := (funext he : a = a') ▸ h
theorem const [Finite X] [Finite A] (v : A) :
    Band L s (fun _ => v) 0 :=
  Layout.At.band (fun _ _ _ => rfl)
theorem pull [Finite X] [Finite A] (h : Band L s a p)
    {M : Layout S Y} {f : Y → X} (hf : M.Local L f) :
    Band M s (fun y => a (f y)) p :=
  TP.pull h ((hf.comp (M.local_fst _)).prod (M.local_snd _))
theorem send [Finite X] [Finite A] (h : Band L s a p) (t : S) :
    Band L t a (p + dist s t * bits A) := by
  rw [dist_comm]
  exact TP.move h t
theorem sub [Finite X] [Finite A] (h : Band L s a p)
    {U : X × A → ℂ} (g : TP (L.prod (Layout.atom s A)) U q) :
    TP L (fun x => U (x, a x)) (p+q) := by
  let := Fintype.ofFinite A
  exact (TP.mul h g).contract.congr (by simp)
theorem tp [Finite X] [Finite A] (h : Band L s a p) (f : A → ℂ) :
    TP L (fun x => f (a x)) p := by
  have hat : (L.prod (Layout.atom s A)).At s (fun u => f u.2) :=
    fun _ _ e => congrArg f (e.2 rfl)
  exact (h.sub hat.tp).mono (add_zero p).le
theorem tp_of_factors [Finite X] [Finite A] (h : Band L s a p)
    {T : X → ℂ} (hf : Function.FactorsThrough T a) :
    TP L T p := by
  obtain ⟨f,rfl⟩ := (Function.factorsThrough_iff T).mp hf
  exact h.tp f
theorem tp_any [Finite X] [Finite A] (h : Band L s a p)
    (ha : Function.Injective a) (T : X → ℂ) :
    TP L T p := h.tp_of_factors (fun _ _ e => congrArg T (ha e))
theorem map [Finite X] [Finite A] [Finite B] (h : Band L s a p) (f : A → B) :
    Band L s (fun x => f (a x)) p := by
  have hat : ((L.prod (Layout.atom s B)).prod (Layout.atom s A)).At s
      (fun u => if f u.2 = u.1.2 then (1:ℂ) else 0) := by
    intro u v e
    simp only [e.2 rfl, e.1.2 rfl]
  exact ((h.pull (L.local_fst _)).sub hat.tp).mono (add_zero p).le
theorem prod [Finite X] [Finite A] [Finite B] (h : Band L s a p)
    {b : X → B} (g : Band L s b q) :
    Band L s (fun x => (a x, b x)) (p+q) := by
  have hf : (L.prod (Layout.atom s (A×B))).Local
      (L.prod (Layout.atom s A)) (fun u => (u.1, u.2.1)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrArg Prod.fst (e.2 t)⟩
  have hg : (L.prod (Layout.atom s (A×B))).Local
      (L.prod (Layout.atom s B)) (fun u => (u.1, u.2.2)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrArg (@Prod.snd A B) (e.2 t)⟩
  refine ((TP.pull h hf).mul (TP.pull g hg)).congr ?_
  rintro ⟨x,u,v⟩
  by_cases ha : a x = u <;> simp [ha]
theorem pi [Finite X] [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    {a : ∀ i, X → A i} {p : I → ℝ} (h : ∀ i, Band L s (a i) (p i)) :
    Band L s (fun x i => a i x) (∑ i, p i) := by
  have hf (i) : (L.prod (Layout.atom s (∀ i, A i))).Local
      (L.prod (Layout.atom s (A i))) (fun u => (u.1, u.2 i)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrFun (e.2 t) i⟩
  exact (TP.prod (fun i _ => TP.pull (h i) (hf i))).congr (by
    intro
    rw [Finset.prod_boole]
    simp [funext_iff])
end Band
theorem tp_star [Fintype I] (f : I → S) (A : I → Type) [∀ i, Finite (A i)]
    (T : (∀ i, A i) → ℂ) (s : S) :
    TP (Layout.pi (fun i => Layout.atom (f i) (A i))) T
      (∑ i, dist (f i) s * bits (A i)) := by
  have h (i) : (Layout.pi (fun i => Layout.atom (f i) (A i))).At (f i)
      (fun x => x i) :=
    fun _ _ e => e i rfl
  exact (Band.pi (fun i => (h i).band_send s)).tp T
theorem ShortSupply.tp [Finite X] {T : X → ℂ}
    (h : ShortSupply L T p q) {w : ℝ} (hw : Width L.supp w) :
    TP L T (p + w*q) := by
  obtain ⟨I,inst,U,hc,hu,he⟩ := h
  rcases isEmpty_or_nonempty I with e | e
  · rw [he, Fintype.sum_empty]
    exact TP.zero _ _
  have hi := (bits_le_iff I q).mpr hc
  refine ((TP.sum hw (fun i => (hu i).tp)).mono
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hw.nonneg))).congr ?_
  intro x; rw [he, Finset.sum_apply]
theorem tp_format [Finite X] {w : ℝ} (hw : Width L.supp w) (T : X → ℂ) :
    TP L T (w * bits X) := by
  simpa using (ShortSupply.format L T).tp hw
theorem exists_tp_format [Finite X] (L : Layout S X) :
    ∃ p, ∀ T, TP L T p := by
  obtain ⟨_,h⟩ := L.exists_width
  exact ⟨_, tp_format h⟩
theorem isClosed_tp [Finite X] (L : Layout S X) (p : ℝ) :
    IsClosed {T | TP L T p} :=
  closure_subset_iff_isClosed.mp fun _ hx =>
    TP.of_mem_zcl (fun _ ht => ht) (closure_subset_zcl _ hx)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Mask ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open Filter
open scoped Classical
namespace Cap
lemma tp_zero_sum {X G : Type} [AddCommGroup G] [Fintype G]
    {L : Layout Plane X} {a b c : Plane} {f g h : X → G}
    (ha : L.At a f) (hb : L.At b g) (hc : L.At c h) :
    TP L (fun x => if f x + g x + h x = 0 then 1 else 0) (perim3 a b c * bits G) := by
  let M := Layout.triple a b c G
  have sub : M.supp ⊆ ({a, b, c} : Set Plane) :=
    (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_prod _ _).trans (Set.union_subset
        ((Layout.supp_atom _ _).trans (by simp))
        ((Layout.supp_atom _ _).trans (by simp)))))
  let t (ψ : AddChar G ℂ) (x : G × G × G) := ψ (x.1 + x.2.1 + x.2.2)
  have ht (ψ) : TP M (t ψ) 0 := by
    have h₁ : M.At a (fun x => ψ x.1) := fun _ _ r => congrArg ψ (r.1 rfl)
    have h₂ : M.At b (fun x => ψ x.2.1) := fun _ _ r => congrArg ψ (r.2.1 rfl)
    have h₃ : M.At c (fun x => ψ x.2.2) := fun _ _ r => congrArg ψ (r.2.2 rfl)
    exact (((h₁.pure.mul h₂.pure).mul h₃.pure).congr (fun x => by
      simp only [t, AddChar.map_add_eq_mul])).tp
  have wt := (TP.sum ((Tensor.width_triangle a b c).subset sub) ht).smul (Fintype.card G : ℂ)⁻¹
  rw [zero_add, show bits (AddChar G ℂ) = bits G by rw [bits_eq, bits_eq, AddChar.card_eq]] at wt
  have hl : L.Local M (fun x => (f x, g x, h x)) :=
    ha.local_atom.prod (hb.local_atom.prod hc.local_atom)
  refine (wt.pull hl).congr (fun x => ?_)
  simp [t, AddChar.sum_apply_eq_ite]
public structure Mask (a b c : Plane) (I : Type) (p : ℝ) where
  test : I → I → I → I → I → Prop
  diag (h u v g) : test h u h v g ↔ g = h ∧ u = v
  tp {X : Type} {L : Layout Plane X} {h₁ u h₂ v g : X → I}
      (hh₁ : L.At a h₁) (hu : L.At a u)
      (hh₂ : L.At b h₂) (hv : L.At b v)
      (hg : L.At c g) :
    TP L (fun x => if test (h₁ x) (u x) (h₂ x) (v x) (g x) then 1 else 0) p
namespace Code
public abbrev Vec (k m : ℕ) := Fin k → Fin m
public abbrev Group' (k m : ℕ) :=
  (Fin k → ZMod (4 * m)) × ZMod (k * m ^ 2 + 1)
variable {k m : ℕ}
public def entry (x : Vec k m) (i : Fin k) : ℤ := x i
lemma bounds (x : Vec k m) (i : Fin k) :
    0 ≤ entry x i ∧ entry x i < m := by
  unfold entry
  omega
public def left (h u : Vec k m) : Group' k m :=
  (fun i => ↑(-entry h i - entry u i),
    ↑(∑ i, (-(entry h i) ^ 2 - 2 * entry h i * entry u i) : ℤ))
public def right (h v : Vec k m) : Group' k m :=
  (fun i => ↑(entry v i), ↑(∑ i, 2 * entry h i * entry v i))
public def top (g : Vec k m) : Group' k m :=
  (fun i => ↑(entry g i), ↑(∑ i, (entry g i) ^ 2))
lemma diag (h u v g : Vec k m) :
    left h u + right h v + top g = 0 ↔ g = h ∧ u = v := by
  unfold left right top
  rw [Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    funext_iff, Pi.add_apply, Pi.zero_apply, ← Int.cast_add,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ← Finset.sum_add_distrib]
  constructor
  · rintro ⟨lin, quad⟩
    have e (i) : -entry h i - entry u i + entry v i + entry g i = 0 := by
      apply abs_eq_zero.mp
      refine Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) ?_ ((dvd_abs _ _).mpr (lin i))
      have := bounds h i
      have := bounds u i
      have := bounds v i
      have := bounds g i
      rw [abs_lt]
      omega
    have eq (i) : -(entry h i) ^ 2 - 2 * entry h i * entry u i +
        2 * entry h i * entry v i + (entry g i) ^ 2 = (entry g i - entry h i) ^ 2 := by
      linear_combination 2 * entry h i * e i
    simp only [eq] at quad
    have eq0 : ∑ i, (entry g i - entry h i) ^ 2 = 0 := by
      refine Int.eq_zero_of_dvd_of_nonneg_of_lt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ?_ quad
      have b (i) : (entry g i - entry h i) ^ 2 ≤ (m:ℤ) ^ 2 := by
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        have := bounds g i
        have := bounds h i
        rw [abs_le]
        omega
      refine (Finset.sum_le_sum (fun i _ => b i)).trans_lt ?_
      simp
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at eq0
    constructor <;> intro i
    all_goals
      have hg := eq0 _ (Finset.mem_univ i)
      rw [sq_eq_zero_iff] at hg
      have hl := e i
      unfold entry at hg hl
      omega
  · rintro ⟨h1, h2⟩
    rw [funext h1, funext h2]
    ring_nf
    simp
lemma exists_mask (a b c : Plane) [NeZero m] {I : Type} (e : I ↪ Vec k m)
    {p : ℝ} (hp : perim3 a b c * bits (Group' k m) ≤ p) :
    Nonempty (Mask a b c I p) := by
  refine ⟨{ test := fun h u h' v g => left (e h) (e u) + right (e h') (e v) + top (e g) = 0
            diag := fun h u v g => by simp [diag]
            tp := ?_ }⟩
  intro X L h u h' v g hh hu hh' hv hg
  have hl : L.At a (fun x => left (e (h x)) (e (u x))) :=
    fun x y r => by dsimp; rw [hh x y r, hu x y r]
  have hr : L.At b (fun x => right (e (h' x)) (e (v x))) :=
    fun x y r => by dsimp; rw [hh' x y r, hv x y r]
  exact (tp_zero_sum hl hr (hg.then_apply (fun z => top (e z)))).mono hp
lemma bits_group [NeZero m] : bits (Group' k m) ≤
    Real.logb 2 (4 ^ k * (k + 1 : ℝ)) + ((k:ℝ) + 2) * Real.logb 2 m := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hmp : (0:ℝ) < m := by positivity
  rw [bits_eq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ZMod.card,
    ← show ↑(k + 2 : ℕ) = (k : ℝ) + 2 by simp, ← Real.logb_pow]
  push_cast
  rw [← Real.logb_mul (by positivity) (by positivity)]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  rw [pow_add, mul_pow]
  have h := one_le_pow₀ hm (n := 2)
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right h _) (by positivity)) ?_
  exact le_of_eq (by ring)
end Code
theorem eventually_mask (a b c : Plane) (I : Type) [Finite I] [Nonempty I]
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Mask a b c (Fin n → I) ((perim3 a b c * bits I + ε) * n)) := by
  let := Fintype.ofFinite I
  let d := Fintype.card I
  have hd : 0 < d := Fintype.card_pos
  let w := perim3 a b c
  have hw : 0 ≤ w := by unfold w perim3; positivity
  have hb := bits_nonneg I
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * w * bits I / ε)
  have hkp : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (by positivity) hk)
  let C := Real.logb 2 (4 ^ k * (k + 1 : ℝ))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2 * w * (C + (k + 2:ℝ) * bits I)/ε))] with n hn
  let m := d ^ (n / k + 1)
  have : NeZero m := ⟨(pow_pos hd _).ne'⟩
  obtain ⟨e⟩ : Nonempty ((Fin n → I) ↪ Code.Vec k m) := by
    apply Function.Embedding.nonempty_of_card_le
    unfold Code.Vec
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    unfold m
    rw [← pow_mul, add_mul, one_mul]
    exact Nat.pow_le_pow_right hd (Nat.lt_div_mul_add hkp).le
  apply Code.exists_mask a b c e
  refine (mul_le_mul_of_nonneg_left Code.bits_group hw).trans ?_
  have hm : Real.logb 2 m = (↑(n / k : ℕ) + 1) * bits I := by
    unfold m d
    rw [Nat.cast_pow, Real.logb_pow, bits_eq, Nat.cast_add, Nat.cast_one]
  rw [hm]
  change w * (C + _) ≤ (w * bits I + ε) * n
  have hn' : ↑(n / k : ℕ) * (k:ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n k
  linarith only [(div_le_iff₀ he).mp hn,
    mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hk).le (Nat.cast_nonneg (n / k)),
    mul_le_mul_of_nonneg_right hn' he.le,
    mul_le_mul_of_nonneg_right hn' (mul_nonneg hw hb)]
end Cap
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.BlockSpec ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor
public structure BlockDiscount (W : Wires Plane) (δ : ℝ) (p : ℕ) (η : ℝ) where
  H : Type
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  I : Type
  [finI : Fintype I]
  [nonemptyI : Nonempty I]
  card_le : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H)
  z : I → (H → W.Index) → ℂ
  price : I → ℝ
  tp : ∀ i, TP (Layout.pi fun _ : H => W.layout) (z i) (price i)
  expansion : ∀ k : ℕ, ∃ J : Finset (Fin k → I),
    (∀ f ∈ J, ∑ i, price (f i) ≤ (W.cost - δ) * k * Fintype.card H) ∧
    ∀ x : Fin k → H → W.Index, ∃ d : ℤ,
      ‖(∏ i, ∏ h, W.tensor ℂ (x i h)) -
        (∑ f ∈ J, ∏ i, z (f i) (x i)) -
        (2 : ℂ) ^ (p * k * Fintype.card H) * d‖ ≤
      ((2 : ℝ) ^ (p * k * Fintype.card H))⁻¹
public noncomputable instance _inst_910c_finH_1 : {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} → {δ : ℝ} → {p : ℕ} → {η : ℝ} → (self : OAI.NumberTheory.Transcendence.Tensor.BlockDiscount W δ p η) → Fintype.{0} self.H := @_root_.OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.finH
public noncomputable instance _inst_910c_nonemptyH_2 : ∀ {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} {δ : ℝ} {p : ℕ} {η : ℝ} (self : OAI.NumberTheory.Transcendence.Tensor.BlockDiscount W δ p η), Nonempty.{1} self.H := @_root_.OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.nonemptyH
public noncomputable instance _inst_910c_finI_3 : {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} → {δ : ℝ} → {p : ℕ} → {η : ℝ} → (self : OAI.NumberTheory.Transcendence.Tensor.BlockDiscount W δ p η) → Fintype.{0} self.I := @_root_.OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.finI
public noncomputable instance _inst_910c_nonemptyI_4 : ∀ {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} {δ : ℝ} {p : ℕ} {η : ℝ} (self : OAI.NumberTheory.Transcendence.Tensor.BlockDiscount W δ p η), Nonempty.{1} self.I := @_root_.OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.nonemptyI
public class BlockObstruction : Prop where
  forbid (W : Wires Plane) (δ : ℝ) (hδ : 0 < δ) :
    ¬ ∀ p η, 0 < η → Nonempty (BlockDiscount W δ p η)
end OAI.NumberTheory.Transcendence.Tensor
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.Spec ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor
public inductive IsTarget : {X : Type} → Layout Plane X → (X → ℂ) → ℝ → Prop where
  | wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.wire a b A) (wire A ℂ) (dist a b * bits A)
  | triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A)
  | prod {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {p q : ℝ}
      (hT : IsTarget L T p) (hU : IsTarget M U q) :
      IsTarget (L.prod M) (tmul T U) (p + q)
  | pi {I : Type} [Fintype I] {X : I → Type} {L : ∀ i, Layout Plane (X i)}
      {T : ∀ i, X i → ℂ} {w : I → ℝ}
      (h : ∀ i, IsTarget (L i) (T i) (w i)) :
      IsTarget (Layout.pi L) (tpi T) (∑ i, w i)
  | reindex {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {w : ℝ}
      (h : IsTarget L T w) (e : Z ≃ X)
      (he : ∀ s x y, M.rel s x y ↔ L.rel s (e x) (e y))
      (hU : ∀ z, U z = T (e z)) :
      IsTarget M U w
public class RobustPrice : Prop where
  obstruction {X : Type} [Fintype X] {L : Layout Plane X}
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w)
    {u v : ℕ} {g h : ℝ} (hg : 0 < g) (hh : 0 ≤ h)
    (hgap : u * h < v * g) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ ∃ Z D : (Fin n → X) → ℂ,
        TP (L.pow n) Z ((w - g) * n) ∧
        TP (L.pow n) D ((w + h) * n) ∧
        (∀ x, ∃ c : ℤ, Z x = (c : ℂ) / 2^(u*n)) ∧
        (∀ x, ∃ c : ℤ, D x = (2 : ℂ)^(v*n) * c) ∧
        ∑ x, ‖tpow Y n x - Z x - D x‖ ≤ ((2 : ℝ)^n)⁻¹
namespace IsTarget
variable {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
theorem pow (h : IsTarget L Y w) (n : ℕ) :
    IsTarget (L.pow n) (tpow Y n) (w * n) := by
  simpa [mul_comm] using IsTarget.pi fun _ : Fin n => h
theorem finite (h : IsTarget L Y w) : Finite X := by
  induction h with
  | wire => infer_instance
  | triple => infer_instance
  | prod => infer_instance
  | pi => infer_instance
  | reindex _ e => exact Finite.of_equiv _ e.symm
theorem zero_or_one (h : IsTarget L Y w) (x : X) : Y x = 0 ∨ Y x = 1 := by
  induction h with
  | wire => unfold Tensor.wire; split <;> simp
  | triple => unfold Tensor.triple; split <;> simp
  | prod _ _ iT iU =>
    rw [tmul_apply]
    rcases iT x.1 with e | e
    · exact .inl (by rw [e, zero_mul])
    rw [e, one_mul]
    exact iU _
  | @pi I _ A _ T _ _ ih =>
    rw [tpi_apply]
    by_cases he : ∃ i, T i (x i) = 0
    · obtain ⟨i, hi⟩ := he
      exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · exact .inr (Finset.prod_eq_one fun i _ =>
        (ih i (x i)).resolve_left fun hi => he ⟨i, hi⟩)
  | reindex _ e _ hU ih => rw [hU]; exact ih (e _)
theorem exists_one (h : IsTarget L Y w) : ∃ x, Y x = 1 := by
  induction h with
  | wire _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a), by simp [Tensor.wire]⟩
  | triple _ _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a, a), by simp [Tensor.triple]⟩
  | prod _ _ iT iU =>
    obtain ⟨x, hx⟩ := iT
    obtain ⟨y, hy⟩ := iU
    exact ⟨(x, y), by simp [hx, hy]⟩
  | pi _ ih =>
    obtain ⟨x, hx⟩ := Classical.axiomOfChoice ih
    exact ⟨x, by simp [hx]⟩
  | reindex _ e _ hU ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨e.symm x, by rw [hU, e.apply_symm_apply, hx]⟩
theorem nonempty (h : IsTarget L Y w) : Nonempty X := by
  obtain ⟨x, _⟩ := h.exists_one
  exact ⟨x⟩
theorem ne_zero (h : IsTarget L Y w) : Y ≠ 0 := by
  rintro rfl
  obtain ⟨_, h⟩ := h.exists_one
  exact zero_ne_one h
end IsTarget
theorem Wires.isTarget (W : Wires Plane) : IsTarget W.layout (W.tensor ℂ) W.cost :=
  .pi fun _ => .wire ..
end OAI.NumberTheory.Transcendence.Tensor
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.AmplifierSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
open Classical
variable {X Z : Type}
public def ind (P : Prop) : ℂ := if P then 1 else 0
@[simp] theorem ind_true : ind True = 1 := by simp [ind]
@[simp] theorem ind_false : ind False = 0 := by simp [ind]
theorem ind_of_true {P : Prop} (h : P) : ind P = 1 := by simp [h]
theorem ind_of_false {P : Prop} (h : ¬P) : ind P = 0 := by simp [h]
theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P <;> simp [h]
theorem ind_forall {I : Type} [Fintype I] (P : I → Prop) :
    ind (∀ i, P i) = ∏ i, ind (P i) := by
  by_cases h : ∀ i, P i
  · rw [ind_of_true h]
    exact (Finset.prod_eq_one fun i _ => ind_of_true (h i)).symm
  · rw [ind_of_false h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ind_of_false hi)).symm
theorem ind_exists [Fintype X] {P : X → Prop}
    (hu : ∀ x y, P x → P y → x = y) :
    ind (∃ x, P x) = ∑ x, ind (P x) := by
  by_cases h : ∃ x, P x
  · rw [ind_of_true h]
    obtain ⟨x, hx⟩ := h
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · exact (ind_of_true hx).symm
    · exact fun y _ hne => ind_of_false fun hy => hne (hu _ _ hy hx)
  · rw [ind_of_false h]
    exact (Finset.sum_eq_zero fun x _ => ind_of_false (not_exists.mp h x)).symm
public def Confusable (P : X → Prop) (x x' : X) : Prop :=
  x = x' ∨ (P x ∧ P x')
public structure IsRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ)
    (ok : X × Z → Prop) : Prop where
  tp : TP (L.prod M) (fun p => ind (ok p)) c
  support (z) : Q z ↔ ∃ x, P x ∧ ok (x, z)
  sep (z) {x x'} : ok (x, z) → ok (x', z) → r x x' → x = x'
public def CanRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ) : Prop :=
  ∃ ok, IsRoute L P r M Q c ok
public structure Amplifier (L : Layout Plane X) (Y : X → ℂ)
    (r : X → X → Prop) (w : ℝ) (W : Wires Plane) (ε : ℝ) (R : ℕ) where
  U : Type
  H : Type
  [finU : Fintype U]
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  card : Fintype.card U = R * Fintype.card H
  place : U → Plane → Plane
  scale : ∀ u x y, dist (place u x) (place u y) = (R : ℝ)⁻¹ * dist x y
  route : CanRoute
    (Layout.pi fun u => L.map (place u))
    (fun x => ∀ u, Y (x u) ≠ 0)
    (fun x y => ∀ u, r (x u) (y u))
    (Layout.pi fun _ : H => W.layout)
    (fun x => ∀ h, W.tensor ℂ (x h) ≠ 0)
    ((W.cost - w + ε) * Fintype.card H)
public noncomputable instance _inst_4ef1_finU_1 : {X : Type} → {L : OAI.NumberTheory.Transcendence.Tensor.Layout OAI.NumberTheory.Transcendence.Tensor.Plane X} → {Y : X → ℂ} → {r : X → X → Prop} → {w : ℝ} → {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} → {ε : ℝ} → {R : ℕ} → (self : OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier L Y r w W ε R) → Fintype.{0} self.U := @_root_.OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.finU
public noncomputable instance _inst_4ef1_finH_2 : {X : Type} → {L : OAI.NumberTheory.Transcendence.Tensor.Layout OAI.NumberTheory.Transcendence.Tensor.Plane X} → {Y : X → ℂ} → {r : X → X → Prop} → {w : ℝ} → {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} → {ε : ℝ} → {R : ℕ} → (self : OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier L Y r w W ε R) → Fintype.{0} self.H := @_root_.OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.finH
public noncomputable instance _inst_4ef1_nonemptyH_3 : ∀ {X : Type} {L : OAI.NumberTheory.Transcendence.Tensor.Layout OAI.NumberTheory.Transcendence.Tensor.Plane X} {Y : X → ℂ} {r : X → X → Prop} {w : ℝ} {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} {ε : ℝ} {R : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier L Y r w W ε R), Nonempty.{1} self.H := @_root_.OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.nonemptyH
public def Amplifies (L : Layout Plane X) (Y : X → ℂ) (r : X → X → Prop) (w : ℝ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ W, ∀ᶠ R in Filter.atTop, Nonempty (Amplifier L Y r w W ε R)
public def HasAmplifiers : Prop :=
  ∀ {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}, IsTarget L Y w →
    Amplifies L Y (Confusable fun x => Y x ≠ 0) w
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.Routes ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
variable {X Z X' Z' : Type}
variable {L : Layout Plane X} {L' : Layout Plane X'}
  {M : Layout Plane Z} {M' : Layout Plane Z'}
variable {P : X → Prop} {P' : X' → Prop} {r : X → X → Prop} {r' : X' → X' → Prop}
variable {Q : Z → Prop} {Q' : Z' → Prop} {c c' : ℝ}
public def Pays (L : Layout Plane X) (P : X → Prop) (c : ℝ) : Prop :=
  TP L (fun x => ind (P x)) c
namespace Pays
theorem tp (h : Pays L P c) : TP L (fun x => ind (P x)) c := h
theorem mono (h : Pays L P c) (hc : c ≤ c') : Pays L P c' :=
  h.tp.mono hc
theorem congr {Q : X → Prop} (h : Pays L P c) (hQ : ∀ x, P x ↔ Q x) :
    Pays L Q c := by
  simpa only [show P = Q from funext fun x => propext (hQ x)] using h
variable [Finite X]
theorem both {Q : X → Prop} (h : Pays L P c) (k : Pays L Q c') :
    Pays L (fun x => P x ∧ Q x) (c + c') :=
  (h.tp.mul k.tp).congr fun _ => (ind_and ..).symm
theorem all {I : Type} [Fintype I] {P : I → X → Prop} {c : I → ℝ}
    (h : ∀ i, Pays L (P i) (c i)) :
    Pays L (fun x => ∀ i, P i x) (∑ i, c i) :=
  (TP.prod fun i _ => (h i).tp).congr fun _ => (ind_forall _).symm
theorem both_zero {Q : X → Prop} (h : Pays L P 0) (k : Pays L Q 0) :
    Pays L (fun x => P x ∧ Q x) 0 := by
  simpa using h.both k
theorem all_zero {I : Type} [Finite I] {P : I → X → Prop}
    (h : ∀ i, Pays L (P i) 0) :
    Pays L (fun x => ∀ i, P i x) 0 := by
  let := Fintype.ofFinite I
  simpa using all h
theorem pull (h : Pays L P c) {f : X' → X} (hf : L'.Local L f) :
    Pays L' (fun x => P (f x)) c :=
  h.tp.pull hf
theorem site (s : Plane) (h : L.At s P) : Pays L P 0 :=
  (h.then_apply ind).tp
omit [Finite X] in
theorem eq {A : Type} [Finite A] {f g : X → A} {s t : Plane}
    (hf : L.At s f) (hg : L.At t g) :
    Pays L (fun x => f x = g x) (dist s t * bits A) :=
  (tp_wire s t A).pull (hf.local_atom.prod hg.local_atom)
theorem projected [Finite Z] {P : X × Z → Prop}
    (h : Pays (L.prod M) P c)
    (hu : ∀ x z z', P (x, z) → P (x, z') → z = z') :
    Pays L (fun x => ∃ z, P (x, z)) c := by
  let := Fintype.ofFinite Z
  exact h.tp.contract.congr fun x => (ind_exists (hu x)).symm
end Pays
namespace CanRoute
theorem mono (h : CanRoute L P r M Q c) (hc : c ≤ c') :
    CanRoute L P r M Q c' := by
  obtain ⟨ok, hk⟩ := h
  exact ⟨ok, { hk with tp := hk.tp.mono hc }⟩
theorem pi {I : Type} [Fintype I] {X Z : I → Type}
    [∀ i, Finite (X i)] [∀ i, Finite (Z i)]
    {L : ∀ i, Layout Plane (X i)} {M : ∀ i, Layout Plane (Z i)}
    {P : ∀ i, X i → Prop} {r : ∀ i, X i → X i → Prop} {Q : ∀ i, Z i → Prop}
    {c : I → ℝ}
    (h : ∀ i, CanRoute (L i) (P i) (r i) (M i) (Q i) (c i)) :
    CanRoute (Layout.pi L)
      (fun x => ∀ i, P i (x i)) (fun x y => ∀ i, r i (x i) (y i))
      (Layout.pi M) (fun z => ∀ i, Q i (z i)) (∑ i, c i) := by
  choose ok hk using h
  refine ⟨fun p => ∀ i, ok i (p.1 i, p.2 i), ?_, ?_, ?_⟩
  · apply Pays.tp
    apply Pays.all
    intro i
    exact (hk i).tp.pull fun _ _ _ hp => ⟨hp.1 i, hp.2 i⟩
  · intro z
    constructor
    · intro hz
      choose x hx hzx using fun i => (hk i).support _ |>.mp (hz i)
      exact ⟨x, hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩ i
      exact ((hk i).support _).mpr ⟨x i, hx i, hzx i⟩
  · intro z x x' hx hx' hxx'
    exact funext fun i => (hk i).sep (z i) (hx i) (hx' i) (hxx' i)
theorem pull [Finite X] [Finite Z]
    (h : CanRoute L P r M Q c)
    (f : X' → X) (g : Z' → Z)
    (hf : Function.Injective f) (hL : L'.Local L f) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (f x)) (him : ∀ x, P x → x ∈ Set.range f)
    (hr : ∀ x y, r' x y → r (f x) (f y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c := by
  obtain ⟨ok, hk⟩ := h
  refine ⟨fun p => ok (f p.1, g p.2), ?_, ?_, ?_⟩
  · exact hk.tp.pull fun s _ _ hp => ⟨hL s hp.1, hM s hp.2⟩
  · intro z
    rw [hQ, hk.support]
    constructor
    · rintro ⟨x, hx, hzx⟩
      obtain ⟨x, rfl⟩ := him x hx
      exact ⟨x, (hP x).mpr hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩
      exact ⟨f x, (hP x).mp hx, hzx⟩
  · intro z x y hx hy hxy
    exact hf (hk.sep _ hx hy (hr x y hxy))
theorem reindex [Finite X] [Finite Z] (h : CanRoute L P r M Q c)
    (e : X' ≃ X) (g : Z' → Z)
    (hL : L'.Local L e) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (e x))
    (hr : ∀ x y, r' x y → r (e x) (e y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c :=
  h.pull e g e.injective hL hM hP (fun x _ => e.surjective x) hr hQ
variable {A : Type} {N : Layout Plane A}
theorem additive [Finite X] [Finite Z] [Finite A]
    [AddGroup X] [AddGroup Z] [AddGroup A]
    (S : (X × Z) × A → Prop)
    (hp : Pays ((L.prod M).prod N) S c)
    (hsub : ∀ u v, S u → S v → S (u - v))
    (hsound : ∀ x z a, P x → S ((x, z), a) → Q z)
    (hcomplete : ∀ z, Q z → ∃ x a, P x ∧ S ((x, z), a))
    (hker : ∀ x a, P x → S ((x, 0), a) → x = 0 ∧ a = 0)
    (hp₀ : P 0) (hr : ∀ x y, r x y → P (x - y)) :
    CanRoute L P r M Q c := by
  have un (z x y a b) (hx : S ((x, z), a)) (hy : S ((y, z), b)) (hxy : P (x - y)) :
      x = y ∧ a = b := by
    have hk : S ((x - y, z - z), a - b) := hsub _ _ hx hy
    rw [sub_self] at hk
    obtain ⟨h₁, h₂⟩ := hker _ _ hxy hk
    exact ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂⟩
  refine ⟨fun p => ∃ a, S (p, a), ?_, ?_, ?_⟩
  · apply Pays.tp
    exact hp.projected fun _ _ _ ha hb => (un _ _ _ _ _ ha hb (by simpa)).2
  · intro z
    constructor
    · intro hz
      obtain ⟨x, a, hx, ha⟩ := hcomplete z hz
      exact ⟨x, hx, a, ha⟩
    · rintro ⟨x, hx, a, ha⟩
      exact hsound x z a hx ha
  · rintro z x y ⟨a, ha⟩ ⟨b, hb⟩ hxy
    exact (un z x y a b ha hb (hr x y hxy)).1
end CanRoute
theorem tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → ℂ}
    {x : ∀ i, X i} : tpi T x ≠ 0 ↔ ∀ i, T i (x i) ≠ 0 := by
  simp [Finset.prod_eq_zero_iff]
namespace Amplifier
variable {Y : X → ℂ} {w ε : ℝ} {R : ℕ} {W : Wires Plane}
theorem pow_route [Finite X] (a : Amplifier L Y r w W ε R) (n : ℕ) :
    CanRoute (Layout.pi fun u => (L.pow n).map (a.place u))
      (fun x => ∀ u, tpow Y n (x u) ≠ 0)
      (fun x y => ∀ u k, r (x u k) (y u k))
      (Layout.pi fun _ : Fin n × a.H => W.layout)
      (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
      (n * ((W.cost - w + ε) * Fintype.card a.H)) := by
  let e : (a.U → Fin n → X) ≃ (Fin n → a.U → X) :=
    ⟨fun x k u => x u k, fun x u k => x k u, fun _ => rfl, fun _ => rfl⟩
  have h := CanRoute.pi fun _ : Fin n => a.route
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply h.reindex e (fun z k h => z (k, h))
  · exact fun _ _ _ hx k u _ he => hx u _ he k
  · exact fun _ _ _ hz k h => hz (k, h)
  · intro x
    simp only [tpow, tpi_ne_zero]
    exact forall_comm
  · exact fun _ _ hxy k u => hxy u k
  · intro z
    simp only [Prod.forall]
end Amplifier
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.Labels ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
variable {X Y Z : Type}
  {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}
  {T : X → ℂ} {U : Y → ℂ} {V : Z → ℂ}
public structure Embedding (L : Layout Plane X) (T : X → ℂ)
    (M : Layout Plane Y) (U : Y → ℂ) where
  f : X → Y
  inj : Function.Injective f
  loc : L.Local M f
  good : ∀ x, T x ≠ 0 ↔ U (f x) ≠ 0
  covers : ∀ y, U y ≠ 0 → y ∈ Set.range f
public def Embedding.trans (e : Embedding L T M U) (d : Embedding M U N V) :
    Embedding L T N V where
  f := d.f ∘ e.f
  inj := d.inj.comp e.inj
  loc := d.loc.comp e.loc
  good _ := (e.good _).trans (d.good _)
  covers z hz := by
    obtain ⟨y, rfl⟩ := d.covers z hz
    obtain ⟨x, rfl⟩ := e.covers y ((d.good y).mpr hz)
    exact ⟨x, rfl⟩
public def Amplifier.pull [Finite Y] {W : Wires Plane} {w ε : ℝ} {R : ℕ}
    {r : Y → Y → Prop}
    (a : Amplifier M U r w W ε R) (e : Embedding L T M U)
    (hr : ∀ x y, Confusable (fun z => U z ≠ 0) x y → r x y) :
    Amplifier L T (Confusable fun x => T x ≠ 0) w W ε R where
  U := a.U
  H := a.H
  card := a.card
  place := a.place
  scale := a.scale
  route := by
    refine a.route.pull (fun x u => e.f (x u)) id ?_ ?_ (Layout.local_id _) ?_ ?_ ?_
      (fun _ => .rfl)
    · exact fun x x' he => funext fun u => e.inj (congrFun he u)
    · exact fun s _ _ h u => e.loc.map (a.place u) s (h u)
    · exact fun _ => forall_congr' fun _ => e.good _
    · intro y hy
      choose x hx using fun u => e.covers _ (hy u)
      exact ⟨x, funext hx⟩
    · intro x x' h u
      apply hr
      rcases h u with h | ⟨h, h'⟩
      · exact .inl (congrArg e.f h)
      · exact .inr ⟨(e.good _).mp h, (e.good _).mp h'⟩
public structure Label where
  A : Type
  [fin : Fintype A]
  [add : AddCommGroup A]
  x : Plane
  y : Plane
  z : Plane
public noncomputable instance _inst_50b2_fin_1 : (self : OAI.NumberTheory.Transcendence.Tensor.Robust.Label) → Fintype.{0} self.A := @_root_.OAI.NumberTheory.Transcendence.Tensor.Robust.Label.fin
public noncomputable instance _inst_50b2_add_2 : (self : OAI.NumberTheory.Transcendence.Tensor.Robust.Label) → AddCommGroup.{0} self.A := @_root_.OAI.NumberTheory.Transcendence.Tensor.Robust.Label.add
namespace Label
variable (t : Label)
public abbrev Index := t.A × t.A × t.A
public def layout : Layout Plane t.Index := Layout.triple t.x t.y t.z t.A
public def tensor : t.Index → ℂ := triple t.A ℂ
public def cost : ℝ := perim3 t.x t.y t.z * bits t.A
end Label
public structure Book where
  I : Type
  [fin : Fintype I]
  lab : I → Label
public noncomputable instance _inst_50b2_fin_3 : (self : OAI.NumberTheory.Transcendence.Tensor.Robust.Book) → Fintype.{0} self.I := @_root_.OAI.NumberTheory.Transcendence.Tensor.Robust.Book.fin
namespace Book
variable (b : Book)
public abbrev Index := ∀ i, (b.lab i).Index
public def layout : Layout Plane b.Index := Layout.pi fun i => (b.lab i).layout
public def tensor : b.Index → ℂ := tpi fun i => (b.lab i).tensor
public def cost : ℝ := ∑ i, (b.lab i).cost
theorem tensor_ne_zero (x : b.Index) :
    b.tensor x ≠ 0 ↔ ∀ i, (b.lab i).tensor (x i) ≠ 0 :=
  tpi_ne_zero
public def Representable (L : Layout Plane X) (T : X → ℂ) (w : ℝ) : Prop :=
  ∃ b : Book, w = b.cost ∧ Nonempty (Embedding L T b.layout b.tensor)
namespace Representable
theorem pull {w : ℝ} (h : Representable M U w) (e : Embedding L T M U) :
    Representable L T w := by
  obtain ⟨b, rfl, ⟨d⟩⟩ := h
  exact ⟨b, rfl, ⟨e.trans d⟩⟩
theorem single (t : Label) : Representable t.layout t.tensor t.cost := by
  let a : Book := { I := Unit, lab := fun _ => t }
  refine ⟨a, by simp [cost, a], ⟨?_⟩⟩
  exact
    { f := fun x _ => x
      inj := fun _ _ h => congrFun h ()
      loc := fun _ _ _ h _ => h
      good := by simp [tensor_ne_zero, a]
      covers := fun y _ => ⟨y (), rfl⟩ }
theorem of_triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
    Representable (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A) := by
  let := Fintype.ofFinite A
  have : NeZero (Fintype.card A) := ⟨Fintype.card_pos.ne'⟩
  let := (Fintype.equivFin A).addCommGroup
  exact single { A := A, x := a, y := b, z := c }
theorem of_wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
    Representable (Layout.wire a b A) (wire A ℂ) (dist a b * bits A) := by
  have e : dist a b = perim3 a b b := by
    rw [perim3, dist_self, dist_comm b a]
    ring
  rw [e]
  apply (of_triple a b b A).pull
  refine
    { f := fun p => (p.1, p.2, p.2)
      inj := ?_
      loc := fun _ _ _ h => ⟨h.1, h.2, h.2⟩
      good := by simp [wire, triple]
      covers := ?_ }
  · simp [Function.Injective]
  · rintro ⟨x, y, z⟩ h
    simp [triple] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨(_, _), rfl⟩
theorem pi {K : Type} [Fintype K] {X : K → Type}
    {L : ∀ k, Layout Plane (X k)} {T : ∀ k, X k → ℂ} {w : K → ℝ}
    (h : ∀ k, Representable (L k) (T k) (w k)) :
    Representable (Layout.pi L) (tpi T) (∑ k, w k) := by
  choose b hw he using h
  let e := fun k => (he k).some
  let a : Book := { I := Σ k, (b k).I, lab := fun i => (b i.1).lab i.2 }
  refine ⟨a, by simp [cost, a, hw, Fintype.sum_sigma], ⟨?_⟩⟩
  refine
    { f := fun x i => (e i.1).f (x i.1) i.2
      inj := ?_
      loc := fun s _ _ hx i => (e i.1).loc s (hx i.1) i.2
      good := ?_
      covers := ?_ }
  · intro x x' hh
    exact funext fun k => (e k).inj (funext fun j => congrFun hh ⟨k, j⟩)
  · intro x
    rw [tpi_ne_zero, tensor_ne_zero]
    constructor
    · intro hx i
      have hg := ((e i.1).good _).mp (hx i.1)
      exact ((b i.1).tensor_ne_zero _).mp hg i.2
    · intro hx k
      rw [(e k).good, tensor_ne_zero]
      exact fun j => hx ⟨k, j⟩
  · intro y hy
    rw [tensor_ne_zero] at hy
    choose x hx using fun k => (e k).covers (fun j => y ⟨k, j⟩)
      (((b k).tensor_ne_zero _).mpr fun j => hy ⟨k, j⟩)
    exact ⟨x, funext fun i => congrFun (hx i.1) i.2⟩
theorem prod {p q : ℝ} (hx : Representable L T p) (hy : Representable M U q) :
    Representable (L.prod M) (tmul T U) (p + q) := by
  let A : Bool → Type := Bool.rec X Y
  let B : ∀ i, Layout Plane (A i) := Bool.rec L M
  let S : ∀ i, A i → ℂ := Bool.rec T U
  let w : Bool → ℝ := Bool.rec p q
  have h : ∀ i, Representable (B i) (S i) (w i) := Bool.rec hx hy
  have e : p + q = ∑ i, w i := by simpa [w] using add_comm p q
  rw [e]
  apply (pi h).pull
  refine
    { f := fun x => Bool.rec x.1 x.2
      inj := fun _ _ he => Prod.ext (congrFun he false) (congrFun he true)
      loc := fun _ _ _ hh => Bool.rec hh.1 hh.2
      good := ?_
      covers := fun y _ => ⟨(y false, y true), by funext i; cases i <;> rfl⟩ }
  intro x
  rw [tmul_apply, mul_ne_zero_iff, tpi_ne_zero, Bool.forall_bool]
theorem of_target {w : ℝ} (h : IsTarget L T w) : Representable L T w := by
  induction h with
  | wire => exact of_wire ..
  | triple => exact of_triple ..
  | prod _ _ ix iy => exact ix.prod iy
  | pi _ ih => exact pi ih
  | reindex _ e he hT ih =>
    exact ih.pull
      { f := e
        inj := e.injective
        loc := fun s x y => (he s x y).mp
        good := fun _ => by rw [hT]
        covers := fun y _ => e.surjective y }
end Representable
public def diag : AddSubgroup b.Index := AddSubgroup.ofSub {x | b.tensor x ≠ 0}
  ⟨0, by
    simp [tensor_ne_zero, Label.tensor, triple]⟩
  (by
    simp [tensor_ne_zero, Label.tensor, triple]
    intro x hx y hy i
    simp [← (hx i).1, ← (hy i).1, ← (hx i).2, ← (hy i).2])
theorem mem_diag (x : b.Index) : x ∈ b.diag ↔ b.tensor x ≠ 0 := .rfl
public def Similar (x y : b.Index) : Prop := x - y ∈ b.diag
theorem similar_of_confusable (x y : b.Index)
    (h : Confusable (fun z => b.tensor z ≠ 0) x y) : b.Similar x y := by
  rcases h with rfl | ⟨hx, hy⟩
  · simp [Similar]
  · exact b.diag.sub_mem hx hy
theorem sufficient
    (h : ∀ b : Book, Amplifies b.layout b.tensor b.Similar b.cost) :
    HasAmplifiers := by
  intro X L T w hY ε hε
  obtain ⟨b, rfl, ⟨e⟩⟩ := Representable.of_target hY
  obtain ⟨W, hW⟩ := h b hε
  refine ⟨W, ?_⟩
  filter_upwards [hW] with R ha
  exact ⟨ha.some.pull e b.similar_of_confusable⟩
end Book
public abbrev Cell (R : ℕ) := Fin R × Fin R
namespace Label
variable (t : Label)
public def u : Plane := t.y - t.x
public def v : Plane := t.z - t.y
public def offset (R : ℕ) (i j : ℕ) : Plane :=
  (R : ℝ)⁻¹ • ((i : ℝ) • t.u + (j : ℝ) • t.v)
theorem norm_offset_le {R i j : ℕ} (hR : 0 < R) (hi : i ≤ R) (hj : j ≤ R) :
    ‖t.offset R i j‖ ≤ ‖t.u‖ + ‖t.v‖ := by
  rw [offset, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity : 0 < (R : ℝ)), mul_add]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  gcongr
public def place {R : ℕ} (o : Plane) (c : Cell R) (z : Plane) : Plane :=
  t.offset R c.1 c.2 + o + (R : ℝ)⁻¹ • z
public def Extract (W : Wires Plane) (δ : ℝ)
    {U : Type} (f : U → Plane → Plane) (H : Type) [Fintype H] : Prop :=
  CanRoute (Layout.pi fun u => t.layout.map (f u))
    (fun x => ∀ u, t.tensor (x u) ≠ 0)
    (fun x y => ∀ u, t.tensor (x u - y u) ≠ 0)
    (Layout.pi fun _ : H => W.layout)
    (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
    ((W.cost - t.cost + δ) * Fintype.card H)
theorem extract_slices {W : Wires Plane} {δ : ℝ}
    {U H S A B : Type} [Fintype H] [Fintype S] [Finite A] [Fintype B]
    (e : S × A ≃ U) (d : S × B ≃ H) {f : U → Plane → Plane}
    (h : ∀ s, t.Extract W δ (fun a => f (e (s, a))) B) :
    t.Extract W δ f H := by
  unfold Extract at *
  have hs := CanRoute.pi h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm] at hs
  rw [← Fintype.card_congr d, Fintype.card_prod, Nat.cast_mul]
  let p := (e.symm.arrowCongr (Equiv.refl t.Index)).trans (Equiv.curry ..)
  apply hs.reindex p (fun z s b => z (d (s, b)))
  · exact fun _ _ _ hx s a => hx (e (s, a))
  · exact fun _ _ _ hz s b => hz (d (s, b))
  · intro x
    rw [← e.forall_congr_right, Prod.forall]
    rfl
  · exact fun _ _ hx s a => hx (e (s, a))
  · intro z
    rw [← d.forall_congr_right, Prod.forall]
public def HasGrid : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, 0 ≤ C →
    ∃ W, ∀ᶠ R in Filter.atTop, ∀ o, ‖o‖ ≤ C →
      t.Extract W δ (t.place (R := R) o) (Fin R)
end Label
namespace Book
variable (b : Book)
public abbrev Copies (R : ℕ) := b.I → Cell R
public abbrev Tiles (R : ℕ) := Fin R × b.Copies R
public def place {R : ℕ} (u : b.Tiles R) (z : Plane) : Plane :=
  (∑ i, (b.lab i).offset R (u.2 i).1 (u.2 i).2) + (R : ℝ)⁻¹ • z
theorem scale {R : ℕ} (u : b.Tiles R) (x y : Plane) :
    dist (b.place u x) (b.place u y) = (R : ℝ)⁻¹ * dist x y := by
  rw [place, place, dist_add_left, dist_smul₀, Real.norm_of_nonneg (by positivity)]
open Filter
theorem packed_label [DecidableEq b.I] (i : b.I) (h : (b.lab i).HasGrid)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ W, ∀ᶠ R in atTop, (b.lab i).Extract W δ (b.place (R := R)) (b.Copies R) := by
  let J := {j // j ≠ i}
  let C := ∑ j : J, (‖(b.lab j.val).u‖ + ‖(b.lab j.val).v‖)
  obtain ⟨W, hW⟩ := h δ hδ C (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨W, ?_⟩
  filter_upwards [hW, eventually_gt_atTop 0] with R hslice hR
  let V := J → Cell R
  let S := V × Fin R
  let cut := Equiv.piSplitAt i (fun _ => Cell R)
  let join : V × Cell R ≃ b.Copies R := (Equiv.prodComm ..).trans cut.symm
  let e : S × Cell R ≃ b.Tiles R :=
    (Equiv.prodCongr (Equiv.prodComm ..) (Equiv.refl _)).trans
      ((Equiv.prodAssoc ..).trans (Equiv.prodCongr (Equiv.refl _) join))
  let d : S × Fin R ≃ b.Copies R := (Equiv.prodAssoc ..).trans join
  apply Label.extract_slices _ e d
  intro s
  let o := ∑ j : J, (b.lab j.val).offset R (s.1 j).1 (s.1 j).2
  have ho : (fun c => b.place (e (s, c))) = (b.lab i).place o := by
    funext c z
    have hc : cut (e (s, c)).2 = (c, s.1) := cut.apply_symm_apply _
    have hi : (e (s, c)).2 i = c := congrArg Prod.fst hc
    rw [place, Fintype.sum_eq_add_sum_subtype_ne _ i, Label.place, hi]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    have hj : (e (s, c)).2 j.val = s.1 j := congrFun (congrArg Prod.snd hc) j
    rw [hj]
  rw [ho]
  apply hslice
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ =>
    Label.norm_offset_le _ hR (s.1 j).1.isLt.le (s.1 j).2.isLt.le)
public def bundle (W : b.I → Wires Plane) : Wires Plane where
  E := Σ i, (W i).E
  src p := (W p.1).src p.2
  dst p := (W p.1).dst p.2
  alphabet p := (W p.1).alphabet p.2
theorem bundle_cost (W : b.I → Wires Plane) :
    (b.bundle W).cost = ∑ i, (W i).cost := by
  exact Fintype.sum_sigma' (fun i e => dist ((W i).src e) ((W i).dst e) * bits ((W i).alphabet e))
theorem bundle_good (W : b.I → Wires Plane) (z : (b.bundle W).Index) :
    (b.bundle W).tensor ℂ z ≠ 0 ↔
      ∀ i, (W i).tensor ℂ (fun e => z ⟨i, e⟩) ≠ 0 := by
  constructor
  · intro h i
    apply tpi_ne_zero.mpr
    intro e
    exact tpi_ne_zero.mp h ⟨i,e⟩
  · intro h
    apply tpi_ne_zero.mpr
    rintro ⟨i,e⟩
    exact tpi_ne_zero.mp (h i) e
theorem combine [DecidableEq b.I] (W : b.I → Wires Plane) (R : ℕ) [NeZero R]
    {ε δ : ℝ} (hδε : Fintype.card b.I * δ ≤ ε)
    (h : ∀ i, (b.lab i).Extract (W i) δ (b.place (R := R)) (b.Copies R)) :
    Nonempty (Amplifier b.layout b.tensor b.Similar b.cost (b.bundle W) ε R) := by
  refine ⟨{
    U := b.Tiles R
    H := b.Copies R
    card := by simp [Tiles]
    place := b.place
    scale := b.scale
    route := ?_ }⟩
  unfold Label.Extract at h
  have hp := CanRoute.pi h
  have hc :
      (∑ i, ((W i).cost - (b.lab i).cost + δ) * Fintype.card (b.Copies R)) ≤
      ((b.bundle W).cost - b.cost + ε) * Fintype.card (b.Copies R) := by
    rw [bundle_cost, cost, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
  let e := Equiv.piComm fun (_ : b.Tiles R) i => (b.lab i).Index
  apply (hp.mono hc).reindex e (fun z i h j => z h ⟨i, j⟩)
  · exact fun _ _ _ hx i u _ he => hx u _ he i
  · exact fun _ _ _ hz i h j => hz h ⟨i, j⟩
  · intro x
    simp only [tensor_ne_zero]
    exact forall_comm
  · intro x y hx i u
    exact (b.tensor_ne_zero (x u - y u)).mp (hx u) i
  · intro z
    simp only [bundle_good]
    exact forall_comm
theorem amplifies_of_hasGrid (h : ∀ t : Label, t.HasGrid) :
    Amplifies b.layout b.tensor b.Similar b.cost := by
  classical
  intro ε hε
  let δ := ε / (Fintype.card b.I + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : Fintype.card b.I * δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hε]
  choose W hW using fun i => b.packed_label i (h _) hδ
  refine ⟨b.bundle W, ?_⟩
  filter_upwards [eventually_all.mpr hW, eventually_gt_atTop 0] with R hh hR
  have : NeZero R := ⟨hR.ne'⟩
  exact b.combine W R hδε hh
end Book
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.Grid ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Grid
variable {R : ℕ}
public inductive Leg
  | a | b | c
public inductive Side
  | h | v | d
public inductive Tag
  | h | v | upper | lower
  deriving DecidableEq
public instance : Fintype Tag where
  elems := {.h, .v, .upper, .lower}
  complete x := by cases x <;> decide
public abbrev Point := ℕ × ℕ
public def shift (p : Point) : Point := (p.1, p.2 + 1)
public def up (c : Cell R) : Leg → Point
  | .a => (c.1.val, c.2.val + 1)
  | .b => (c.1.val + 1, c.2.val + 1)
  | .c => (c.1.val + 1, c.2.val + 2)
public def neighbor (c : Cell R) : Side → Cell (R+1)
  | .h => (c.1.castSucc, c.2.castSucc)
  | .v => (c.1.succ, c.2.succ)
  | .d => (c.1.castSucc, c.2.succ)
public abbrev Down (R : ℕ) := { d : Cell (R+1) // ∃ c s, neighbor c s = d }
public def opp (c : Cell R) (s : Side) : Down R := ⟨_, c, s, rfl⟩
public def down (d : Down R) : Leg → Point
  | .a => (d.val.1.val, d.val.2.val)
  | .b => (d.val.1.val, d.val.2.val + 1)
  | .c => (d.val.1.val + 1, d.val.2.val + 1)
public def Side.pos : Side → Bool → Leg
  | .h => fun b => if b then .b else .a
  | .v => fun b => if b then .c else .b
  | .d => fun b => if b then .c else .a
public def Side.neg : Side → Bool → Leg
  | .h => fun b => if b then .c else .b
  | .v => fun b => if b then .b else .a
  | .d => fun b => if b then .c else .a
theorem edge (c : Cell R) (s : Side) (b : Bool) :
    up c (s.pos b) = down (opp c s) (s.neg b) := by
  cases s <;> cases b <;> rfl
public def Tag.side : Tag → Side
  | .h => .h
  | .v => .v
  | .upper | .lower => .d
public abbrev Line (R : ℕ) := Fin R × Tag
namespace Line
public def side (p : Line R) := p.2.side
public def len : Line R → ℕ
  | (_, .h) | (_, .v) => R
  | (k, .upper) => R - k.val
  | (k, .lower) => k.val
public def coord : Line R → ℕ → Point
  | (k, .h), n => (n, k.val)
  | (k, .v), n => (k.val + 1, n)
  | (k, .upper), n => (n, k.val + n)
  | (k, .lower), n => (R - k.val + n, n)
theorem bounds (p : Line R) {n : ℕ} (hn : n ≤ p.len) :
    (p.coord n).1 ≤ R ∧ (p.coord n).2 ≤ R := by
  rcases p with ⟨k, _|_|_|_⟩ <;> simp only [len, coord] at * <;> omega
public def cell : (p : Line R) → Fin p.len → Cell R
  | (k, .h), i => (i, k)
  | (k, .v), i => (k, i)
  | (k, .upper), i =>
      have : i.val < R - k.val := i.isLt
      (⟨i.val, by omega⟩, ⟨k.val + i.val, by omega⟩)
  | (k, .lower), i =>
      have : i.val < k.val := i.isLt
      (⟨R - k.val + i.val, by omega⟩, ⟨i.val, by omega⟩)
public def endpoint {n : ℕ} (i : Fin n) : Bool → Fin (n + 1)
  | false => i.castSucc
  | true => i.succ
theorem step (p : Line R) (i : Fin p.len) (b : Bool) :
    shift (p.coord (endpoint i b)) = up (p.cell i) (p.side.pos b) := by
  rcases p with ⟨k, _|_|_|_⟩ <;> cases b <;> rfl
theorem cover (c : Cell R) (s : Side) :
    ∃ (p : Line R) (i : Fin p.len), p.cell i = c ∧ p.side = s := by
  rcases c with ⟨a, b⟩
  cases s with
  | h => exact ⟨(b, .h), a, rfl, rfl⟩
  | v => exact ⟨(a, .v), b, rfl, rfl⟩
  | d =>
    by_cases h : a.val ≤ b.val
    · let k : Fin R := ⟨b.val - a.val, by omega⟩
      refine ⟨(k, .upper), ⟨a.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega
    · let k : Fin R := ⟨R + b.val - a.val, by omega⟩
      refine ⟨(k, .lower), ⟨b.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega
public def idx : Line R → ℕ
  | (k, .h) | (k, .v) | (k, .lower) => k.val
  | (k, .upper) => R + k.val
theorem key_injective : Function.Injective (fun p : Line R => (p.side, p.idx)) := by
  rintro ⟨k, _|_|_|_⟩ ⟨j, _|_|_|_⟩ <;>
    simp [side, idx, Tag.side] <;> omega
end Line
public def intercept (c : Cell R) : Side → ℕ
  | .h => c.2.val
  | .v => c.1.val
  | .d => R + c.2.val - c.1.val
theorem Line.intercept_cell (p : Line R) (i : Fin p.len) :
    intercept (p.cell i) p.side = p.idx := by
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp [cell, side, Tag.side, intercept, idx] <;> omega
variable {A : Type}
public def origin [NeZero R] : Cell R := (0, 0)
theorem integrate [NeZero R] [AddCommGroup A] (w : Line R → A) :
    ∃ (u : Cell R → A) (v : Down R → A), u origin = 0 ∧
      ∀ (p : Line R) (i : Fin p.len),
        u (p.cell i) - v (opp (p.cell i) p.side) = w p := by
  let f := Function.extend (fun p : Line R => (p.side, p.idx)) w (fun _ => 0)
  let F (s : Side) (n : ℕ) := ∑ i ∈ Finset.range n, f (s, i)
  have shiftF (s n) : F s (n + 1) = F s n + f (s, n) :=
    Finset.sum_range_succ _ _
  let u (c : Cell R) :=
    F .h (c.2.val + 1) - F .v c.1.val - F .d (intercept c .d)
  let v (d : Down R) :=
    F .h d.val.2.val - F .v d.val.1.val -
      F .d (R + d.val.2.val - d.val.1.val)
  have huv (c : Cell R) (s : Side) :
      u c - v (opp c s) = f (s, intercept c s) := by
    cases s <;> simp only [u, v, opp, neighbor, intercept, Fin.val_castSucc, Fin.val_succ]
    · rw [shiftF]
      abel
    · rw [shiftF .v, ← add_assoc R, Nat.add_sub_add_right]
      abel
    · rw [show R + (c.2.val + 1) - c.1.val = R + c.2.val - c.1.val + 1 by omega, shiftF .d]
      abel
  refine ⟨fun c => u c - u origin, fun d => v d - u origin, sub_self _, ?_⟩
  intro p i
  rw [sub_sub_sub_cancel_right, huv, Line.intercept_cell]
  exact Line.key_injective.extend_apply ..
theorem rigid [NeZero R] (u : Cell R → A) (v : Down R → A)
    (he : ∀ (p : Line R) (i : Fin p.len),
      u (p.cell i) = v (opp (p.cell i) p.side)) :
    (∀ c, u c = u origin) ∧ (∀ d, v d = u origin) := by
  have h (c s) : u c = v (opp c s) := by
    obtain ⟨p, i, rfl, rfl⟩ := Line.cover c s
    exact he p i
  suffices hu : ∀ c, u c = u origin by
    refine ⟨hu, ?_⟩
    rintro ⟨d, c, s, rfl⟩
    exact (h c s).symm.trans (hu c)
  cases R with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    rintro ⟨i, j⟩
    induction i using Fin.induction with
    | succ i ih =>
      rw [← ih, h _ .d, h (_, _) .v]
      rfl
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        rw [← ih, h _ .h, h (_, _) .d]
        rfl
public abbrev Tri (A : Type) := A × A × A
public def Leg.read : Leg → Tri A → A
  | .a => Prod.fst
  | .b => fun t => t.2.1
  | .c => fun t => t.2.2
public def diag (x : A) : Tri A := (x, x, x)
theorem read_diag (l : Leg) (x : A) : l.read (diag x) = x := by cases l <;> rfl
theorem Leg.read_sub [Sub A] (l : Leg) (x y : Tri A) :
    l.read (x - y) = l.read x - l.read y := by cases l <;> rfl
public def Diagonal (t : Tri A) : Prop := t.1 = t.2.1 ∧ t.1 = t.2.2
theorem Diagonal.diag_fst {t : Tri A} (h : Diagonal t) : diag t.1 = t :=
  Prod.ext rfl (Prod.ext h.1 h.2)
theorem Diagonal.read {t : Tri A} (h : Diagonal t) (l : Leg) :
    l.read t = t.1 :=
  (congrArg l.read h.diag_fst).symm.trans (read_diag l _)
theorem Diagonal.sub [Sub A] {t t' : Tri A} (h : Diagonal t) (h' : Diagonal t') :
    Diagonal (t - t') :=
  ⟨congrArg₂ _ h.1 h'.1, congrArg₂ _ h.2 h'.2⟩
public abbrev Input (R : ℕ) (A : Type) := Cell R → Tri A
public abbrev Output (R : ℕ) (A : Type) := Fin R → Tag → A × A
public abbrev Aux (R : ℕ) (A : Type) :=
  (Down R → Tri A) × (∀ p : Line R, Fin (p.len + 1) → A)
public def Ideal (x : Input R A) : Prop := ∀ c, Diagonal (x c)
public def Paired (z : Output R A) : Prop := ∀ k t, (z k t).1 = (z k t).2
variable [AddCommGroup A] [NeZero R]
public def Match (x : Input R A) (a : Aux R A) (p : Line R) (i : Fin p.len) (b : Bool) :
    Prop :=
  a.2 p (Line.endpoint i b) =
    (p.side.pos b).read (x (p.cell i)) -
      (p.side.neg b).read (a.1 (opp (p.cell i) p.side))
public def Valid (x : Input R A) (z : Output R A) (a : Aux R A) : Prop :=
  ((x origin).1 = 0 ∧ ∀ p i b, Match x a p i b) ∧
  (∀ d, Diagonal (a.1 d)) ∧
  ∀ p : Line R, (z p.1 p.2).1 = a.2 p 0 ∧ (z p.1 p.2).2 = a.2 p (Fin.last _)
namespace Valid
variable {x x' : Input R A} {z z' : Output R A} {a a' : Aux R A}
theorem sub (h : Valid x z a) (h' : Valid x' z' a') :
    Valid (x - x') (z - z') (a - a') := by
  refine ⟨⟨?_, ?_⟩, fun d => (h.2.1 d).sub (h'.2.1 d), fun p =>
    ⟨congrArg₂ _ (h.2.2 p).1 (h'.2.2 p).1, congrArg₂ _ (h.2.2 p).2 (h'.2.2 p).2⟩⟩
  · exact sub_eq_zero.mpr (h.1.1.trans h'.1.1.symm)
  · intro p i b
    have m := h.1.2 p i b
    have m' := h'.1.2 p i b
    unfold Match at *
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Leg.read_sub, m, m']
    abel
theorem step (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (i : Fin p.len) (b : Bool) :
    a.2 p (Line.endpoint i b) =
      (x (p.cell i)).1 - (a.1 (opp (p.cell i) p.side)).1 := by
  have m := h.1.2 p i b
  rw [Match, (hx _).read, (h.2.1 _).read] at m
  exact m
theorem signal (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (j : Fin (p.len + 1)) :
    a.2 p j = (z p.1 p.2).1 :=
  Fin.induction (h.2.2 p).1.symm
    (fun i ih => (h.step hx p i true).trans ((h.step hx p i false).symm.trans ih))
    j
theorem sound (h : Valid x z a) (hx : Ideal x) : Paired z :=
  fun k t => ((h.2.2 (k, t)).2.trans (h.signal hx _ _)).symm
theorem ker (h : Valid x 0 a) (hx : Ideal x) : x = 0 ∧ a = 0 := by
  obtain ⟨hu, hv⟩ := rigid (fun c => (x c).1) (fun d => (a.1 d).1) fun p i =>
    sub_eq_zero.mp ((h.step hx p i false).symm.trans (h.signal hx p _))
  refine ⟨?_, Prod.ext ?_ (funext fun p => funext fun j => h.signal hx p j)⟩
  · funext c
    rw [← (hx c).diag_fst, hu, h.1.1]
    rfl
  · funext d
    rw [← (h.2.1 d).diag_fst, hv, h.1.1]
    rfl
theorem complete (hz : Paired z) : ∃ x a, Ideal x ∧ Valid x z a := by
  let w (p : Line R) := (z p.1 p.2).1
  obtain ⟨u, v, hpin, huv⟩ := integrate w
  refine ⟨fun c => diag (u c), (fun d => diag (v d), fun p _ => w p),
    (fun _ => ⟨rfl, rfl⟩), ⟨hpin, ?_⟩, (fun _ => ⟨rfl, rfl⟩),
    fun p => ⟨rfl, (hz p.1 p.2).symm⟩⟩
  intro p i b
  simp only [Match, read_diag, huv]
end Valid
end OAI.NumberTheory.Transcendence.Tensor.Robust.Grid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.Table ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
variable {ι : Type}
public def DivBy (z : ℂ) (d : ℤ) : Prop :=
  ∃ c : ℤ, z = (2 : ℂ) ^ d * c
namespace DivBy
variable {z w : ℂ} {d e : ℤ}
theorem zero (d : ℤ) : DivBy 0 d :=
  ⟨0, by simp⟩
theorem one : DivBy 1 0 :=
  ⟨1, by simp⟩
theorem neg (hz : DivBy z d) : DivBy (-z) d := by
  obtain ⟨c, rfl⟩ := hz
  exact ⟨-c, by rw [Int.cast_neg, mul_neg]⟩
theorem add (hz : DivBy z d) (hw : DivBy w d) : DivBy (z + w) d := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨c, rfl⟩ := hw
  exact ⟨b + c, by rw [Int.cast_add, mul_add]⟩
theorem mul (hz : DivBy z d) (hw : DivBy w e) : DivBy (z * w) (d + e) := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨c, rfl⟩ := hw
  exact ⟨b * c, by rw [zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), Int.cast_mul]; ring⟩
theorem mono (hz : DivBy z d) (he : e ≤ d) : DivBy z e := by
  let n := (d - e).toNat
  have ed : d = e + n := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr he), add_sub_cancel]
  obtain ⟨c, rfl⟩ := hz
  refine ⟨2 ^ n * c, ?_⟩
  rw [ed, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_natCast, mul_assoc]
  simp
theorem sum {s : Finset ι} {f : ι → ℂ} (hf : ∀ i ∈ s, DivBy (f i) d) :
    DivBy (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero d
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (hf i (Finset.mem_insert_self ..))
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))
theorem prod {s : Finset ι} {f : ι → ℂ} {g : ι → ℤ}
    (hf : ∀ i ∈ s, DivBy (f i) (g i)) :
    DivBy (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul (hf i (Finset.mem_insert_self ..))
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))
end DivBy
public structure Table (I J X : Type) where
  z : I → J → X → ℂ
  a : I → ℝ
  d : J → ℤ
namespace Table
variable {I J X K : Type}
public def row (T : Table I J X) [Fintype J] (i : I) (x : X) : ℂ :=
  ∑ j, T.z i j x
public def total (T : Table I J X) [Fintype I] [Fintype J] (x : X) : ℂ :=
  ∑ i, T.row i x
public def Arch (T : Table I J X) [Fintype J] : Prop :=
  ∀ i x, ‖T.row i x‖ ≤ (2 : ℝ) ^ (-T.a i)
public def Divisible (T : Table I J X) : Prop :=
  ∀ i j x, DivBy (T.z i j x) (T.d j)
public def power (T : Table I J X) (K : Type) [Fintype K] :
    Table (K → I) (K → J) (K → X) where
  z i j x := ∏ k, T.z (i k) (j k) (x k)
  a i := ∑ k, T.a (i k)
  d j := ∑ k, T.d (j k)
theorem Divisible.power {T : Table I J X} (h : T.Divisible)
    (K : Type) [Fintype K] : (T.power K).Divisible :=
  fun _ _ _ => DivBy.prod fun _ _ => h _ _ _
section
variable [Fintype K] [DecidableEq K] [Fintype J]
theorem power_row (T : Table I J X) (i : K → I) (x : K → X) :
    (T.power K).row i x = ∏ k, T.row (i k) (x k) :=
  (Fintype.prod_sum fun k j => T.z (i k) j (x k)).symm
theorem power_total [Fintype I] (T : Table I J X) (x : K → X) :
    (T.power K).total x = ∏ k, T.total (x k) := by
  simp_rw [total, power_row]
  exact (Fintype.prod_sum fun k i => T.row i (x k)).symm
theorem Arch.power {T : Table I J X} (h : T.Arch) :
    (T.power K).Arch := by
  intro i x
  rw [power_row, norm_prod]
  simp only [Table.power, ← Finset.sum_neg_distrib,
    Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => h _ _
end
variable [Fintype I] [Fintype J]
theorem trim (T : Table I J X) (hA : T.Arch) (hD : T.Divisible)
    (p : ℕ) (b : ℝ) (hb : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ b) :
    ∃ s : Finset (I × J), (∀ t ∈ s, T.a t.1 ≤ (p : ℝ) + b ∧ T.d t.2 ≤ p) ∧
      ∀ x, ∃ c : ℤ,
        ‖T.total x - (∑ t ∈ s, T.z t.1 t.2 x) - (2 : ℂ) ^ p * c‖ ≤
          ((2 : ℝ) ^ p)⁻¹ := by
  classical
  let R := Finset.univ.filter fun i => T.a i ≤ (p : ℝ) + b
  let C := Finset.univ.filter fun j => T.d j ≤ p
  refine ⟨R ×ˢ C, ?_, ?_⟩
  · simp [R, C]
  intro x
  have hdiv : DivBy (∑ i ∈ R, ∑ j ∈ Cᶜ, T.z i j x) p := by
    apply DivBy.sum
    intro i _
    apply DivBy.sum
    intro j hj
    exact (hD i j x).mono (le_of_lt (by simpa [C] using hj))
  obtain ⟨c, hc⟩ := hdiv
  rw [zpow_natCast] at hc
  refine ⟨c, ?_⟩
  rw [← hc, Finset.sum_product, sub_sub, ← Finset.sum_add_distrib]
  simp_rw [Finset.sum_add_sum_compl]
  change ‖(∑ i, T.row i x) - ∑ i ∈ R, T.row i x‖ ≤ _
  rw [← Finset.sum_compl_add_sum R, add_sub_cancel_right]
  let r := (2 : ℝ) ^ (-((p : ℝ) + b))
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  calc
    _ ≤ ∑ i ∈ Rᶜ, ‖T.row i x‖ := norm_sum_le _ _
    _ ≤ Rᶜ.card • r := by
      apply Finset.sum_le_card_nsmul
      intro i hi
      apply (hA i x).trans
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact neg_le_neg (le_of_lt (by simpa [R] using hi))
    _ ≤ (2 : ℝ) ^ b * r := by
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hb) hr
      exact_mod_cast Finset.card_le_univ _
    _ = _ := by
      dsimp [r]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show b + (-((p : ℝ) + b)) = -(p : ℝ) by ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
end Table
namespace Table
variable {I J X : Type}
public def price (T : Table I J X) (c α β : ℝ) (i : I) (j : J) : ℝ :=
  c + α * T.a i + β * T.d j
theorem price_sum {K : Type} [Fintype K] (T : Table I J X)
    (c α β : ℝ) (i : K → I) (j : K → J) :
    ∑ k, T.price c α β (i k) (j k) =
      (T.power K).price (Fintype.card K * c) α β i j := by
  simp [price, Finset.sum_add_distrib, ← Finset.mul_sum, power]
public def Priced (T : Table I J X) (L : Layout Plane X) (c α β : ℝ) : Prop :=
  ∀ i j, TP L (T.z i j) (T.price c α β i j)
variable [Fintype I] [Fintype J]
private theorem card_rows_power [Nonempty J] (r : ℝ)
    (hc : (Fintype.card (I × J) : ℝ) ≤ (2 : ℝ) ^ r) (n : ℕ) :
    (Fintype.card (Fin n → I) : ℝ) ≤ (2 : ℝ) ^ (r * n) := by
  have hI : Fintype.card I ≤ Fintype.card (I × J) := by
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    exact Fintype.card_le_of_injective (fun i => (i, j)) (fun _ _ => congrArg Prod.fst)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Real.rpow_mul_natCast (by norm_num)]
  exact pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr hI).trans hc) n
variable {H : Type} [Fintype H] [Nonempty H]
variable [Nonempty I] [Nonempty J]
theorem discount {W : Wires Plane} {δ η c α β : ℝ} {p : ℕ}
    (T : Table I J (H → W.Index))
    (htotal : ∀ x, T.total x = ∏ h, W.tensor ℂ (x h))
    (hA : T.Arch) (hD : T.Divisible)
    (hprice : T.Priced (Layout.pi fun _ => W.layout) c α β)
    (hcard : (Fintype.card (I × J) : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H))
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hbudget : c + (α * (p + η) + β * p) * Fintype.card H ≤
      (W.cost - δ) * Fintype.card H) :
    Nonempty (BlockDiscount W δ p η) := by
  refine ⟨{
    H := H
    I := I × J
    card_le := hcard
    z := fun t => T.z t.1 t.2
    price := fun t => T.price c α β t.1 t.2
    tp := fun t => hprice t.1 t.2
    expansion := ?_
  }⟩
  intro k
  let N := Fintype.card H
  let P := T.power (Fin k)
  obtain ⟨s, hs, hx⟩ := P.trim hA.power (hD.power _)
    (p * k * N) (η * N * k) (card_rows_power _ hcard k)
  let e := (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => I) (fun _ => J)).symm
  refine ⟨s.map e.toEmbedding, ?_, ?_⟩
  · intro f hf
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hf
    change ∑ l, T.price c α β (t.1 l) (t.2 l) ≤ (W.cost - δ) * k * N
    rw [price_sum, Fintype.card_fin]
    obtain ⟨ha, hd⟩ := hs t ht
    have hd' : (P.d t.2 : ℝ) ≤ (p : ℝ) * k * N := by exact_mod_cast hd
    rw [Nat.cast_mul, Nat.cast_mul] at ha
    calc
      _ ≤ (k : ℝ) * c + α * ((p : ℝ) * k * N + η * N * k) + β * ((p : ℝ) * k * N) :=
        add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha hα))
          (mul_le_mul_of_nonneg_left hd' hβ)
      _ = (k : ℝ) * (c + (α * (p + η) + β * p) * N) := by ring
      _ ≤ (k : ℝ) * ((W.cost - δ) * N) :=
        mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring
  · intro x
    have ex : P.total x = ∏ i, ∏ h, W.tensor ℂ (x i h) := by
      rw [power_total]
      simp_rw [htotal]
    obtain ⟨d, hd⟩ := hx x
    refine ⟨d, ?_⟩
    rw [← ex, Finset.sum_map]
    exact hd
end Table
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.TablePush ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Table
variable {I J X Z : Type}
public def Controlled [Fintype J] (T : Table I J X) (r : X → X → Prop) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (code : X → C) (w : I → C → ℝ),
    (∀ x y, code x = code y → r x y) ∧
    (∀ i c, 0 ≤ w i c) ∧
    (∀ i x, ‖T.row i x‖ ≤ w i (code x)) ∧
    ∀ i, ∑ c, w i c ≤ (2 : ℝ) ^ (-T.a i)
section
variable [Fintype J] {T : Table I J X} {r : X → X → Prop}
theorem Controlled.power (h : T.Controlled r)
    (K : Type) [Fintype K] [DecidableEq K] :
    (T.power K).Controlled (fun x y => ∀ k, r (x k) (y k)) := by
  obtain ⟨C, finC, code, w, hcode, hnonneg, hnorm, hsum⟩ := h
  refine ⟨K → C, inferInstance, fun x k => code (x k),
    fun i c => ∏ k, w (i k) (c k), ?_, ?_, ?_, ?_⟩
  · exact fun _ _ he k => hcode _ _ (congrFun he k)
  · exact fun _ _ => Finset.prod_nonneg fun _ _ => hnonneg _ _
  · intro i x
    rw [power_row, norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => hnorm _ _
  · intro i
    rw [← Fintype.prod_sum fun k c => w (i k) c]
    simp only [Table.power, ← Finset.sum_neg_distrib,
      Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Finset.prod_le_prod
      (fun _ _ => Finset.sum_nonneg fun _ _ => hnonneg _ _)
      fun _ _ => hsum _
theorem Controlled.norm_sum_le (h : T.Controlled r) (i : I) (s : Finset X)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, r x y → x = y) :
    ‖∑ x ∈ s, T.row i x‖ ≤ (2 : ℝ) ^ (-T.a i) := by
  classical
  obtain ⟨C, finC, code, w, hcode, hnonneg, hnorm, hsum⟩ := h
  calc
    _ ≤ ∑ x ∈ s, ‖T.row i x‖ := _root_.norm_sum_le _ _
    _ ≤ ∑ x ∈ s, w i (code x) := Finset.sum_le_sum fun _ _ => hnorm _ _
    _ = ∑ c ∈ s.image code, w i c := by
      rw [Finset.sum_image]
      exact fun _ hx _ hy he => hsep _ hx _ hy (hcode _ _ he)
    _ ≤ ∑ c, w i c :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ => hnonneg _ _
    _ ≤ _ := hsum i
end
section
variable [Fintype X]
public def push (T : Table I J X) (ok : X × Z → Prop) : Table I J Z where
  z i j y := ∑ x, T.z i j x * ind (ok (x, y))
  a := T.a
  d := T.d
variable {T : Table I J X}
theorem Divisible.push (h : T.Divisible) (ok : X × Z → Prop) :
    (T.push ok).Divisible := by
  intro i j y
  apply DivBy.sum
  intro x _
  by_cases e : ok (x, y)
  · rw [ind_of_true e, mul_one]
    exact h i j x
  · rw [ind_of_false e, mul_zero]
    exact DivBy.zero _
variable [Fintype J]
theorem push_row (T : Table I J X) (ok : X × Z → Prop) (i : I) (y : Z) :
    (T.push ok).row i y = ∑ x, T.row i x * ind (ok (x, y)) := by
  simp only [row, push, Finset.sum_mul]
  rw [Finset.sum_comm]
theorem push_total [Fintype I] (T : Table I J X) (ok : X × Z → Prop) (y : Z) :
    (T.push ok).total y = ∑ x, T.total x * ind (ok (x, y)) := by
  simp only [total, push_row, Finset.sum_mul]
  rw [Finset.sum_comm]
variable {L : Layout Plane X} {P : X → Prop} {r : X → X → Prop}
  {M : Layout Plane Z} {Q : Z → Prop} {c : ℝ} {ok : X × Z → Prop}
theorem Controlled.push_arch (h : T.Controlled r)
    (hk : IsRoute L P r M Q c ok) :
    (T.push ok).Arch := by
  classical
  intro i y
  rw [push_row]
  let s := Finset.univ.filter fun x => ok (x, y)
  have e : ∑ x, T.row i x * ind (ok (x, y)) = ∑ x ∈ s, T.row i x := by
    simp [ind, s, Finset.sum_filter]
  rw [e]
  apply h.norm_sum_le
  exact fun _ hx _ hx' =>
    hk.sep y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2
theorem push_total_route [Fintype I]
    (hT : ∀ x, T.total x = ind (P x))
    (hk : IsRoute L P r M Q c ok) (hr : ∀ x y, P x → P y → r x y)
    (z : Z) :
    (T.push ok).total z = ind (Q z) := by
  rw [push_total, hk.support z, ind_exists]
  · simp_rw [ind_and, hT]
  · exact fun _ _ hx hy => hk.sep z hx.2 hy.2 (hr _ _ hx.1 hy.1)
end
public def splitTable (Y Z D : X → ℂ) (n : ℕ) (b d : ℤ) :
    Table Bool (Option Bool) X where
  z
    | false, none => 0
    | false, some false => Z
    | false, some true => D
    | true, none => Y
    | true, some false => -Z
    | true, some true => -D
  a
    | false => -2
    | true => n - 2
  d
    | none => 0
    | some false => b
    | some true => d
section
variable (Y Z D : X → ℂ) (n : ℕ) (b d : ℤ)
theorem splitTable_marked (x : X) :
    (splitTable Y Z D n b d).row true x = Y x - Z x - D x := by
  rw [row, Fintype.sum_option, Fintype.sum_bool]
  change Y x + (-D x + -Z x) = _
  ring
theorem splitTable_unmarked (x : X) :
    (splitTable Y Z D n b d).row false x = Y x - (Y x - Z x - D x) := by
  rw [row, Fintype.sum_option, Fintype.sum_bool]
  change 0 + (D x + Z x) = _
  ring
theorem splitTable_total (x : X) :
    (splitTable Y Z D n b d).total x = Y x := by
  rw [total, Fintype.sum_bool, splitTable_marked, splitTable_unmarked]
  ring
theorem splitTable_divisible (hY : ∀ x, Y x = 0 ∨ Y x = 1)
    (hZ : ∀ x, DivBy (Z x) b) (hD : ∀ x, DivBy (D x) d) :
    (splitTable Y Z D n b d).Divisible := by
  rintro (_ | _) (_ | (_ | _)) x
  · exact DivBy.zero _
  · exact hZ _
  · exact hD _
  · change DivBy (Y x) 0
    rcases hY x with e | e
    · rw [e]; exact DivBy.zero _
    · rw [e]; exact DivBy.one
  · exact (hZ x).neg
  · exact (hD x).neg
theorem splitTable_controlled [Fintype X]
    (hY : ∀ x, Y x = 0 ∨ Y x = 1)
    (herr : ∑ x, ‖Y x - Z x - D x‖ ≤ ((2 : ℝ) ^ n)⁻¹) :
    (splitTable Y Z D n b d).Controlled (Confusable fun x => Y x ≠ 0) := by
  classical
  let δ := ((2 : ℝ) ^ n)⁻¹
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let E := fun x => Y x - Z x - D x
  change ∑ x, ‖E x‖ ≤ δ at herr
  have hE (x : X) : ‖E x‖ ≤ δ := le_trans
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ x)) herr
  let code (x : X) := if Y x = 0 then some x else none
  let weight (mark : Bool) : Option X → ℝ :=
    fun c => Option.elim c (if mark then δ else 1 + δ) (fun x => ‖E x‖)
  refine ⟨Option X, inferInstance, code, weight, ?_, ?_, ?_, ?_⟩
  · intro x y he
    by_cases hx : Y x = 0 <;> by_cases hy : Y y = 0 <;> simp [code, hx, hy] at he
    · exact .inl he
    · exact .inr ⟨hx, hy⟩
  · intro mark c
    cases c with
    | some _ => exact norm_nonneg _
    | none =>
      cases mark
      · exact add_nonneg zero_le_one hδ
      · exact hδ
  · intro mark x
    cases mark
    · rw [splitTable_unmarked]
      change ‖Y x - E x‖ ≤ _
      dsimp only [code]
      split
      next hx =>
        rw [hx, zero_sub, norm_neg]
        exact le_rfl
      next hx =>
        apply (norm_sub_le _ _).trans
        rw [(hY x).resolve_left hx, norm_one]
        exact add_le_add le_rfl (hE x)
    · rw [splitTable_marked]
      dsimp only [code]
      split
      · exact le_rfl
      · exact hE x
  · intro mark
    rw [Fintype.sum_option]
    cases mark
    · change 1 + δ + ∑ x, ‖E x‖ ≤ (2 : ℝ) ^ (-(-2 : ℝ))
      norm_num
      linarith only [herr, hδ']
    · change δ + ∑ x, ‖E x‖ ≤ (2 : ℝ) ^ (-((n : ℝ) - 2))
      rw [show -((n : ℝ) - 2) = 2 + -(n : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      change _ ≤ (2 : ℝ) ^ (2 : ℝ) * δ
      norm_num
      linarith only [herr, hδ]
end
end OAI.NumberTheory.Transcendence.Tensor.Robust.Table
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.AmplifyPrice ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
variable {I J X Z : Type}
variable {L : Layout Plane X} {M : Layout Plane Z}
variable {c α β : ℝ}
namespace Table
theorem Priced.map_power [Finite X] {T : Table I J X}
    (h : T.Priced L c α β)
    {U : Type} [Fintype U] (f : U → Plane → Plane) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ u x y, dist (f u x) (f u y) = r * dist x y) :
    (T.power U).Priced (Layout.pi fun u => L.map (f u))
      (r * (Fintype.card U * c)) (r * α) (r * β) := by
  intro i j
  refine (TP.tpi (fun u =>
    (h (i u) (j u)).map (f u) hr (fun x y => (hf u x y).le))).mono ?_
  rw [← Finset.mul_sum, price_sum]
  unfold price
  exact le_of_eq (by ring)
theorem Priced.push [Fintype X] [Finite Z] {T : Table I J X}
    (h : T.Priced L c α β)
    {ok : X × Z → Prop} {d : ℝ} (hk : Pays (L.prod M) ok d) :
    (T.push ok).Priced M (c + d) α β := by
  intro i j
  have hs : (M.prod L).Local (L.prod M) Prod.swap :=
    fun _ _ _ he => ⟨he.2, he.1⟩
  refine (((h i j).pull (M.local_snd L)).mul (hk.pull hs).tp).contract.mono ?_
  change T.price c α β i j + d ≤ T.price (c + d) α β i j
  unfold price
  exact le_of_eq (by ring)
theorem splitTable_priced [Finite X] {Y Z D : X → ℂ}
    {w g h : ℝ} {n u v : ℕ}
    (hY : TP L Y (w * n)) (hZ : TP L Z ((w - g) * n))
    (hD : TP L D ((w + h) * n))
    (hα : 0 ≤ α) (hg : g = α + β * u) (hh : h = β * v - α) :
    (splitTable Y Z D n (-↑(u * n)) (v * n)).Priced L
      ((w - α) * n + 2 * α) α β := by
  have neg {T : X → ℂ} {p : ℝ} (hT : TP L T p) : TP L (-T) p := by
    simpa using hT.smul (-1)
  have := mul_nonneg hα (Nat.cast_nonneg (α := ℝ) n)
  subst g
  subst h
  rintro (_|_) (_|(_|_)) <;>
    simp only [price, splitTable] <;> push_cast
  · exact TP.zero L _
  · exact hZ.mono (le_of_eq (by ring))
  · exact hD.mono (le_of_eq (by ring))
  · exact hY.mono (le_of_eq (by ring))
  · exact (neg hZ).mono (by linarith only [this])
  · exact (neg hD).mono (by linarith only [this])
theorem Priced.mono {T : Table I J X} (h : T.Priced L c α β)
    {c' : ℝ} (hc : c ≤ c') : T.Priced L c' α β :=
  fun i j => (h i j).mono <| by unfold price; gcongr
variable [Fintype I] [Fintype J]
public structure Plan (T : Table I J X) (L : Layout Plane X) (P : X → Prop)
    (c α β : ℝ) : Prop where
  total : ∀ x, T.total x = ind (P x)
  divisible : T.Divisible
  priced : T.Priced L c α β
public def Survives [Fintype X] (T : Table I J X)
    (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop) : Prop :=
  ∀ {Z : Type} [Fintype Z] [Nonempty Z] {M : Layout Plane Z} {Q d ok},
    IsRoute L P r M Q d ok → ∀ {c α β}, T.Plan L P c α β →
      ∃ S : Table I J X, S.Plan L P c α β ∧
        ∀ i z, ‖(S.push ok).row i z‖ ≤ (2 : ℝ) ^ (-S.a i + (bits I + bits Z))
public def Ready [Fintype X] (T : Table I J X)
    (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (f : U → Plane → Plane),
    (T.power U).Survives (Layout.pi fun u => L.map (f u))
      (fun x => ∀ u, P (x u)) (fun x y => ∀ u, r (x u) (y u))
variable [Fintype X] {T : Table I J X} {r : X → X → Prop} {P : X → Prop}
theorem Plan.power (h : T.Plan L P c α β)
    {U : Type} [Fintype U] [DecidableEq U] (f : U → Plane → Plane) {s : ℝ}
    (hs : 0 ≤ s) (hf : ∀ u x y, dist (f u x) (f u y) = s * dist x y) :
    (T.power U).Plan (Layout.pi fun u => L.map (f u)) (fun x => ∀ u, P (x u))
      (s * (Fintype.card U * c)) (s * α) (s * β) where
  total x := by simp_rw [power_total, h.total, ind_forall]
  divisible := h.divisible.power _
  priced := h.priced.map_power f hs hf
theorem Plan.push (h : T.Plan L P c α β) (hs : T.Survives L P r)
    [Fintype Z] [Nonempty Z] {Q d} (hk : CanRoute L P r M Q d)
    (hr : ∀ x y, P x → P y → r x y) :
    ∃ A : Table I J Z, A.Arch ∧ A.Plan M Q (c + d + α * (bits I + bits Z)) α β := by
  obtain ⟨ok, hok⟩ := hk
  obtain ⟨S, hp, hrow⟩ := hs hok h
  let A := { S.push ok with a := fun i => S.a i - (bits I + bits Z) }
  refine ⟨A, ?_, push_total_route hp.total hok hr, hp.divisible.push _, ?_⟩
  · intro i z
    simpa only [row, A, sub_eq_add_neg, neg_add, neg_neg] using hrow i z
  · intro i j
    refine ((hp.priced.push hok.tp) i j).mono ?_
    simp only [price, A, Table.push]
    exact le_of_eq (by ring)
theorem Controlled.ready (h : T.Controlled r) : T.Ready L P r := by
  intro U _ _ _ Z _ _ _ _ _ _ hk _ _ _ hp
  exact ⟨_, hp, fun i z =>
    ((h.power U).push_arch hk i z).trans <| Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_add_of_nonneg_right (add_nonneg (bits_nonneg _) (bits_nonneg _)))⟩
end Table
open Filter
private theorem target_ind {Y : X → ℂ} {w : ℝ}
    (hY : IsTarget L Y w) (x : X) :
    ind (Y x ≠ 0) = Y x := by
  rcases hY.zero_or_one x with e|e <;> simp [e]
variable [BlockObstruction]
theorem forbid_tile_table (I J : Type) [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J]
    {Y : X → ℂ} {w : ℝ} [Fintype X] {r : X → X → Prop}
    (h : Amplifies L Y r w)
    (hr : ∀ x y, Y x ≠ 0 → Y y ≠ 0 → r x y)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ T : Table I J (Fin n → X),
      T.Ready (L.pow n) (fun x => tpow Y n x ≠ 0) (fun x y => ∀ i, r (x i) (y i)) →
      ¬ T.Plan (L.pow n) (fun x => tpow Y n x ≠ 0) ((w - 3 * δ) * n) α β := by
  classical
  obtain ⟨W, hW⟩ := h hδ
  obtain ⟨p, η, hη, hno⟩ : ∃ p η, 0 < η ∧ ¬ Nonempty (BlockDiscount W δ p η) := by
    by_contra! h
    apply BlockObstruction.forbid W δ hδ
    exact h
  have large (C s : ℝ) (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, C ≤ n * s := by
    obtain ⟨k, hk⟩ := exists_nat_gt (C / s)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (div_le_iff₀ hs).mp (hk.le.trans (by exact_mod_cast hn))
  obtain ⟨R, ⟨a⟩, hR, hb⟩ := (hW.and ((eventually_gt_atTop 0).and
    (large (α * (p + 2 * η + bits W.Index) + β * p) δ hδ))).exists
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hcopies : 0 < Fintype.card a.H := Fintype.card_pos
  filter_upwards [eventually_gt_atTop 0, large
      (bits ((a.U → I) × (a.U → J))) (η * Fintype.card a.H) (by positivity)]
    with n hn hsize
  intro T hready hplan
  have : NeZero n := ⟨hn.ne'⟩
  let := Fintype.ofFinite W.Index
  have hp := hplan.power a.place (by positivity) a.scale
  obtain ⟨A, ha, ht⟩ := hp.push (hready _ _) (a.pow_route n)
    (fun _ _ hx hy u i => hr _ _ (tpi_ne_zero.mp (hx u) i) (tpi_ne_zero.mp (hy u) i))
  apply hno
  refine A.discount ?_ ha ht.divisible ht.priced ?_ (by positivity) (by positivity) ?_
  · intro z
    rw [ht.total, ind_forall]
    exact Finset.prod_congr rfl fun _ _ => target_ind W.isTarget _
  · rw [← bits_le_iff, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact hsize.trans (le_of_eq (by ring))
  ·
    rw [bits_fun _ W.Index, Nat.card_eq_fintype_card, a.card, Fintype.card_prod, Fintype.card_fin]
    simp only [Nat.cast_mul]
    rw [mul_assoc (R : ℝ), inv_mul_cancel_left₀ hR'.ne']
    rw [bits_prod] at hsize
    have he := (inv_mul_le_iff₀ hR').mpr hb
    have hi := (le_add_of_nonneg_right (bits_nonneg (a.U → J))).trans hsize
    apply (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (by positivity))) le_rfl).trans
    linear_combination ((n : ℝ) * (Fintype.card a.H : ℝ)) * he
omit [BlockObstruction] in
private theorem slope {g h u v : ℝ}
    (hg : 0 < g) (hh : 0 ≤ h) (hu : 0 ≤ u) (hgap : u * h < v * g) :
    ∃ α β : ℝ, 0 < α ∧ 0 ≤ β ∧ g = α + β * u ∧ h = β * v - α := by
  have hv : 0 < v := pos_of_mul_pos_left
    ((mul_nonneg hu hh).trans_lt hgap) hg.le
  refine ⟨(v * g - u * h) / (u + v), (g + h) / (u + v),
    div_pos (sub_pos.mpr hgap) (by positivity), by positivity, ?_, ?_⟩ <;>
    field_simp <;> ring
theorem not_ready_of_discount [Fintype X]
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w) (htp : TP L Y w)
    {r : X → X → Prop} (h : Amplifies L Y r w)
    (hr : ∀ x y, Y x ≠ 0 → Y y ≠ 0 → r x y)
    {u v : ℕ} {g h' : ℝ}
    (hg : 0 < g) (hh : 0 ≤ h') (hgap : u * h' < v * g) :
    ∀ᶠ n : ℕ in atTop, ∀ Z D,
      TP (L.pow n) Z ((w - g) * n) →
      TP (L.pow n) D ((w + h') * n) →
      (∀ x, DivBy (Z x) (-↑(u * n))) →
      (∀ x, DivBy (D x) (v * n)) →
      ¬ (Table.splitTable (tpow Y n) Z D n (-↑(u * n)) (v * n)).Ready
        (L.pow n) (fun x => tpow Y n x ≠ 0) (fun x y => ∀ i, r (x i) (y i)) := by
  obtain ⟨a, b, ha, hb, hlow, hhigh⟩ := slope hg hh (by positivity) hgap
  filter_upwards [eventually_ge_atTop 8,
    forbid_tile_table Bool (Option Bool) h hr ha.le hb
      (show 0 < a / 4 by positivity)] with n hn hno
  intro Z D hZ hD hdZ hdD hready
  apply hno _ hready
  refine ⟨fun x => ?_, Table.splitTable_divisible _ _ _ _ _ _
    (hY.pow n).zero_or_one hdZ hdD, ?_⟩
  · rw [Table.splitTable_total, target_ind (hY.pow n)]
  · have hy := htp.tpow n
    rw [mul_comm] at hy
    apply (Table.splitTable_priced hy hZ hD ha.le hlow hhigh).mono
    have h8 : 8 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_left h8 ha.le]
theorem robustPrice (ha : HasAmplifiers)
    (tp : ∀ {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w},
      IsTarget L Y w → TP L Y w) :
    RobustPrice := by
  constructor
  intro X _ L Y w hY u v g h hg hh hgap
  filter_upwards [not_ready_of_discount hY (tp hY) (ha hY)
    (fun _ _ hx hy => .inr ⟨hx, hy⟩) hg hh hgap] with n hno
  rintro ⟨Z, D, hZ, hD, hdZ, hdD, herr⟩
  refine hno Z D hZ hD ?_ ?_ (Table.Controlled.ready ?_)
  · intro x
    obtain ⟨c, hc⟩ := hdZ x
    exact ⟨c, by rw [hc, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]⟩
  · intro x
    rw [DivBy, ← Nat.cast_mul, zpow_natCast]
    exact hdD x
  · obtain ⟨C, fin, code, m, hc, hm⟩ := Table.splitTable_controlled _ _ _ _
      (-↑(u * n)) (v * n) (hY.pow n).zero_or_one herr
    refine ⟨C, fin, code, m, ?_, hm⟩
    intro x y he i
    rcases hc x y he with rfl | ⟨hx, hy⟩
    · exact .inl rfl
    · exact .inr ⟨tpi_ne_zero.mp hx i, tpi_ne_zero.mp hy i⟩
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.TargetPrice ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor
theorem IsTarget.tp {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
    (h : IsTarget L Y w) : TP L Y w := by
  induction h with
  | wire => exact tp_wire _ _ _
  | triple => exact tp_triple _ _ _ _
  | prod h₁ h₂ i₁ i₂ =>
    have := h₁.finite
    have := h₂.finite
    exact i₁.tmul i₂
  | pi h ih =>
    have := fun i => (h i).finite
    exact TP.tpi ih
  | reindex h e he hU ih =>
    have := h.finite
    exact (ih.pull (f := e) (fun _ _ _ => (he ..).mp)).congr fun _ => (hU _).symm
end OAI.NumberTheory.Transcendence.Tensor
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.Final ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
namespace Robust.Label
open Grid
variable (t : Label) {R : ℕ}
theorem perim :
    perim3 t.x t.y t.z = (‖t.u‖ + ‖t.v‖ + ‖t.u + t.v‖) / 2 := by
  rw [show t.u + t.v = t.z - t.x by unfold u v; abel,
    perim3, dist_comm t.x, dist_comm t.y t.z]
  simp only [dist_eq_norm, u, v]
theorem cost_nn : 0 ≤ t.cost := by
  rw [cost, perim]
  have := bits_nonneg t.A
  positivity
public def dir : Side → Plane
  | .h => t.u
  | .v => t.v
  | .d => t.u + t.v
public def corner : Leg → Plane
  | .a => t.x
  | .b => t.y
  | .c => t.z
public def site (R : ℕ) (o : Plane) (p : Point) : Plane :=
  t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • (t.x - t.v)
variable (o : Plane)
theorem site_up (c : Cell R) (l : Leg) :
    t.site R o (up c l) = t.place o c (t.corner l) := by
  cases l <;> simp only [site, up, place, offset, corner, u, v] <;>
    push_cast <;> module
public def downSite (d : Down R) (l : Leg) : Plane :=
  t.site R o (down d l)
theorem perim_down (d : Down R) :
    perim3 (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) =
      (R : ℝ)⁻¹ * perim3 t.x t.y t.z := by
  let p := t.downSite o d
  have e₁ : p .b - p .a = (R : ℝ)⁻¹ • t.v := by
    simp only [p, downSite, down, site, offset]
    push_cast
    module
  have e₂ : p .c - p .b = (R : ℝ)⁻¹ • t.u := by
    simp only [p, downSite, down, site, offset]
    push_cast
    module
  have e₃ : p .c - p .a = (R : ℝ)⁻¹ • (t.u + t.v) := by
    rw [smul_add, ← e₁, ← e₂]
    abel
  change perim3 (p .a) (p .b) (p .c) = _
  rw [perim, perim3, dist_comm (p .a), dist_comm (p .b) (p .c)]
  have hn : 0 ≤ (R : ℝ)⁻¹ := by positivity
  simp only [dist_eq_norm, e₁, e₂, e₃, norm_smul, Real.norm_of_nonneg hn]
  ring
public def track (p : Line R) (i : ℕ) : Plane :=
  t.site R o (shift (p.coord i))
theorem site_shift (R : ℕ) (p : Point) :
    t.site R o (shift p) = t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • t.x := by
  simp only [site, shift, offset]
  push_cast
  module
theorem displacement (p : Line R) (i : ℕ) :
    t.track o p i - t.track o p 0 =
      ((R : ℝ)⁻¹ * i) • t.dir p.side := by
  simp only [track, site_shift, add_sub_add_right_eq_sub]
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp only [Line.coord, offset, Line.side, Tag.side, dir] <;>
    push_cast <;> module
public def bound (C : ℝ) : ℝ := ‖t.u‖ + ‖t.v‖ + C + ‖t.x‖
theorem track_le {C : ℝ} (ho : ‖o‖ ≤ C) (hR : 0 < R) (p : Line R)
    {i : ℕ} (hi : i ≤ p.len) :
    ‖t.track o p i‖ ≤ t.bound C := by
  obtain ⟨h₁, h₂⟩ := p.bounds hi
  rw [track, site_shift, bound]
  apply (norm_add_le ..).trans
  refine add_le_add ((norm_add_le ..).trans
    (add_le_add (t.norm_offset_le hR h₁ h₂) ho)) ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast hR))
public def wires (f : Side → Plane) : Wires Plane where
  E := Tag
  src k := -f k.side
  dst k := f k.side
  alphabet _ := t.A
public abbrev Board (t : Label) (R : ℕ) := (Input R t.A × Output R t.A) × Aux R t.A
public def inLayout (R : ℕ) (o : Plane) : Layout Plane (Input R t.A) :=
  Layout.pi fun c => t.layout.map (t.place o c)
public def outLayout (R : ℕ) (f : Side → Plane) : Layout Plane (Output R t.A) :=
  Layout.pi fun _ => (t.wires f).layout
public def downLayout (d : Down R) : Layout Plane (Tri t.A) :=
  Layout.triple (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) t.A
public def auxLayout (R : ℕ) (o : Plane) : Layout Plane (Aux R t.A) :=
  (Layout.pi (t.downLayout o)).prod
    (Layout.pi fun p => Layout.pi fun i => Layout.atom (t.track o p i) t.A)
public def protocol (R : ℕ) (o : Plane) (f : Side → Plane) : Layout Plane (Board t R) :=
  ((t.inLayout R o).prod (t.outLayout R f)).prod (t.auxLayout R o)
theorem diag_support (x : Tri t.A) : t.tensor x ≠ 0 ↔ Diagonal x := by
  simp [tensor, triple, Diagonal]
theorem in_good (x : Input R t.A) :
    (∀ c, t.tensor (x c) ≠ 0) ↔ Ideal x :=
  forall_congr' fun _ => t.diag_support _
variable (f : Side → Plane)
theorem out_good (z : Output R t.A) :
    (∀ k, (t.wires f).tensor ℂ (z k) ≠ 0) ↔ Paired z := by
  constructor
  · intro h k i
    have hi := tpi_ne_zero.mp (h k) i
    change wire t.A ℂ (z k i) ≠ 0 at hi
    simpa [wire] using hi
  · intro h k
    apply tpi_ne_zero.mpr
    intro i
    change wire t.A ℂ (z k i) ≠ 0
    simpa [wire] using h k i
theorem at_signal (p : Line R) (j : Fin (p.len + 1)) :
    (t.protocol R o f).At (t.track o p j) (fun x => x.2.2 p j) :=
  fun _ _ h => h.2.2 p j rfl
theorem at_up (c : Cell R) (l : Leg) :
    (t.protocol R o f).At (t.site R o (up c l))
      (fun x => l.read (x.1.1 c)) := by
  rw [site_up]
  intro _ _ h
  have he := h.1.1 c _ rfl
  cases l
  · exact he.1 rfl
  · exact he.2.1 rfl
  · exact he.2.2 rfl
theorem at_down (d : Down R) (l : Leg) :
    (t.protocol R o f).At (t.site R o (down d l))
      (fun x => l.read (x.2.1 d)) := by
  intro _ _ h
  have he := h.2.1 d
  cases l
  · exact he.1 rfl
  · exact he.2.1 rfl
  · exact he.2.2 rfl
theorem pays_match (p : Line R) (i : Fin p.len) (b : Bool) :
    Pays (t.protocol R o f) (fun x => Match x.1.1 x.2 p i b) 0 := by
  apply Pays.site (t.track o p (Line.endpoint i b))
  intro x y h
  have hs := t.at_signal o f p _ x y h
  rw [track, p.step] at h
  have hu := t.at_up o f _ _ x y h
  rw [edge] at h
  have hd := t.at_down o f _ _ x y h
  simp only [Match, hs, hu, hd]
theorem pays_down (d : Down R) :
    Pays (t.protocol R o f) (fun x => Diagonal (x.2.1 d)) ((R : ℝ)⁻¹ * t.cost) := by
  have h : Pays (t.downLayout o d) Diagonal ((R : ℝ)⁻¹ * t.cost) := by
    rw [cost, ← mul_assoc, ← t.perim_down o d]
    unfold Pays downLayout
    apply (tp_triple _ _ _ t.A).congr
    intro x
    unfold triple ind
    by_cases hx : Diagonal x
    · exact (if_pos hx).trans (if_pos hx).symm
    · exact (if_neg hx).trans (if_neg hx).symm
  exact h.pull fun _ _ _ he => he.2.1 d
public def connector (p : Line R) : ℝ :=
  dist (-f p.side) (t.track o p 0) + dist (f p.side) (t.track o p p.len)
theorem pays_connect (p : Line R) :
    Pays (t.protocol R o f) (fun x =>
      (x.1.2 p.1 p.2).1 = x.2.2 p 0 ∧
      (x.1.2 p.1 p.2).2 = x.2.2 p (Fin.last _)) (t.connector o f p * bits t.A) := by
  rw [connector, add_mul]
  apply Pays.both
  · exact Pays.eq (fun _ _ h => (h.1.2 p.1 p.2).1 rfl) (t.at_signal o f p 0)
  · exact Pays.eq (fun _ _ h => (h.1.2 p.1 p.2).2 rfl) (t.at_signal o f p (Fin.last _))
public def auxCost (R : ℕ) : ℝ := ((R : ℝ) + 1)^2 * ((R : ℝ)⁻¹ * t.cost)
theorem pays_all_down :
    Pays (t.protocol R o f) (fun x => ∀ d, Diagonal (x.2.1 d)) (t.auxCost R) := by
  classical
  refine (Pays.all (t.pays_down o f)).mono ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, auxCost]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) t.cost_nn)
  have hd : Fintype.card (Down R) ≤ Fintype.card (Cell (R + 1)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simp only [Cell, Fintype.card_prod, Fintype.card_fin] at hd
  rw [sq]
  exact_mod_cast hd
public def totalCost (R : ℕ) (o : Plane) (f : Side → Plane) : ℝ :=
  t.auxCost R + ∑ p : Line R, t.connector o f p * bits t.A
theorem pays_protocol [NeZero R] :
    Pays (t.protocol R o f) (fun x => Valid x.1.1 x.1.2 x.2) (t.totalCost R o f) := by
  rw [totalCost, ← zero_add (t.auxCost R + _)]
  apply Pays.both
  · apply Pays.both_zero
    · apply Pays.site
      exact (t.at_up o f (R := R) origin .a).then_apply (· = 0)
    · exact Pays.all_zero fun p => Pays.all_zero fun i =>
        Pays.all_zero fun b => t.pays_match o f p i b
  · exact (t.pays_all_down o f).both (Pays.all (t.pays_connect o f))
theorem extract [NeZero R] {δ : ℝ}
    (hc : t.totalCost R o f ≤ ((t.wires f).cost - t.cost + δ) * R) :
    t.Extract (t.wires f) δ (t.place (R := R) o) (Fin R) := by
  unfold Extract
  rw [Fintype.card_fin]
  refine CanRoute.mono ?_ hc
  change CanRoute (t.inLayout R o) (fun x => ∀ c, t.tensor (x c) ≠ 0)
    (fun x y => ∀ c, t.tensor ((x - y) c) ≠ 0)
    (t.outLayout R f) (fun z => ∀ k, (t.wires f).tensor ℂ (z k) ≠ 0) _
  simp only [in_good, out_good]
  refine CanRoute.additive (N := t.auxLayout R o)
    (fun x => Valid x.1.1 x.1.2 x.2) (t.pays_protocol o f)
    (fun _ _ => Valid.sub)
    (fun _ _ _ hx h => h.sound hx)
    (fun _ => Valid.complete)
    (fun _ _ hx h => h.ker hx)
    (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ => id)
theorem extend_far (d : Plane) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Plane, ∀ (x y : Plane) (s : ℝ),
      ‖x‖ ≤ B → ‖y‖ ≤ B → y - x = s • d →
      dist (-p) x + dist p y ≤ dist (-p) p - s * ‖d‖ + ε := by
  obtain ⟨M, hM, hB⟩ : ∃ M : ℝ, 0 < M ∧ B^2 ≤ M * ε :=
    ⟨_, show 0 < B^2 / ε + 1 by positivity, (div_le_iff₀ hε).mp (by linarith)⟩
  obtain ⟨p, hp, hpd⟩ : ∃ p : Plane, ‖p‖ = M ∧ inner ℝ p d = M * ‖d‖ := by
    by_cases hd : d = 0
    · simpa [hd] using exists_norm_eq Plane hM.le
    refine ⟨(M / ‖d‖) • d, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
  refine ⟨p, ?_⟩
  intro x y s hx hy he
  have len : dist (-p) p = 2 * M := by
    rw [dist_comm, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hp]
    norm_num
  have proj : inner ℝ p y - inner ℝ p x = s * (M * ‖d‖) := by
    rw [← inner_sub_right, he, real_inner_smul_right, hpd]
  rw [len, dist_comm (-p) x, dist_eq_norm, dist_eq_norm, sub_neg_eq_add, add_comm x p]
  apply le_of_mul_le_mul_left _ hM
  have add := norm_add_sq_real p x
  have sub := norm_sub_sq_real p y
  rw [hp] at add sub
  linarith only [add, sub, proj, hB,
    pow_le_pow_left₀ (norm_nonneg _) hx 2,
    pow_le_pow_left₀ (norm_nonneg _) hy 2,
    sq_nonneg (M - ‖p + x‖), sq_nonneg (M - ‖p - y‖)]
private theorem sum_tag (g : Tag → ℝ) :
    ∑ i, g i = g .h + g .v + g .upper + g .lower := by
  rw [show (Finset.univ : Finset Tag) = {.h, .v, .upper, .lower} by
    ext i; cases i <;> simp]
  simp [add_assoc]
public def run (p : Line R) : ℝ :=
  ((R : ℝ)⁻¹ * p.len) * ‖t.dir p.side‖
theorem sum_run (k : Fin R) :
    ∑ i, t.run (k, i) = 2 * perim3 t.x t.y t.z := by
  have hR : 0 < (R : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt k.isLt
  rw [sum_tag, perim]
  simp only [run, Line.len, Line.side, Tag.side, dir]
  rw [Nat.cast_sub k.isLt.le]
  field_simp
  ring
public def length (f : Side → Plane) (i : Tag) : ℝ :=
  dist (-f i.side) (f i.side)
theorem connector_budget {ε : ℝ}
    (h : ∀ p : Line R, t.connector o f p ≤ length f p.2 - t.run p + ε) :
    ∑ p : Line R, t.connector o f p * bits t.A ≤
      ((t.wires f).cost - 2 * t.cost + 4 * ε * bits t.A) * R := by
  have he : ∑ _ : Tag, ε = 4 * ε := by rw [sum_tag]; ring
  have hw : (∑ i, length f i) * bits t.A = (t.wires f).cost := by
    rw [Finset.sum_mul]
    rfl
  rw [Fintype.sum_prod_type, mul_comm _ (R : ℝ)]
  conv_rhs =>
    rw [← Fintype.card_fin R, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  apply (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (h (k, i)) (bits_nonneg _)).trans
  dsimp only
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_run, he, ← hw, cost]
  exact le_of_eq (by ring)
open Filter
theorem aux_budget {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, t.auxCost R ≤ (t.cost + δ) * R := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * t.cost / δ)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 1] with R hR h1
  have h : 3 * t.cost ≤ R * δ := (div_le_iff₀ hδ).mp
    (hk.le.trans (by exact_mod_cast hR))
  have h1' : 1 ≤ (R : ℝ) := by exact_mod_cast h1
  have hpos : 0 < (R : ℝ) := zero_lt_one.trans_le h1'
  rw [auxCost]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hpos.le,
    mul_le_mul_of_nonneg_right h1' t.cost_nn]
theorem hasGrid : t.HasGrid := by
  intro δ hδ C _
  let ε := (δ / 2) / (4 * bits t.A + 1)
  have hn := bits_nonneg t.A
  have hε : 0 < ε := by unfold ε; positivity
  have he : 4 * ε * bits t.A ≤ δ / 2 := by
    have e : ε * (4 * bits t.A + 1) = δ / 2 := div_mul_cancel₀ _ (by positivity)
    linarith only [e, hε]
  choose f hf using fun s => extend_far (t.dir s) (t.bound C) hε
  refine ⟨t.wires f, ?_⟩
  filter_upwards [t.aux_budget (half_pos hδ), eventually_gt_atTop 0] with R haux hR
  intro o ho
  have : NeZero R := ⟨hR.ne'⟩
  apply extract
  have hconn (p : Line R) : t.connector o f p ≤ length f p.2 - t.run p + ε :=
    hf p.side _ _ _
      (t.track_le o ho hR p (Nat.zero_le _))
      (t.track_le o ho hR p le_rfl)
      (t.displacement o p p.len)
  apply (add_le_add haux (t.connector_budget o f hconn)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity)
end Robust.Label
open Robust
theorem Robust.Book.amplifies (b : Book) :
    Amplifies b.layout b.tensor b.Similar b.cost :=
  b.amplifies_of_hasGrid Label.hasGrid
theorem hasAmplifiers : HasAmplifiers :=
  Book.sufficient Book.amplifies
theorem RobustPrice.assemblyStep [BlockObstruction] : RobustPrice := by
  exact Robust.robustPrice hasAmplifiers IsTarget.tp
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Spec ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo
open OAI.NumberTheory.Transcendence.Arith
open scoped Kronecker
public abbrev lg := Real.logb 2
public structure Levels where
  b : ℝ
  h : ℝ
  C : ℝ
  η : ℝ
  k : ℝ
  G : ℝ
  A : ℝ
  J : ℕ
namespace Levels
variable (p : Levels)
public def P : ℝ := 10^4 * (p.C + p.b + p.h)^2
public def γ : ℝ := p.G / lg p.k
public def s : ℝ := (2:ℝ)^(-12 * (p.P+10) * p.G)
public def R : ℝ := 10^6 * p.P * p.A / p.η
public structure Valid : Prop where
  bread : 1 ≤ p.b
  hexchange : 0 ≤ p.h
  dim : 2 ≤ p.C
  gap : 0 < p.η
  gap_le : p.η ≤ 1
  scale : 2 ≤ p.k
  gain : 10^6 * p.P / p.η ≤ p.G
  allowance : 2 ≤ p.A
  cat : 0 < p.J
  slope : p.γ ≤ 1/100
end Levels
public def ht (γ : ℝ) := Real.sqrt (γ + γ^2)
public inductive Site : Type where
  | chord (i : Bool)
  | rail (i : Bool)
  | hub
  deriving DecidableEq, Fintype
open Site
public def point (γ : ℝ) : Site → Plane
  | chord i => !₂[if i then 1 else 0, 0]
  | rail i => !₂[if i then 1 else 0, ht γ]
  | hub => !₂[1/2, ht γ]
public abbrev Label := { I : Finset Site // 2 ≤ I.card }
public abbrev Leg (I : Label) := { s // s ∈ I.val }
scoped instance (I : Label) : Nonempty (Leg I) :=
  I.val.nonempty_coe_sort.mpr (Finset.card_pos.mp (lt_of_lt_of_le (by decide) I.property))
public def perimeter (γ : ℝ) (I : Label) : ℝ :=
  if I.val.card ≤ 3 then
    Finset.univ.sup' Finset.univ_nonempty fun t : Leg I × Leg I × Leg I =>
      perim3 (point γ t.1) (point γ t.2.1) (point γ t.2.2)
  else if ∃ i, chord i ∉ I.val then
    (1 + ht γ + Real.sqrt (1 + (ht γ)^2)) / 2
  else if ∃ i, rail i ∉ I.val then
    (2 + ht γ + γ) / 2
  else
    1 + ht γ
public structure Shape (p : Levels) where
  N : ℝ
  M : ℝ
  alphabet : Label → ℕ
  alphabet_pos : ∀ I, 0 < alphabet I
  state : Bool → ℕ
  middle : ℕ
  memOut : Bool → ℕ
  memIn : Bool → ℕ
namespace Shape
variable {p : Levels} (s : Shape p)
public abbrev Symbol (I : Label) := Fin (s.alphabet I)
public abbrev Entry := ∀ I, Leg I → s.Symbol I
public abbrev Local (x : Site) := ∀ I : { I : Label // x ∈ I.val }, s.Symbol I.val
public def atSite (e : s.Entry) (x : Site) : s.Local x := fun I => e I.val ⟨x, I.property⟩
public def Y (e : s.Entry) : ℂ := ∏ I, if ∀ i j, e I i = e I j then 1 else 0
public def price : ℝ := ∑ I, perimeter p.γ I * lg (s.alphabet I)
public def baseline : ℝ := lg s.N + lg s.M + lg p.J
public structure Valid (m : ℕ) : Prop where
  N_one : 1 ≤ s.N
  M_one : 1 ≤ s.M
  N_le : s.N ≤ (2:ℝ)^(p.A*m)
  M_le : s.M ≤ p.C * p.k^(p.b+p.h)
  size_le : (Fintype.card s.Entry : ℝ) ≤ (2:ℝ)^(p.A*m)
  state_le (i) : s.state i ≤ s.N
  middle_le : s.middle ≤ s.N
  out_le (i) : s.memOut i ≤ s.M
  in_le (i) : s.memIn i ≤ s.M
  target : s.baseline + (p.b+2*p.h)*p.G - 10*lg p.C ≤ s.price
public abbrev State (i) := Fin (s.state i)
public abbrev Mid := Fin s.middle
public abbrev Out (i) := Fin (s.memOut i)
public abbrev In (i) := Fin (s.memIn i)
public abbrev Row (i) := s.State i × s.Out i
public abbrev Col (i) := s.Mid × s.In i
public abbrev StatePair := ∀ i, s.State i
public abbrev Memory := ∀ i, s.Out i × s.In i
public abbrev Seam := s.StatePair × s.Memory
public abbrev Route := s.Seam × (Bool → Fin p.J)
public def Plug : Site → Type
  | chord i => s.State i
  | rail i => s.Out i × Fin p.J
  | hub => ∀ i, s.In i × Fin p.J
public def plug (r : s.Route) : ∀ x, s.Plug x
  | chord i => r.1.1 i
  | rail i => ((r.1.2 i).1, r.2 i)
  | hub => fun i => ((r.1.2 i).2, r.2 i)
public abbrev Stops (R : Type) := ∀ x, s.Local x → s.Plug x → R
public abbrev Gates (R : Type) := ∀ i, Matrix (s.Row i) (s.Col i) R
section
variable {R : Type} [CommSemiring R]
public def seam (g : s.Gates R) (z : s.Seam) : R :=
  ∑ k : s.Mid, ∏ i, g i (z.1 i, (z.2 i).1) (k, (z.2 i).2)
public def close (v : s.Seam → R) (t : s.Stops R) (e : s.Entry) : R :=
  ∑ r : s.Route, v r.1 * ∏ x : Site, t x (s.atSite e x) (s.plug r x)
public def output (g : s.Gates R) (t : s.Stops R) : s.Entry → R :=
  s.close (s.seam g) t
end
public structure Cell where
  n : ℕ
  r : ℕ
  D : ℕ
  n_pos : 0 < n
  r_pos : 0 < r
  D_pos : 0 < D
public abbrev Cell.N (c : Cell) := Bool → Fin c.n
public abbrev Cell.U (c : Cell) := Bool → Fin c.r
public abbrev Cell.Plan (c : Cell) := (c.N × c.U) × Fin c.D
public structure Fill (c : Cell) (R : Type) where
  atEnd (i) : s.State i → Fin c.n → Fin c.r → R
  atMid : c.N → Fin c.D → R
  atHub : s.Memory → c.U → Fin c.D → R
public def cell {c : Cell} {R : Type} [CommSemiring R] (f : s.Fill c R) (z : s.Seam) : R :=
  ∑ h : c.Plan, f.atMid h.1.1 h.2 * f.atHub z.2 h.1.2 h.2 *
    ∏ i, f.atEnd i (z.1 i) (h.1.1 i) (h.1.2 i)
public structure Cells where
  ν : ℝ
  τ : ℝ
  num : ℕ
  c : Fin num → Cell
  ν_nonneg : 0 ≤ ν
  τ_nonneg : 0 ≤ τ
  gap : ν + 2*τ ≤ p.b + 2*p.h - p.η
  count : num ≤ p.C * p.k^ν
  slant (i) : (c i).r ≤ p.C * p.k^τ
  rise (i) : ht p.γ * lg (c i).D ≤ 1
  volume : ∑ i, ((c i).n : ℝ) * (c i).r ≤ p.C * s.N
public def cells (l : s.Cells) {R : Type} [CommSemiring R] (f : ∀ i, s.Fill (l.c i) R)
    (z : s.Seam) : R :=
  ∑ i, s.cell (f i) z
public def Terminal {K : Type} [Field K] (g : s.Gates K) : Prop :=
  ∃ l f, s.seam g = s.cells l f
public structure Family (E : Type) [Field E] where
  Param : Type
  [finite : Finite Param]
  gates : s.Gates (MvPolynomial Param E)
public noncomputable instance _inst_fam_fin {p : Levels} {s : Shape p} {E : Type} [Field E] (F : s.Family E) : Finite F.Param := F.finite
namespace Family
variable {s} {E : Type} [Field E] (F : s.Family E)
public def specialize {K : Type} [Field K] (σ : E →+* K) (x : F.Param → K) : s.Gates K :=
  fun i => (F.gates i).map (MvPolynomial.eval₂Hom σ x)
public def Degree (d : ℕ) : Prop :=
  ∀ i a b, (F.gates i a b).totalDegree ≤ d
public def Height (m : ℕ) (H : ℝ) : Prop :=
  ∃ h : Option Nat.Primes → ℝ,
    (∀ v, 0 ≤ h v) ∧ Summable h ∧ (∑' v, h v) ≤ H*m ∧
    ∀ (v : Emb E) i a b,
      if v.base = none then
        ∑ t ∈ (F.gates i a b).support, v.abv ((F.gates i a b).coeff t)
          ≤ (2:ℝ)^(h v.base)
      else ∀ t, v.abv ((F.gates i a b).coeff t) ≤ (2:ℝ)^(h v.base)
end Family
public structure Gauge (K : Type) [Field K] where
  outer (i) : (Matrix (s.State i) (s.State i) K)ˣ
  inner : (Matrix s.Mid s.Mid K)ˣ
public def right {K : Type} [Field K] (h : s.Gauge K) : Bool → Matrix s.Mid s.Mid K
  | false => h.inner.val
  | true => h.inner.inv.transpose
public def gauge {K : Type} [Field K] (h : s.Gauge K) (g : s.Gates K) : s.Gates K :=
  fun i =>
    ((h.outer i).val ⊗ₖ (1 : Matrix (s.Out i) (s.Out i) K)) * g i *
    (s.right h i ⊗ₖ (1 : Matrix (s.In i) (s.In i) K))
public def Cost {K : Type} [Field K] (r : ℝ) (g : s.Gates K) : Prop :=
  ∀ i, (g i).rank ≤ r * (s.N * s.M)
public def Close {K : Type} [NormedField K] (r prec : ℝ) (g g' : s.Gates K) : Prop :=
  ∃ c, s.Cost r c ∧ ∀ i a b, ‖g i a b - (g' i a b + c i a b)‖ ≤ (2:ℝ)^(-prec)
variable {E : Type} [Field E]
public def Good (r : ℝ) (F : s.Family E) : Prop :=
  ∃ (σ : E →+* ℂ)
    (x : Bool → F.Param → ℂ)
    (c : Bool → s.Gates ℂ)
    (t : Bool → s.Stops ℂ),
    (∀ i, s.Cost r (c i)) ∧
    4 * ∑ e, ‖s.Y e - (∑ i, s.output (F.specialize σ (x i) + c i) (t i) e)‖ ^ 2
      ≤ ∑ e, ‖s.Y e‖ ^ 2
public def Move {K : Type} [NormedField K] (more : ℝ → s.Family E → Prop)
    (j : ℕ) (pre prec : ℝ) (g : Bool → s.Gates K) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ pre + r ≤ p.s ∧ (
    (∀ i, ∃ g', s.Terminal g' ∧ s.Close r prec (g i) g')
    ∨ ∃ (F' : s.Family E) (σ : E →+* K),
        more (pre + r) F' ∧
        ∀ i, ∃ x h,
          s.Close r (prec * j^2) (g i) (s.gauge h (F'.specialize σ x)))
public def threshold (m : ℕ) : ℝ := (2:ℝ)^((m:ℝ)^((3:ℝ)/4))
variable [NumberField E]
public def Stage (m degree j : ℕ) (more : ℝ → s.Family E → Prop)
    (pre : ℝ) (F : s.Family E) : Prop :=
  F.Degree degree ∧
  ∀ x : Bool → F.Param → ℤ, (∀ i a, |(x i a : ℝ)| ≤ threshold m) →
    ∃ (H d : ℝ) (free : Finset (Place E)),
      1 ≤ H ∧ F.Height m H ∧
      0 < d ∧
      d ≤ ∑ w ∈ free, w.weight ∧
      ∀ w ∈ free, s.Move more j pre (p.R^20 * (1+H) / d * m)
        (fun i => F.specialize (algebraMap E w.Completion) (fun a => (x i a : ℤ)))
public def Tree (m degree : ℕ) : ℕ → ℕ → ℝ → s.Family E → Prop
  | 0 => fun _ _ _ => False
  | depth + 1 => fun j => s.Stage m degree j (Tree m degree depth (j+1))
end Shape
public def SensorPrinciple : Prop :=
  ∀ (p : Levels), p.Valid → ∀ (degree depth : ℕ),
    ∀ᶠ m in Filter.atTop, ∀ (s : Shape p), s.Valid m →
      ∀ (E : Type) [Field E] [NumberField E] (r : ℝ) (F : s.Family E),
        s.Good r F → ¬ s.Tree m degree depth 1 r F
end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatSpec ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo
open scoped Classical
public def blockTensor (s : Finset Plane) {I X : Type} [Fintype I] (t : I → X → ℂ)
    (p : X × (↥s → I)) : ℂ :=
  ∑ i, if p.2 = (fun _ => i) then t i p.1 else 0
public structure FlatTest where
  ρ {X : Type} (L : Layout Plane X) (t : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (t) : 0 ≤ ρ L t
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {t u} :
    L.Res t M u → ρ M u ≤ ρ L t
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (t) :
    ρ (Layout.pi L) (tpi t) = ∏ i, ρ (L i) (t i)
  directSum (s : Finset Plane) (hs : 2 ≤ s.card) :
    ∃ a : ℝ, 0 < a ∧ ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X),
      L.supp ⊆ s → ∀ {I : Type} [Fintype I] [Nonempty I] (t : I → X → ℂ),
        ρ (L.prod (Layout.shared Subtype.val I)) (blockTensor s t) ^ a⁻¹ =
          ∑ i, ρ L (t i) ^ a⁻¹
  bit (x y : Plane) :
    ρ (Layout.wire x y Bool) (wire Bool ℂ) = (2:ℝ) ^ dist x y
public def FlatBound : Prop :=
  ∀ (p : Levels), p.Valid → ∀ (s : Shape p) (h : FlatTest),
    h.ρ (Layout.pi fun I =>
      Layout.shared (fun i : Leg I => point p.γ i.val) (s.Symbol I))
      s.Y ≤ 2 ^ s.price
end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical
public def FTP {X : Type} (L : Layout Plane X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ v : SensorTwo.FlatTest, v.ρ L T ≤ (2 : ℝ) ^ p
public def width (S : Finset Plane) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian Plane)
  else 0
public structure Label where
  S : Finset Plane
  nonempty : S.Nonempty
  size : ℕ
  two : 2 ≤ size
namespace Label
variable (l : Label)
public instance : NeZero l.size := ⟨(lt_of_lt_of_le (by decide) l.two).ne'⟩
public abbrev Index := ↥l.S → Fin l.size
public def layout : Layout Plane l.Index :=
  Layout.shared Subtype.val _
public def tensor : l.Index → ℤ :=
  shared _ _ _
public def cost : ℝ :=
  width l.S * Real.logb 2 l.size
end Label
public structure Target where
  n : ℕ
  label : Fin n → Label
namespace Target
variable (t : Target)
public abbrev Index := ∀ i, (t.label i).Index
public def layout : Layout Plane t.Index :=
  Layout.pi fun i => (t.label i).layout
public def Y : t.Index → ℤ :=
  tpi fun i => (t.label i).tensor
public def cost : ℝ := ∑ i, (t.label i).cost
public def support : Finset Plane :=
  Finset.univ.biUnion (fun i => (t.label i).S)
end Target
lemma Target.Y_entry (t : Target) (x : t.Index) : t.Y x = 0 ∨ t.Y x = 1 := by
  unfold Target.Y tpi
  by_cases h : ∃ i, (t.label i).tensor (x i) = 0
  · obtain ⟨i, hi⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  refine Or.inr (Finset.prod_eq_one fun i _ => ?_)
  have hi : (t.label i).tensor (x i) ≠ 0 := fun he => h ⟨i, he⟩
  unfold Label.tensor shared at *
  dsimp only
  split at hi
  · exact if_pos ‹_›
  · exact (hi rfl).elim
lemma FTP.mono {X : Type} {L : Layout Plane X} {T : X → ℂ} {p q : ℝ}
    (h : FTP L T p) (hp : p ≤ q) : FTP L T q :=
  fun v => (h v).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
public def logBot (x : ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x
public def expBot (x : WithBot ℝ) : ℝ := WithBot.recBotCoe 0 Real.exp x
public def scaleBot (a : ℝ) (x : WithBot ℝ) : WithBot ℝ := x.map (a * ·)
public def soft {I : Type*} [Fintype I] (w : ℝ) (c : I → WithBot ℝ) : WithBot ℝ :=
  if w = 0 then Finset.univ.sup c else
    scaleBot w (logBot (∑ i, expBot (scaleBot w⁻¹ (c i))))
public def IsBlock {S X K : Type} [Zero K] {I : Type*} (s : Finset S)
    (L : Layout S X) (T : I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j
public structure FlexPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) where
  val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ
  ultra : IsNonarchimedean v
  val_eq_bot {X : Type} [Finite X] {L : Layout S X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout S X) (c : K) (T) :
    val L (c • T) = logBot (v c) + val L T
  mono_kernel {X Y : Type} [Fintype X] [Finite Y]
      {L : Layout S X} {M : Layout S Y} {T U}
      {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
      (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    val M U ≤ val L T
public structure Price {S K : Type} [Field K] (W : Finset S → ℝ) (v : AbsoluteValue K ℝ)
    extends FlexPrice S v where
  width_nonneg (s : Finset S) (hs : s.Nonempty) : 0 ≤ W s
  width_singleton (a : S) : W {a} = 0
  direct {X I : Type} [Finite X] [Fintype I] {s : Finset S} {L : Layout S X}
      {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) :
    val L (∑ i, T i) = soft (W s) (fun i => val L (T i))
public def FlexPrice.real {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (P : FlexPrice S v) [Finite X] (L : Layout S X) (T : X → K) : ℝ :=
  (P.val L T).unbotD 0
public abbrev PlanePrice {K : Type} [Field K] (v : AbsoluteValue K ℝ) := Price Flat.width v
public def trivAV (K : Type) [Field K] : AbsoluteValue K ℝ := .trivial
public structure ColdPrice (K : Type) [Field K] extends Price Flat.width (trivAV K) where
  hom {X : Type} [Finite X] (L : Layout Plane X) (T) {a : ℝ} (ha : 0 < a) :
    val (L.map (a • ·)) T = scaleBot a (val L T)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Pricing ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public structure Pricing (R K : Type) [CommRing R] [Field K] where
  v : AbsoluteValue K ℝ
  price : PlanePrice v
  map : R →+* K
  integral (r : R) : v (map r) ≤ 1
variable {R K : Type} [CommRing R] [Field K]
public def ColdPrice.pricing (P : ColdPrice K) : Pricing K K where
  v := trivAV K
  price := P.toPrice
  map := .id K
  integral r := by
    classical
    change (if r = 0 then 0 else (1 : ℝ)) ≤ 1
    split <;> simp
public def Pricing.comp {R' : Type} [CommRing R'] (P : Pricing R K) (f : R' →+* R) : Pricing R' K where
  v := P.v
  price := P.price
  map := P.map.comp f
  integral r := P.integral (f r)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Reduction ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
public def IsReduction {A R k : Type} [Field A] [CommRing R] [Field k]
    (P : Pricing R A) (ρ : R →+* k) (J : ColdPrice k) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → R),
    J.val L (ρ ∘ T) ≤ P.price.val L (P.map ∘ T)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Defs ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
public structure Bose (R L X : Type) [CommRing R] where
  label : View Plane L
  row : X → Pair
  I : Type
  [fin : Finite I]
  loc : I → Pair
  tap : I → Signal R L X
public noncomputable instance _inst_bose_fin {R L X : Type} [CommRing R] (b : Bose R L X) : Finite b.I := b.fin
namespace Bose
variable {R S L L' X Y : Type} [CommRing R] [CommRing S]
public inductive Taps (T : Bose R L X) : Signal R L X → Pair → Prop
  | tap (i : T.I) : Taps T (T.tap i) (T.loc i)
  | row (x : X) : Taps T (Signal.var x) (T.row x)
  | has {z : L → R} {s : Plane} (h : T.label.center.Has s z) :
      Taps T (Signal.C z) ⟨s, 0⟩
  | zero (a : Pair) : Taps T 0 a
  | add {x y : Signal R L X} {a : Pair}
      (hx : Taps T x a) (hy : Taps T y a) : Taps T (x + y) a
  | mul {x y : Signal R L X} {s : Plane} {a b : ℝ}
      (hx : Taps T x ⟨s, a⟩) (hy : Taps T y ⟨s, b⟩) : Taps T (x * y) ⟨s, a + b⟩
  | convex {z : Signal R L X} {a b : Pair}
      (ha : Taps T z a) (hb : Taps T z b) {u v : ℝ}
      (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u + v = 1) :
      Taps T z (u • a + v • b)
  | lower {z : Signal R L X} {s : Plane} {a b : ℝ}
      (ha : Taps T z ⟨s, a⟩) (h : b ≤ a) : Taps T z ⟨s, b⟩
public inductive Read (T : Bose R L X) : Signal R L X → PL → Prop
  | tap {z : Signal R L X} {a : Pair} (h : T.Taps z a) : Read T z a.pl
  | add {x y : Signal R L X} {f g : PL} (hx : Read T x f) (hy : Read T y g) :
      Read T (x + y) (f ⊓ g)
  | sup {z : Signal R L X} {f g : PL} (hf : Read T z f) (hg : Read T z g) :
      Read T z (f ⊔ g)
  | mono {z : Signal R L X} {f g : PL} (hf : Read T z f) (h : g ≤ f) :
      Read T z g
public def Tapped (T : Bose R L X) (z : Signal R L X) (f : PL) : Prop :=
  f.Cvx ∧ ∀ a : Pair, a.pl ≤ f → T.Taps z a
public structure Embeds (T : Bose R L X) (U : Bose R L Y) (f : X → Y) : Prop where
  inj : Function.Injective f
  label : T.label.center ≤ U.label.center
  row (x : X) : U.row (f x) = T.row x
  tap (i : T.I) : U.Taps (Signal.rename f (T.tap i)) (T.loc i)
public abbrev empty (R : Type) [CommRing R] (V : View Plane L) : Bose R L Empty where
  label := V
  row := Empty.elim
  I := Empty
  loc := Empty.elim
  tap := Empty.elim
public abbrev addTaps (T : Bose R L X) {J : Type} [Finite J] (a : J → Pair) (z : J → Signal R L X) :
    Bose R L X where
  label := T.label
  row := T.row
  I := T.I ⊕ J
  loc := Sum.elim T.loc a
  tap := Sum.elim T.tap z
public abbrev addTap (T : Bose R L X) (a : Pair) (z : Signal R L X) : Bose R L X :=
  T.addTaps (fun _ : Unit => a) (fun _ => z)
public abbrev addRows (T : Bose R L X) (r : Y → Pair) : Bose R L (X ⊕ Y) where
  label := T.label
  row := Sum.elim T.row r
  I := T.I
  loc := T.loc
  tap i := Signal.rename Sum.inl (T.tap i)
public abbrev map (T : Bose R L X) (f : R →+* S) : Bose S L X where
  label := T.label
  row := T.row
  I := T.I
  loc := T.loc
  tap i := Signal.map f (T.tap i)
public abbrev comap (T : Bose R L X) (f : L' → L) : Bose R L' X where
  label := T.label.comap f
  row := T.row
  I := T.I
  loc := T.loc
  tap i := Signal.comap f (T.tap i)
public def setLabel (T : Bose R L X) (V : View Plane L) : Bose R L X :=
  { T with label := V }
public abbrev prod (T : Bose R L X) (U : Bose R L' Y) : Bose R (L × L') (X ⊕ Y) where
  label := T.label.prod U.label
  row := Sum.elim T.row U.row
  I := T.I ⊕ U.I
  loc := Sum.elim T.loc U.loc
  tap := Sum.elim
    (fun i => Signal.comap Prod.fst (Signal.rename Sum.inl (T.tap i)))
    (fun i => Signal.comap Prod.snd (Signal.rename Sum.inr (U.tap i)))
public abbrev place (T : Bose R L X) (r : X → Pair) (a : T.I → Pair) : Bose R L X :=
  { T with row := r, loc := a }
public abbrev model {I : Type} [Finite I] [Fintype X] (r : X → Pair) (a : I → Pair)
    (A : I → X → R) : Bose R Unit X where
  label := ⊥
  row := r
  I := I
  loc := a
  tap i := Signal.lin (A i) Signal.var
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor
variable {R S L L' X Y Z : Type} [CommRing R] [CommRing S]
  {T : Bose R L X} {U : Bose R L Y}
  {x y : Signal R L X} {a : Pair} {f g : PL}
section transport
variable {V : Bose S L' Y}
lemma Taps.transport (hx : T.Taps x a) (F : Signal R L X →+* Signal S L' Y)
    (ht : ∀ i, V.Taps (F (T.tap i)) (T.loc i))
    (hr : ∀ x, V.Taps (F (Signal.var x)) (T.row x))
    (hc : ∀ {z : L → R} {s}, T.label.center.Has s z → V.Taps (F (Signal.C z)) ⟨s, 0⟩) :
    V.Taps (F x) a := by
  induction hx with
  | tap i => exact ht i
  | row x => exact hr x
  | has hz => exact hc hz
  | zero => rw [map_zero]; exact .zero _
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | mul _ _ ix iy => rw [map_mul]; exact .mul ix iy
  | convex _ _ hu hv huv ia ib => exact .convex ia ib hu hv huv
  | lower _ h ix => exact .lower ix h
lemma Read.transport (hx : T.Read x f) (F : Signal R L X →+ Signal S L' Y)
    (ht : ∀ {x a}, T.Taps x a → V.Taps (F x) a) :
    V.Read (F x) f := by
  induction hx with
  | tap h => exact .tap (ht h)
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | sup _ _ ix iy => exact .sup ix iy
  | mono _ h ix => exact .mono ix h
end transport
lemma Embeds.taps {e : X → Y} (h : T.Embeds U e) (hx : T.Taps x a) :
    U.Taps (Signal.rename e x) a := by
  refine hx.transport (Signal.rename e).toRingHom h.tap (fun u => ?_) (fun hz => ?_)
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Signal.rename_var, ← h.row]
    exact .row _
  · simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Signal.rename_C]
    exact .has fun _ _ hr => hz (h.label hr)
lemma Embeds.read {e : X → Y} (h : T.Embeds U e) (hx : T.Read x f) :
    U.Read (Signal.rename e x) f :=
  hx.transport (Signal.rename e).toAddMonoidHom h.taps
lemma Embeds.tapped {e : X → Y} (h : T.Embeds U e) (hx : T.Tapped x f) :
    U.Tapped (Signal.rename e x) f :=
  ⟨hx.1, fun _ ha => h.taps (hx.2 _ ha)⟩
lemma Taps.map (hx : T.Taps x a) (φ : R →+* S) :
    (T.map φ).Taps (Signal.map φ x) a := by
  refine hx.transport _ (fun i => Taps.tap (T := T.map φ) i) (fun u => ?_) (fun hz => ?_)
  · rw [Signal.map_var]
    exact Taps.row (T := T.map φ) u
  · rw [Signal.map_C]
    exact .has fun _ _ hr => congrArg φ (hz hr)
lemma Read.map (hx : T.Read x f) (φ : R →+* S) :
    (T.map φ).Read (Signal.map φ x) f :=
  hx.transport (Signal.map φ).toAddMonoidHom fun h => h.map φ
lemma Taps.comap (hx : T.Taps x a) (c : L' → L) :
    (T.comap c).Taps (Signal.comap c x) a := by
  refine hx.transport (Signal.comap c).toRingHom
    (fun i => Taps.tap (T := T.comap c) i) (fun u => Taps.row (T := T.comap c) u)
    (fun {z s} hz => ?_)
  change (T.comap c).Taps (Signal.C (z ∘ c)) _
  exact .has fun _ _ hr => hz ⟨hr.1, fun e => congrArg c (hr.2 e)⟩
lemma Read.comap (hx : T.Read x f) (c : L' → L) :
    (T.comap c).Read (Signal.comap c x) f :=
  hx.transport (Signal.comap c).toAddMonoidHom fun h => h.comap c
lemma embeds_id {T' : Bose R L X}
    (hl : T.label.center ≤ T'.label.center) (hr : T'.row = T.row)
    (ht : ∀ i, T'.Taps (T.tap i) (T.loc i)) :
    T.Embeds T' id where
  inj := Function.injective_id
  label := hl
  row u := congrFun hr u
  tap i := by simpa only [Signal.rename_id] using ht i
lemma Embeds.refl (T : Bose R L X) : T.Embeds T id := embeds_id le_rfl rfl Taps.tap
lemma Embeds.trans {V : Bose R L Z} {e : X → Y} {d : Y → Z}
    (h : T.Embeds U e) (h' : U.Embeds V d) : T.Embeds V (d ∘ e) where
  inj := h'.inj.comp h.inj
  label := h.label.trans h'.label
  row u := (h'.row _).trans (h.row _)
  tap i := by rw [← Signal.rename_rename]; exact h'.taps (h.tap i)
lemma embeds_addRows (T : Bose R L X) (r : Y → Pair) :
    T.Embeds (T.addRows r) Sum.inl where
  inj := Sum.inl_injective
  label := le_rfl
  row _ := rfl
  tap i := Taps.tap (T := T.addRows r) i
lemma Embeds.addRows {r : Z → Pair} {e : X ⊕ Z → Y}
    (h : T.Embeds U (e ∘ Sum.inl)) (hi : Function.Injective e)
    (hr : ∀ z, U.row (e (.inr z)) = r z) : (T.addRows r).Embeds U e where
  inj := hi
  label := h.label
  row := Sum.rec h.row hr
  tap i := by
    change U.Taps (Signal.rename e (Signal.rename Sum.inl (T.tap i))) (T.loc i)
    rw [Signal.rename_rename]
    exact h.tap i
section
variable {J : Type} [Finite J] (T : Bose R L X) (b : J → Pair) (z : J → Signal R L X)
lemma embeds_addTaps : T.Embeds (T.addTaps b z) id :=
  embeds_id le_rfl rfl fun i => Taps.tap (T := T.addTaps b z) (Sum.inl i)
lemma taps_addTaps (j : J) : (T.addTaps b z).Taps (z j) (b j) :=
  Taps.tap (T := T.addTaps b z) (Sum.inr j)
end
lemma Embeds.addTaps {J : Type} [Finite J] {b : J → Pair} {z : J → Signal R L X}
    {e : X → Y} (h : T.Embeds U e)
    (ht : ∀ j, U.Taps (Signal.rename e (z j)) (b j)) :
    (T.addTaps b z).Embeds U e where
  inj := h.inj
  label := h.label
  row := h.row
  tap := by
    rintro (i | j)
    · exact h.tap i
    · exact ht j
lemma embeds_setLabel {V : View Plane L} (h : T.label.center ≤ V.center) :
    T.Embeds (T.setLabel V) id :=
  embeds_id h rfl fun i => Taps.tap (T := T.setLabel V) i
lemma Taps.center (z : L → R) : T.Taps (Signal.C z) 0 :=
  .has fun _ _ hr => congrArg z (hr.2 rfl)
lemma Taps.smul (hx : T.Taps x a) (r : R) : T.Taps (r • x) a := by
  have h : T.Taps (algebraMap R (Signal R L X) r) ⟨a.site, 0⟩ :=
    Taps.has (z := fun _ => r) (fun _ _ _ => rfl)
  rw [Algebra.smul_def]
  simpa only [zero_add] using Taps.mul (b := a.b) h hx
lemma Taps.neg (hx : T.Taps x a) : T.Taps (-x) a := by
  simpa using hx.smul (-1 : R)
lemma Taps.sub (hx : T.Taps x a) (hy : T.Taps y a) : T.Taps (x - y) a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
lemma Taps.sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Taps (z i) a) : T.Taps (∑ i ∈ s, z i) a :=
  Finset.sum_induction _ (fun x => T.Taps x a) (fun _ _ => Taps.add) (.zero _) h
lemma Taps.lin {ι : Type} [Fintype ι] (c : ι → R) {z : ι → Signal R L X}
    (h : ∀ i, T.Taps (z i) a) : T.Taps (Signal.lin c z) a :=
  Taps.sum fun _ _ => (h _).smul _
lemma Read.smul (hx : T.Read x f) (r : R) : T.Read (r • x) f :=
  hx.transport (DistribSMul.toAddMonoidHom _ r) fun h => h.smul r
lemma Read.neg (hx : T.Read x f) : T.Read (-x) f := by
  simpa using hx.smul (-1 : R)
lemma Read.sub (hx : T.Read x f) (hy : T.Read y g) : T.Read (x - y) (f ⊓ g) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Holds ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor Function
variable {R L X : Type} [CommRing R] [Finite L] {T : Bose R L X} {s : Plane}
theorem Taps.holds {z : L → R} (h : T.label.center.Holds s z) :
    T.Taps (Signal.C z) ⟨s, 0⟩ := by
  suffices ∀ {u : Plane} {A : Type} {x : L → A}, T.label.center.Holds u x →
      ∀ f : A → R, T.Taps (Signal.C (f ∘ x)) ⟨u, 0⟩ from this h id
  intro u A x hx
  induction hx with
  | actual h =>
      intro f
      exact .has (fun _ _ e => congrArg f (h e))
  | @segment u v _ _ _ _ a b ha hb hab ih₁ ih₂ =>
      intro f
      have : a • (⟨u, 0⟩ : Pair) + b • (⟨v, 0⟩ : Pair) = ⟨a • u + b • v, 0⟩ :=
        Pair.ext rfl (by simp)
      rw [← this]
      exact .convex (ih₁ f) (ih₂ f) ha hb hab
  | @combine _ A B _ x y z' _ _ h ihx ihy =>
      intro f
      classical
      have hfac : FactorsThrough (f ∘ z') (fun l => (x l, y l)) :=
        fun _ _ e => congrArg f (h _ _ (Prod.mk.inj e).1 (Prod.mk.inj e).2)
      obtain ⟨g, eq⟩ := (factorsThrough_iff _).mp hfac
      let δ (a b : A) : R := if a = b then 1 else 0
      let I := (Set.finite_range x).toFinset
      have : f ∘ z' = ∑ a ∈ I, (δ a ∘ x) * ((g ∘ Prod.mk a) ∘ y) := by
        rw [eq]
        funext l
        have : x l ∈ I := by simp [I]
        simp [Finset.sum_apply, δ, this]
      rw [this, map_sum]
      apply Taps.sum
      intro a _
      rw [map_mul]
      simpa only [zero_add] using (ihx (δ a)).mul (ihy (g ∘ Prod.mk a))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Shift ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X Y : Type} [CommRing R]
namespace Signal
public def shiftVar (z : Y → Signal R L X) : X ⊕ Y → Signal R L (X ⊕ Y) :=
  Sum.elim (fun x => var (.inl x)) (fun y => var (.inr y) + rename Sum.inl (z y))
public def shift (z : Y → Signal R L X) :
    Signal R L (X ⊕ Y) →ₐ[R] Signal R L (X ⊕ Y) :=
  AlgHom.pi fun l =>
    (MvPolynomial.aeval (fun i => shiftVar z i l)).comp (Pi.evalAlgHom R _ l)
end Signal
public abbrev Bose.shift (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X) :
    Bose R L (X ⊕ Y) :=
  { T with tap := fun i => Signal.shift z (T.tap i) }
public def BoseWeight.shift (z : Y → Signal R L X) (w : BoseWeight R L (X ⊕ Y)) :
    BoseWeight R L (X ⊕ Y) :=
  fun l => MvPowerSeries.subst
    (fun i => (↑(Signal.shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) (w l)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.ShiftBasic ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
open MvPowerSeries
variable {σ τ ρ R : Type*} [CommRing R] [Finite σ]
lemma subst_rename (e : σ → τ) {a : τ → MvPowerSeries ρ R} (ha : HasSubst a)
    (f : MvPowerSeries σ R) : subst a (rename e f) = subst (a ∘ e) f := by
  rw [rename_eq_subst, subst_comp_subst_apply (.X_comp _) ha]
  congr 1
  funext i
  exact subst_X ha _
lemma subst_rename_of_eq (e : σ → τ) {a : τ → MvPowerSeries τ R} (ha : HasSubst a)
    (h : ∀ i, a (e i) = X (e i)) (f : MvPowerSeries σ R) :
    subst a (rename e f) = rename e f := by
  have he : a ∘ e = X ∘ e := funext h
  rw [subst_rename e ha, he, rename_eq_subst]
end OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R S L X Y : Type} [CommRing R] [CommRing S] (z : Y → Signal R L X)
namespace Signal
lemma shift_apply (p : Signal R L (X ⊕ Y)) (l : L) :
    shift z p l = MvPolynomial.aeval (fun i => shiftVar z i l) (p l) := rfl
lemma shift_var (i : X ⊕ Y) : shift z (var i) = shiftVar z i := by
  funext l
  rw [shift_apply, var_apply, MvPolynomial.aeval_X]
lemma shift_rename (p : Signal R L X) :
    shift z (rename Sum.inl p) = rename Sum.inl p := by
  funext l
  rw [shift_apply, rename_apply, MvPolynomial.aeval_rename, MvPolynomial.rename_eq_aeval]
  rfl
lemma map_shiftVar (φ : R →+* S) (i : X ⊕ Y) :
    map φ (shiftVar z i) = shiftVar (fun y => map φ (z y)) i := by
  cases i <;> simp [shiftVar, map_rename]
lemma map_shift (φ : R →+* S) (p : Signal R L (X ⊕ Y)) :
    map φ (shift z p) = shift (fun y => map φ (z y)) (map φ p) := by
  funext l
  rw [map_apply, shift_apply, shift_apply, map_apply]
  simp_rw [← map_shiftVar, map_apply]
  exact MvPolynomial.map_eval₂ ..
open MvPowerSeries
lemma subst_shiftVar (l : L) (p : Signal R L (X ⊕ Y)) :
    subst (fun i => (↑(shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) (p l : MvPowerSeries _ R) =
      (↑(shift z p l) : MvPowerSeries (X ⊕ Y) R) := by
  rw [subst_coe, shift_apply]
  simpa using (MvPolynomial.comp_aeval_apply (fun i => shiftVar z i l)
    (MvPolynomial.coeToMvPowerSeries.algHom R) (p l)).symm
lemma hasSubst_shiftVar [Finite X] [Finite Y] {z : Y → Signal R L X}
    (h : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0) (l : L) :
    HasSubst (fun i => (↑(shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) := by
  refine hasSubst_of_constantCoeff_zero (fun i => ?_)
  change MvPolynomial.constantCoeff (shiftVar z i l) = 0
  cases i <;> simp [shiftVar, var_apply, Signal.rename_apply, h]
end Signal
namespace BoseWeight
lemma shift_apply (w : BoseWeight R L (X ⊕ Y)) (l : L) :
    shift z w l = MvPowerSeries.subst
      (fun i => (↑(Signal.shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) (w l) := rfl
variable {z} [Finite X] [Finite Y]
  (h : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0)
include h
lemma shift_mul (w w' : BoseWeight R L (X ⊕ Y)) :
    shift z (w * w') = shift z w * shift z w' :=
  funext fun l => MvPowerSeries.subst_mul (Signal.hasSubst_shiftVar h l) _ _
lemma shift_rename (w : BoseWeight R L X) :
    shift z (rename Sum.inl w) = rename Sum.inl w := by
  funext l
  rw [shift_apply, rename_apply, SeriesBlocks.subst_rename_of_eq _
    (Signal.hasSubst_shiftVar h l)]
  exact fun i => MvPolynomial.coe_X _
lemma shift_neg_shift (w : BoseWeight R L (X ⊕ Y)) : shift (-z) (shift z w) = w := by
  have hn : ∀ y l, MvPolynomial.constantCoeff ((-z) y l) = 0 := by simpa
  have he (i) : Signal.shift (-z) (Signal.shiftVar z i) = Signal.var i := by
    cases i <;> simp [Signal.shiftVar, Signal.shift_var, Signal.shift_rename]
  funext l
  rw [shift_apply, shift_apply, MvPowerSeries.subst_comp_subst_apply
    (Signal.hasSubst_shiftVar h l) (Signal.hasSubst_shiftVar hn l)]
  simp only [Signal.subst_shiftVar, he, Signal.var_apply, MvPolynomial.coe_X,
    MvPowerSeries.subst_self, id_eq]
end BoseWeight
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.TapPL ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor
variable {R L X : Type} [CommRing R] {T : Bose R L X}
  {x y : Signal R L X} {f g : PL} {ι : Type*}
lemma Read.sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (h : ∀ i ∈ s, T.Read x (f i)) : T.Read x (s.sup' hs f) :=
  Finset.sup'_induction hs _ (fun _ h₁ _ h₂ => h₁.sup h₂) h
lemma Read.zero (f : PL) : T.Read 0 f := by
  induction f using PL.induction with
  | pair a => exact .tap (.zero a)
  | sup _ _ h h' => exact h.sup h'
  | inf _ _ h _ => exact h.mono inf_le_left
lemma Read.add_same (hx : T.Read x f) (hy : T.Read y f) :
    T.Read (x + y) f :=
  (hx.add hy).mono (le_inf le_rfl le_rfl)
lemma Read.sum {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Read (z i) f) : T.Read (∑ i ∈ s, z i) f :=
  Finset.sum_induction _ (fun x => T.Read x f) (fun _ _ => Read.add_same) (.zero f) h
namespace Tapped
lemma zero (hf : f.Cvx) : T.Tapped 0 f :=
  ⟨hf, fun _ _ => .zero _⟩
lemma add (hx : T.Tapped x f) (hy : T.Tapped y f) :
    T.Tapped (x + y) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).add (hy.2 _ h)⟩
lemma smul (hx : T.Tapped x f) (r : R) : T.Tapped (r • x) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).smul r⟩
lemma neg (hx : T.Tapped x f) : T.Tapped (-x) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).neg⟩
lemma sum {s : Finset ι} {z : ι → Signal R L X} (hf : f.Cvx)
    (h : ∀ i ∈ s, T.Tapped (z i) f) : T.Tapped (∑ i ∈ s, z i) f :=
  ⟨hf, fun _ ha => .sum fun _ hi => (h _ hi).2 _ ha⟩
lemma mono (hx : T.Tapped x f) (hg : g.Cvx) (h : g ≤ f) : T.Tapped x g :=
  ⟨hg, fun _ ha => hx.2 _ (ha.trans h)⟩
lemma read (hx : T.Tapped x f) : T.Read x f := by
  obtain ⟨⟨s, hs, rfl⟩, h⟩ := hx
  exact .sup' hs fun _ ha => .tap (h _ (Finset.le_sup' _ ha))
end Tapped
lemma Taps.one (s : Plane) : T.Taps 1 ⟨s, 0⟩ := by
  rw [← map_one (Signal.C (R := R) (L := L) (X := X))]
  exact .has fun _ _ _ => rfl
lemma Taps.pow {a : Pair} (hx : T.Taps x a) (n : ℕ) :
    T.Taps (x ^ n) ⟨a.site, n * a.b⟩ := by
  induction n with
  | zero => simpa using Taps.one (T := T) a.site
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx
lemma Taps.pow_rescale {a : Pair} (hx : T.Taps x a) (n : ℕ) :
    T.Taps (x ^ n) (a.rescale (n : ℝ)⁻¹) := by
  simpa only [Pair.rescale, div_inv_eq_mul, mul_comm] using hx.pow n
lemma Tapped.pow (hx : T.Tapped x f) {n : ℕ} (hn : 0 < n) :
    T.Tapped (x ^ n) (f.rescale (n : ℝ)⁻¹) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨hx.1.rescale (by positivity), fun a ha => ?_⟩
  have ha' := PL.rescale_mono _ h.le ha
  simp only [← Pair.pl_rescale _ h.ne', PL.rescale_rescale, inv_mul_cancel₀ h.ne',
    PL.rescale_one] at ha'
  simpa only [Pair.rescale_rescale, mul_inv_cancel₀ h.ne', Pair.rescale_one] using
    (hx.2 _ ha').pow_rescale n
lemma Read.frob (hx : T.Read x f) (p j : ℕ) [Fact p.Prime] [CharP R p] :
    T.Read (x ^ p ^ j) (f.rescale ((p : ℝ) ^ j)⁻¹) := by
  have hp := (Fact.out : p.Prime).pos
  rw [← Nat.cast_pow]
  have hn : 0 < ((p ^ j : ℕ) : ℝ)⁻¹ := by positivity
  induction hx with
  | tap h =>
    rw [← Pair.pl_rescale _ hn.ne']
    exact .tap (h.pow_rescale _)
  | @add x y f g _ _ hx hy =>
    have hadd : (x + y) ^ p ^ j = x ^ p ^ j + y ^ p ^ j :=
      funext fun l => add_pow_char_pow (x l) (y l) p j
    rw [hadd]
    refine (hx.add hy).mono ?_
    intro P
    simp only [PL.inf_apply, PL.rescale_apply, min_div_div_right hn.le, le_refl]
  | sup _ _ hx hy =>
    refine (hx.sup hy).mono ?_
    intro P
    simp only [PL.sup_apply, PL.rescale_apply, max_div_div_right hn.le, le_refl]
  | mono _ h hx => exact hx.mono (PL.rescale_mono _ hn.le h)
lemma Taps.tapped {a : Pair} (hx : T.Taps x a) : T.Tapped x a.pl := by
  refine ⟨a.cvx, fun b hb => ?_⟩
  obtain ⟨e, h⟩ := (b.pl_le_iff a).mp hb
  change T.Taps x ⟨b.site, b.b⟩
  rw [e]
  exact hx.lower h
lemma tapped_sup'_pl {s : Finset Pair} (hs : s.Nonempty) (h : ∀ a ∈ s, T.Taps x a) :
    T.Tapped x (s.sup' hs Pair.pl) :=
  ⟨PL.cvx_sup'_pl hs, fun _ ha =>
    Pair.mem_of_le (A := {a | T.Taps x a})
      (fun _ ha _ hb _ _ => Taps.convex ha hb)
      (fun _ _ _ hab ha => Taps.lower ha hab) hs (fun {_} => h _) ha⟩
lemma Tapped.sup (hf : T.Tapped x f) (hg : T.Tapped x g) :
    T.Tapped x (f ⊔ g) := by
  classical
  obtain ⟨s, hs, rfl⟩ := hf.1
  obtain ⟨u, hu, rfl⟩ := hg.1
  rw [← Finset.sup'_union hs hu]
  refine tapped_sup'_pl _ fun a ha => ?_
  rcases Finset.mem_union.mp ha with ha | ha
  · exact hf.2 a (Finset.le_sup' _ ha)
  · exact hg.2 a (Finset.le_sup' _ ha)
lemma Tapped.sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (h : ∀ i ∈ s, T.Tapped x (f i)) : T.Tapped x (s.sup' hs f) :=
  Finset.sup'_induction hs _ (fun _ h₁ _ h₂ => h₁.sup h₂) h
lemma Tapped.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Tapped x (f i)) : T.Tapped x (finSup f) :=
  finSup_induction (fun _ _ => Tapped.sup) h
lemma Read.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Read x (f i)) : T.Read x (finSup f) :=
  finSup_induction (fun _ _ => Read.sup) h
lemma Tapped.mul (hx : T.Tapped x f) (hy : T.Tapped y g)
    (hc : f.FiniteConv g) : T.Tapped (x * y) (f.conv g) := by
  refine ⟨hx.1.conv hy.1 hc, fun a ha => ?_⟩
  obtain ⟨b, c, e, hb, hc⟩ := hc.split ha
  simpa only [e] using (hx.2 _ hb).mul (hy.2 _ hc)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Universal ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R L X Y Z J : Type} [CommRing R] [Finite J]
  {T : Bose R L X} {U : Bose R L Y}
lemma addRows_embeds_iff {r : Z → Pair} {e : X ⊕ Z → Y} (he : Function.Injective e) :
    (T.addRows r).Embeds U e ↔
      T.Embeds U (e ∘ Sum.inl) ∧ ∀ z, U.row (e (.inr z)) = r z :=
  ⟨fun h => ⟨(T.embeds_addRows r).trans h, fun z => h.row (.inr z)⟩,
    fun h => h.1.addRows he h.2⟩
lemma addTaps_embeds_iff {b : J → Pair} {z : J → Signal R L X} {e : X → Y} :
    (T.addTaps b z).Embeds U e ↔
      T.Embeds U e ∧ ∀ j, U.Taps (Signal.rename e (z j)) (b j) :=
  ⟨fun h => ⟨(T.embeds_addTaps b z).trans h, fun j => h.tap (.inr j)⟩,
    fun h => h.1.addTaps h.2⟩
lemma addTap_embeds_iff {b : Pair} {z : Signal R L X} {e : X → Y} :
    (T.addTap b z).Embeds U e ↔
      T.Embeds U e ∧ U.Taps (Signal.rename e z) b := by
  simp [addTap, addTaps_embeds_iff]
theorem prod_embeds_iff {L' : Type} {U : Bose R L' Y} {V : Bose R (L × L') Z}
    {e : X ⊕ Y → Z} (he : Function.Injective e) :
    (T.prod U).Embeds V e ↔
      (T.comap Prod.fst).Embeds V (e ∘ Sum.inl) ∧
      (U.comap Prod.snd).Embeds V (e ∘ Sum.inr) := by
  constructor
  · intro h
    refine ⟨⟨he.comp Sum.inl_injective,
        fun _ _ _ k => ⟨(h.label k).1.1, (h.label k).2⟩,
        fun x => h.row (.inl x), ?_⟩,
      ⟨he.comp Sum.inr_injective,
        fun _ _ _ k => ⟨(h.label k).1.2, (h.label k).2⟩,
        fun y => h.row (.inr y), ?_⟩⟩
    · intro i
      rw [← Signal.rename_rename]
      exact h.tap (Sum.inl i)
    · intro i
      rw [← Signal.rename_rename]
      exact h.tap (Sum.inr i)
  · rintro ⟨h, g⟩
    refine ⟨he, fun _ _ _ k => ⟨⟨(h.label k).1, (g.label k).1⟩, (h.label k).2⟩,
      Sum.rec h.row g.row, ?_⟩
    rintro (i | j) <;> simp only [prod, Sum.elim_inl, Sum.elim_inr,
      Signal.comap_rename, Signal.rename_rename]
    · exact h.tap i
    · exact g.tap j
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Apply ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X α : Type} [CommRing R]
namespace Mask
variable (M : Mask)
public def share (j : M.Y → X) (z : Signal R L X) :
    Option M.Y → Signal R L X :=
  fun c => c.elim (z - ∑ y, Signal.var (j y)) (fun y => Signal.var (j y))
@[simp]
lemma share_none (j : M.Y → X) (z : Signal R L X) :
    M.share j z none = z - ∑ y, Signal.var (j y) := rfl
@[simp]
lemma share_some (j : M.Y → X) (z : Signal R L X) (y : M.Y) :
    M.share j z (some y) = Signal.var (j y) := rfl
lemma sum_share (j : M.Y → X) (z : Signal R L X) :
    ∑ c, M.share j z c = z := by
  rw [Fintype.sum_option]
  simp
public def tapSig (j : M.Y → X) (z : Signal R L X) :
    M.Tap → Signal R L X :=
  Sum.elim (fun _ => M.share j z none) (fun p => Signal.var (j p.1))
end Mask
namespace Bose
variable (T : Bose R L X)
public def mask (M : Mask) (z : Signal R L X) : Bose R L (X ⊕ M.Y) :=
  (T.addRows M.row).addTaps M.tapLoc
    (M.tapSig Sum.inr (Signal.rename Sum.inl z))
public def masks [Finite α] (M : α → Mask) (z : α → Signal R L X) :
    Bose R L (X ⊕ (Σ i, (M i).Y)) :=
  (T.addRows (fun y => (M y.1).row y.2)).addTaps
    (fun t : Σ i, (M i).Tap => (M t.1).tapLoc t.2)
    (fun t => (M t.1).tapSig (fun y => Sum.inr ⟨t.1, y⟩) (Signal.rename Sum.inl (z t.1)) t.2)
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Path ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R L : Type} [CommRing R]
public inductive Path : {X Y : Type} → (T : Bose R L X) → (U : Bose R L Y) → (e : X → Y) → (ε : ℝ) → Prop
  | refl {X} (T : Bose R L X) {ε} (h : 0 ≤ ε) : Path T T id ε
  | mask {X} {T : Bose R L X} (M : Mask) {z : Signal R L X} {g : PL} {ε}
      (hr : T.Read z g) (h : M.profile 0 < g 0)
      (bound : ∀ t : ℝ, 0 < t → ∫ x, (M.profile x - g x)⁺ ∂bose t ≤ ε) :
      Path T (T.mask M z) Sum.inl ε
  | trans {X Y Z} {T : Bose R L X} {U : Bose R L Y} {V : Bose R L Z} {e d ε δ}
      (h : Path T U e ε) (h' : Path U V d δ) : Path T V (d ∘ e) (ε + δ)
variable {X Y : Type} {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {ε δ : ℝ}
lemma Path.mono (h : T.Path U e ε) (hle : ε ≤ δ) : T.Path U e δ := by
  simpa using h.trans (.refl _ (sub_nonneg.mpr hle))
lemma Path.embeds (h : T.Path U e ε) : T.Embeds U e := by
  induction h with
  | refl => exact .refl _
  | mask M => exact (embeds_addRows _ M.row).trans (embeds_addTaps _ _ _)
  | trans _ _ ih ih' => exact ih.trans ih'
lemma Path.finite [hx : Finite X] (h : T.Path U e ε) : Finite Y := by
  revert hx
  induction h with
  | refl => intro hx; infer_instance
  | mask => intro hx; infer_instance
  | trans _ _ ih ih' =>
    intro hx
    have := ih
    exact ih'
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Embedding ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X Z α : Type} [CommRing R] [Finite α]
namespace Mask
variable (M : Mask)
lemma rename_share (f : X → Z) (j : M.Y → X) (z : Signal R L X) (c : Option M.Y) :
    Signal.rename f (M.share j z c) = M.share (f ∘ j) (Signal.rename f z) c := by
  cases c <;> simp
lemma rename_tapSig (f : X → Z) (j : M.Y → X) (z : Signal R L X) (i : M.Tap) :
    Signal.rename f (M.tapSig j z i) = M.tapSig (f ∘ j) (Signal.rename f z) i := by
  cases i
  · exact M.rename_share f j z none
  · exact Signal.rename_var f _
public structure Applied (T : Bose R L X) (j : M.Y → X) (z : Signal R L X) : Prop where
  row (y : M.Y) : T.row (j y) = M.row y
  tap (i : M.Tap) : T.Taps (M.tapSig j z i) (M.tapLoc i)
namespace Applied
variable {M} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X} (h : M.Applied T j z)
include h
lemma head (i : M.I) : T.Taps (M.share j z none) (M.head i) :=
  h.tap (.inl i)
lemma side (y : M.Y) (i : M.J y) : T.Taps (Signal.var (j y)) (M.side y i) :=
  h.tap (.inr ⟨y, i⟩)
lemma sideFacet (y : M.Y) (i : Option (M.J y)) :
    T.Taps (Signal.var (j y)) (M.sideFacet y i) := by
  cases i with
  | none => rw [sideFacet_none, ← h.row]; exact .row _
  | some i => exact h.side y i
lemma rename {U : Bose R L Z} {f : X → Z} (hf : T.Embeds U f) :
    M.Applied U (f ∘ j) (Signal.rename f z) where
  row y := (hf.row _).trans (h.row y)
  tap i := by rw [← rename_tapSig]; exact hf.taps (h.tap i)
end Applied
end Mask
namespace Bose
lemma mask_embeds_iff
    {T : Bose R L X} {U : Bose R L Z} {M : Mask} {z : Signal R L X} {f : X ⊕ M.Y → Z}
    (hf : Function.Injective f) :
    (T.mask M z).Embeds U f ↔
      T.Embeds U (f ∘ Sum.inl) ∧
      M.Applied U (f ∘ Sum.inr) (Signal.rename (f ∘ Sum.inl) z) := by
  simp only [mask, addTaps_embeds_iff, addRows_embeds_iff hf, Mask.rename_tapSig,
    Signal.rename_rename, and_assoc]
  exact and_congr_right' ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.row, h.tap⟩⟩
lemma masks_embeds_iff
    {T : Bose R L X} {U : Bose R L Z} {M : α → Mask} {z : α → Signal R L X}
    {f : X ⊕ (Σ i, (M i).Y) → Z} (hf : Function.Injective f) :
    (T.masks M z).Embeds U f ↔
      T.Embeds U (f ∘ Sum.inl) ∧
      ∀ i, (M i).Applied U (fun y => f (.inr ⟨i, y⟩)) (Signal.rename (f ∘ Sum.inl) (z i)) := by
  simp only [masks, addTaps_embeds_iff, addRows_embeds_iff hf, Mask.rename_tapSig,
    Signal.rename_rename, and_assoc, Sigma.forall, ← forall_and]
  exact and_congr_right' (forall_congr' fun i => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.row, h.tap⟩⟩)
variable (T : Bose R L X)
lemma embeds_mask (M : Mask) (z : Signal R L X) :
    T.Embeds (T.mask M z) Sum.inl :=
  ((mask_embeds_iff Function.injective_id).mp (.refl _)).1
lemma applied_mask (M : Mask) (z : Signal R L X) :
    M.Applied (T.mask M z) Sum.inr (Signal.rename Sum.inl z) :=
  ((mask_embeds_iff Function.injective_id).mp (.refl _)).2
lemma embeds_masks (M : α → Mask) (z : α → Signal R L X) :
    T.Embeds (T.masks M z) Sum.inl :=
  ((masks_embeds_iff Function.injective_id).mp (.refl _)).1
lemma applied_masks (M : α → Mask) (z : α → Signal R L X) (i : α) :
    (M i).Applied (T.masks M z) (fun y => Sum.inr ⟨i, y⟩) (Signal.rename Sum.inl (z i)) :=
  ((masks_embeds_iff Function.injective_id).mp (.refl _)).2 i
variable {T} {U : Bose R L Z} {f : X → Z}
lemma Embeds.mask (h : T.Embeds U f) (M : Mask) (z : Signal R L X) :
    (T.mask M z).Embeds (U.mask M (Signal.rename f z)) (Sum.map f id) := by
  rw [mask_embeds_iff (h.inj.sumMap Function.injective_id)]
  refine ⟨h.trans (U.embeds_mask _ _), ?_⟩
  change M.Applied _ _ (Signal.rename (Sum.inl ∘ f) z)
  rw [← Signal.rename_rename]
  exact U.applied_mask _ _
lemma Embeds.masks (h : T.Embeds U f) (M : α → Mask) (z : α → Signal R L X) :
    (T.masks M z).Embeds (U.masks M (fun i => Signal.rename f (z i))) (Sum.map f id) := by
  rw [masks_embeds_iff (h.inj.sumMap Function.injective_id)]
  refine ⟨h.trans (U.embeds_masks _ _), fun i => ?_⟩
  change (M i).Applied _ _ (Signal.rename (Sum.inl ∘ f) (z i))
  rw [← Signal.rename_rename]
  exact U.applied_masks _ _ _
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Read ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X : Type} [CommRing R]
namespace Mask.Applied
variable {M : Mask} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X}
  (h : M.Applied T j z)
include h
lemma tappedShare (c : Option M.Y) :
    T.Tapped (M.share j z c) (M.clause c) := by
  cases c with
  | none => exact Bose.Tapped.finSup fun i => (h.head i).tapped
  | some y => exact Bose.Tapped.finSup fun i => (h.sideFacet y i).tapped
lemma read : T.Read z M.profile := by
  rw [← M.sum_share j z]
  exact .sum fun c _ => (h.tappedShare c).read.mono (finInf_le M.clause c)
end Mask.Applied
namespace Bose
variable {α : Type} [Finite α] (T : Bose R L X)
lemma read_mask (M : Mask) (z : Signal R L X) :
    (T.mask M z).Read (Signal.rename Sum.inl z) M.profile :=
  (T.applied_mask M z).read
lemma read_masks (M : α → Mask) (z : α → Signal R L X) (i : α) :
    (T.masks M z).Read (Signal.rename Sum.inl (z i)) (M i).profile :=
  (T.applied_masks M z i).read
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Tent ===
section
open OAI.NumberTheory.Transcendence.Tensor
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X : Type} [CommRing R] {T : Bose R L X}
private lemma axis_taps {w : Signal R L X} {C a : ℝ}
    (hn : T.Taps w ⟨-C • axis, 0⟩) (hp : T.Taps w ⟨C • axis, 0⟩)
    (ha : |a| ≤ C) : T.Taps w ⟨a • axis, 0⟩ := by
  have : Convex ℝ {x : ℝ | T.Taps w ⟨x • axis, 0⟩} := by
    intro x hx y hy u v hu hv h
    change T.Taps w _
    convert Bose.Taps.convex hx hy hu hv h using 1
    apply Pair.ext <;> simp [add_smul, mul_smul]
  exact this.ordConnected.out hn hp (abs_le.mp ha)
private lemma mask_mul {M : Mask} {j : M.Y → X} {w c : Signal R L X}
    (h : M.Applied T j w)
    (hhead : ∀ i, T.Taps c ⟨(M.head i).site, 0⟩)
    (hside : ∀ y i, T.Taps c ⟨(M.sideFacet y i).site, 0⟩) :
    T.Read (c * w) M.profile := by
  have aux {x : Signal R L X} {a : Pair}
      (hx : T.Taps x a) (hc : T.Taps c ⟨a.site, 0⟩) :
      T.Read (c * x) a.pl := by
    exact .tap (by simpa using hc.mul (b := a.b) hx)
  have mul_share (k : Option M.Y) : T.Read (c * M.share j w k) (M.clause k) := by
    cases k with
    | none => exact .finSup fun i => aux (h.head i) (hhead i)
    | some y => exact .finSup fun i => aux (h.sideFacet y i) (hside y i)
  rw [← M.sum_share j w, Finset.mul_sum]
  exact .sum fun k _ => (mul_share k).mono (finInf_le M.clause k)
namespace Activation.Tent
public def catalyst (u : Tent) (s : Plane) : Mask :=
  u.mask.cap ⟨s, 0⟩ u.mask_neg
lemma catalyst_neg (u : Tent) (s : Plane) :
    (u.catalyst s).profile 0 < 0 := by
  rw [catalyst, Mask.profile_cap]
  exact lt_of_le_of_lt (inf_le_left (α := ℝ)) u.mask_neg
lemma Small.read_catalyst {u : Tent} {C : ℝ} (hu : u.Small C)
    {s : Plane} {j : u.mask.Y → X} {w : L → R}
    (h : u.mask.Applied T j (Signal.C w))
    (c : L → R) {z : L → R}
    (hn : T.label.Has (-C • axis) c)
    (hp : T.label.Has (C • axis) c)
    (hs : T.label.Has s (z + c * w)) :
    T.Read (Signal.C z) (u.catalyst s).profile := by
  have tap {a : ℝ} (ha : |a| ≤ C) : T.Taps (Signal.C c) ⟨a • axis, 0⟩ :=
    axis_taps (.has hn.center) (.has hp.center) ha
  have hm : T.Read (Signal.C (c * w)) u.mask.profile := by
    rw [map_mul]
    refine mask_mul h (fun i => tap (hu.2.1 i)) ?_
    rintro y (_ | i)
    · exact tap hu.1
    · exact tap (hu.2.2 i)
  have hh := (Bose.Read.tap (.has hs.center)).sub hm
  rw [← map_sub, add_sub_cancel_right] at hh
  rwa [catalyst, Mask.profile_cap, inf_comm]
end Activation.Tent
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Defs ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R L X : Type} [CommRing R]
public inductive Tag (T : Bose R L X) (p : ℕ) : ℕ → Signal R L X → PL → Prop
  | bottom {x f} : Tag T p 0 x f
  | read {n x f} (hx : T.Read x f) : Tag T p n x f
  | dvd {n x f} (hx : (p : Signal R L X) ∣ x) : Tag T p n x f
  | frob {x z} {f g : PL} (hz : T.Read z g) (h : (p : Signal R L X) ∣ x ^ p - z)
      (hfg : ∀ P, p * f P ≤ g (p • P)) :
      Tag T p 1 x f
  | add {n x y f g} (hx : Tag T p n x f) (hy : Tag T p n y g) :
      Tag T p n (x + y) (f ⊓ g)
  | sup {n x f g} (hf : Tag T p n x f) (hg : Tag T p n x g) :
      Tag T p n x (f ⊔ g)
  | mono {n x f g} (hx : Tag T p n x f) (h : g ≤ f) : Tag T p n x g
  | smul {n x f} (hx : Tag T p n x f) (r : R) : Tag T p n (r • x) f
  | mul {n x y c} (hx : Tag T p n x (.const c)) (hy : T.Taps y 0) :
      Tag T p n (x * y) (.const c)
  | mul_add {a b x y c} {u : Pair}
      (hx : Tag T p a x (.const c)) (hy : Tag T p b y (.const c))
      (xt : T.Taps x 0) (yt : T.Taps y 0) (hc : 0 < c)
      (hx0 : ∀ l, MvPolynomial.constantCoeff (x l) = 0)
      (hu : T.Taps x u) (huc : c ≤ u.b) :
      Tag T p (a + b) (x * y) (.const c)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.VTag ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R L X Y : Type} [CommRing R]
public def VTag (T : Bose R L X) (p n : ℕ) (z : L → R) (req : PL → Prop) : Prop :=
  ∀ {Y : Type} [Finite Y] {U : Bose R L Y} {e : X → Y}, T.Embeds U e →
    ∀ {ε : ℝ}, 0 < ε →
      ∃ (Z : Type) (V : Bose R L Z) (d : Y → Z),
        U.Path V d ε ∧ ∃ g, V.Tag p n (Signal.C z) g ∧ req g
variable {T : Bose R L X} {U : Bose R L Y} {p n : ℕ} {z : L → R} {req : PL → Prop}
lemma Embeds.vtag {e : X → Y} (he : T.Embeds U e) (hz : T.VTag p n z req) :
    U.VTag p n z req :=
  fun he' _ hε => hz (he.trans he') hε
lemma VTag.mono (hz : T.VTag p n z req) {req' : PL → Prop} (h : ∀ g, req g → req' g) :
    T.VTag p n z req' := by
  intro _ _ _ _ he _ hε
  obtain ⟨Z, V, d, hp, g, ht, hr⟩ := hz he hε
  exact ⟨Z, V, d, hp, g, ht, h g hr⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Statement ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
public def Theorem : Prop :=
  ∀ {R k L X : Type} [CommRing R] [Field k] [Finite X] (T : Bose R L X)
    (π : R →+* k) (_ : Function.Surjective π)
    {p m : ℕ} (_ : ∀ x : R, π x = 0 → (p : R) ∣ x)
    (z : L → R) {n : ℕ} (_ : n ≤ m)
    (D : Set Momentum) (_ : IsCompact D)
    (g : Momentum → ℝ) (_ : ContinuousOn g D) (_ : ∀ P ∈ D, 0 < g P),
    (∀ P ∈ D, ∀ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A),
      (∀ y i f, T.Tag p i (Signal.C y) f →
        ∀ Q, (g P : EReal) < f.eval Q → A.Pass i (φ (π ∘ y)) Q) →
      A.Pass n (φ (π ∘ z)) P) →
    T.VTag p n z (fun f => ∀ P ∈ D, (g P : EReal) < f.eval P)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Basic ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R S L L' X Y : Type} [CommRing R] [CommRing S]
  {T : Bose R L X} {U : Bose R L Y} {V : Bose S L' Y}
  {x y : Signal R L X} {p n : ℕ} {f g : PL}
lemma Tag.lower (hx : T.Tag p n x f) {m : ℕ} (h : m ≤ n) : T.Tag p m x f := by
  induction hx generalizing m with
  | bottom => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h; exact .bottom
  | read hx => exact .read hx
  | dvd hx => exact .dvd hx
  | frob hz he hfg =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact .bottom
    · obtain rfl : m = 1 := le_antisymm h hm
      exact .frob hz he hfg
  | add _ _ ix iy => exact .add (ix h) (iy h)
  | sup _ _ ix iy => exact .sup (ix h) (iy h)
  | mono _ he ix => exact .mono (ix h) he
  | smul _ _ ix => exact .smul (ix h) _
  | mul _ hy ix => exact .mul (ix h) hy
  | @mul_add a b _ _ _ _ _ _ xt yt hc hx0 hu huc ix iy =>
    rw [← Nat.add_sub_of_le (min_le_left m a)]
    exact .mul_add (ix (min_le_right _ _)) (iy (by omega)) xt yt hc hx0 hu huc
lemma Tag.transport (hx : T.Tag p n x f) (F : Signal R L X →+* Signal S L' Y) (φ : R → S)
    (ht : ∀ {x a}, T.Taps x a → V.Taps (F x) a)
    (hs : ∀ r x, F (r • x) = φ r • F x)
    (hc : ∀ {x}, (∀ l, MvPolynomial.constantCoeff (x l) = 0) →
      ∀ l, MvPolynomial.constantCoeff (F x l) = 0) :
    V.Tag p n (F x) f := by
  induction hx with
  | bottom => exact .bottom
  | read hx => exact .read (hx.transport F.toAddMonoidHom ht)
  | dvd hx => exact .dvd (by simpa using map_dvd F hx)
  | frob hz he hfg =>
    exact .frob (hz.transport F.toAddMonoidHom ht) (by simpa using map_dvd F he) hfg
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | sup _ _ ix iy => exact .sup ix iy
  | mono _ he ix => exact .mono ix he
  | smul _ _ ix => rw [hs]; exact .smul ix _
  | mul _ hy ix => rw [map_mul]; exact .mul ix (ht hy)
  | mul_add _ _ xt yt hpos hx0 hu huc ix iy =>
    rw [map_mul]
    exact .mul_add ix iy (ht xt) (ht yt) hpos (hc hx0) (ht hu) huc
lemma Embeds.tag {e : X → Y} (h : T.Embeds U e) (hx : T.Tag p n x f) :
    U.Tag p n (Signal.rename e x) f := by
  refine hx.transport (Signal.rename e).toRingHom id h.taps (map_smul (Signal.rename e)) ?_
  intro x h l
  simp [Signal.rename_apply, h]
lemma Tag.map (hx : T.Tag p n x f) (φ : R →+* S) :
    (T.map φ).Tag p n (Signal.map φ x) f := by
  refine hx.transport (Signal.map φ) φ (fun h => h.map φ) (fun r x => ?_) (fun h l => ?_)
  · funext l
    simp [Signal.map_apply, Algebra.smul_def]
  · simp [Signal.map_apply, h]
lemma Tag.comap (hx : T.Tag p n x f) (c : L' → L) :
    (T.comap c).Tag p n (Signal.comap c x) f :=
  hx.transport (Signal.comap c).toRingHom id (fun h => h.comap c)
    (fun _ _ => rfl) (fun h l => h (c l))
lemma Tag.zero : T.Tag p n 0 f := .dvd (dvd_zero _)
lemma Tag.add_same (hx : T.Tag p n x f) (hy : T.Tag p n y f) : T.Tag p n (x + y) f :=
  (hx.add hy).mono (le_inf le_rfl le_rfl)
lemma Tag.neg (hx : T.Tag p n x f) : T.Tag p n (-x) f := by
  simpa using hx.smul (-1 : R)
lemma Tag.sub (hx : T.Tag p n x f) (hy : T.Tag p n y g) : T.Tag p n (x - y) (f ⊓ g) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
lemma Tag.sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Tag p n (z i) f) :
    T.Tag p n (∑ i ∈ s, z i) f :=
  Finset.sum_induction _ (fun x => T.Tag p n x f) (fun _ _ => Tag.add_same) .zero h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.VTagLift ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R L X : Type} [CommRing R]
variable {T : Bose R L X} {p : ℕ}
lemma VTag.of_tag {n : ℕ} {z : L → R} {req : PL → Prop} {g : PL}
    (ht : T.Tag p n (Signal.C z) g) (hr : req g) :
    T.VTag p n z req := by
  intro Y _ U e he _ hε
  exact ⟨Y, U, id, .refl U hε.le, g, by simpa using he.tag ht, hr⟩
lemma VTag.realize [Finite X] {ι : Type} [Finite ι]
    {n : ι → ℕ} {z : ι → L → R} {req : ι → PL → Prop}
    (hv : ∀ i, T.VTag p (n i) (z i) (req i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : Type) (U : Bose R L Y) (e : X → Y),
      T.Path U e ε ∧ ∀ i, ∃ g, U.Tag p (n i) (Signal.C (z i)) g ∧ req i g := by
  classical
  suffices ∀ s : Finset ι, ∃ (Y : Type) (U : Bose R L Y) (e : X → Y),
      T.Path U e ε ∧ ∀ i ∈ s, ∃ g, U.Tag p (n i) (Signal.C (z i)) g ∧ req i g by
    let fin := Fintype.ofFinite ι
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨X, T, id, .refl T hε.le, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨Y, U, e, hpath, htags⟩ := ih (half_pos hε)
    have := hpath.finite
    obtain ⟨Z, V, d, hpath', htag⟩ := hv i hpath.embeds (half_pos hε)
    refine ⟨Z, V, d ∘ e, (hpath.trans hpath').mono (add_halves ε).le, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact htag
    · obtain ⟨g, ht, hr⟩ := htags j hj
      exact ⟨g, by simpa using hpath'.embeds.tag ht, hr⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Gap ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Bose Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {R k L X : Type} [CommRing R] [Field k] {π : R →+* k}
  {T : Bose R L X} {m : ℕ} {x y : Signal R L X} {i j : ℕ} {P : Momentum}
lemma compact_tag {p : ℕ} {D : Set Momentum} (hD : IsCompact D) {g : Momentum → ℝ}
    (hg : ContinuousOn g D) (init : ∃ f, T.Tag p i x f)
    (h : ∀ P ∈ D, ∃ f, T.Tag p i x f ∧ (g P : EReal) < f.eval P) :
    ∃ f, T.Tag p i x f ∧ ∀ P ∈ D, (g P : EReal) < f.eval P := by
  let U : {f : PL // T.Tag p i x f} → Set D :=
    fun f => {P | (g P : EReal) < f.val.eval P}
  have := isCompact_iff_compactSpace.mp hD
  have : Nonempty {f : PL // T.Tag p i x f} := ⟨⟨_, init.choose_spec⟩⟩
  refine (isCompact_univ.elim_directed_cover U ?_ ?_ ?_).elim fun f hf =>
    ⟨_, f.property, fun P hp => hf (mem_univ (⟨P, hp⟩ : D))⟩
  · exact fun f => isOpen_lt (continuous_coe_real_ereal.comp hg.domRestrict)
      (f.val.continuous_eval.comp continuous_subtype_val)
  · intro P _
    obtain ⟨f, hf, hlt⟩ := h P.val P.property
    exact mem_iUnion.mpr ⟨⟨f, hf⟩, hlt⟩
  · intro f f'
    refine ⟨⟨_, f.property.sup f'.property⟩, ?_, ?_⟩
    · exact fun P hp => lt_of_lt_of_le hp (PL.eval_mono le_sup_left P)
    · exact fun P hp => lt_of_lt_of_le hp (PL.eval_mono le_sup_right P)
lemma eq_zero_of_bounded_coord {G : ℝ} (hg : 0 < G)
    (h : ∀ u, P.coord u ≤ G) : P = 0 := by
  have hnu (u : Plane) : P.coord u ≤ 0 := by
    by_contra! hp
    obtain ⟨a, ha, hlt⟩ := EReal.exists_between_coe_real hp
    have ha : 0 < a := EReal.coe_lt_coe_iff.mp ha
    let c := (G + 1) / a
    have hc : (0 : EReal) ≤ c := EReal.coe_le_coe_iff.mpr (by unfold c; positivity)
    have ge : (G + 1 : ℝ) ≤ G := by
      rw [← EReal.coe_le_coe_iff]
      refine le_trans ?_ (h (c • u))
      rw [Momentum.coord_smul, ← show c * a = G + 1 from div_mul_cancel₀ _ ha.ne', EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left hlt.le hc
    linarith
  apply Momentum.ext; intro u
  rw [Momentum.zero_coord]
  exact le_antisymm (hnu u) (by simpa [Momentum.coord_neg] using hnu (-u))
public structure Gap (π : R →+* k) (_m : ℕ) (_T : Bose R L X) where
  p : ℕ
  kernel : ∀ r : R, π r = 0 → (p : R) ∣ r
  G : ℝ
  pos : 0 < G
namespace Gap
variable (g : Gap π m T)
public def spec (i : ℕ) (x : Signal R L X) : Set Momentum :=
  {P | ∀ f, T.Tag g.p (min i m) x f → f.eval P ≤ g.G}
lemma spec_mono_tag (hij : min i m ≤ min j m) :
    g.spec i x ⊆ g.spec j x :=
  fun _ h f hf => h f (hf.lower hij)
lemma bound {f : PL} (hp : P ∈ g.spec i x) (hf : T.Tag g.p i x f) :
    f.eval P ≤ g.G :=
  hp f (hf.lower (min_le_left ..))
lemma empty_of_const (c : ℝ) (hc : g.G < c) (h : T.Tag g.p (min i m) x (.const c)) :
    g.spec i x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro P hp
  exact hc.not_ge (by simpa using hp _ h)
lemma kernel_signal {f : L → R} (hf : π ∘ f = 0) :
    (g.p : Signal R L X) ∣ Signal.C f := by
  choose w hw using fun l => g.kernel (f l) (congrFun hf l)
  have e : f = g.p * w := funext hw
  rw [e, map_mul, map_natCast]
  exact dvd_mul_right _ _
public def spectra : Spectra π L m (Signal R L X) where
  label := Signal.C.toRingHom
  spec := g.spec
  spec_bot _ := g.empty_of_const (g.G + 1) (lt_add_one _) (by rw [Nat.zero_min]; exact .bottom)
  spec_mono hij _ := g.spec_mono_tag (by omega)
  spec_subset_last _ _ := g.spec_mono_tag (by omega)
  spec_one_subset := by
    intro P hp
    apply eq_zero_of_bounded_coord g.pos
    intro u
    have hu : T.Taps 1 ⟨u, 0⟩ := by
      rw [← map_one Signal.C]
      exact .has (fun _ _ _ => rfl)
    simpa using hp _ (.read (.tap hu))
  spec_add _ x y := by
    intro P hp
    by_contra h
    simp only [mem_union, not_or, spec, mem_ofPred_eq] at h
    push Not at h
    obtain ⟨⟨f, hf, hfx⟩, ⟨f', hf', hfy⟩⟩ := h
    exact (lt_min hfx hfy).not_ge (by simpa using hp _ (hf.add hf'))
  spec_scalar i c x := by
    change g.spec i (algebraMap _ _ c * x) ⊆ _
    rw [← Algebra.smul_def]
    exact fun _ hp f hf => hp f (hf.smul c)
  spec_kernel hk := g.empty_of_const (g.G + 1) (lt_add_one _) (.dvd (g.kernel_signal hk))
lemma const_of_empty (hx : g.spec i x = ∅) :
    ∃ c, g.G < c ∧ T.Tag g.p (min i m) x (.const c) := by
  have loc (P : Momentum) : ∃ f, T.Tag g.p (min i m) x f ∧ (g.G : EReal) < f.eval P := by
    simpa [spec] using eq_empty_iff_forall_notMem.mp hx P
  obtain ⟨_, h₀, _⟩ := loc 0
  obtain ⟨f, hf, h⟩ := compact_tag isCompact_univ continuousOn_const ⟨_, h₀⟩ (fun P _ => loc P)
  obtain ⟨P, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous_eval.continuousOn
  obtain ⟨c, hc, hcp⟩ := EReal.exists_between_coe_real (h P (mem_univ P))
  refine ⟨c, EReal.coe_lt_coe_iff.mp hc, hf.mono fun q => ?_⟩
  simpa using hcp.le.trans (hmin (mem_univ (Momentum.of q)))
lemma empty_mul (hx : g.spec i x = ∅) (hy : T.Taps y 0) :
    g.spec i (x * y) = ∅ := by
  obtain ⟨c, hc, h⟩ := g.const_of_empty hx
  exact g.empty_of_const c hc (h.mul hy)
lemma first_tag (hy : T.Taps y 0) (hp : P ∈ g.spec i (x * y)) :
    ∃ a < i, g.spec a x = ∅ ∧ (g.spec (a + 1) x).Nonempty := by
  have hex : ∃ j ≤ i, (g.spec j x).Nonempty :=
    ⟨i, le_rfl, nonempty_iff_ne_empty.mpr (fun h => (g.empty_mul h hy).subset hp)⟩
  classical
  obtain ⟨j, ⟨hji, hj⟩, hmin⟩ := Nat.findX hex
  cases j with
  | zero => exact (hj.ne_empty (g.spectra.spec_bot x)).elim
  | succ a =>
    exact ⟨a, hji, not_nonempty_iff_eq_empty.mp
      (fun h => hmin a (Nat.lt_succ_self _) ⟨le_of_lt hji, h⟩), hj⟩
lemma count {a b : ℕ} (xt : T.Taps x 0) (yt : T.Taps y 0)
    (x0 : ∀ l, MvPolynomial.constantCoeff (x l) = 0)
    (tap : ∃ u : Pair, T.Taps x u ∧ g.G < u.b)
    (hp : P ∈ g.spec i (x * y))
    (ha : g.spec a x = ∅) (hb : g.spec b y = ∅) :
    a + b < i := by
  by_contra! hi
  obtain ⟨u, hu, hub⟩ := tap
  obtain ⟨c, hc, hx⟩ := g.const_of_empty ha
  obtain ⟨d, hd, hy⟩ := g.const_of_empty hb
  have h := lt_min (lt_min hc hd) hub
  refine (g.empty_of_const _ h (Tag.lower (.mul_add (hx.mono ?_) (hy.mono ?_)
    xt yt (g.pos.trans h) x0 hu (min_le_right ..)) (by omega))).subset hp
  · exact fun _ => min_le_of_left_le (min_le_left ..)
  · exact fun _ => min_le_of_left_le (min_le_right ..)
end Gap
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Cell ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Set Bose
variable {C : Finset Cut} {s t : Set C} {P Q : Momentum}
open scoped Classical in
public def Fits (s : Set C) (P : Momentum) : Prop :=
  ∀ c : C, if c ∈ s then c.val.b < P.coord c.val.u else P.coord c.val.u < c.val.b
lemma Fits.unique (hs : Fits s P) (ht : Fits t P) : s = t := by
  ext c
  specialize hs c
  specialize ht c
  split_ifs at hs ht <;> grind
lemma fits_zero : Fits (∅ : Set C) 0 := by
  intro c
  simpa using c.val.pos
lemma Fits.close (hs : Fits s P) (ht : Fits s Q) : Close C P Q := by
  intro c hc
  specialize hs ⟨c, hc⟩
  specialize ht ⟨c, hc⟩
  split_ifs at hs ht
  · exact Or.inr ⟨hs.le, ht.le⟩
  · exact Or.inl ⟨hs.le, ht.le⟩
lemma conv_bound {f g : PL} (hf : 0 ≤ f) (hg : 0 ≤ g) (P : Momentum) :
    ∃ X Y : Momentum, X.SumsTo Y P ∧
      f.eval X ≤ (f.conv g).eval P ∧ g.eval Y ≤ (f.conv g).eval P := by
  let S := {p : Momentum × Momentum × Momentum |
    p.1.SumsTo p.2.1 p.2.2 ∧
    f.eval p.1 ≤ (f.conv g).eval p.2.2 ∧ g.eval p.2.1 ≤ (f.conv g).eval p.2.2}
  have hc : IsClosed S := by
    unfold S
    rw [ofPred_and, ofPred_and]
    exact Momentum.isClosed_sumsTo.inter
      ((isClosed_le (f.continuous_eval.comp continuous_fst)
        ((f.conv g).continuous_eval.comp (continuous_snd.comp continuous_snd))).inter
      (isClosed_le (g.continuous_eval.comp (continuous_fst.comp continuous_snd))
        ((f.conv g).continuous_eval.comp (continuous_snd.comp continuous_snd))))
  have mem : P ∈ (fun p => p.2.2) '' S := by
    refine Momentum.denseRange_of.induction_on P
      (hc.isCompact.image (continuous_snd.comp continuous_snd)).isClosed ?_
    intro p
    obtain ⟨x, y, rfl, hxy⟩ := (PL.finiteConv_of_nonneg hf hg).attain p
    refine ⟨(Momentum.of x, Momentum.of y, Momentum.of (x + y)),
      ⟨Momentum.sumsTo_of x y, ?_⟩, rfl⟩
    simp only [PL.eval_of, hxy, EReal.coe_le_coe_iff]
    exact ⟨le_add_of_nonneg_right (hg y), le_add_of_nonneg_left (hf x)⟩
  obtain ⟨⟨X, Y, Z⟩, h, rfl⟩ := mem
  exact ⟨X, Y, h⟩
variable {R k L X Y : Type} [CommRing R] [Field k] {π : R →+* k}
  {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {m i : ℕ}
  {g : Gap π m T} {H : ℝ}
  {x y : Signal R L X}
public structure Localized (T : Bose R L X) (H : ℝ) (s : Set C) (x : Signal R L X) : Prop where
  witness : ∃ f, T.Tapped x f ∧ 0 ≤ f ∧ ∀ P, f.eval P ≤ H → Fits s P
  vanishes : s ≠ ∅ → ∀ l, MvPolynomial.constantCoeff (x l) = 0
namespace Localized
lemma embeds (hx : Localized T H s x) (he : T.Embeds U e) :
    Localized U H s (Signal.rename e x) where
  witness := by
    obtain ⟨f, hf, h⟩ := hx.witness
    exact ⟨f, he.tapped hf, h⟩
  vanishes hs l := by rw [Signal.rename_apply, MvPolynomial.constantCoeff_rename, hx.vanishes hs]
lemma taps (hx : Localized T H s x) : T.Taps x 0 := by
  obtain ⟨f, hf, h0, -⟩ := hx.witness
  exact hf.2 0 (by rwa [Pair.pl_zero])
lemma fits (hx : Localized T H s x) (hg : g.G ≤ H) (hp : P ∈ g.spec i x) :
    Fits s P := by
  obtain ⟨f, hf, -, hf'⟩ := hx.witness
  exact hf' P ((hp f (.read hf.read)).trans (EReal.coe_le_coe_iff.mpr hg))
lemma high_tap (hx : Localized T H s x) (hs : s ≠ ∅) (hg : g.G ≤ H) :
    ∃ u : Pair, T.Taps x u ∧ g.G < u.b := by
  obtain ⟨f, hf, -, hf'⟩ := hx.witness
  obtain ⟨a, ha, e⟩ := hf.1.exists_pair_le 0
  refine ⟨a, hf.2 a ha, hg.trans_lt ?_⟩
  by_contra! hle
  apply hs
  exact (hf' 0 (by simpa [PL.eval_origin, ← e] using hle)).unique fits_zero
lemma locate (hx : Localized T H s x) (hy : Localized T H t y)
    (hg : g.G ≤ H) (hp : P ∈ g.spec i (x * y)) :
    ∃ X Y : Momentum, X.SumsTo Y P ∧ Fits s X ∧ Fits t Y := by
  obtain ⟨f, hf, hf0, hf'⟩ := hx.witness
  obtain ⟨w, hw, hw0, hw'⟩ := hy.witness
  have hconv := hf.mul hw (PL.finiteConv_of_nonneg hf0 hw0)
  have h := (hp _ (.read hconv.read)).trans (EReal.coe_le_coe_iff.mpr hg)
  obtain ⟨X, Y, hp, hx, hy⟩ := conv_bound hf0 hw0 P
  exact ⟨X, Y, hp, hf' X (hx.trans h), hw' Y (hy.trans h)⟩
end Localized
public structure Resolution (T : Bose R L X) (H : ℝ) (x : Signal R L X)
    (u : Set C → Signal R L X) : Prop where
  sum : ∑ s, u s = x
  loc (s : Set C) : Localized T H s (u s)
namespace Resolution
variable {u v : Set C → Signal R L X}
lemma embeds (hx : Resolution T H x u) (he : T.Embeds U e) :
    Resolution U H (Signal.rename e x) (fun s => Signal.rename e (u s)) where
  sum := by rw [← map_sum, hx.sum]
  loc s := (hx.loc s).embeds he
lemma split (hx : Resolution T H x u) {pool : Set (Signal R L X)}
    (parts : ∀ S : Finset (Set C), ∑ s ∈ S, u s ∈ pool)
    (hg : g.G ≤ H) (c : Cut) (hc : c ∈ C) :
    ∃ y ∈ pool, ∃ z ∈ pool,
      y + z = x ∧ g.spec m y ⊆ {X | X.coord c.u < c.b} ∧
      g.spec m z ⊆ {X | c.b < X.coord c.u} := by
  classical
  let d : C := ⟨c, hc⟩
  refine ⟨_, parts _, _, parts _,
    (add_comm ..).trans ((Finset.sum_filter_add_sum_filter_not _
      (fun s : Set C => d ∈ s) u).trans hx.sum), ?_, ?_⟩
  · intro X hX
    obtain ⟨s, hs, hX⟩ := g.spectra.spec_sum _ _ u hX
    simpa only [if_neg (Finset.mem_filter.mp hs).2] using! (hx.loc s).fits hg hX d
  · intro X hX
    obtain ⟨s, hs, hX⟩ := g.spectra.spec_sum _ _ u hX
    simpa only [if_pos (Finset.mem_filter.mp hs).2] using! (hx.loc s).fits hg hX d
lemma spectrum (hx : Resolution T H x u) (hg : g.G ≤ H) :
    g.spec i (u s) ⊆ g.spec i x := by
  classical
  rw [← hx.sum, ← Finset.add_sum_erase _ u (Finset.mem_univ s)]
  apply g.spectra.subset_sum_of_disjoint
  refine Set.disjoint_left.mpr fun P hs hp => ?_
  obtain ⟨t, ht, hpt⟩ := g.spectra.spec_sum _ _ _ hp
  exact (Finset.mem_erase.mp ht).1 (((hx.loc t).fits hg hpt).unique ((hx.loc s).fits hg hs))
lemma product (hx : Resolution T H x u) (hy : Resolution T H y v)
    (hg : g.G ≤ H) (hp : P ∈ g.spec i (x * y)) :
    ∃ (X Y X' Y' : Momentum) (a b : ℕ),
      Close C X X' ∧ Close C Y Y' ∧ X'.SumsTo Y' P ∧
      X ∈ g.spec (a + 1) x ∧ Y ∈ g.spec (b + 1) y ∧
      a < i ∧ b < i ∧ (a + b < i ∨ (Close C X 0 ∧ Close C Y 0)) := by
  rw [← hx.sum, Finset.sum_mul] at hp
  obtain ⟨s, -, hp⟩ := g.spectra.spec_sum _ _ _ hp
  rw [← hy.sum, Finset.mul_sum] at hp
  obtain ⟨t, -, hp⟩ := g.spectra.spec_sum _ _ _ hp
  have hu := hx.loc s
  have hv := hy.loc t
  have hp' : P ∈ g.spec i (v t * u s) := by rw [mul_comm]; exact hp
  obtain ⟨X', Y', hsum, hx', hy'⟩ := hu.locate hv hg hp
  obtain ⟨a, ha, he, X, hX⟩ := g.first_tag hv.taps hp
  obtain ⟨b, hb, he', Y, hY⟩ := g.first_tag hu.taps hp'
  have hx0 := hu.fits hg hX
  have hy0 := hv.fits hg hY
  refine ⟨X, Y, X', Y', a, b, hx0.close hx', hy0.close hy', hsum,
    hx.spectrum hg hX, hy.spectrum hg hY, ha, hb, ?_⟩
  rcases ne_or_eq s ∅ with hs | rfl
  · exact Or.inl (g.count hu.taps hv.taps (hu.vanishes hs) (hu.high_tap hs hg) hp he he')
  rcases ne_or_eq t ∅ with ht | rfl
  · left
    rw [add_comm]
    exact g.count hv.taps hu.taps (hv.vanishes ht) (hv.high_tap ht hg) hp' he' he
  exact Or.inr ⟨hx0.close fits_zero, hy0.close fits_zero⟩
end Resolution
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Wall ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Filter Set Topology MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
public structure WallMask (C : Finset Cut) (H : ℝ) where
  M : Mask
  assign : Option M.Y → Set C
  wall : Set C → PL
  convex (s) : (wall s).Cvx
  high (s) (P) : (wall s).eval P ≤ H → Fits s P
  nonneg {s} (hs : s ≠ ∅) : 0 ≤ wall s
  le_clause (c) : wall (assign c) ≤ M.clause c
  neg : M.profile 0 < 0
namespace WallMask
variable {C : Finset Cut}
open scoped Classical in
private def residual (s : Set C) (c : C) : PL :=
  let q := (Pair.mk c.val.u (-c.val.b)).pl
  if c ∈ s then -q else q
variable [Nonempty C] {s : Set C}
private def violation (s : Set C) : PL := finSup (residual s)
private lemma violation_convex (s : Set C) : (violation s).Cvx := by
  refine finSup_induction (fun _ _ => PL.Cvx.sup) (fun c => ?_)
  dsimp only [residual]
  split
  · rw [← Pair.pl_neg]
    exact Pair.cvx _
  · exact Pair.cvx _
private lemma violation_zero : violation (∅ : Set C) 0 < 0 := by
  rw [violation, PL.finSup_apply, finSup_lt_iff]
  intro c
  simpa [residual] using c.val.pos
private lemma fits_of_neg {P : Momentum} (h : (violation s).eval P < 0) :
    Fits s P := by
  intro c
  have hr := lt_of_le_of_lt (PL.eval_mono (le_finSup (residual s) c) P) h
  dsimp only [residual] at hr
  have ha : (c.val.b : EReal) + (-c.val.b : ℝ) = 0 := by rw [← EReal.coe_add]; simp
  split_ifs at hr ⊢
  · rw [PL.eval_neg, PL.eval_pair] at hr
    by_contra! hle
    apply hr.not_ge
    simpa using EReal.neg_le_neg_iff.mpr ((add_le_add_left hle _).trans_eq ha)
  · rw [PL.eval_pair] at hr
    by_contra! hle
    exact hr.not_ge (ha.ge.trans (add_le_add_left hle _))
omit [Nonempty C] in
private def sign (C : Finset Cut) (x : Plane) : Set C :=
  {c | c.val.b < ⟪c.val.u, x⟫}
private lemma violation_sign (x : Plane) :
    violation (sign C x) x ≤ 0 := by
  rw [violation, PL.finSup_apply]
  apply finSup_le
  intro c
  simp only [residual, sign, mem_ofPred_eq]
  by_cases h : c.val.b < ⟪c.val.u, x⟫ <;> simp [h, Pair.apply_def] <;> linarith
private lemma violation_sign_ae :
    ∀ᵐ x ∂radial, violation (sign C x) x < 0 := by
  have h : ∀ᵐ x ∂radial, ∀ c : C, ⟪c.val.u, x⟫ ≠ c.val.b :=
    eventually_all.mpr fun c => ae_inner_ne_radial _ c.val.pos.ne'
  filter_upwards [h] with x hx
  rw [violation, PL.finSup_apply, finSup_lt_iff]
  intro c
  simp only [residual, sign, mem_ofPred_eq]
  by_cases h : c.val.b < ⟪c.val.u, x⟫ <;>
    simp only [h, ite_true, ite_false, PL.neg_apply, Pair.pl_apply, Pair.mk_apply] <;>
    rcases (hx c).lt_or_gt with h | h <;> linarith
private def steep (H : ℝ) (n : ℕ) (s : Set C) : PL :=
  (n : ℝ) • violation s + PL.const (H + 1)
open scoped Classical in
private def target (H : ℝ) (n : ℕ) (s : Set C) : PL :=
  if s = ∅ then steep H n s else steep H n s ⊔ 0
variable {H : ℝ} {n : ℕ}
private lemma target_convex : (target H n s).Cvx := by
  have h : (steep H n s).Cvx :=
    ((violation_convex s).smul (by positivity)).add (PL.cvx_const _)
  unfold target
  split
  · exact h
  · exact h.sup PL.cvx_zero
private lemma target_high {P : Momentum} (h : (target H n s).eval P ≤ H) :
    Fits s P := by
  have le : steep H n s ≤ target H n s := by
    unfold target
    split
    · exact le_rfl
    · exact le_sup_left
  have hb := (PL.eval_mono le P).trans h
  rw [steep, PL.eval_add_const, PL.eval_smul] at hb
  apply fits_of_neg
  by_contra! hn
  exact hb.not_gt ((EReal.coe_lt_coe_iff.mpr (lt_add_one H)).trans_le
    (le_add_of_nonneg_left (mul_nonneg (by positivity) hn)))
private lemma target_le {x : Plane} {a : ℝ} (ha : 0 ≤ a)
    (h : n * violation s x + (H + 1) ≤ a) :
    target H n s x ≤ a := by
  unfold target
  split
  · exact h
  · exact max_le h ha
private lemma steep_eventually (H : ℝ) {a : ℝ} (ha : a < 0) :
    ∀ᶠ n : ℕ in atTop, n * a + (H + 1) ≤ -1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((-1 - (H + 1)) / a))] with n hn
  exact le_sub_iff_add_le.mp ((div_le_iff_of_neg ha).mp hn)
private lemma err_mem (n : ℕ) :
    0 < 1 / (n + 1 : ℝ) ∧ 1 / (n + 1 : ℝ) ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))⟩
private lemma cheap_index {ε : ℝ} (hH : 0 < H) (hε : 0 < ε) (f : ℕ → PL)
    (hi : ∀ n (s : Set C) x, f n x < target H n s x + 1 / (n + 1 : ℝ)) :
    ∃ n, f n 0 < 0 ∧ ∀ t, (∫ x, max (f n x) 0 ∂(bose t)) ≤ ε := by
  let F n x := max (f n x) 0
  have nn (n x) : 0 ≤ F n x := le_max_right ..
  have mf n : AEStronglyMeasurable (F n) radial :=
    ((f n).continuous.max continuous_const).aestronglyMeasurable
  have lim : ∀ᵐ x ∂radial, Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [violation_sign_ae (C := C)] with x hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun n => nn n x) ?_
    filter_upwards [steep_eventually H hx] with n hn
    exact max_le ((hi n _ x).le.trans
      (add_le_of_nonpos_left (target_le le_rfl (hn.trans (by norm_num))))) (err_mem n).1.le
  let v := violation (∅ : Set C)
  obtain ⟨a, ha, ha'⟩ := exists_between (show v 0 < 0 from violation_zero)
  let A := {x | a ≤ v x}
  have cl : IsClosed A := isClosed_le continuous_const v.continuous
  have fin := radial_lt_top (cl.isOpen_compl.mem_nhds ha.not_ge)
  let b := A.indicator (fun _ => H + 1 + 1)
  have ib : Integrable b radial :=
    (integrable_indicator_iff cl.measurableSet).mpr (integrableOn_const fin.ne)
  have neg : ∀ᶠ n in atTop, ∀ x ∉ A, f n x < 0 := by
    filter_upwards [steep_eventually H ha'] with n hn x hx
    apply (hi n ∅ x).trans_le
    have hb : target H n (∅ : Set C) x ≤ -1 := by
      rw [target, if_pos rfl]
      refine le_trans ?_ hn
      exact add_le_add (mul_le_mul_of_nonneg_left (le_of_not_ge hx) (by positivity)) le_rfl
    simpa using add_le_add hb (err_mem n).2
  have bd : ∀ᶠ n in atTop, ∀ᵐ x ∂radial, ‖F n x‖ ≤ b x := by
    filter_upwards [neg] with n hn
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (nn n x)]
    by_cases hx : x ∈ A
    · unfold b
      rw [indicator_of_mem hx]
      refine max_le ((hi n (sign C x) x).le.trans (add_le_add ?_ (err_mem n).2))
        (by positivity)
      exact target_le (by positivity) (add_le_of_nonpos_left
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (violation_sign x)))
    · unfold b
      rw [indicator_of_notMem hx]
      exact max_le (hn x hx).le le_rfl
  have conv := tendsto_integral_filter_of_dominated_convergence b (f := fun _ => 0)
    (.of_forall mf) bd ib lim
  rw [integral_zero] at conv
  obtain ⟨n, hn, hb, he⟩ := (neg.and (bd.and (conv.eventually (ge_mem_nhds hε)))).exists
  refine ⟨n, hn 0 ha.not_ge, fun t => ?_⟩
  exact (integral_mono_measure (bose_le_radial t) (.of_forall (nn n))
    (ib.mono' (mf n) hb)).trans he
lemma exists_cheap {ε : ℝ} (hH : 0 < H) (hε : 0 < ε) :
    ∃ W : WallMask C H, ∀ t, (∫ x, max (W.M.profile x) 0 ∂(bose t)) ≤ ε := by
  choose M assign lo hi using fun n => Mask.exists_approx (fun s : Set C =>
    target H n s + PL.const (1 / (n + 1 : ℝ))) (err_mem n).1
  obtain ⟨n, hn, hc⟩ := cheap_index hH hε (fun i => (M i).profile) hi
  refine ⟨{ M := M n
            assign := assign n
            wall := target H n
            convex := fun _ => target_convex
            high := fun _ _ => target_high
            nonneg := fun {s} hs => by rw [target, if_neg hs]; exact le_sup_right
            le_clause := fun c x => by simpa using lo n c x
            neg := hn }, hc⟩
variable {R L X : Type} [CommRing R] {T : Bose R L X}
  (W : WallMask C H) {x : Signal R L X} {j : W.M.Y → X}
omit [Nonempty C]
lemma assign_head : W.assign none = ∅ := by
  by_contra h
  have hz := ((W.nonneg h).trans (W.le_clause none)) 0
  apply W.neg.not_ge
  simpa using hz
open Bose in
lemma resolve (ha : W.M.Applied T j x) (hx : T.Taps x 0) :
    ∃ u : Set C → Signal R L X, Resolution T H x u := by
  classical
  let u (s : Set C) := ∑ c with W.assign c = s, W.M.share j x c
  have wall (s) : T.Tapped (u s) (W.wall s) := by
    refine .sum (W.convex s) ?_
    intro c hc
    rw [← (Finset.mem_filter.mp hc).2]
    exact (ha.tappedShare c).mono (W.convex _) (W.le_clause c)
  have sum : ∑ s, u s = x := (Finset.sum_fiberwise ..).trans (W.M.sum_share j x)
  have side (s) (hs : s ≠ ∅) : T.Taps (u s) 0 :=
    (wall s).2 _ (by rw [Pair.pl_zero]; exact W.nonneg hs)
  have taps (s) : T.Taps (u s) 0 := by
    rcases ne_or_eq s ∅ with hs | rfl
    · exact side s hs
    · rw [← sum, ← Finset.add_sum_erase _ u (Finset.mem_univ ∅)] at hx
      simpa only [add_sub_cancel_right] using
        hx.sub (.sum (s := Finset.univ.erase ∅) (z := u)
          (fun s hs => side s (Finset.mem_erase.mp hs).1))
  refine ⟨u, sum, fun s => ⟨?_, ?_⟩⟩
  · have ht := (taps s).tapped
    rw [Pair.pl_zero] at ht
    exact ⟨_, (wall s).sup ht, le_sup_right,
      fun P hp => W.high s P ((PL.eval_mono le_sup_left P).trans hp)⟩
  · intro hs l
    unfold u
    rw [Finset.sum_apply, map_sum]
    apply Finset.sum_eq_zero
    rintro (_ | y) hc
    · exact (hs (((Finset.mem_filter.mp hc).2).symm.trans W.assign_head)).elim
    · simp [Signal.var]
end WallMask
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Pools ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Bose Set
variable {R L X Y : Type} [CommRing R] {T : Bose R L X}
  {C : Finset Cut} {H : ℝ}
  {S S' : Set (Signal R L X)}
public structure Step (T : Bose R L X) (C : Finset Cut) (H : ℝ) (S S' : Set (Signal R L X)) : Prop where
  subset : S ⊆ S'
  operations (x : Signal R L X) (hx : x ∈ S) (y : Signal R L X) (hy : y ∈ S) :
    -x ∈ S' ∧ x + y ∈ S' ∧ x * y ∈ S'
  resolve (x : Signal R L X) (hx : x ∈ S) :
    ∃ u : Set C → Signal R L X,
      Resolution T H x u ∧ ∀ A : Finset (Set C), ∑ s ∈ A, u s ∈ S'
lemma Step.embeds (h : Step T C H S S') {U : Bose R L Y} {e : X → Y}
    (he : T.Embeds U e) : Step U C H (Signal.rename e '' S) (Signal.rename e '' S') where
  subset := image_mono h.subset
  operations := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_neg, ← map_add, ← map_mul]
    obtain ⟨hn, ha, hm⟩ := h.operations x hx y hy
    exact ⟨mem_image_of_mem _ hn, mem_image_of_mem _ ha, mem_image_of_mem _ hm⟩
  resolve := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hA⟩ := h.resolve x hx
    refine ⟨_, hu.embeds he, fun A => ?_⟩
    rw [← map_sum]
    exact mem_image_of_mem _ (hA A)
public structure Pool (T : Bose R L X) (S : Set (Signal R L X)) : Prop where
  finite : S.Finite
  taps : ∀ x ∈ S, T.Taps x 0
lemma Pool.embeds (h : Pool T S) {U : Bose R L Y} {e : X → Y}
    (he : T.Embeds U e) : Pool U (Signal.rename e '' S) where
  finite := h.finite.image _
  taps := by
    rintro _ ⟨x, hx, rfl⟩
    exact he.taps (h.taps x hx)
lemma Pool.step (h : Pool T S)
    (hr : ∀ x ∈ S, ∃ u : Set C → Signal R L X, Resolution T H x u) :
    ∃ S', Pool T S' ∧ Step T C H S S' := by
  choose u hu using fun x : S => hr x x.property
  have := h.finite.to_subtype
  let A := (fun x => -x) '' S
  let B := image2 (· + ·) S S
  let D := image2 (· * ·) S S
  let E := range (fun p : S × Finset (Set C) => ∑ s ∈ p.2, u p.1 s)
  refine ⟨(S ∪ A) ∪ ((B ∪ D) ∪ E), ⟨?_, ?_⟩, (subset_union_left.trans subset_union_left), ?_, ?_⟩
  · exact (h.finite.union (h.finite.image _)).union
      (((h.finite.image2 _ h.finite).union (h.finite.image2 _ h.finite)).union (finite_range _))
  · rintro _ ((hx | ⟨x, hx, rfl⟩) | ((⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩) | ⟨⟨x, I⟩, rfl⟩))
    · exact h.taps _ hx
    · exact (h.taps x hx).neg
    · exact (h.taps x hx).add (h.taps y hy)
    · simpa using! Taps.mul (s := 0) (a := 0) (b := 0) (h.taps x hx) (h.taps y hy)
    · exact .sum fun s _ => ((hu x).loc s).taps
  · intro x hx y hy
    exact ⟨.inl (.inr ⟨x, hx, rfl⟩),
      .inr (.inl (.inl ⟨x, hx, y, hy, rfl⟩)),
      .inr (.inl (.inr ⟨x, hx, y, hy, rfl⟩))⟩
  · exact fun x hx => ⟨_, hu ⟨x, hx⟩, fun I => .inr (.inr ⟨(⟨x, hx⟩, I), rfl⟩)⟩
public structure Chain (T : Bose R L X) (C : Finset Cut) (H : ℝ) (d : ℕ)
    (S : Set (Signal R L X)) where
  pool : ℕ → Set (Signal R L X)
  start : pool 0 = S
  mono : Monotone pool
  step : ∀ j < d, Step T C H (pool j) (pool (j + 1))
public def Chain.cons {d : ℕ} (h : Step T C H S S') (c : Chain T C H d S') :
    Chain T C H (d + 1) S where
  pool j := Nat.casesOn j S c.pool
  start := rfl
  mono := by
    apply monotone_nat_of_le_succ
    rintro (_ | j)
    · exact h.subset.trans c.start.ge
    · exact c.mono (Nat.le_succ j)
  step := by
    rintro (_ | j) hj
    · change Step _ _ _ _ (c.pool 0)
      rw [c.start]
      exact h
    · exact c.step j (Nat.lt_of_succ_lt_succ hj)
variable [Nonempty C] {ε : ℝ}
lemma resolve_one (hH : 0 < H) (hε : 0 < ε) {x : Signal R L X} (hx : T.Taps x 0) :
    ∃ (Y : Type) (U : Bose R L Y) (e : X → Y), T.Path U e ε ∧
      ∃ u : Set C → Signal R L Y, Resolution U H (Signal.rename e x) u := by
  obtain ⟨W, h⟩ := WallMask.exists_cheap (C := C) hH hε
  refine ⟨_, _, _, ?_, W.resolve (T.applied_mask W.M x) ((T.embeds_mask W.M x).taps hx)⟩
  have hr : T.Read x 0 := Pair.pl_zero ▸ Read.tap hx
  refine .mask W.M hr W.neg ?_
  simpa using! fun t (_ : 0 < t) => h t
lemma resolve_pool (hH : 0 < H) (hε : 0 < ε) (fin : S.Finite)
    (hz : ∀ x ∈ S, T.Taps x 0) :
    ∃ (Y : Type) (U : Bose R L Y) (e : X → Y), T.Path U e ε ∧
      ∀ y ∈ Signal.rename e '' S,
        ∃ u : Set C → Signal R L Y, Resolution U H y u := by
  induction S, fin using Set.Finite.induction_on generalizing ε with
  | empty => exact ⟨_, _, _, .refl _ hε.le, by simp⟩
  | @insert x S _ _ ih =>
    obtain ⟨Y, U, e, he, h⟩ := ih (half_pos hε)
      (fun y hy => hz y (mem_insert_of_mem _ hy))
    obtain ⟨Z, V, f, hf, hx⟩ := resolve_one (C := C) hH (half_pos hε)
      (he.embeds.taps (hz x (mem_insert x S)))
    refine ⟨Z, V, f ∘ e, add_halves ε ▸ he.trans hf, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [← Signal.rename_rename]
    rcases hy with rfl | hy
    · exact hx
    · obtain ⟨u, hu⟩ := h _ (mem_image_of_mem _ hy)
      exact ⟨_, hu.embeds hf.embeds⟩
lemma build_chain (hH : 0 < H) (hε : 0 < ε) (d : ℕ) (hS : Pool T S) :
    ∃ (Y : Type) (U : Bose R L Y) (e : X → Y), T.Path U e ε ∧
      Nonempty (Chain U C H d (Signal.rename e '' S)) := by
  induction d generalizing X ε with
  | zero =>
    exact ⟨_, _, _, .refl _ hε.le, ⟨⟨fun _ => _, rfl, monotone_const, by simp⟩⟩⟩
  | succ d ih =>
    obtain ⟨Y, U, e, he, hr⟩ := resolve_pool (C := C) hH (half_pos hε) hS.finite hS.taps
    obtain ⟨S', hS', step⟩ := (hS.embeds he.embeds).step hr
    obtain ⟨Z, V, f, hf, ⟨c⟩⟩ := ih (half_pos hε) hS'
    refine ⟨Z, V, f ∘ e, add_halves ε ▸ he.trans hf, ?_⟩
    have s := step.embeds hf.embeds
    simp only [image_image, Signal.rename_rename] at s
    exact ⟨c.cons s⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Main ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Bose Set
variable {R k L X : Type} [CommRing R] [Field k] {T : Bose R L X}
  {π : R →+* k} {p m : ℕ}
  {D : Set Momentum} {g : Momentum → ℝ}
private def problem (T : Bose R L X) (p n : ℕ) (z : L → R)
    (hD : IsCompact D) (hg : ContinuousOn g D) : Problem R L where
  D := D
  closed := hD.isClosed
  z := z
  n := n
  constraint y i P Q := ∀ f, T.Tag p i (Signal.C y) f → P ∈ D ∧ f.eval Q ≤ g P
  closed_constraint y i := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun f => isClosed_iInter fun _ =>
      (hD.isClosed.preimage continuous_fst).isClosed_le
        (f.continuous_eval.comp continuous_snd).continuousOn
        (continuous_coe_real_ereal.comp_continuousOn
          (hg.comp continuousOn_fst (fun _ h => h)))
private lemma stage
    (kernel : ∀ x : R, π x = 0 → (p : R) ∣ x)
    (z : L → R) {n : ℕ} (hn : n ≤ m)
    (hD : IsCompact D) (hg : ContinuousOn g D) (pos : ∀ P ∈ D, 0 < g P)
    (d : ℕ) (C : Finset Cut) (F : Finset (L → R))
    {Y : Type} {U : Bose R L Y} {e : X → Y} (he : T.Embeds U e)
    (bad : ¬ ∃ f, U.Tag p n (Signal.C z) f ∧ ∀ P ∈ D, (g P : EReal) < f.eval P)
    {H : ℝ} (hH : ∀ P ∈ D, g P ≤ H)
    {S : Set (Signal R L Y)} (init : ∀ y ∈ F, Signal.C y ∈ S)
    (c : Chain U C H d S) :
    Nonempty (Stage π m (problem T p n z hD hg) d C F) := by
  have h₀ : ∃ f, U.Tag p n (Signal.C z) f := ⟨_, .read (.tap (.center z))⟩
  have h := mt (compact_tag hD hg h₀) bad
  push Not at h
  obtain ⟨P, hP, h⟩ := h
  let G : Gap π m U := ⟨p, kernel, g P, pos P hP⟩
  have hG : G.G ≤ H := hH P hP
  refine ⟨{
    B := Signal R L Y
    s := G.spectra
    P := P
    mem := hP
    fail := ?_
    respects := ?_
    pool := c.pool
    mono := c.mono
    base := fun y hy => c.start.symm.subset (init y hy)
    operations := fun j hj => (c.step j hj).operations
    split := ?_
    product := ?_
  }⟩
  · change P ∈ G.spec n (Signal.C z)
    intro f hf
    rw [min_eq_left hn] at hf
    exact h f hf
  · intro y i Q hq f hf
    exact ⟨hP, G.bound hq (by simpa using! he.tag hf)⟩
  · intro j hj x hx
    obtain ⟨_, hres, parts⟩ := (c.step j hj).resolve x hx
    exact hres.split parts hG
  · intro j hj x hx y hy i Q hq
    obtain ⟨_, hu, -⟩ := (c.step j hj).resolve x hx
    obtain ⟨_, hv, -⟩ := (c.step j hj).resolve y hy
    exact hu.product hv hG hq
theorem transfer : Theorem := by
  intro R k L X _ _ _ T π surj p m kernel z n hn D hD g hg pos test Y _ U e he ε hε
  by_contra fail
  have allStages (d C F) (hc : C.Nonempty) :
      Nonempty (Stage π m (problem T p n z hD hg) d C F) := by
    let S : Set (Signal R L Y) := Signal.C '' (F : Set (L → R))
    have hS : Pool U S :=
      ⟨F.finite_toSet.image _, by rintro _ ⟨y, _, rfl⟩; exact .center y⟩
    obtain ⟨b, hb⟩ := (hD.image_of_continuousOn hg).bddAbove
    have hH : 0 < max b 1 := lt_max_of_lt_right one_pos
    have := hc.to_subtype
    obtain ⟨Z, V, f, path, ⟨c⟩⟩ := build_chain (C := C) hH hε d hS
    refine stage kernel z hn hD hg pos d C F (he.trans path.embeds)
      (fun h => fail ⟨_, _, _, path, h⟩)
      (fun P hP => (hb (mem_image_of_mem g hP)).trans (le_max_left ..)) ?_ c
    intro y hy
    exact ⟨_, mem_image_of_mem _ hy, Signal.rename_C _ _⟩
  obtain ⟨A, φ, P, hP, bad, respects⟩ := compactness surj allStages
  exact test P hP A φ (fun y i f hf Q hlt hq => hlt.not_ge
    (respects y i Q hq f hf).2) bad
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Local ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
open OAI.NumberTheory.Transcendence.Tensor
variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}
public structure Admissible (D : LocalData R K p) (t : ℝ) (P H : Pricing R K) : Prop where
  pos : 0 < t
  hot_map : P.map = D.φ
  cold_map : H.map = D.φ
  trivial : H.v = trivAV K
  hot : Real.log (P.v p) = -(D.c * Real.log p) / t
  bound {X : Type} [Finite X] (l : Layout Plane X) {x : X → K} (h : ∀ i, P.v (x i) ≤ 1) :
    P.price.val l x ≤ H.price.val l x
public def phase [CharZero K] (D : LocalData R K p) (n : ℕ) (x : Signal R L X) :
    BoseWeight K L X :=
  fun l => PowerSeries.subst (↑(Signal.map D.φ x l) : MvPowerSeries X K) (D.exp n)
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Charge ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [hp : Fact p.Prime]
namespace Admissible
variable {D : LocalData R K p} {P H : Pricing R K} {t : ℝ}
omit [Fact p.Prime] in
lemma integral (h : D.Admissible t P H) (r : R) : P.v (D.φ r) ≤ 1 := by
  rw [← h.hot_map]
  exact P.integral r
lemma hot_s (h : D.Admissible t P H) : Real.log (P.v D.s) = D.beta / t := by
  rw [D.log_s, h.hot, beta]
  ring
lemma lt_one (h : D.Admissible t P H) : P.v p < 1 := by
  by_contra! he
  refine not_lt.mpr (Real.log_nonneg he) ?_
  rw [h.hot]
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos D.pos (Real.log_pos (by exact_mod_cast hp.out.one_lt)))) h.pos
lemma coeff_le_one [CharZero K] (h : D.Admissible t P H) (j : ℕ) : P.v (D.coeff j) ≤ 1 :=
  D.av_coeff P.price.ultra h.lt_one j
omit [Fact p.Prime] in
lemma cold (h : D.Admissible t P H) (x : K) : Real.log (H.v x) = 0 := by
  classical
  rw [h.trivial]
  change Real.log (if x = 0 then 0 else 1) = 0
  split <;> simp
end Admissible
theorem log_coeff_bound [CharZero K] (D : LocalData R K p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ} {P H}, D.Admissible t P H → ∀ j,
      -Real.log (P.v (D.coeff j)) ≤ (ε * j + C) / t := by
  have hpos : 0 < D.c * Real.log p :=
    mul_pos D.pos (Real.log_pos (by exact_mod_cast hp.out.one_lt))
  let ε' := ε / (D.c * Real.log p)
  have hε' : 0 < ε' := div_pos hε hpos
  refine ⟨(2 / ε') * (D.c * Real.log p), mul_pos (by positivity) hpos, ?_⟩
  intro t P H h j
  rw [D.log_coeff P.price.ultra h.lt_one, h.hot, ← mul_div_assoc, mul_neg, neg_div, neg_neg]
  refine div_le_div_of_nonneg_right ?_ h.pos.le
  refine (mul_le_mul_of_nonneg_right (defect_le ε' hε' _) hpos.le).trans_eq ?_
  rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hpos.ne']
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Phase ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X Y : Type} [CommRing R] {x y : Signal R L X}
namespace Signal
public def Vanishes (x : Signal R L X) : Prop :=
  ∀ l, MvPolynomial.constantCoeff (x l) = 0
namespace Vanishes
lemma zero : Vanishes (0 : Signal R L X) := fun _ => map_zero _
lemma var (i : X) : Vanishes (var i : Signal R L X) := fun _ => MvPolynomial.constantCoeff_X _ _
lemma rename (hx : x.Vanishes) (e : X → Y) : (rename e x).Vanishes :=
  fun _ => by simp [rename_apply, hx _]
lemma add (hx : x.Vanishes) (hy : y.Vanishes) : (x + y).Vanishes :=
  fun _ => by simp [hx _, hy _]
lemma sub (hx : x.Vanishes) (hy : y.Vanishes) : (x - y).Vanishes :=
  fun _ => by simp [hx _, hy _]
lemma neg (hx : x.Vanishes) : (-x).Vanishes :=
  fun _ => by simp [hx _]
lemma mul_left (hy : y.Vanishes) (x : Signal R L X) : (x * y).Vanishes :=
  fun _ => by simp [hy _]
lemma mul_right (hx : x.Vanishes) (y : Signal R L X) : (x * y).Vanishes :=
  fun _ => by simp [hx _]
lemma smul (hx : x.Vanishes) (r : R) : (r • x).Vanishes := by
  rw [Algebra.smul_def]
  exact hx.mul_left _
lemma pow (hx : x.Vanishes) {n : ℕ} (hn : n ≠ 0) : (x ^ n).Vanishes :=
  fun _ => by simp [hx _, hn]
lemma sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, (z i).Vanishes) : (∑ i ∈ s, z i).Vanishes :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h
end Vanishes
end Signal
namespace LocalData
open PowerSeries
variable {K : Type} [Field K] {p : ℕ} (D : LocalData R K p)
public def image (l : L) : Signal R L X →+* MvPowerSeries X K :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp ((Pi.evalRingHom _ l).comp (Signal.map D.φ))
lemma image_apply (l : L) (x : Signal R L X) :
    D.image l x = ↑(Signal.map D.φ x l) := rfl
lemma image_rename [Finite X] (l : L) (e : X → Y) (x : Signal R L X) :
    D.image l (Signal.rename e x) = MvPowerSeries.rename e (D.image l x) := by
  rw [image_apply, image_apply, MvPowerSeries.rename_coe, Signal.map_rename, Signal.rename_apply]
lemma image_var (l : L) (i : X) : D.image l (Signal.var i) = MvPowerSeries.X i := by
  rw [image_apply, Signal.map_var, Signal.var_apply, MvPolynomial.coe_X]
lemma hasSubst_image (hx : x.Vanishes) (l : L) : HasSubst (D.image l x) := by
  apply HasSubst.of_constantCoeff_zero
  rw [image_apply]
  change MvPolynomial.constantCoeff (Signal.map D.φ x l) = 0
  simp [Signal.map_apply, hx l]
variable [CharZero K] (n : ℕ)
lemma phase_apply (x : Signal R L X) (l : L) :
    D.phase n x l = subst (D.image l x) (D.exp n) := rfl
lemma phase_eq_exp (hx : x.Vanishes) (l : L) :
    D.phase n x l =
      subst ((D.pi * D.s ^ n) • D.image l x) (PowerSeries.exp K) :=
  subst_rescale _ (D.hasSubst_image hx l) _
lemma phase_add (hx : x.Vanishes) (hy : y.Vanishes) :
    D.phase n (x + y) = D.phase n x * D.phase n y := by
  funext l
  rw [Pi.mul_apply, D.phase_eq_exp n (hx.add hy), D.phase_eq_exp n hx, D.phase_eq_exp n hy,
    map_add, smul_add]
  exact subst_exp_add ((D.hasSubst_image hx _).smul' _) ((D.hasSubst_image hy _).smul' _)
@[simp]
lemma phase_zero : D.phase n (0 : Signal R L X) = 1 := by
  funext l
  rw [Pi.one_apply, D.phase_eq_exp n .zero, map_zero, smul_zero,
    subst_zero_eq_C_constantCoeff, constantCoeff_exp, map_one, map_one]
lemma phase_mul_neg (hx : x.Vanishes) : D.phase n x * D.phase n (-x) = 1 := by
  rw [← D.phase_add n hx hx.neg, add_neg_cancel, phase_zero]
lemma phase_sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, (z i).Vanishes) :
    D.phase n (∑ i ∈ s, z i) = ∏ i ∈ s, D.phase n (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    rw [D.phase_add n h.1 (.sum h.2), ih h.2]
lemma subst_phase (hx : x.Vanishes) (l : L) {z : X → MvPowerSeries Y K}
    (hz : MvPowerSeries.HasSubst z) :
    MvPowerSeries.subst z (D.phase n x l) =
      subst (MvPowerSeries.subst z (D.image l x)) (D.exp n) :=
  MvPowerSeries.subst_comp_subst_apply (D.hasSubst_image hx l).const hz _
lemma rename_phase [Finite X] (hx : x.Vanishes) (e : X → Y) :
    BoseWeight.rename e (D.phase n x) = D.phase n (Signal.rename e x) := by
  funext l
  rw [BoseWeight.rename_apply, MvPowerSeries.rename_eq_subst,
    D.subst_phase n hx _ (.X_comp _), ← MvPowerSeries.rename_eq_subst,
    ← image_rename, phase_apply]
end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ}
lemma trivAV_apply (x : K) : trivAV K x = if x = 0 then 0 else 1 := rfl
lemma trivAV_eq_one {x : K} (hx : x ≠ 0) : trivAV K x = 1 := if_neg hx
lemma trivAV_le_one (x : K) : trivAV K x ≤ 1 := by
  simp only [trivAV_apply]; split <;> simp
lemma trivAV_ultra (K : Type) [Field K] : IsNonarchimedean (trivAV K) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  exact (trivAV_le_one _).trans ((trivAV_eq_one hx).symm.le.trans (le_max_left ..))
namespace FlexPrice
variable (P : FlexPrice S v)
section
variable [Finite X] [Finite Y]
@[simp]
lemma val_zero (L : Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl
@[simp]
lemma real_zero (L : Layout S X) : P.real L 0 = 0 := by simp [real]
lemma val_eq_real (L : Layout S X) {T : X → K} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold real
  have h : P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
  cases e : P.val L T
  · exact (h e).elim
  · rfl
lemma val_le_real (L : Layout S X) (T) : P.val L T ≤ ↑(P.real L T) := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  rw [P.val_eq_real L h]
lemma val_le_of_pull_mul {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
    (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
  · intro ⟨x,y⟩
    by_cases hxy : x = f y <;> simp [hxy, hi]
  · intro y
    simp [h]
lemma val_le_of_pull {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X}
    (hf : M.Local L f)
    (h : ∀ y, U y = T (f y)) : P.val M U ≤ P.val L T :=
  P.val_le_of_pull_mul hf (M.pure_const 1) (by simp) (by simpa)
lemma val_pull_le {L : Layout S X} {M : Layout S Y} (T : X → K)
    {f : Y → X} (hf : M.Local L f) :
    P.val M (T ∘ f) ≤ P.val L T :=
  P.val_le_of_pull hf fun _ => rfl
lemma val_equiv {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} (e : X ≃ Y)
    (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    P.val L T = P.val M U :=
  le_antisymm (P.val_le_of_pull he h)
    (P.val_le_of_pull he.symm fun y => by rw [h, e.apply_symm_apply])
lemma val_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.val (L.comap e) (T ∘ e) = P.val L T :=
  P.val_equiv e (L.local_comap e) (fun _ => rfl)
lemma real_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.real (L.comap e) (T ∘ e) = P.real L T := by rw [real, val_comap]; rfl
lemma val_le_of_res (P : FlexPrice S (trivAV K)) {L : Layout S X} {M : Layout S Y}
    {T : X → K} {U : Y → K} (h : L.Res T M U) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at h
  obtain ⟨_,hf,h⟩ := h
  exact P.mono_kernel hf (fun _ => trivAV_le_one _) h
end
lemma val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} {f : X → Y}
    (hf : L.Local M f) (h : ∀ y, U y = ∑ x, if f x = y then T x else 0) :
    P.val M U ≤ P.val L T :=
  P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro; split <;> simp) (by simp [h])
lemma val_contract_le [Finite X] [Fintype Y]
    (L : Layout S X) (M : Layout S Y) (T : X × Y → K) :
    P.val L (fun x => ∑ y, T (x,y)) ≤ P.val (L.prod M) T := by
  let := Fintype.ofFinite X
  refine P.val_le_of_push (L.local_fst M) (fun x => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm
    (s := Finset.univ (α := X))]
  simp
lemma val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
    {L : Layout S X} {M : Layout S Y} (N : Layout S Z) {T : X → K} {U : Y → K}
    (f : Y × Z → X) (g : Y × Z → K)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) (hi : ∀ i, v (g i) ≤ 1)
    (h : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (P.val_contract_le M N (fun i => T (f i) * g i)).trans
    (P.val_le_of_pull_mul hf hg hi fun _ => rfl)
section
variable [Finite X]
lemma val_one (L : Layout S X) [Nonempty X] :
    P.val L (fun _ => 1) = 0 := by
  let T : X → K := fun _ => 1
  change P.val L T = 0
  have hT : T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h : P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (P.val_le_of_pull (L.local_fst L) fun _ => mul_one _)
      (P.val_le_of_pull (L.local_id.prod L.local_id) fun _ => (mul_one _).symm)
  rw [P.val_tmul, P.val_eq_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [P.val_eq_real L hT, add_eq_left.mp h]
  rfl
lemma val_const (L : Layout S X) (c : K) [Nonempty X] :
    P.val L (fun _ => c) = logBot (v c) := by
  rw [show (fun _ : X => c) = c • fun _ => (1:K) from funext fun _ => (mul_one _).symm,
    P.val_smul, P.val_one, add_zero]
lemma entry_le_val (L : Layout S X) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ P.val L T := by
  have : Nonempty X := ⟨x⟩
  rw [← P.val_const L]
  exact P.val_pull_le T (L.local_const L x)
lemma val_pure_le_zero {L : Layout S X} {T : X → K}
    (hT : L.Pure T) (hi : ∀ x, v (T x) ≤ 1) :
    P.val L T ≤ 0 := by
  rw [← P.val_one (.subsingle S Unit)]
  exact P.val_le_of_pull_mul (L.local_const _ ()) hT hi (by simp)
lemma val_pure {L : Layout S X} {T : X → K} (hT : L.Pure T)
    (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val L T = logBot (v (T x)) := by
  refine le_antisymm ?_ (P.entry_le_val ..)
  have : Nonempty X := ⟨x⟩
  by_cases hz : T x = 0
  · have he : T = 0 := funext fun y =>
      v.eq_zero.mp (le_antisymm (by simpa [hz] using hx y) (v.nonneg _))
    exact (P.val_eq_bot.mpr he).le.trans bot_le
  rw [← P.val_const L]
  refine P.val_le_of_pull_mul L.local_id ((L.pure_const (T x)⁻¹).mul hT) ?_ ?_
  · intro y
    rw [map_mul, map_inv₀]
    exact (inv_mul_le_iff₀ (v.pos hz)).mpr (by simpa using hx y)
  · intro y
    exact (mul_inv_cancel_left₀ hz _).symm
lemma val_delta [DecidableEq X] (L : Layout S X) (x : X) :
    P.val L (fun y => if y = x then 1 else 0) = 0 := by
  refine (P.val_pure (Layout.pure_eq L.local_id (L.local_const L x)) x ?_).trans ?_
  · intro y; by_cases h : y = x <;> simp [h]
  · simp [logBot]
lemma val_atom (a : S) (T : X → K) (x : X)
    (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val (Layout.atom a X) T = logBot (v (T x)) :=
  P.val_pure (Layout.at_atom a T).pure x hx
lemma val_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) {T}
    (hT : T ≠ 0) :
    0 ≤ P.val L T := by
  obtain ⟨x,hx⟩ : ∃ x, T x ≠ 0 := Function.ne_iff.mp hT
  apply le_trans _ (P.entry_le_val L T x)
  simp [trivAV_eq_one hx, logBot]
lemma real_nonneg (P : FlexPrice S (trivAV K)) (L : Layout S X) (T) :
    0 ≤ P.real L T := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  exact WithBot.coe_le_coe.mp (show ((0 : ℝ) : WithBot ℝ) ≤ _ from
    (P.val_nonneg L h).trans (P.val_le_real L T))
end
lemma val_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) (T) :
    P.val (Layout.pi L) (tpi T) = ∑ i, P.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty]
    rw [show tpi T = fun _ => 1 from funext (fun x => Fintype.prod_empty _)]
    exact P.val_one _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← P.val_tmul]
  refine P.val_equiv (Equiv.piSplitAt i A)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)
lemma val_tpow [Finite X] (L : Layout S X) (T) (n : ℕ) :
    P.val (L.pow n) (tpow T n) = n • P.val L T := by
  simp [Layout.pow, tpow, val_tpi]
end FlexPrice
lemma tmul_ne_zero {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    tmul T U ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hU
  exact Function.ne_iff.mpr ⟨(x,y), mul_ne_zero hx hy⟩
lemma tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → K}
    (h : ∀ i, T i ≠ 0) : tpi T ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.mp (h i)
  exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)⟩
lemma tpow_ne_zero {T : X → K} (hT : T ≠ 0) (n : ℕ) : tpow T n ≠ 0 :=
  tpi_ne_zero (fun _ => hT)
namespace FlexPrice
variable (P : FlexPrice S v)
lemma real_tmul [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T U} (hT : T ≠ 0) (hU : U ≠ 0) :
    P.real (L.prod M) (tmul T U) = P.real L T + P.real M U := by
  have h := P.val_tmul L M T U
  rwa [P.val_eq_real _ (tmul_ne_zero hT hU), P.val_eq_real _ hT, P.val_eq_real _ hU,
    ← WithBot.coe_add, WithBot.coe_eq_coe] at h
lemma real_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) {T : ∀ i, A i → K} (hT : ∀ i, T i ≠ 0) :
    P.real (Layout.pi L) (tpi T) = ∑ i, P.real (L i) (T i) := by
  apply WithBot.coe_eq_coe.mp
  rw [← P.val_eq_real _ (tpi_ne_zero hT), P.val_tpi, WithBot.coe_sum]
  exact Finset.sum_congr rfl (fun i _ => P.val_eq_real _ (hT i))
end FlexPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.BlockRestrictions ===
section
noncomputable section
variable {X Y I S K : Type} [CommRing K] {R : Subring K}
  [Finite X] [Fintype I]
open OAI.NumberTheory.Transcendence.Tensor
variable {s : Finset S} {L : Layout S X} {M : Layout S Y}
lemma OAI.NumberTheory.Transcendence.Tensor.Layout.IRes.sum_shared
    {T : X → K} {U : I → Y → K} (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    (h : ∀ i, L.IRes R T M (U i)) :
    (L.prod (Layout.shared (Subtype.val : s → S) I)).IRes R
      (tmul T (OAI.NumberTheory.Transcendence.Tensor.shared s I K)) M (∑ i, U i) := by
  classical
  let := Fintype.ofFinite X
  have : Nonempty (↥s) := hs.to_subtype
  simp only [Layout.IRes, finsum_eq_sum_of_fintype] at h ⊢
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice h
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice fun i =>
    (hf i).1.factor_nonempty s hs
      ((L.supp_prod M).trans (Set.union_subset hL hM))
  let k (a : s) (p : (X × (s → I)) × Y) :=
    g (p.1.2 a) a (p.1.1, p.2)
  refine ⟨fun p => ∏ a, k a p,
    Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q e
    dsimp only [k]
    rw [e.1.2 a rfl]
    exact (hg _).1 _ _ _ ⟨e.1.1, e.2⟩
  intro y
  simp only [Finset.sum_apply, Fintype.sum_prod_type, tmul_apply,
    fun i => (hf i).2, mul_assoc, ← Finset.mul_sum, Layout.sum_shared_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hg i).2, ← Finset.prod_attach]
  rfl
lemma OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock.extract
    {T : I → X → K} {U : Y → K} (ht : OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock s L T) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    {J : Type} (e : J → I) (he : Function.Injective e)
    (h : ∀ j, L.IRes R (T (e j)) M U) :
    L.IRes R (∑ i, T i) (M.prod (Layout.shared (Subtype.val : s → S) J))
      (tmul U (shared s J K)) := by
  classical
  let := Fintype.ofFinite X
  simp only [Layout.IRes, finsum_eq_sum_of_fintype] at h ⊢
  choose F hF hU using h
  choose g hg hprod using fun j => (hF j).factor_nonempty s hs
    ((L.supp_prod M).trans (Set.union_subset hL hM))
  let P (a : s) (x : X) (j : J) := ∃ z, L.rel a x z ∧ T (e j) z ≠ 0
  let k (a : s) (p : X × Y × (s → J)) :=
    if P a p.1 (p.2.2 a) then g (p.2.2 a) a (p.1, p.2.1) else 0
  refine ⟨fun p => ∏ a, k a p,
    Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q r
    dsimp only [k]
    rw [r.2.2 a rfl]
    exact if_congr (exists_congr (fun z => and_congr_left (fun _ =>
      ⟨L.trans (L.symm r.1), L.trans r.1⟩))) (hg _ _ _ _ ⟨r.1, r.2.1⟩) rfl
  rintro ⟨y, f⟩
  let b : s := ⟨hs.choose, hs.choose_spec⟩
  rw [tmul_apply, hU (f b) y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have zero (i) (a : s) (hi : i ≠ e (f a)) :
      T i x * (↑(∏ c, k c (x, y, f)) : K) = 0 := by
    by_cases hx : T i x = 0
    · rw [hx, zero_mul]
    have : k a (x, y, f) = 0 := by
      refine if_neg ?_
      rintro ⟨z, r, hz⟩
      exact hi (ht _ a.property _ _ _ _ r hx hz)
    rw [Finset.prod_eq_zero (Finset.mem_univ a) this, Subring.coe_zero, mul_zero]
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_eq_single (e (f b))
    (fun i _ hi => zero i b hi) (by simp)]
  unfold shared
  split
  · rename_i hf
    rw [mul_one]
    by_cases hx : T (e (f b)) x = 0
    · simp [hx]
    rw [hprod, ← Finset.prod_attach]
    congr 2
    refine Finset.prod_congr rfl fun a _ => ?_
    dsimp only [k]
    have heq : f a = f b := hf a b
    rw [if_pos (show P a x (f a) from heq.symm ▸
      (show P a x (f b) from ⟨x, L.refl _ _, hx⟩)), heq]
  · rename_i hf
    obtain ⟨a, ha⟩ : ∃ a, f b ≠ f a :=
      not_forall.mp (fun h => hf (fun i j => (h i).symm.trans (h j)))
    rw [mul_zero, zero _ a (he.ne ha)]
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Cell ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace Classical
public def support (K : Cell) : PL :=
  K.vertices.sup' K.vertices_nonempty fun x => (Pair.mk x 0).pl
public def width (K : Cell) : ℝ := Flat.width K.vertices
variable (K L : Cell)
lemma cvx_support : K.support.Cvx :=
  ⟨K.vertices.image (fun x => Pair.mk x 0), K.vertices_nonempty.image _, by
    rw [support, Finset.sup'_image]
    rfl⟩
lemma support_eq (P : Plane) :
    K.support P = K.vertices.sup' K.vertices_nonempty fun x => ⟪x, P⟫ := by
  simp [support]
private lemma convex_half (P : Plane) (r : ℝ) : Convex ℝ {x | ⟪x, P⟫ ≤ r} := by
  simp_rw [real_inner_comm P]
  exact convex_halfSpace_le (innerSL ℝ P).toLinearMap.isLinear _
lemma support_le {P : Plane} {r : ℝ} :
    K.support P ≤ r ↔ ∀ x ∈ K, ⟪x, P⟫ ≤ r := by
  rw [support_eq, Finset.sup'_le_iff]
  exact K.vertices_subset_iff (convex_half ..)
lemma inner_le_support {x : Plane} (hx : x ∈ K) (P : Plane) :
    ⟪x, P⟫ ≤ K.support P :=
  K.support_le.mp le_rfl _ hx
lemma support_attained (P : Plane) : ∃ x ∈ K, K.support P = ⟪x, P⟫ := by
  obtain ⟨x, hx, h⟩ := Finset.exists_mem_eq_sup' K.vertices_nonempty (fun x => ⟪x, P⟫)
  exact ⟨x, K.vertices_subset hx, (K.support_eq _).trans h⟩
lemma support_nonneg : 0 ≤ K.support := by
  intro P
  change 0 ≤ _
  simpa using K.inner_le_support K.zero_mem P
lemma support_nonneg_apply (P : Plane) : 0 ≤ K.support P := K.support_nonneg P
lemma support_mono : Monotone support :=
  fun _ L h _ => (support_le _).mpr fun _ hx => L.inner_le_support (h hx) _
lemma support_le_radius (P : Plane) : K.support P ≤ K.radius * ‖P‖ :=
  K.support_le.mpr fun _ hx =>
    (real_inner_le_norm ..).trans <|
      mul_le_mul_of_nonneg_right (K.norm_le_radius hx) (norm_nonneg _)
lemma mem_iff {x : Plane} : x ∈ K ↔ ∀ P, ⟪x, P⟫ ≤ K.support P := by
  refine ⟨fun h => K.inner_le_support h, fun h => ?_⟩
  by_contra hx
  obtain ⟨f, c, hK, hx⟩ := geometric_hahn_banach_closed_point K.convex K.isClosed hx
  let P := (InnerProductSpace.toDual ℝ Plane).symm f
  obtain ⟨y, hy, hP⟩ := K.support_attained P
  have eq (z : Plane) : ⟪z, P⟫ = f z := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  specialize h P
  rw [hP, eq, eq] at h
  exact (hx.trans_le h).not_gt (hK y hy)
@[simp] lemma support_le_support : K.support ≤ L.support ↔ K ≤ L :=
  ⟨fun h _ hx => L.mem_iff.mpr fun P => (K.inner_le_support hx P).trans (h P),
   fun h => support_mono h⟩
@[simp] lemma support_zero : (0 : Cell).support = 0 := by
  apply le_antisymm _ (support_nonneg _)
  intro P
  change _ ≤ 0
  simp [support_le]
@[simp] lemma support_at_zero : K.support 0 = 0 := by
  apply le_antisymm _ (K.support_nonneg_apply _)
  simp [support_le]
@[simp] lemma support_sup : (K ⊔ L).support = K.support ⊔ L.support := by
  apply le_antisymm _ (sup_le (support_mono le_sup_left) (support_mono le_sup_right))
  intro P
  rw [support_le]
  change (((K ⊔ L : Cell) : Set Plane) ⊆ {x | ⟪x, P⟫ ≤ max (K.support P) (L.support P)})
  rw [coe_sup]
  refine convexHull_min (Set.union_subset ?_ ?_) (convex_half ..)
  · exact K.support_le.mp (le_max_left ..)
  · exact L.support_le.mp (le_max_right ..)
@[simp] lemma support_add : (K + L).support = K.support + L.support := by
  apply PL.ext; intro P
  change _ = K.support P + L.support P
  refine le_antisymm ((support_le _).mpr ?_) ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [inner_add_left]
    exact add_le_add (K.inner_le_support hx _) (L.inner_le_support hy _)
  · obtain ⟨x, hx, hx'⟩ := K.support_attained P
    obtain ⟨y, hy, hy'⟩ := L.support_attained P
    rw [hx', hy', ← inner_add_left]
    exact (K + L).inner_le_support ⟨x, hx, y, hy, rfl⟩ _
lemma support_smul_eval (a : ℝ) (P : Plane) : (a • K).support P = K.support (a • P) := by
  refine le_antisymm ((support_le _).mpr ?_) (K.support_le.mpr ?_)
  · rintro _ ⟨x, hx, rfl⟩
    rw [real_inner_smul_left, ← real_inner_smul_right]
    exact K.inner_le_support hx _
  · intro x hx
    rw [real_inner_smul_right, ← real_inner_smul_left]
    exact (a • K).inner_le_support ⟨x, hx, rfl⟩ _
lemma homog_support : K.support.Homog := by
  intro a ha P
  refine le_antisymm (K.support_le.mpr ?_) ?_
  · intro x hx
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (K.inner_le_support hx _) ha
  · obtain ⟨x, hx, hx'⟩ := K.support_attained P
    rw [hx', ← real_inner_smul_right]
    exact K.inner_le_support hx _
lemma support_smul {a : ℝ} (ha : 0 ≤ a) : (a • K).support = a • K.support := by
  apply PL.ext; intro P
  rw [support_smul_eval]
  exact K.homog_support a ha _
lemma support_hull_le (s : Finset Plane) {P : Plane} {r : ℝ} :
    (hull s).support P ≤ r ↔ 0 ≤ r ∧ ∀ x ∈ s, ⟪x, P⟫ ≤ r := by
  refine ⟨fun h => ⟨((hull s).support_nonneg_apply _).trans h,
    fun _ hx => ((hull s).inner_le_support (mem_hull hx) _).trans h⟩, ?_⟩
  rintro ⟨h0, h⟩
  rw [support_le]
  change (hull s : Set Plane) ⊆ {x | ⟪x, P⟫ ≤ r}
  rw [coe_hull]
  exact convexHull_min (Set.insert_subset (by simpa using h0) h) (convex_half ..)
@[simp] lemma support_seg (x P : Plane) : (seg x).support P = max ⟪x, P⟫ 0 :=
  eq_of_forall_ge_iff fun _ => by rw [seg, support_hull_le, max_le_iff]; simp [and_comm]
lemma support_of_convexHull (s : Finset Plane) (hs : s.Nonempty)
    (h : convexHull ℝ (s : Set Plane) = K) (P : Plane) :
    K.support P = s.sup' hs (fun x => ⟪x, P⟫) := by
  apply le_antisymm
  · rw [support_le]
    change (K : Set Plane) ⊆ {x | ⟪x, P⟫ ≤ _}
    rw [← h]
    exact convexHull_min (fun _ hx => Finset.le_sup' (fun x => ⟪x, P⟫) hx) (convex_half ..)
  · rw [Finset.sup'_le_iff]
    exact fun x hx => K.inner_le_support (show x ∈ (K : Set Plane) from
      h ▸ subset_convexHull _ _ hx) P
end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
public structure Pitch (p : Params) where
  Ix : ClockSector
  Iy : ClockSector
  Iw : ClockSector
  triple : ClockTriple p.q p.M Ix Iy Iw
  Ux : Cell
  Uy : Cell
  wx : ∀ P, ¬ Ix.interior P → p.Z * ‖P‖ ≤ Ux.support P
  wy : ∀ P, ¬ Iy.interior P → p.M ^ 10 * ‖P‖ ≤ Uy.support P
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Scene ===
section
open Filter
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch
open Fan (Bin)
variable {p : Params}
public def scene (j : Pitch p) {n} (fan : Fan n)
    (time : Bin n → ℝ) (ends : Finset (Bin n)) (walls : Bin n → Cell) :
    Tag.Scene (Bin n) where
  time := time
  ends := ends
  cone i := {P | ∀ v ∈ fan.sides i, 0 ≤ P.coord v}
  safe i := {P | ∀ᶠ x in P.rigid, (walls i).support x ≤ 3 / 4}
  anchor := {P | ∀ᶠ x in P.rigid, j.Uy.support x ≤ 3 / 4}
  letter := {P | ∀ᶠ x in P.rigid, j.Ux.support x ≤ 3 / 4}
  endpoint := {P | j.Iw.Endpoint P}
  rest := {P | P.ClockHoriz ∧ ¬ j.Iw.Endpoint P}
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Theorem ===
section
section
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Filter
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch
open Fan (Bin)
open Geometry
variable {p : Params}
private theorem or_tiny {D : ℝ} {U : Cell} {region : Plane → Prop} {P : Momentum}
    (wall : ∀ x, ¬ region x → D * ‖x‖ ≤ U.support x)
    (h : ∀ᶠ x in P.rigid, U.support x ≤ 3 / 4) :
    ∀ᶠ x in P.rigid, region x ∨ D * ‖x‖ ≤ 1 :=
  h.mono fun x hx ↦ or_iff_not_imp_left.mpr fun h' ↦
    (wall x h').trans (hx.trans (by norm_num))
theorem exists_geometry (j : Pitch p) :
    ∃ (n : ℕ) (fan : Fan n) (time : Bin n → ℝ) (ends : Finset (Bin n)),
      (Fintype.card (Bin n) : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 4) ∧
      (∀ i j, time i - time j ≤ 4 / p.q) ∧
      (∃ h, PeelGeom p j.Ux.support fan.inside time ends h) ∧
      (∀ walls : Bin n → Cell,
        (∀ i P, P ∉ fan.inside i → p.Z * ‖P‖ ≤ (walls i).support P) →
          Nonempty (Tag.Speed p (j.scene fan time ends walls))) := by
  let c : Frame p := ⟨j.Ix, j.Iy, j.Iw, j.triple⟩
  obtain ⟨g⟩ := c.exists_grid
  refine ⟨g.n, g.fan, g.time, g.ends, g.card_le, g.span,
    ⟨_, g.peel j.Ux.support_nonneg_apply j.wx⟩, fun walls hw ↦ ?_⟩
  apply Grid.speed_scene (g := g)
  exact {
    time := rfl
    ends := rfl
    anchor := or_tiny j.wy
    letter := or_tiny j.wx
    cone := by
      intro i P h
      simp only [g.fan.mem_cover_iff]
      apply (eventually_all_finite (g.fan.sides i).finite_toSet).mpr
      intro v hv
      exact (P.eventually_inner_ge_iff v 0).mono fun _ h' ↦ h'.mpr (h v hv)
    safe := fun {i} ↦ or_tiny (region := (· ∈ g.fan.inside i)) (hw i)
    endpoint := fun h ↦
      (j.Iw.stable_endpoint.eventually h).mono fun _ hx ↦ ClockSector.endpoint_of.mp hx
    rest := fun h ↦
      ((Momentum.stable_clockHoriz.and j.Iw.stable_endpoint.not).eventually h).mono
        fun _ hx ↦
          let hs := Momentum.clockHoriz_of.mp hx.1
          ⟨hs, fun hw ↦ hx.2 (ClockSector.endpoint_of.mpr ⟨hs, hw⟩)⟩
  }
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job ===
section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
variable {K : Type} [Field K]
public structure Job (p : Params) (γ : 𝓞 K) (E : Type) extends Pitch p where
  y : E → 𝓞 K
  bit : E → 𝓞 K
  pad : Fin p.B → E → 𝓞 K
  bit_idem : ∀ e, bit e * bit e = bit e
namespace Job
variable {p : Params} {γ : 𝓞 K} {E E' : Type} (j : Job p γ E)
public def low (i : Fin p.B) (e : E) : 𝓞 K := γ * j.bit e + j.pad i e
public def letter : Letter p.B → (E → 𝓞 K)
  | .bit => j.bit
  | .low i => j.low i
  | .pad i => j.pad i
public def Held (T : View Plane E) : Prop :=
  T.center.HoldsOn j.Uy j.y ∧ ∀ l, T.center.HoldsOn j.Ux (j.letter l)
public def Small (η : ℝ) : Prop :=
  (∀ e, WidthLE (j.y e) p.B) ∧
    ∀ (l : Letter p.B) e, WidthLE (j.letter l e) ((p.B : ℝ) ^ 3 + l.cost * η)
public def widthGoal (p : Params) (η : ℝ) : ℝ :=
  ((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200
public def comap (f : E' → E) : Job p γ E' where
  toPitch := j.toPitch
  y := j.y ∘ f
  bit := j.bit ∘ f
  pad i := j.pad i ∘ f
  bit_idem _ := j.bit_idem _
@[simp]
theorem comap_letter (f : E' → E) (l : Letter p.B) :
    (j.comap f).letter l = j.letter l ∘ f := by
  cases l <;> rfl
variable {j} {η : ℝ} {T : View Plane E} {T' : View Plane E'}
theorem Small.comap (hj : j.Small η) (f : E' → E) : (j.comap f).Small η := by
  refine ⟨fun e => hj.1 _, fun l e => ?_⟩
  rw [comap_letter]
  exact hj.2 _ _
theorem Held.comap (hj : j.Held T) (f : E' → E) (hf : T.center.comap f ≤ T'.center) :
    (j.comap f).Held T' := by
  refine ⟨hj.1.pull hf, fun l => ?_⟩
  rw [comap_letter]
  exact (hj.2 l).pull hf
end Job
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobPeel ===
section
open NumberField OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job
variable {K : Type} [Field K] {p : Params} {γ : 𝓞 K} {E : Type}
public def Peel (j : Job p γ E) (T : View Plane E) (r : E → 𝓞 K) : Prop :=
  ∀ (N : ℕ) [Fact (Nat.Prime p.q)] (red : 𝓞 K →+* ZMod (p.q ^ N)) (U : View Plane E),
    T.center ≤ U.center →
    (∀ i, U.center.Holds !₂[p.V, 0] (j.pad i)) →
    U.Knows p.q (red ∘ r) (fun P => max (P 0) 0)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobTag ===
section
open NumberField OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job
variable {K : Type} [Field K] [NumberField K] {p : Params} {γ : 𝓞 K} {E : Type}
public def Tag (j : Job p γ E) (T : View Plane E) (r : E → 𝓞 K) : Prop :=
  ∀ (k : Type) [Field k] (A : SpectralAlgebra k p.m) (t : CoreTest K A E),
    t.Available T → t.red γ ≠ 0 →
    ∀ i : Fin p.B,
      (∀ P : Momentum, ↑(p.a / 4 : ℝ) ≤ P.s → P.s ≤ ↑(4 * p.b : ℝ) →
        A.Pass 1 (t.eval (j.low i)) P) →
      (∀ P, j.Iw.Endpoint P →
        A.Pass p.m (t.eval (fun e => γ ^ p.d * (j.bit e * j.y e) - r e)) P) ∧
      (∀ P : Momentum, P.ClockHoriz → ¬ j.Iw.Endpoint P →
        A.Pass p.m (t.eval r) P)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Sizing ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
open NumberField Primes Real
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
public def D (C : ℕ) : ℕ := 100 * (C + 1)
public structure Size (Q : DigitPrime K) (s : Scale Q.q sa) (C : ℕ) where
  B : ℕ
  q_large : 1000000 ≤ Q.q
  q_le : Q.q ≤ B
  B_small : B ^ 500 ≤ s.b
  m_le : (s.m : ℝ) ≤ exp B
  poly_le : (s.m : ℝ) ^ C ≤ exp B
  width_le : (log s.m) ^ C ≤ B
  C_le : Q.C ≤ B
  c_lower : 1 / (B : ℝ) ≤ Q.c
  margin (d : Digit s) : Q.C + (log d.R) ^ C + log 2 ≤ (log d.R) ^ (D C)
private def slack (C m : ℕ) : ℕ := ⌈(log m) ^ (C + 5)⌉₊
private lemma pow_div_fact_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / n.factorial ≤ exp x :=
  (Finset.single_le_sum (f := fun k => x ^ k / k.factorial)
    (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
    (sum_le_exp_of_nonneg hx (n + 1))
private lemma slack_ok (Q : DigitPrime K) (sa : ScaleParams) (C B₀ : ℕ) :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ m : ℕ, m = b ^ sa.J →
      B₀ ≤ slack C m ∧
      Q.q ≤ slack C m ∧
      (slack C m) ^ 500 ≤ b ∧
      (m : ℝ) ≤ exp (slack C m) ∧
      (m : ℝ) ^ C ≤ exp (slack C m) ∧
      (log m) ^ C ≤ slack C m ∧
      Q.C ≤ slack C m ∧
      1 / (slack C m : ℝ) ≤ Q.c := by
  let N := 500 * (C + 5)
  let K0 : ℝ := (2 * (sa.J : ℝ) ^ (C + 5)) ^ 500
  let L : ℝ := 1 + B₀ + Q.q + Q.C + 1 / Q.c + C + K0 * ((N + 1).factorial : ℝ)
  refine (Filter.eventually_ge_atTop ⌈exp L⌉₊).mono fun b hb m hm => ?_
  have hQC : 0 < Q.C := Q.C_pos
  have hQc : 0 < Q.c := Q.c_pos
  have hK0 : 0 ≤ K0 :=
    pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) 500
  have hL_ge : 1 ≤ L ∧ (B₀ : ℝ) ≤ L ∧ (Q.q : ℝ) ≤ L ∧ Q.C ≤ L ∧ 1 / Q.c ≤ L ∧
      (C : ℝ) ≤ L ∧ K0 * ((N + 1).factorial : ℝ) ≤ L := by
    have haux (a1 a2 a3 a4 a5 a6 a7 : ℝ) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
        (h4 : 0 ≤ a4) (h5 : 0 ≤ a5) (h6 : 0 ≤ a6) (h7 : 0 ≤ a7) :
        let s := a1 + a2 + a3 + a4 + a5 + a6 + a7
        a1 ≤ s ∧ a2 ≤ s ∧ a3 ≤ s ∧ a4 ≤ s ∧ a5 ≤ s ∧ a6 ≤ s ∧ a7 ≤ s := by
      intro s; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    exact haux 1 B₀ Q.q Q.C (1 / Q.c) C (K0 * ((N + 1).factorial : ℝ))
      zero_le_one (Nat.cast_nonneg _) (Nat.cast_nonneg _) hQC.le
      (by positivity) (Nat.cast_nonneg _) (mul_nonneg hK0 (Nat.cast_nonneg _))
  have hexp : exp L ≤ (b : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hb)
  have hbpos : (0 : ℝ) < b := (exp_pos L).trans_le hexp
  have hlogb : L ≤ log b := by
    rw [← log_exp L]
    exact log_le_log (exp_pos L) hexp
  have hlogb1 : 1 ≤ log b := hL_ge.1.trans hlogb
  have hJ1 : (1 : ℝ) ≤ sa.J := by exact_mod_cast (le_trans (by decide) sa.J_large)
  have hlogm_eq : log m = (sa.J : ℝ) * log b := by rw [hm, Nat.cast_pow, log_pow]
  have hlogb_le_m : log b ≤ log m := by
    rw [hlogm_eq]
    exact le_mul_of_one_le_left (zero_le_one.trans hlogb1) hJ1
  have hlogm1 : 1 ≤ log m := hlogb1.trans hlogb_le_m
  have hs_lo : (log m) ^ (C + 5) ≤ (slack C m : ℝ) := Nat.le_ceil _
  have hlogm_le_s : log m ≤ (slack C m : ℝ) :=
    (le_self_pow₀ hlogm1 (by omega : C + 5 ≠ 0)).trans hs_lo
  have hL_le_s : L ≤ (slack C m : ℝ) := hlogb.trans (hlogb_le_m.trans hlogm_le_s)
  have hmpos : (0 : ℝ) < m := by rw [hm, Nat.cast_pow]; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.cast_le.mp (hL_ge.2.1.trans hL_le_s)
  · exact Nat.cast_le.mp (hL_ge.2.2.1.trans hL_le_s)
  · apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    have hs_hi : (slack C m : ℝ) ≤ 2 * (log m) ^ (C + 5) := by
      have h1 : (1 : ℝ) ≤ (log m) ^ (C + 5) := one_le_pow₀ hlogm1
      have hlt : (slack C m : ℝ) < (log m) ^ (C + 5) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have hpow : (slack C m : ℝ) ^ 500 ≤ K0 * (log b) ^ N := by
      calc (slack C m : ℝ) ^ 500 ≤ (2 * (log m) ^ (C + 5)) ^ 500 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hs_hi 500
        _ = (2 * ((sa.J : ℝ) ^ (C + 5) * (log b) ^ (C + 5))) ^ 500 := by
            rw [hlogm_eq, mul_pow (sa.J : ℝ)]
        _ = K0 * (log b) ^ N := by
            dsimp [K0, N]
            rw [← mul_assoc, mul_pow, ← pow_mul, mul_comm (C + 5) 500]
    have hfact_pos : (0 : ℝ) < ((N + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfact := (div_le_iff₀ hfact_pos).mp (pow_div_fact_le_exp (by linarith : 0 ≤ log b) (N + 1))
    rw [exp_log hbpos] at hfact
    refine hpow.trans (le_of_mul_le_mul_right ?_ hfact_pos)
    calc K0 * (log b) ^ N * ((N + 1).factorial : ℝ)
        = (K0 * ((N + 1).factorial : ℝ)) * (log b) ^ N := by ring
      _ ≤ log b * (log b) ^ N := by
          gcongr
          exact hL_ge.2.2.2.2.2.2.trans hlogb
      _ = (log b) ^ (N + 1) := by rw [pow_succ']
      _ ≤ (b : ℝ) * ((N + 1).factorial : ℝ) := hfact
  · rw [← exp_log hmpos]
    exact exp_le_exp.mpr hlogm_le_s
  · calc (m : ℝ) ^ C = (exp (log m)) ^ C := by rw [exp_log hmpos]
      _ = exp ((C : ℝ) * log m) := (exp_nat_mul _ _).symm
      _ ≤ exp (slack C m) := by
          apply exp_le_exp.mpr
          have hC_le : (C : ℝ) ≤ log m := hL_ge.2.2.2.2.2.1.trans (hlogb.trans hlogb_le_m)
          calc (C : ℝ) * log m ≤ log m * log m := by gcongr
            _ = (log m) ^ 2 := (sq _).symm
            _ ≤ (log m) ^ (C + 5) := pow_le_pow_right₀ hlogm1 (by omega)
            _ ≤ (slack C m : ℝ) := hs_lo
  · exact (pow_le_pow_right₀ hlogm1 (by omega)).trans hs_lo
  · exact hL_ge.2.2.2.1.trans hL_le_s
  · have hspos : (0 : ℝ) < slack C m := by linarith [hL_ge.1.trans hL_le_s]
    have h1 : 1 / Q.c ≤ (slack C m : ℝ) := hL_ge.2.2.2.2.1.trans hL_le_s
    rw [div_le_iff₀ hspos]
    have := (div_le_iff₀ hQc).mp h1
    linarith
private lemma margin_ok (c : ℝ) (C : ℕ) :
    ∀ᶠ m : ℝ in Filter.atTop, ∀ R : ℝ, (1 + log m) ^ 20 ≤ R →
      c + (log R) ^ C + log 2 ≤ (log R) ^ (D C) := by
  let M : ℝ := max 1 (c + log 2 + 1)
  refine (Filter.eventually_ge_atTop (exp (exp M))).mono fun m hm R hR => ?_
  have hexpM : exp M ≤ log m := by
    rw [← log_exp (exp M)]
    exact log_le_log (exp_pos _) hm
  have h1 : 1 ≤ exp M := one_le_exp (le_trans zero_le_one (le_max_left _ _))
  have hR' : exp M ≤ R := calc
    exp M ≤ 1 + log m := by linarith
    _ ≤ (1 + log m) ^ 20 := le_self_pow₀ (by linarith) (by decide)
    _ ≤ R := hR
  have hx : M ≤ log R := by
    rw [← log_exp M]
    exact log_le_log (exp_pos _) hR'
  have hx1 : 1 ≤ log R := (le_max_left _ _).trans hx
  have hxc : c + log 2 + 1 ≤ log R := (le_max_right _ _).trans hx
  have hpow : (log R) ^ (C + 1) ≤ (log R) ^ (D C) :=
    pow_le_pow_right₀ hx1 (by unfold D; omega)
  have h1c : 1 ≤ (log R) ^ C := one_le_pow₀ hx1
  calc
    c + (log R) ^ C + log 2 ≤ (log R - 1) * 1 + (log R) ^ C := by linarith
    _ ≤ (log R - 1) * (log R) ^ C + (log R) ^ C := by gcongr
    _ = (log R) ^ (C + 1) := by rw [pow_succ']; ring
    _ ≤ (log R) ^ (D C) := hpow
lemma eventually_size (Q : DigitPrime K) (hq : 1000000 ≤ Q.q) (sa : ScaleParams)
    (C B₀ : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, ∃ sz : Size Q s C, B₀ ≤ sz.B := by
  filter_upwards [Scale.tendsto_b.eventually (slack_ok Q sa C B₀),
    Scale.tendsto_m_real.eventually (margin_ok Q.C C)] with s h mar
  obtain ⟨hle, hq', hb, hm, hp, hw, hC, hc⟩ := h s.m s.m_eq
  exact ⟨⟨slack C s.m, hq, hq', hb, hm, hp, hw, hC, hc,
    fun d => mar d.R d.R_lower⟩, hle⟩
namespace Size
variable {Q : DigitPrime K} {s : Scale Q.q sa} {C : ℕ} (sz : Size Q s C)
section
variable {M : ℝ} (lo : 1000 * (Q.q : ℝ) ≤ M) (hi : M ≤ (s.m : ℝ) ^ C)
public def params : Params where
  q := Q.q
  m := s.m
  M := M
  B := sz.B
  q_lower := sz.q_large
  B_lower := sz.q_le
  m_lower := sz.B_small.trans s.b_le_m
  M_lower := lo
  m_upper := sz.m_le
  M_upper := hi.trans sz.poly_le
lemma depth_le (d : Digit s) (hd : ¬ d.low) :
    ((sz.params lo hi)).r * ((sz.params lo hi)).d ≤ d.j := by
  have hj : s.N ≤ 2 * d.j := le_of_not_gt hd
  have h : 2 * (((sz.params lo hi)).r * ((sz.params lo hi)).d) ≤ s.m * s.b ^ 2 := by
    dsimp only [Params.d, Params.r, params]
    have hB : 4 ≤ sz.B := le_trans (by decide) (sz.q_large.trans sz.q_le)
    have hB1 : 1 ≤ sz.B := le_trans (by decide) hB
    have hpow : 4 * sz.B ^ 401 ≤ s.b ^ 2 := by
      have h1 : sz.B ^ 400 ≤ s.b := (Nat.pow_le_pow_right hB1 (by omega)).trans sz.B_small
      have h2 : 4 * sz.B ≤ s.b := calc
        4 * sz.B ≤ sz.B * sz.B := Nat.mul_le_mul_right _ hB
        _ = sz.B ^ 2 := (sq _).symm
        _ ≤ sz.B ^ 500 := Nat.pow_le_pow_right hB1 (by omega)
        _ ≤ s.b := sz.B_small
      calc 4 * sz.B ^ 401 = (4 * sz.B) * sz.B ^ 400 := by
            rw [pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm]
        _ ≤ s.b * s.b := Nat.mul_le_mul h2 h1
        _ = s.b ^ 2 := (sq _).symm
    have hmul : 2 * (sz.B ^ 400 * (2 * s.m * sz.B)) = s.m * (4 * sz.B ^ 401) := by
      rw [pow_succ]
      let t := sz.B ^ 400
      change 2 * (t * (2 * s.m * sz.B)) = s.m * (4 * (t * sz.B))
      ring
    exact hmul.le.trans (Nat.mul_le_mul_left s.m hpow)
  exact Nat.le_of_mul_le_mul_left (h.trans hj) (by decide)
lemma total_error (d : Digit s) (n nw nb : ℕ)
    (hw : nw ≤ s.m ^ C) (hb : nb ≤ ((sz.params lo hi)).B ^ 3) :
    nw * (n * (nb * ((sz.params lo hi)).tol)) ≤ n * (1 / d.R) := by
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  dsimp only [Params.tol, params] at hb ⊢
  have hB : (1000000 : ℝ) ≤ sz.B := by exact_mod_cast (sz.q_large.trans sz.q_le)
  have hnw : (nw : ℝ) ≤ exp sz.B := (by exact_mod_cast hw : (nw : ℝ) ≤ (s.m : ℝ) ^ C).trans sz.poly_le
  have hB3 : (sz.B : ℝ) ^ 3 ≤ exp sz.B := by
    have h4 := pow_div_fact_le_exp (Nat.cast_nonneg sz.B) 4
    have h24 : (4 : ℕ).factorial = 24 := by decide
    rw [h24] at h4
    push_cast at h4
    have : (sz.B : ℝ) ^ 3 ≤ (sz.B : ℝ) ^ 4 / 24 := by
      rw [le_div_iff₀ (by norm_num), show (sz.B : ℝ) ^ 4 = (sz.B : ℝ) ^ 3 * (sz.B : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) 3)
    exact this.trans h4
  have hnb : (nb : ℝ) ≤ exp sz.B := (by exact_mod_cast hb : (nb : ℝ) ≤ (sz.B : ℝ) ^ 3).trans hB3
  have hR : d.R ≤ exp (100 * sz.B) := calc
    d.R ≤ (s.m : ℝ) ^ 100 := d.R_upper
    _ ≤ (exp sz.B) ^ 100 := pow_le_pow_left₀ (Nat.cast_nonneg _) sz.m_le 100
    _ = exp (100 * sz.B) := by rw [← exp_nat_mul]; norm_num
  rw [exp_neg, ← div_eq_mul_inv, mul_div_assoc', div_le_div_iff₀ (exp_pos _) d.R_pos, one_mul]
  calc
    (nw : ℝ) * (nb : ℝ) * d.R ≤ exp sz.B * exp sz.B * exp (100 * sz.B) := by
      have hR0 := d.R_pos.le
      exact mul_le_mul (mul_le_mul hnw hnb (Nat.cast_nonneg _) (exp_pos _).le) hR hR0 (by positivity)
    _ = exp (102 * sz.B) := by rw [← exp_add, ← exp_add]; ring_nf
    _ ≤ exp ((sz.B : ℝ) ^ 40) := by
      apply exp_le_exp.mpr
      have h2 : (sz.B : ℝ) ^ 2 ≤ (sz.B : ℝ) ^ 40 := pow_le_pow_right₀ (by linarith) (by omega)
      nlinarith
lemma width_packet (j : ℕ) :
    j * Q.c - ((sz.params lo hi)).d * (((sz.params lo hi)).r * Q.c) + (((sz.params lo hi)).d + 1) * Q.C +
      (((((sz.params lo hi)).B : ℝ) ^ 2 + Job.widthGoal (sz.params lo hi) (((sz.params lo hi)).r * Q.c)) + ((sz.params lo hi)).B) ≤
    j * Q.c - sz.B := by
  change _ ≤ _ - (((sz.params lo hi)).B : ℝ)
  have h :
      (((sz.params lo hi)).d + 1) * Q.C + (((sz.params lo hi)).B : ℝ) ^ 2 + 2 * (((sz.params lo hi)).B : ℝ) +
          ((sz.params lo hi)).m * (((sz.params lo hi)).B : ℝ) ^ 200 ≤ ((sz.params lo hi)).m * (((sz.params lo hi)).r * Q.c) := by
    dsimp only [Params.d, Params.r, params]
    have hB : (1000000 : ℝ) ≤ sz.B := by exact_mod_cast (sz.q_large.trans sz.q_le)
    have hm : (2 : ℝ) ≤ s.m := by exact_mod_cast s.m_ge
    have hBpos : (0 : ℝ) < sz.B := by linarith
    have hB2_le : (sz.B : ℝ) ^ 2 ≤ (sz.B : ℝ) ^ 200 := pow_le_pow_right₀ (by linarith) (by omega)
    have hB201 : (sz.B : ℝ) ^ 201 ≤ (sz.B : ℝ) ^ 399 := pow_le_pow_right₀ (by linarith) (by omega)
    have h1 : (((2 * s.m * sz.B : ℕ) : ℝ) + 1) * Q.C ≤ 3 * (s.m : ℝ) * (sz.B : ℝ) ^ 2 := by
      push_cast
      have h3 : 2 * (s.m : ℝ) * (sz.B : ℝ) + 1 ≤ 3 * (s.m : ℝ) * (sz.B : ℝ) := by nlinarith
      calc (2 * (s.m : ℝ) * (sz.B : ℝ) + 1) * Q.C
          ≤ (3 * (s.m : ℝ) * (sz.B : ℝ)) * (sz.B : ℝ) :=
            mul_le_mul h3 sz.C_le Q.C_pos.le (by positivity)
        _ = 3 * (s.m : ℝ) * (sz.B : ℝ) ^ 2 := by ring
    have h2 : (sz.B : ℝ) ^ 2 + 2 * (sz.B : ℝ) ≤ 2 * (s.m : ℝ) * (sz.B : ℝ) ^ 2 := by nlinarith
    have h3 : 6 * (s.m : ℝ) * (sz.B : ℝ) ^ 200 ≤ (s.m : ℝ) * (sz.B : ℝ) ^ 399 := by
      have h6 : 6 * (sz.B : ℝ) ^ 200 ≤ (sz.B : ℝ) ^ 201 := by
        rw [show (sz.B : ℝ) ^ 201 = (sz.B : ℝ) * (sz.B : ℝ) ^ 200 by rw [pow_succ']]
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hBpos.le 200)
      calc 6 * (s.m : ℝ) * (sz.B : ℝ) ^ 200 = (s.m : ℝ) * (6 * (sz.B : ℝ) ^ 200) := by ring
        _ ≤ (s.m : ℝ) * (sz.B : ℝ) ^ 399 :=
            mul_le_mul_of_nonneg_left (h6.trans hB201) (by linarith)
    have hrhs : (s.m : ℝ) * (sz.B : ℝ) ^ 399 ≤ (s.m : ℝ) * (((sz.B ^ 400 : ℕ) : ℝ) * Q.c) := by
      push_cast
      have h400 : (sz.B : ℝ) ^ 399 = (sz.B : ℝ) ^ 400 * (1 / (sz.B : ℝ)) := by
        rw [show (400 : ℕ) = 399 + 1 from rfl, pow_succ]
        field_simp
      rw [h400]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left sz.c_lower (pow_nonneg hBpos.le 400)) (by linarith)
    have hmB2 : (s.m : ℝ) * (sz.B : ℝ) ^ 2 ≤ (s.m : ℝ) * (sz.B : ℝ) ^ 200 :=
      mul_le_mul_of_nonneg_left hB2_le (by linarith)
    linarith
  unfold Job.widthGoal
  linear_combination h
end
lemma bits_le_exp : (sz.B : ℝ) ^ 3 ≤ exp sz.B := by
  have hB : (1000000 : ℝ) ≤ sz.B := by exact_mod_cast (sz.q_large.trans sz.q_le)
  have h4 := pow_div_fact_le_exp (Nat.cast_nonneg sz.B) 4
  have h24 : (4 : ℕ).factorial = 24 := by decide
  rw [h24] at h4
  push_cast at h4
  have : (sz.B : ℝ) ^ 3 ≤ (sz.B : ℝ) ^ 4 / 24 := by
    rw [le_div_iff₀ (by norm_num), show (sz.B : ℝ) ^ 4 = (sz.B : ℝ) ^ 3 * (sz.B : ℝ) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) 3)
  exact this.trans h4
end Size
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.LowSignal ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes MeasureTheory
variable {K : Type} [Field K] [NumberField K]
public structure Low (Q : DigitPrime K) (E : Type) where
  x : E → 𝓞 K
  h : ℝ
  cell : Cell
  S : Band
  s : ℝ
  v : ℝ
  h_nonneg : 0 ≤ h
  width (e : E) : WidthLE (x e) h
  fundamental : S.Fundamental Q.q
  s_pos : 0 < s
  s_le {f : ℝ} : f ∈ S.carrier → s ≤ f
  v_pos : 0 < v
variable {Q : DigitPrime K} {E ι : Type}
namespace Low
variable (a : Low Q E)
public def dest : Plane := a.v • axis
public def res : E → ZMod Q.q := Q.res ∘ a.x
public def charge : ℝ :=
  (Real.log Q.q) * ∫ P : Plane, max (a.v * P 0 - a.cell.support P) 0 ∂angular
public def budget : ℝ :=
  (1 + a.h) / a.s *
    ((∫ P : Plane, max (2 * a.v * P 0 - a.cell.support P) 0 ∂angular) / a.v)
public def comap {E' : Type} (f : E' → E) : Low Q E' :=
  { a with x := a.x ∘ f, width := fun e => a.width (f e) }
end Low
public def View.withLows (V : View Plane E) [Finite ι] (lows : ι → Low Q E) : View Plane E :=
  V ⊔ View.join (fun i => View.copy (lows i).dest (lows i).res)
public def charge [Fintype ι] (lows : ι → Low Q E) : ℝ :=
  ∑ i, (lows i).charge
public structure LowOK (V : View Plane E) (n : ℕ) [Fintype ι] (lows : ι → Low Q E)
    (M B : ℝ) : Prop where
  holds (i : ι) : V.center.HoldsOn (lows i).cell (lows i).x
  budget : ∑ i, (lows i).budget ≤ n * M
  card : Fintype.card ι ≤ n * B
  v_le (i : ι) : (lows i).v ≤ B
  inv_s_le (i : ι) : (lows i).s⁻¹ ≤ B
  card_S_le (i : ι) : (lows i).S.card ≤ B
namespace Low
variable (a : Low Q E) {E' : Type} (f : E' → E)
lemma charge_nonneg : 0 ≤ a.charge := by
  apply mul_nonneg
  · exact Real.log_nonneg (by exact_mod_cast Q.prime_q.one_lt.le)
  · exact integral_nonneg (fun _ => le_max_right ..)
lemma budget_nonneg : 0 ≤ a.budget :=
  mul_nonneg
    (div_nonneg (add_nonneg zero_le_one a.h_nonneg) a.s_pos.le)
    (div_nonneg (integral_nonneg (fun _ => le_max_right ..)) a.v_pos.le)
@[simp] lemma x_comap : (a.comap f).x = a.x ∘ f := rfl
@[simp] lemma h_comap : (a.comap f).h = a.h := rfl
@[simp] lemma cell_comap : (a.comap f).cell = a.cell := rfl
@[simp] lemma S_comap : (a.comap f).S = a.S := rfl
@[simp] lemma s_comap : (a.comap f).s = a.s := rfl
@[simp] lemma v_comap : (a.comap f).v = a.v := rfl
@[simp] lemma dest_comap : (a.comap f).dest = a.dest := rfl
@[simp] lemma res_comap : (a.comap f).res = a.res ∘ f := rfl
@[simp] lemma charge_comap : (a.comap f).charge = a.charge := rfl
@[simp] lemma budget_comap : (a.comap f).budget = a.budget := rfl
end Low
@[simp]
lemma charge_comap [Fintype ι] (lows : ι → Low Q E) {E' : Type} (f : E' → E) :
    charge (fun i => (lows i).comap f) = charge lows := rfl
namespace LowOK
variable [Fintype ι] {lows : ι → Low Q E} {V : View Plane E} {M B : ℝ} {n : ℕ}
lemma mono (h : LowOK V n lows M B) {M' B' : ℝ} (hM : M ≤ M') (hB : B ≤ B') :
    LowOK V n lows M' B' where
  holds := h.holds
  budget := h.budget.trans (by gcongr)
  card := h.card.trans (by gcongr)
  v_le i := (h.v_le i).trans hB
  inv_s_le i := (h.inv_s_le i).trans hB
  card_S_le i := (h.card_S_le i).trans hB
lemma pull (h : LowOK V n lows M B) {E' : Type} {f : E' → E} {W : View Plane E'}
    (hw : V.comap f ≤ W.center) :
    LowOK W n (fun i => (lows i).comap f) M B where
  holds i := (h.holds i).pull_center hw
  budget := h.budget
  card := h.card
  v_le := h.v_le
  inv_s_le := h.inv_s_le
  card_S_le := h.card_S_le
lemma mono_view (h : LowOK V n lows M B) {W : View Plane E}
    (hw : V ≤ W.center) : LowOK W n lows M B :=
  h.pull (f := id) hw
end LowOK
namespace View
variable (V : View Plane E) [Finite ι] (lows : ι → Low Q E)
@[simp]
lemma rel_withLows (u : Plane) (x y : E) :
    (V.withLows lows).rel u x y ↔
      V.rel u x y ∧ (∀ i, u = (lows i).dest → (lows i).res x = (lows i).res y) :=
  Iff.rfl
lemma le_withLows : V ≤ V.withLows lows :=
  le_sup_left
lemma has_withLows (i : ι) :
    (V.withLows lows).Has (lows i).dest (lows i).res :=
  fun _ _ h => h.2 i rfl
lemma comap_withLows {E' : Type} (f : E' → E) :
    (V.withLows lows).comap f = (V.comap f).withLows (fun i => (lows i).comap f) :=
  rfl
lemma sup_withLows (W : View Plane E) :
    V ⊔ W.withLows lows = (V ⊔ W).withLows lows :=
  (sup_assoc ..).symm
lemma withLows_sup (W : View Plane E) :
    V.withLows lows ⊔ W = (V ⊔ W).withLows lows :=
  sup_right_comm ..
lemma center_withLows :
    (V.withLows lows).center = V.center.withLows lows :=
  withLows_sup ..
variable {V}
lemma withLows_mono {W : View Plane E} (h : V ≤ W) :
    V.withLows lows ≤ W.withLows lows :=
  sup_le_sup h le_rfl
end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Reach ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Real NumberField
lemma Primes.Band.Covers.eventually {B : Primes.Band} {q : ℝ} (h : B.Covers q) (hq : 1 ≤ q) :
    ∀ᶠ x in atTop, ∃ n : ℕ, x / q ^ n ∈ B.carrier := by
  obtain ⟨c, hc⟩ := B.isCompact.bddAbove
  filter_upwards [eventually_gt_atTop c, eventually_gt_atTop 0] with x hx hx'
  obtain ⟨n, hn⟩ := h x hx'
  cases n with
  | ofNat n =>
    have hm : x ≤ x * q ^ n := le_mul_of_one_le_right hx'.le (one_le_pow₀ hq)
    exact False.elim (hx.not_ge (hm.trans (hc hn)))
  | negSucc n =>
    exact ⟨n + 1, by rw [div_eq_mul_inv]; exact hn⟩
namespace Activation.LowSensors
variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {E ι : Type}
public def Reaches (S : Sensors (𝓞 K) E) (a : Low Q E) (ρ : ℝ) : Prop :=
  ∀ x ∈ a.S.carrier, ∀ y : ℝ, 0 < y → |log y - log x| ≤ ρ →
    ∃ t, S.Has a.x t ∧ a.v * y ≤ t.W y
variable {S T : Sensors (𝓞 K) E} {a : Low Q E} {ρ : ℝ}
lemma Reaches.mono (h : Reaches S a ρ)
    (hST : ∀ ⦃z t⦄, S.Has z t → T.Has z t) : Reaches T a ρ := by
  intro x hx y hy hd
  obtain ⟨t, ht, hw⟩ := h x hx y hy hd
  exact ⟨t, hST ht, hw⟩
lemma Reaches.covers (h : Reaches S a ρ) (hρ : 0 ≤ ρ) : S.Covers a.x Q.q a.v := by
  have hq : (1 : ℝ) ≤ Q.q := by exact_mod_cast Q.prime_q.one_lt.le
  filter_upwards [a.fundamental.covers.eventually hq] with x hx
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, h _ hn _ (a.S.pos_of_mem hn) (by simpa using hρ)⟩
namespace Resolution
variable (r : Resolution) [Fintype ι] (lows : ι → Low Q E)
public def sensors : Sensors (𝓞 K) E where
  I := Σ i, r.Index (lows i).S
  tent ij := r.tent (lows ij.1).v_pos ij.2
  z ij := (lows ij.1).x
lemma reaches (i : ι) : Reaches (r.sensors lows) (lows i) (r.η ^ 2) := by
  intro x hx y hy hd
  obtain ⟨j, hj⟩ := r.reach (lows i).v_pos hx hy hd
  exact ⟨_, ⟨⟨i, j⟩, rfl, rfl⟩, hj⟩
end Resolution
end Activation.LowSensors
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.TagTest ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
public structure TagTest (Q : DigitPrime K) (s : Scale Q.q sa)
    {k : Type} [Field k] (A : SpectralAlgebra k s.m) (E : Type)
    extends CoreTest K A E where
  q_ne : (Q.q : k) ≠ 0
  l : ℝ
  mem : l ∈ s.core.carrier
variable {Q : DigitPrime K} {s : Scale Q.q sa}
variable {k : Type} [Field k] {A : SpectralAlgebra k s.m} {E ι : Type}
public structure TagTest.Good (t : TagTest Q s A E)
    (V : View Plane E) (lows : ι → Low Q E) : Prop where
  available : t.toCoreTest.Available V
  low (i : ι) {P : Momentum} {f : ℝ}
    (h : P.s = (f : EReal))
    (hmem : t.l * f ∈ (lows i).S.carrier)
    (hgap : ((3 / 4 : ℝ) : EReal) < P.coord (lows i).dest) :
    A.Pass 1 (t.eval (lows i).x) P
namespace TagTest
variable {F : Type}
public def project (t : TagTest Q s A E) (f : E → F) : TagTest Q s A F where
  toCoreTest := t.toCoreTest.project f
  q_ne := t.q_ne
  l := t.l
  mem := t.mem
@[simp] lemma project_l (t : TagTest Q s A E) (f : E → F) : (t.project f).l = t.l := rfl
@[simp] lemma project_toCoreTest (t : TagTest Q s A E) (f : E → F) :
    (t.project f).toCoreTest = t.toCoreTest.project f := rfl
variable {t : TagTest Q s A E} {f : E → F} {V : View Plane E} {W : View Plane F}
variable {lows : ι → Low Q E}
lemma Good.project_of_mem (h : t.Good V lows)
    (hf : W.comap f ≤ V.center) {ι' : Type} {base : ι' → Low Q F}
    (hlows : ∀ i, ∃ j, lows j = (base i).comap f) :
    (t.project f).Good W base where
  available := h.available.project hf
  low i := by
    obtain ⟨j, hj⟩ := hlows i
    intro P r hr hmem hgap
    have claim := h.low j hr
    rw [hj] at claim
    exact claim hmem hgap
lemma Good.project {base : ι → Low Q F} (h : t.Good V (fun i => (base i).comap f))
    (hf : W.comap f ≤ V.center) : (t.project f).Good W base :=
  h.project_of_mem hf (fun i => ⟨i, rfl⟩)
lemma Good.mono (h : t.Good V lows) {V' : View Plane E} (hV : V' ≤ V.center) :
    t.Good V' lows where
  available := h.available.mono hV
  low := h.low
end TagTest
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Decompose ===
section
section
noncomputable section
open scoped Classical RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace PL
variable {f : PL}
lemma Cvx.exists_cell (hf : f.Cvx) (hh : f.Homog) (hn : 0 ≤ f) :
    ∃ K : Cell, K.support = f := by
  obtain ⟨s, hs, eq⟩ := hf.exists_lin hh
  refine ⟨Cell.hull s, PL.ext fun P => eq_of_forall_ge_iff fun r => ?_⟩
  rw [Cell.support_hull_le]
  have h : f P ≤ r ↔ ∀ x ∈ s, ⟪x, P⟫ ≤ r := by
    rw [eq, sup'_apply, Finset.sup'_le_iff]
    simp
  rw [← h]
  exact ⟨And.right, fun h => ⟨(hn P).trans h, h⟩⟩
lemma Homog.exists_cell_inf' (hf : f.Homog) (hn : 0 ≤ f) :
    ∃ (s : Finset Cell) (hs : s.Nonempty), f = s.inf' hs Cell.support := by
  obtain ⟨s, hs, h, rfl⟩ := hf.exists_inf'_cvx
  have each (g) (hg : g ∈ s) : ∃ K : Cell, K.support = g :=
    (h g hg).1.exists_cell (h g hg).2 (hn.trans (Finset.inf'_le id hg))
  choose! K hK using each
  refine ⟨s.image K, hs.image _, ?_⟩
  rw [Finset.inf'_image]
  exact (Finset.inf'_congr hs rfl hK).symm
lemma Homog.exists_cvx_add_cell (hf : f.Homog) :
    ∃ K : Cell, (f + K.support).Cvx := by
  obtain ⟨g, hg, gh, hfg⟩ := hf.exists_cvx_add
  obtain ⟨s, hs, eq⟩ := hg.exists_lin gh
  obtain ⟨x, hx⟩ := hs
  let p : Pair := ⟨x, 0⟩
  have h : p.pl ≤ g := by
    rw [eq]
    exact Finset.le_sup' (fun x => (Pair.mk x 0).pl) hx
  obtain ⟨K, hK⟩ := (hg.sub_pair p).exists_cell
    (gh.sub (p.homog rfl)) (sub_nonneg.mpr h)
  refine ⟨K, ?_⟩
  rw [hK, ← add_sub_assoc]
  exact hfg.sub_pair _
end PL
namespace Cell
lemma convexify {s : Finset PL} (h : ∀ f ∈ s, f.Homog) :
    ∃ K : Cell, ∀ f ∈ s, (f + K.support).Cvx := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert f s _ ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨K, hK⟩ := h.1.exists_cvx_add_cell
    obtain ⟨L, hL⟩ := ih h.2
    refine ⟨K + L, ?_⟩
    rw [support_add, Finset.forall_mem_insert]
    constructor
    · rw [← add_assoc]
      exact hK.add L.cvx_support
    · intro g hg
      rw [add_comm K.support, ← add_assoc]
      exact (hL g hg).add K.cvx_support
end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Lattice ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Cell
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
variable (K L : Cell)
lemma finiteConv_support : K.support.FiniteConv L.support :=
  PL.finiteConv_of_nonneg K.support_nonneg L.support_nonneg
private lemma intersection :
    ∃ M : Cell, (M : Set Plane) = (K : Set Plane) ∩ L ∧
      M.support = K.support.conv L.support := by
  have h := K.finiteConv_support L
  have cv := K.cvx_support.conv L.cvx_support h
  have hg := K.homog_support.conv L.homog_support h
  have hn := PL.conv_nonneg K.support_nonneg L.support_nonneg
  obtain ⟨M, hM⟩ := cv.exists_cell hg hn
  refine ⟨M, Set.ext fun x => ⟨fun hx => ⟨?_, ?_⟩, ?_⟩, hM⟩
  · refine K.mem_iff.mpr fun P => (M.inner_le_support hx P).trans ?_
    rw [hM]
    simpa using h.le_add P 0
  · refine L.mem_iff.mpr fun P => (M.inner_le_support hx P).trans ?_
    rw [hM]
    simpa using h.le_add 0 P
  · rintro ⟨hxK, hxL⟩
    refine M.mem_iff.mpr fun P => ?_
    rw [hM]
    obtain ⟨Q, R, rfl, hQR⟩ := h.attain P
    rw [hQR, inner_add_right]
    exact add_le_add (K.inner_le_support hxK _) (L.inner_le_support hxL _)
public instance : Lattice Cell where
  inf K L := {
    carrier := (K : Set Plane) ∩ L
    zero_mem' := ⟨K.zero_mem, L.zero_mem⟩
    fg' := by
      obtain ⟨M, h, _⟩ := K.intersection L
      rw [← h]
      exact M.fg
  }
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h g _ hx := ⟨h hx, g hx⟩
@[simp] lemma coe_inf : ((K ⊓ L : Cell) : Set Plane) = (K : Set Plane) ∩ L := rfl
@[simp] lemma mem_inf {x : Plane} : x ∈ K ⊓ L ↔ x ∈ K ∧ x ∈ L := Iff.rfl
lemma support_inf : (K ⊓ L).support = K.support.conv L.support := by
  obtain ⟨M, h, hM⟩ := K.intersection L
  have he : K ⊓ L = M := SetLike.ext' h.symm
  rw [he, hM]
end Cell
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField
variable {K : Type} [Field K] [NumberField K]
namespace Price
public def archEu {X : Type} (v : InfinitePlace K) (T : X → K) : ℝ :=
  Real.sqrt (∑ᶠ x, v (T x) ^ 2)
public def arch {X : Type} (T : X → K) : ℝ :=
  ∑ v, (Place.inf v).weight * Real.log (archEu v T)
end Price
variable {A : Type} [Field A]
namespace ColdPrice
public structure Sample (H : ColdPrice A) (i : K →+* A) (t : ℝ) (v : FinPlace K) where
  av : AbsoluteValue A ℝ
  price : PlanePrice av
  av_map (x : K) : av (i x) = v.abv x ^ t
  upper {X : Type} [Finite X] (L : Layout Plane X) {T : X → A} (h : ∀ x, av (T x) ≤ 1) :
    price.val L T ≤ H.val L T
public def ProductFormulaAt (H : ColdPrice A) (i : K →+* A) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) {t : ℝ}, 0 < t →
    ∃ P : ∀ v : s, Sample H i t v,
      0 ≤ (∑ v : s, v.val.place.weight * ((P v).price.real L (i ∘ T) - H.real L (i ∘ T))) +
        t * Price.arch T
public def ProductFormula (H : ColdPrice A) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (i : F →+* A), ProductFormulaAt H i
end ColdPrice
public def Price.LocalProductFormula : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F], Complex.I ∈ F →
    ∃ H : ColdPrice F, H.ProductFormulaAt (RingHom.id F)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sample ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
open NumberField OAI.NumberTheory.Transcendence.Arith
variable {A K : Type} [Field A] [Field K] [NumberField K]
public def global (H : ColdPrice A) (i : K →+* A) : Pricing (𝓞 K) A :=
  H.pricing.comp (i.comp (algebraMap (𝓞 K) K))
variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {v : FinPlace K}
public def Sample.atWhole (p : H.Sample i t v) (ht : 0 ≤ t) : Pricing v.whole A where
  v := p.av
  price := p.price
  map := i.comp v.whole.subtype
  integral x := by
    rw [RingHom.comp_apply, p.av_map]
    exact Real.rpow_le_one (v.abv.nonneg _) (v.abv_whole_le_one x) ht
public def Sample.pricing (p : H.Sample i t v) (ht : 0 ≤ t) : Pricing (𝓞 K) A :=
  (p.atWhole ht).comp v.toWhole
end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence Tensor
open NumberField
variable {K X Y I : Type} [Field K]
section
variable (v : InfinitePlace K)
lemma archEu_nonneg (T : X → K) : 0 ≤ archEu v T := Real.sqrt_nonneg _
@[simp] lemma archEu_zero : archEu v (0 : X → K) = 0 := by simp [archEu]
@[simp] lemma archEu_neg (T : X → K) : archEu v (-T) = archEu v T := by
  simp [archEu, InfinitePlace.coe_apply]
lemma archEu_unit [Unique X] : archEu v (1 : X → K) = 1 := by
  simp [archEu, finsum_eq_sum_of_fintype]
lemma archEu_mk [Fintype X] (σ : K →+* ℂ) (T : X → K) :
    archEu (.mk σ) T = ‖WithLp.toLp 2 (σ ∘ T)‖ := by
  rw [archEu, finsum_eq_sum_of_fintype, EuclideanSpace.norm_eq]
  rfl
lemma archEu_pos [Finite X] {T : X → K} (h : T ≠ 0) : 0 < archEu v T := by
  let := Fintype.ofFinite X
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  rw [archEu, finsum_eq_sum_of_fintype, Real.sqrt_pos]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨x, Finset.mem_univ _, pow_pos (InfinitePlace.pos_iff.mpr hx) _⟩
lemma archEu_sum_le [Finite X] (s : Finset I) (T : I → X → K) :
    archEu v (∑ i ∈ s, T i) ≤ ∑ i ∈ s, archEu v (T i) := by
  let := Fintype.ofFinite X
  have eq : v.embedding ∘ (∑ i ∈ s, T i) = ∑ i ∈ s, (v.embedding ∘ T i) := by
    ext; simp [Finset.sum_apply]
  rw [← v.mk_embedding]
  simp_rw [archEu_mk, eq, WithLp.toLp_sum]
  exact norm_sum_le _ _
lemma archEu_smul [Finite X] (c : K) (T : X → K) :
    archEu v (c • T) = v c * archEu v T := by
  let := Fintype.ofFinite X
  simp only [archEu, finsum_eq_sum_of_fintype, Pi.smul_apply, smul_eq_mul, map_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq]
  exact v.val.nonneg _
lemma archEu_tmul [Finite X] [Finite Y] (T : X → K) (U : Y → K) :
    archEu v (tmul T U) = archEu v T * archEu v U := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [archEu, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    tmul, map_mul, mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, Real.sqrt_mul (by positivity)]
lemma archEu_tpi [Fintype I] {A : I → Type} [∀ i, Finite (A i)] (T : ∀ i, A i → K) :
    archEu v (tpi T) = ∏ i, archEu v (T i) := by
  classical
  let := fun i => Fintype.ofFinite (A i)
  simp only [archEu, finsum_eq_sum_of_fintype, tpi, map_prod]
  rw [← Real.sqrt_prod _ (fun _ _ => by positivity), Fintype.prod_sum]
  simp only [Finset.prod_pow]
lemma archEu_tpow [Finite X] (T : X → K) (n : ℕ) :
    archEu v (tpow T n) = archEu v T ^ n := by simp [tpow, archEu_tpi]
end
variable [NumberField K]
lemma arch_unit [Unique X] : arch (1 : X → K) = 0 := by simp [arch, archEu_unit]
lemma arch_tmul [Finite X] [Finite Y] {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    arch (tmul T U) = arch T + arch U := by
  unfold arch
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [archEu_tmul, Real.log_mul (archEu_pos v hT).ne' (archEu_pos v hU).ne', mul_add]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.Word ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Real OAI.NumberTheory.Transcendence Arith
variable {K : Type} [Field K] [NumberField K]
namespace Price
theorem arch_le_of_sum_le_exp {X : Type} [Fintype X] {T : X → K}
    (hT : T ≠ 0) {A : ℝ} (h : ∀ v : InfinitePlace K, ∑ x, v (T x) ≤ exp A) :
    arch T ≤ A := by
  calc
    _ ≤ ∑ v : InfinitePlace K, (Place.inf v).weight * A := Finset.sum_le_sum fun v _ => by
      gcongr
      · exact (Place.inf v).weight_pos.le
      rw [Real.log_le_iff_le_exp (archEu_pos v hT), archEu, finsum_eq_sum_of_fintype]
      apply le_trans _ (h v)
      exact sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => v.val.nonneg _,
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => v.val.nonneg _⟩
    _ = A := by rw [← Finset.sum_mul, Place.sum_weight_inf, one_mul]
end Price
namespace Activation.Arch
theorem arch_words {B : Type} (f : B → K) (cost : B → ℝ)
    (hs : ∀ v : InfinitePlace K, Summable fun b => v (f b) * exp (-cost b)) :
    ∃ C : ℝ, ∀ (n : ℕ) {X : Type} [Finite X] (e : X → Fin n → B),
      Function.Injective e → ∀ d : ℝ, (∀ x, ∑ i, cost (e x i) = d) →
      ∀ T : X → K, (∀ x, T x = ∏ i, f (e x i)) → T ≠ 0 →
        Price.arch T ≤ n * C + d := by
  let F (v : InfinitePlace K) (b : B) := v (f b) * exp (-cost b)
  obtain ⟨C, hC⟩ := Set.finite_range (fun v => ∑' b, F v b) |>.bddAbove
  refine ⟨C, ?_⟩
  intro n X _ e he d hd T hT hn
  let := Fintype.ofFinite X
  apply Price.arch_le_of_sum_le_exp hn
  intro v
  have nn (b) : 0 ≤ F v b := mul_nonneg (v.val.nonneg _) (exp_nonneg _)
  rw [exp_add, ← div_le_iff₀ (exp_pos d), div_eq_mul_inv, ← exp_neg]
  calc
    _ = ∑ x, ∏ i, F v (e x i) := by
      simp_rw [F, Finset.prod_mul_distrib, ← map_prod, ← exp_sum, Finset.sum_neg_distrib,
        hd, Finset.sum_mul, hT]
    _ ≤ ∏ _i : Fin n, ∑' b, F v b := sum_pi_le _ (fun _ => nn) (fun _ => hs v) he _
    _ ≤ exp (n * C) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, exp_nat_mul]
      exact pow_le_pow_left₀ (tsum_nonneg nn)
        ((hC (Set.mem_range_self v)).trans ((le_add_of_nonneg_right zero_le_one).trans
          (add_one_le_exp C))) _
end Activation.Arch
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.ArchOnly ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
open OAI.NumberTheory.Transcendence Tensor
variable {K : Type} [Field K] [NumberField K]
public def ArchOnly (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
      ¬ ∀ n : ℕ, ∃ E Z, tpow T n = E + Z ∧
        (∀ w, archEu w E ≤ Real.exp (-n)) ∧
        H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - 1))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Spec ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Filter
public def ColdPrice.height
    {K : Type} [Field K] [NumberField K] (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) (a : s → ℝ) {δ : ℝ}, 0 < δ →
    (∃ᶠ n : ℕ in atTop,
      ∀ v : s, ∃ Z, H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - δ)) ∧
        ∀ x, v.val.abv ((tpow T n - Z) x) ≤ Real.exp (n * a v)) →
    0 ≤ (∑ v : s, v.val.place.weight * a v) + Price.arch T
public def ColdPrice.tpUpper {K : Subfield ℂ} (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] {L : Layout Plane X} {T : X → K} {p : ℝ},
    TP L (K.subtype ∘ T) p → H.val L T ≤ ↑(p * Real.log 2)
public def Price.HeightInput : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
    ∃ H : ColdPrice K, H.height ∧ H.tpUpper
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Restrict ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {S K A X : Type} [Field K] [Field A] {W : Finset S → ℝ}
    {v : AbsoluteValue A ℝ} {w : AbsoluteValue K ℝ}
public def Price.restrict (P : Price W v) (i : K →+* A)
    (h : ∀ x, v (i x) = w x) : Price W w where
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  val L T := P.val L (i ∘ T)
  ultra x y := by
    simp only [← h, map_add]
    exact P.ultra _ _
  val_eq_bot := by simp [P.val_eq_bot, funext_iff]
  val_tmul L M T U := by
    rw [show i ∘ tmul T U = tmul (i ∘ T) (i ∘ U) from funext fun _ => map_mul i _ _,
      P.val_tmul]
  val_smul L c T := by
    rw [show i ∘ (c • T) = i c • (i ∘ T) from funext fun _ => map_mul i _ _,
      P.val_smul, h]
  mono_kernel hf hi hTU :=
    P.mono_kernel (hf.hom i) (fun a => (h _).le.trans (hi a)) (by simp [hTU])
  direct := by
    intro X I _ _ s L T hs hL hT
    rw [show i ∘ (∑ j, T j) = ∑ j, i ∘ T j from funext (by simp)]
    apply P.direct hs hL
    intro a ha j k x y e hx hy
    exact hT a ha j k x y e (by simpa using hx) (by simpa using hy)
public def ColdPrice.restrict (P : ColdPrice A) (i : K →+* A) : ColdPrice K where
  toPrice := P.toPrice.restrict i (by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [trivAV_eq_one ((map_ne_zero_iff i i.injective).mpr hx), trivAV_eq_one hx])
  hom L T _ ha := P.hom L (i ∘ T) ha
variable [Finite X]
lemma Price.restrict_val (P : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x)
    (L : Layout S X) (T) :
    (P.restrict i h).val L T = P.val L (i ∘ T) := rfl
lemma Price.restrict_real (P : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x)
    (L : Layout S X) (T) :
    (P.restrict i h).real L T = P.real L (i ∘ T) := rfl
lemma ColdPrice.restrict_val (P : ColdPrice A) (i : K →+* A)
    (L : Layout Plane X) (T) :
    (P.restrict i).val L T = P.val L (i ∘ T) := rfl
lemma ColdPrice.restrict_real (P : ColdPrice A) (i : K →+* A)
    (L : Layout Plane X) (T) :
    (P.restrict i).real L T = P.real L (i ∘ T) := rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
open OAI.NumberTheory.Transcendence Tensor Arith
variable {K A X : Type} [Field K] [NumberField K] [Field A] [Finite X]
lemma ProductFormulaAt.sample_nonempty {H : ColdPrice A} {i : K →+* A}
    (h : H.ProductFormulaAt i) {t : ℝ} (ht : 0 < t) (v : FinPlace K) :
    Nonempty (H.Sample i t v) := by
  classical
  obtain ⟨P, _⟩ := h (Layout.atom 0 Unit) (T := fun _ => 1)
    (fun e => one_ne_zero (congrFun e ())) (fun _ => isIntegral_one) {v} ht
  exact ⟨P ⟨v, Finset.mem_singleton_self v⟩⟩
lemma ProductFormulaAt.query {H : ColdPrice A} {i : K →+* A}
    (h : H.ProductFormulaAt i) (L : Layout Plane X) {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {I : Type} [Fintype I]
    {v : I → FinPlace K} (hv : Function.Injective v) {t : ℝ} (ht : 0 < t) :
    ∃ P : ∀ j, Sample H i t (v j),
      0 ≤ (∑ j, (v j).place.weight * ((P j).price.real L (i ∘ T) - H.real L (i ∘ T))) +
        t * Price.arch T := by
  classical
  let s := Finset.univ.image v
  obtain ⟨P, hP⟩ := h L hn hi s ht
  let e : I ≃ s := .ofBijective (fun j => ⟨v j, by simp [s]⟩) ⟨
    fun _ _ h => hv (congrArg Subtype.val h),
    by
      rintro ⟨_, hx⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j, rfl⟩⟩
  rw [← e.sum_comp] at hP
  exact ⟨fun j => P (e j), hP⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Function
@[simp] lemma expBot_bot : expBot ⊥ = 0 := rfl
@[simp] lemma expBot_coe (x : ℝ) : expBot x = Real.exp x := rfl
@[simp] lemma expBot_zero : expBot 0 = 1 := Real.exp_zero
lemma expBot_add (x y : WithBot ℝ) : expBot (x + y) = expBot x * expBot y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, Real.exp_add]
lemma expBot_sum {ι : Type*} (s : Finset ι) (f : ι → WithBot ℝ) :
    expBot (∑ i ∈ s, f i) = ∏ i ∈ s, expBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [expBot_add]
lemma expBot_strictMono : StrictMono expBot := by
  intro x y
  induction x <;> induction y <;> simp [Real.exp_pos]
lemma expBot_injective : Injective expBot := expBot_strictMono.injective
variable {x y : WithBot ℝ}
@[simp] lemma expBot_le_expBot : expBot x ≤ expBot y ↔ x ≤ y := expBot_strictMono.le_iff_le
@[simp] lemma expBot_lt_expBot : expBot x < expBot y ↔ x < y := expBot_strictMono.lt_iff_lt
@[simp] lemma expBot_eq_expBot : expBot x = expBot y ↔ x = y := expBot_injective.eq_iff
@[simp] lemma expBot_nonneg (x) : 0 ≤ expBot x := expBot_le_expBot.mpr (show ⊥ ≤ x from bot_le)
@[simp] lemma expBot_pos : 0 < expBot x ↔ x ≠ ⊥ := by
  rw [← expBot_bot, expBot_lt_expBot, bot_lt_iff_ne_bot]
@[simp] lemma expBot_eq_zero : expBot x = 0 ↔ x = ⊥ := by rw [← expBot_bot, expBot_eq_expBot]
variable {a b : ℝ}
@[simp] lemma logBot_zero : logBot 0 = ⊥ := by simp [logBot]
lemma logBot_of_ne_zero (ha : a ≠ 0) : logBot a = Real.log a := if_neg ha
@[simp] lemma logBot_eq_bot : logBot a = ⊥ ↔ a = 0 := by simp [logBot]
@[simp] lemma logBot_one : logBot 1 = 0 := by simp [logBot]
@[simp] lemma logBot_exp (a : ℝ) : logBot (Real.exp a) = a := by simp [logBot]
@[simp] lemma logBot_expBot (x) : logBot (expBot x) = x := by induction x <;> simp
lemma expBot_logBot (ha : 0 ≤ a) : expBot (logBot a) = a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rw [logBot_of_ne_zero h.ne', expBot_coe, Real.exp_log h]
lemma logBot_le_logBot (ha : 0 ≤ a) (hb : 0 ≤ b) : logBot a ≤ logBot b ↔ a ≤ b := by
  rw [← expBot_le_expBot, expBot_logBot ha, expBot_logBot hb]
lemma logBot_mono (ha : 0 ≤ a) (hab : a ≤ b) : logBot a ≤ logBot b :=
  (logBot_le_logBot ha (ha.trans hab)).mpr hab
lemma logBot_mul (a b : ℝ) : logBot (a * b) = logBot a + logBot b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp [logBot, ha, hb, Real.log_mul ha hb]
lemma logBot_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    logBot (∏ i ∈ s, f i) = ∑ i ∈ s, logBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [logBot_mul]
@[simp] lemma scaleBot_bot (a) : scaleBot a ⊥ = ⊥ := rfl
@[local simp] lemma scaleBot_coe (a b : ℝ) : scaleBot a b = ↑(a * b) := rfl
@[simp] lemma scaleBot_eq_bot : scaleBot a x = ⊥ ↔ x = ⊥ := by
  induction x <;> simp [-WithBot.coe_mul]
@[simp] lemma scaleBot_one (x) : scaleBot 1 x = x := by induction x <;> simp
@[simp] lemma scaleBot_zero (a) : scaleBot a 0 = 0 := by simpa using scaleBot_coe a 0
lemma scaleBot_add (a x y) : scaleBot a (x + y) = scaleBot a x + scaleBot a y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, -WithBot.coe_mul, mul_add]
lemma scaleBot_scaleBot (a b x) : scaleBot a (scaleBot b x) = scaleBot (a * b) x := by
  induction x <;> simp [-WithBot.coe_mul, mul_assoc]
lemma scaleBot_sum {ι : Type*} (s : Finset ι) (a) (f : ι → WithBot ℝ) :
    scaleBot a (∑ i ∈ s, f i) = ∑ i ∈ s, scaleBot a (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [scaleBot_add]
lemma scaleBot_injective (ha : a ≠ 0) : Injective (scaleBot a) :=
  WithBot.map_injective (mul_right_injective₀ ha)
lemma scaleBot_mono (ha : 0 ≤ a) : Monotone (scaleBot a) := by
  intro x y
  induction x <;> induction y <;> simp [-WithBot.coe_mul]
  exact fun h => mul_le_mul_of_nonneg_left h ha
lemma scaleBot_strictMono (ha : 0 < a) : StrictMono (scaleBot a) :=
  (scaleBot_mono ha.le).strictMono_of_injective (scaleBot_injective ha.ne')
lemma scaleBot_le_scaleBot (ha : 0 < a) : scaleBot a x ≤ scaleBot a y ↔ x ≤ y :=
  (scaleBot_strictMono ha).le_iff_le
variable {I J : Type*} [Fintype I] [Fintype J] {w : ℝ}
lemma soft_zero (c : I → WithBot ℝ) : soft 0 c = Finset.univ.sup c := if_pos rfl
lemma expBot_soft (hw : w ≠ 0) (c : I → WithBot ℝ) :
    expBot (scaleBot w⁻¹ (soft w c)) = ∑ i, expBot (scaleBot w⁻¹ (c i)) := by
  rw [soft, if_neg hw, scaleBot_scaleBot, inv_mul_cancel₀ hw, scaleBot_one, expBot_logBot]
  exact Finset.sum_nonneg (fun _ _ => expBot_nonneg _)
@[simp] lemma soft_eq_bot {c : I → WithBot ℝ} : soft w c = ⊥ ↔ ∀ i, c i = ⊥ := by
  by_cases h : w = 0
  · simp [h, soft_zero, Finset.sup_eq_bot_iff]
  rw [soft, if_neg h, scaleBot_eq_bot, logBot_eq_bot,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => expBot_nonneg _)]
  simp
@[simp] lemma soft_bot (w : ℝ) : soft w (fun _ : I => ⊥) = ⊥ := by simp
@[simp] lemma soft_empty [IsEmpty I] (w : ℝ) (c : I → WithBot ℝ) : soft w c = ⊥ := by simp
lemma soft_equiv (w : ℝ) (e : I ≃ J) (c : J → WithBot ℝ) :
    soft w (fun i => c (e i)) = soft w c := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    simpa [Function.comp_def] using (Finset.sup_map Finset.univ e.toEmbedding c).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, expBot_soft h]
  exact e.sum_comp (fun i => expBot (scaleBot w⁻¹ (c i)))
lemma soft_add_const (w : ℝ) (c : I → WithBot ℝ) (x : WithBot ℝ) :
    soft w (fun i => c i + x) = soft w c + x := by
  by_cases h : w = 0
  · rw [h, soft_zero, soft_zero]
    exact (Finset.apply_sup_eq_sup_comp (· + x)
      (show Monotone (· + x) from fun _ _ h => add_le_add_left h x).map_sup (by simp)).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, scaleBot_add, expBot_add, expBot_soft h]
  simp_rw [scaleBot_add, expBot_add, Finset.sum_mul]
lemma soft_const [Nonempty I] (w : ℝ) (x : WithBot ℝ) :
    soft w (fun _ : I => x) = x + ↑(w * Real.log (Fintype.card I)) := by
  by_cases h : w = 0
  · rw [h, soft_zero, Finset.sup_const Finset.univ_nonempty, zero_mul, WithBot.coe_zero, add_zero]
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, Finset.sum_const, Finset.card_univ, scaleBot_add, expBot_add,
      scaleBot_coe, inv_mul_cancel_left₀ h, expBot_coe, Real.exp_log (by positivity),
      nsmul_eq_mul, mul_comm]
lemma soft_mono (hw : 0 ≤ w) {c d : I → WithBot ℝ} (h : ∀ i, c i ≤ d i) :
    soft w c ≤ soft w d := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero, soft_zero]
    exact Finset.sup_mono_fun (fun i _ => h i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne',
      expBot_soft hp.ne']
  exact Finset.sum_le_sum (fun i _ =>
    expBot_le_expBot.mpr (scaleBot_mono (inv_nonneg.mpr hw) (h i)))
lemma le_soft (hw : 0 ≤ w) (c : I → WithBot ℝ) (i : I) : c i ≤ soft w c := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero]
    exact Finset.le_sup (Finset.mem_univ i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne']
  exact Finset.single_le_sum (f := fun j => expBot (scaleBot w⁻¹ (c j)))
    (fun j _ => expBot_nonneg _) (Finset.mem_univ i)
lemma soft_le_add_log_card (hw : 0 ≤ w) {c : I → WithBot ℝ} (h : ∀ i, c i ≤ x) :
    soft w c ≤ x + ↑(w * Real.log (Fintype.card I)) := by
  cases isEmpty_or_nonempty I
  · simp
  rw [← soft_const]
  exact soft_mono hw h
variable {K : I → Type*} [∀ i, Fintype (K i)]
lemma soft_sigma (w : ℝ) (c : (Σ i, K i) → WithBot ℝ) :
    soft w c = soft w (fun i => soft w (fun j => c ⟨i, j⟩)) := by
  by_cases h : w = 0
  · simp only [h, soft_zero]
    simpa using Finset.sup_sigma Finset.univ (fun _ => Finset.univ) c
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h]
  exact Fintype.sum_sigma _
lemma soft_fiberwise [DecidableEq J] (w : ℝ) (f : I → J) (c : I → WithBot ℝ) :
    soft w c = soft w (fun j => soft w (fun i : {i // f i = j} => c i)) := by
  rw [← soft_equiv w (Equiv.sigmaFiberEquiv f) c, soft_sigma]
  rfl
lemma sum_soft [DecidableEq I] (w : ℝ) (c : ∀ i : I, K i → WithBot ℝ) :
    ∑ i, soft w (c i) = soft w (fun f : ∀ i, K i => ∑ i, c i (f i)) := by
  by_cases h : w = 0
  ·
    simp only [h, soft_zero]
    apply le_antisymm
    · by_cases hn : ∀ i, Nonempty (K i)
      · choose f _ hf using fun i => Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (c i)
        simp_rw [hf]
        exact Finset.le_sup (f := fun f : ∀ i, K i => ∑ i, c i (f i)) (Finset.mem_univ f)
      · obtain ⟨i, hi⟩ := not_forall.mp hn
        have := not_nonempty_iff.mp hi
        exact le_trans (le_of_eq (WithBot.sum_eq_bot_iff.mpr ⟨i, Finset.mem_univ _, by simp⟩))
          bot_le
    · exact Finset.sup_le fun f _ =>
        Finset.sum_le_sum fun i _ => Finset.le_sup (Finset.mem_univ (f i))
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h, scaleBot_sum, expBot_sum, expBot_soft h]
  exact Fintype.prod_sum _
lemma nsmul_soft (n : ℕ) (w : ℝ) (c : I → WithBot ℝ) :
    n • soft w c = soft w (fun f : Fin n → I => ∑ i, c (f i)) := by
  simpa using sum_soft w (fun _ : Fin n => c)
private noncomputable def expIso : WithBot ℝ ≃o NNReal where
  toFun x := ⟨expBot x, expBot_nonneg x⟩
  invFun a := logBot a
  left_inv x := logBot_expBot x
  right_inv a := NNReal.eq (expBot_logBot a.2)
  map_rel_iff' := expBot_le_expBot
lemma continuous_expBot : Continuous expBot :=
  NNReal.continuous_coe.comp expIso.continuous
lemma continuous_logBot : Continuous logBot := by
  have habs : Continuous (fun x : ℝ => (⟨|x|, abs_nonneg _⟩ : NNReal)) :=
    continuous_id.abs.subtype_mk _
  refine (expIso.symm.continuous.comp habs).congr (fun x => ?_)
  change logBot |x| = logBot x
  simp [logBot]
lemma continuous_scaleBot (ha : 0 < a) : Continuous (scaleBot a) := by
  let e : WithBot ℝ ≃o WithBot ℝ :=
    { toFun := scaleBot a
      invFun := scaleBot a⁻¹
      left_inv := by
        intro x
        rw [scaleBot_scaleBot, inv_mul_cancel₀ ha.ne', scaleBot_one]
      right_inv := by
        intro x
        rw [scaleBot_scaleBot, mul_inv_cancel₀ ha.ne', scaleBot_one]
      map_rel_iff' := scaleBot_le_scaleBot ha }
  exact e.continuous
scoped instance : ContinuousAdd (WithBot ℝ) where
  continuous_add := by
    have h : Continuous (fun p : WithBot ℝ × WithBot ℝ => logBot (expBot p.1 * expBot p.2)) :=
      continuous_logBot.comp ((continuous_expBot.comp continuous_fst).mul (continuous_expBot.comp continuous_snd))
    simpa [← expBot_add] using h
lemma continuous_soft (hw : 0 ≤ w) : Continuous (soft (I := I) w) := by
  rcases hw.eq_or_lt with hz | hp
  · subst w
    unfold soft
    simp only [↓reduceIte]
    exact Continuous.finset_sup_apply fun i _ => continuous_apply i
  unfold soft
  simp only [if_neg hp.ne']
  exact (continuous_scaleBot hp).comp (continuous_logBot.comp (continuous_finsetSum _ fun i _ =>
    continuous_expBot.comp ((continuous_scaleBot (inv_pos.mpr hp)).comp (continuous_apply i))))
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Cost ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open OAI.NumberTheory.Transcendence.Tensor
variable {K S X Y : Type} [Field K] (v : AbsoluteValue K ℝ)
public def logSup (T : X → K) : WithBot ℝ := ⨆ x, logBot (v (T x))
variable [Finite X] [Finite Y]
lemma entry_le_logSup (T : X → K) (x : X) :
    logBot (v (T x)) ≤ logSup v T :=
  Finite.le_ciSup (fun x => logBot (v (T x))) x
omit [Finite X] in
lemma logSup_le {T : X → K} {a : WithBot ℝ}
    (h : ∀ x, logBot (v (T x)) ≤ a) : logSup v T ≤ a :=
  ciSup_le' h
omit [Finite X] in
lemma logSup_nonpos {T : X → K} (h : ∀ x, v (T x) ≤ 1) :
    logSup v T ≤ 0 :=
  logSup_le v fun x => (logBot_mono (v.nonneg _) (h x)).trans_eq logBot_one
lemma logSup_eq_bot (T : X → K) : logSup v T = ⊥ ↔ T = 0 := by
  constructor
  · intro h
    funext x
    have := entry_le_logSup v T x
    rwa [h, le_bot_iff, logBot_eq_bot, v.eq_zero] at this
  · rintro rfl
    exact le_bot_iff.mp <| logSup_le v (by simp)
lemma add_logSup_le {a b : WithBot ℝ} {T : X → K}
    (h : ∀ x, a + logBot (v (T x)) ≤ b) : a + logSup v T ≤ b := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [(logSup_eq_bot v T).mpr (Subsingleton.elim ..)]
    simp
  obtain ⟨x, hx⟩ := Finite.exists_max (fun x => logBot (v (T x)))
  exact (add_le_add le_rfl (logSup_le v hx)).trans (h x)
lemma logSup_tmul (T : X → K) (U : Y → K) :
    logSup v (tmul T U) = logSup v T + logSup v U := by
  apply le_antisymm
  · refine logSup_le v fun i => ?_
    rw [tmul_apply, map_mul, logBot_mul]
    exact add_le_add (entry_le_logSup ..) (entry_le_logSup ..)
  · refine add_logSup_le v fun y => ?_
    rw [add_comm]
    refine add_logSup_le v fun x => ?_
    rw [add_comm, ← logBot_mul, ← map_mul]
    exact entry_le_logSup v (tmul T U) (x, y)
lemma logSup_smul (c : K) (T : X → K) :
    logSup v (c • T) = logBot (v c) + logSup v T := by
  apply le_antisymm
  · refine logSup_le v fun x => ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul, logBot_mul]
    exact add_le_add le_rfl (entry_le_logSup ..)
  · refine add_logSup_le v fun x => ?_
    rw [← logBot_mul, ← map_mul]
    exact entry_le_logSup v (c • T) x
variable {v} (hv : IsNonarchimedean v)
include hv
lemma logBot_sum_le {I : Type*} [Fintype I] {t : I → K} {a : WithBot ℝ}
    (h : ∀ i, logBot (v (t i)) ≤ a) : logBot (v (∑ i, t i)) ≤ a := by
  rcases isEmpty_or_nonempty I with he | hn
  · simp
  obtain ⟨i, -, hi⟩ := hv.finset_image_add_of_nonempty t Finset.univ_nonempty
  exact (logBot_mono (v.nonneg _) hi).trans (h i)
lemma logSup_sum_le {I : Type*} [Fintype I] {T : I → X → K} {a : WithBot ℝ}
    (h : ∀ i, logSup v (T i) ≤ a) : logSup v (∑ i, T i) ≤ a := by
  refine logSup_le v fun x => ?_
  rw [Finset.sum_apply]
  exact logBot_sum_le hv fun i => (entry_le_logSup ..).trans (h i)
public def cost (H : FlexPrice S (trivAV K)) : FlexPrice S v where
  ultra := hv
  val L T := H.val L T + logSup v T
  val_eq_bot := by simp [H.val_eq_bot, logSup_eq_bot]
  val_tmul L M T U := by
    rw [H.val_tmul, logSup_tmul, add_add_add_comm]
  val_smul L c T := by
    rw [H.val_smul, logSup_smul]
    by_cases hc : c = 0
    · simp [hc]
    · rw [trivAV_eq_one hc, logBot_one, zero_add, add_left_comm]
  mono_kernel hk hi h := by
    refine add_le_add (H.mono_kernel hk (fun _ => trivAV_le_one _) h) ?_
    refine logSup_le v fun y => ?_
    rw [h]
    refine logBot_sum_le hv fun x => ?_
    rw [map_mul]
    exact (logBot_mono (mul_nonneg (v.nonneg _) (v.nonneg _))
      (mul_le_of_le_one_right (v.nonneg _) (hi _))).trans (entry_le_logSup ..)
lemma cost_val (H : FlexPrice S (trivAV K)) (L : Layout S X) (T : X → K) :
    (cost hv H).val L T = H.val L T + logSup v T := rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Minorant ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Filter
private def expW (w : ℝ) (x : WithBot ℝ) := expBot (scaleBot w⁻¹ x)
private lemma expW_add (w x y) :
    expW w (x + y) = expW w x * expW w y := by
  simp only [expW, scaleBot_add, expBot_add]
private lemma expW_zero (w) : expW w 0 = 1 := by simp [expW]
private lemma expW_bot (w) : expW w ⊥ = 0 := by simp [expW]
private lemma expW_nsmul (w) (n : ℕ) (x) : expW w (n • x) = expW w x ^ n := by
  induction n with
  | zero => rw [zero_smul, expW_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, expW_add, ih, pow_succ]
private lemma expW_soft {w} (hw : 0 < w) {I : Type} [Fintype I] (f : I → WithBot ℝ) :
    expW w (soft w f) = ∑ i, expW w (f i) :=
  expBot_soft hw.ne' _
private lemma expW_nonneg (w x) : 0 ≤ expW w x := expBot_nonneg _
private lemma expW_strictMono {w : ℝ} (hw : 0 < w) : StrictMono (expW w) :=
  expBot_strictMono.comp (scaleBot_strictMono (inv_pos.mpr hw))
variable {K S X Y : Type} [Field K] {v : AbsoluteValue K ℝ}
  (p : FlexPrice S v)
private abbrev chip [Finite X] (L : Layout S X) (T : X → K) :=
  (Raw.of L T).obj
private lemma mul_chip [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    (T : X → K) (U : Y → K) :
    chip L T * chip M U = chip (L.prod M) (tmul T U) := rfl
private def rate (w : ℝ) [Finite X] (L : Layout S X) : (X → K) → ℝ :=
  hull (fun T => expW w (p.val L T))
private lemma rate_nonneg (w) [Finite X] (L : Layout S X) (T) :
    0 ≤ rate p w L T :=
  hull_nonneg (fun _ => expW_nonneg ..) _
private lemma rate_zero (w) [Finite X] (L : Layout S X) :
    rate p w L 0 = 0 :=
  hull_zero (fun _ => expW_nonneg ..)
variable {w : ℝ} (hw : 0 < w)
include hw
section
variable [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
private lemma rate_map (e : (X → K) →+ (Y → K))
    (h : ∀ T, p.val M (e T) ≤ p.val L T) (T : X → K) :
    rate p w M (e T) ≤ rate p w L T :=
  hull_map_le (fun _ => expW_nonneg ..) (fun _ => expW_nonneg ..) e
    (fun _ => (expW_strictMono hw).monotone (h _)) T
private lemma rate_map_mul (e : (X → K) →+ (Y → K)) {a : WithBot ℝ}
    (h : ∀ T, p.val M (e T) ≤ a + p.val L T) (T : X → K) :
    rate p w M (e T) ≤ expW w a * rate p w L T :=
  hull_map_le_mul (fun _ => expW_nonneg ..) (fun _ => expW_nonneg ..) e (expW_nonneg ..)
    (fun _ => ((expW_strictMono hw).monotone (h _)).trans_eq (expW_add ..)) T
private lemma rate_pull {f : Y → X} (hf : M.Local L f) (T : X → K) :
    rate p w M (T ∘ f) ≤ rate p w L T :=
  rate_map p hw ⟨⟨fun T => T ∘ f, rfl⟩, fun _ _ => rfl⟩
    (fun T => p.val_pull_le T hf) T
private lemma rate_tmul (L : Layout S X) (M : Layout S Y) (T U) :
    rate p w (L.prod M) (tmul T U) ≤ expW w (p.val L T) * rate p w M U :=
  rate_map_mul p hw
    ⟨⟨tmul T, funext fun _ => mul_zero _⟩, fun _ _ => funext fun _ => mul_add ..⟩
    (fun U => (p.val_tmul L M T U).le) U
private lemma rate_smul (L : Layout S X) (c : K) (T : X → K) :
    rate p w L (c • T) = expW w (logBot (v c)) * rate p w L T := by
  have h (d : K) (U : X → K) :
      rate p w L (d • U) ≤ expW w (logBot (v d)) * rate p w L U :=
    rate_map_mul p hw ⟨⟨(d • ·), smul_zero _⟩, smul_add _⟩
      (fun U => (p.val_smul L d U).le) U
  by_cases hc : c = 0
  · simp [hc, rate_zero, expW_bot]
  apply le_antisymm (h ..)
  have hh := mul_le_mul_of_nonneg_left (h c⁻¹ (c • T)) (expW_nonneg w (logBot (v c)))
  rwa [inv_smul_smul₀ hc, ← mul_assoc, ← expW_add, ← logBot_mul, ← map_mul,
    mul_inv_cancel₀ hc, map_one, logBot_one, expW_zero, one_mul] at hh
end
private lemma rate_le_rel {r s : Raw K S} (h : r.Rel s) :
    rate p w r.lay r.val ≤ rate p w s.lay s.val := by
  rcases h with ⟨e, he, h⟩ | ⟨hr, -⟩
  · rw [funext h]
    exact rate_pull p hw he _
  · rw [hr, rate_zero]
    exact rate_nonneg ..
private def envelope : Obj K S → ℝ :=
  Quotient.lift (fun r => rate p w r.lay r.val) fun _ _ h =>
    le_antisymm (rate_le_rel p hw h) (rate_le_rel p hw (Raw.Rel.symm h))
private lemma envelope_chip [Finite X] (L : Layout S X) (T) :
    envelope p hw (chip L T) = rate p w L T := rfl
private lemma envelope_nonneg (x) : 0 ≤ envelope p hw x := by
  induction x using Obj.induct
  exact rate_nonneg ..
private lemma envelope_one : envelope p hw 1 = 1 := by
  let L := Layout.subsingle S Unit
  let T : Unit → K := fun _ => 1
  change hull (fun U => expW w (p.val L U)) T = 1
  apply le_antisymm
  · exact (hull_le (fun _ => expW_nonneg ..) _).trans_eq (by rw [p.val_one, expW_zero])
  apply (hull_glb (fun _ => expW_nonneg ..) _).2
  rintro _ ⟨I, _, U, h, rfl⟩
  have he := congrFun h ()
  rw [Finset.sum_apply] at he
  rcases isEmpty_or_nonempty I with he' | hn
  · simp [T] at he
  obtain ⟨i, -, hi⟩ := p.ultra.finset_image_add_of_nonempty
    (fun i => U i ()) Finset.univ_nonempty
  rw [he, show T () = 1 from rfl, map_one] at hi
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => expW_nonneg ..) (Finset.mem_univ i))
  rw [← expW_zero w]
  exact (expW_strictMono hw).monotone
    ((logBot_one.symm.trans_le (logBot_mono zero_le_one hi)).trans (p.entry_le_val ..))
private lemma envelope_bound [Finite X] (L : Layout S X) (T) (t : Obj K S) :
    envelope p hw (chip L T * t) ≤ expW w (p.val L T) * envelope p hw t := by
  induction t using Obj.induct
  exact rate_tmul p hw ..
section
variable {p} {hw} {q : Obj K S →* ℝ} (hq : OrbitCone (envelope p hw) q)
include hq
private lemma q_nonneg (x) : 0 ≤ q x :=
  hq.nonneg (envelope_nonneg p hw) _
private lemma q_upper [Finite X] (L : Layout S X) (T) :
    q (chip L T) ≤ expW w (p.val L T) :=
  hq.bound (map_one q) (envelope_bound p hw L T)
private lemma q_eq_zero [Finite X] (L : Layout S X) (T) :
    q (chip L T) = 0 ↔ T = 0 := by
  constructor
  · intro h
    funext x
    have lower : expW w (logBot (v (T x))) * q 1 ≤ 1 * q (chip L T) := by
      apply hq.coeff_le
      rintro t
      obtain ⟨@⟨Y, _, M, U⟩, rfl⟩ := t.exists_rep
      rw [one_mul, one_mul]
      change _ * rate p w M U ≤ rate p w (L.prod M) (tmul T U)
      rw [← rate_smul p hw]
      exact rate_pull p hw ((M.local_const L x).prod M.local_id) (tmul T U)
    rw [map_one, mul_one, h, one_mul, ← expW_bot w, (expW_strictMono hw).le_iff_le,
      le_bot_iff, logBot_eq_bot, v.eq_zero] at lower
    exact lower
  · rintro rfl
    exact le_antisymm (by simpa [expW_bot] using q_upper hq L 0) (q_nonneg hq _)
private lemma q_smul [Finite X] (L : Layout S X) (c : K) (T) :
    q (chip L (c • T)) = expW w (logBot (v c)) * q (chip L T) := by
  have he (t) : envelope p hw (chip L (c • T) * t) =
      expW w (logBot (v c)) * envelope p hw (chip L T * t) := by
    obtain ⟨@⟨Y, _, M, U⟩, rfl⟩ := t.exists_rep
    change rate p w (L.prod M) (tmul (c • T) U) = _ * rate p w (L.prod M) (tmul T U)
    rw [show tmul (c • T) U = c • tmul T U from funext fun _ => mul_assoc .., rate_smul p hw]
  apply le_antisymm (hq.le_mul fun t => (he t).le)
  rw [← one_mul (q (chip L (c • T)))]
  exact hq.coeff_le fun t => by rw [one_mul, he]
private lemma q_sum [Finite X] (L : Layout S X) {I : Type} [Fintype I] (T : I → X → K) :
    q (chip L (∑ i, T i)) ≤ ∑ i, q (chip L (T i)) := by
  apply hq.le_sum
  intro t
  obtain ⟨@⟨Y, _, M, U⟩, rfl⟩ := t.exists_rep
  change rate p w (L.prod M) (tmul (∑ i, T i) U) ≤ ∑ i, rate p w (L.prod M) (tmul (T i) U)
  rw [show tmul (∑ i, T i) U = ∑ i, tmul (T i) U by ext; simp [Finset.sum_mul]]
  exact hull_sum_le (fun _ => expW_nonneg ..) ..
private lemma q_mono [Fintype X] [Finite Y] {L : Layout S X} {M : Layout S Y} {T U}
    {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    q (chip M U) ≤ q (chip L T) := by
  apply hq.le
  intro t
  obtain ⟨@⟨Z, _, N, V⟩, rfl⟩ := t.exists_rep
  change rate p w (M.prod N) (tmul U V) ≤ rate p w (L.prod N) (tmul T V)
  let e : (X × Z → K) →+ (Y × Z → K) := {
    toFun A yz := ∑ x, A (x, yz.2) * f (x, yz.1)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
  }
  rw [show tmul U V = e (tmul T V) from funext fun (y, z) => by
    rw [tmul_apply, h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..]
  apply rate_map p hw e
  intro A
  have hl : ((M.prod N).prod L).Local (L.prod M) (fun t => (t.2, t.1.1)) :=
    fun _ _ _ h => ⟨h.2, h.1.1⟩
  exact p.val_le_of_pull_contract L (fun t => (t.2, t.1.2)) _
    (fun _ _ _ h => ⟨h.2, h.1.2⟩) (hf.pull hl) (fun _ => hi _) (fun _ => rfl)
private def minorant : FlexPrice S v where
  val L T := scaleBot w (logBot (q (chip L T)))
  ultra := p.ultra
  val_eq_bot := by intros; rw [scaleBot_eq_bot, logBot_eq_bot, q_eq_zero hq]
  val_tmul L M T U := by rw [← mul_chip, map_mul, logBot_mul, scaleBot_add]
  val_smul L c T := by
    rw [q_smul hq, logBot_mul, scaleBot_add, expW, logBot_expBot,
      scaleBot_scaleBot, mul_inv_cancel₀ hw.ne', scaleBot_one]
  mono_kernel hf hi h := scaleBot_mono hw.le (logBot_mono (q_nonneg hq _) (q_mono hq hf hi h))
private lemma expW_minorant [Finite X] (L : Layout S X) (T) :
    expW w ((minorant hq).val L T) = q (chip L T) := by
  simp only [minorant, expW, scaleBot_scaleBot, inv_mul_cancel₀ hw.ne',
    scaleBot_one, expBot_logBot (q_nonneg hq _)]
end
theorem exists_minorant [Finite X] (L : Layout S X) (T : X → K) :
    ∃ m : FlexPrice S v,
      (∀ {Y : Type} [Finite Y] (M : Layout S Y) (U), m.val M U ≤ p.val M U) ∧
      (∀ {Y I : Type} [Finite Y] [Fintype I] (M : Layout S Y) (U : I → Y → K),
        m.val M (∑ i, U i) ≤ soft w (fun i => m.val M (U i))) ∧
      ∀ b : WithBot ℝ, m.val L T < b → ∀ᶠ n : ℕ in atTop,
        ∃ (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → K),
          ∑ i, U i = tpow T n ∧ soft w (fun i => p.val (L.pow n) (U i)) < n • b := by
  have hbound : ∀ x, ∃ C, ∀ t, envelope p hw (x * t) ≤ C * envelope p hw t := by
    intro x
    induction x using Obj.induct with
    | mk r => exact ⟨_, envelope_bound p hw r.lay r.val⟩
  obtain ⟨q, hq, hg⟩ := OrbitCone.extract (envelope_nonneg p hw) (envelope_one ..)
    hbound (chip L T)
  refine ⟨minorant hq, fun M U => ?_, fun M U => ?_, fun b hb => ?_⟩
  · rw [← (expW_strictMono hw).le_iff_le, expW_minorant]
    exact q_upper hq ..
  · rw [← (expW_strictMono hw).le_iff_le, expW_soft hw]
    simp only [expW_minorant]
    exact q_sum hq ..
  rw [← (expW_strictMono hw).lt_iff_lt, expW_minorant] at hb
  filter_upwards [hg _ hb] with n hn
  have he : chip (L.pow n) (tpow T n) = chip L T ^ n := (Raw.of L T).power_obj n
  rw [← expW_nsmul, ← he, envelope_chip, rate, hull] at hn
  obtain ⟨_, ⟨I, _, U, hU, rfl⟩, h⟩ := exists_lt_of_csInf_lt (offers_nonempty ..) hn
  refine ⟨I, inferInstance, U, hU, ?_⟩
  rwa [← (expW_strictMono hw).lt_iff_lt, expW_soft hw]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Scale ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open MeasureTheory
open scoped Classical
lemma width_image_smul (s : Finset Plane) {a : ℝ} (ha : 0 ≤ a) :
    width (s.image (a • ·)) = a * width s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [width]
  rw [width, width, dif_pos hs, dif_pos (hs.image _), mul_left_comm a,
    ← integral_const_mul a]
  simp only [Finset.sup'_image, Finset.mul₀_sup' ha, Function.comp_def, real_inner_smul_right]
end OAI.NumberTheory.Transcendence.Tensor.Flat
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
lemma scaleBot_soft {I : Type*} [Fintype I] {a : ℝ} (ha : 0 < a)
    (w : ℝ) (c : I → WithBot ℝ) :
    scaleBot a (soft w c) = soft (a * w) (fun i => scaleBot a (c i)) := by
  by_cases hw : w = 0
  · rw [hw, mul_zero, soft_zero, soft_zero]
    exact Finset.apply_sup_eq_sup_comp _ (scaleBot_mono ha.le).map_sup (scaleBot_bot a)
  rw [soft, soft, if_neg hw, if_neg (mul_ne_zero ha.ne' hw), scaleBot_scaleBot]
  simp only [scaleBot_scaleBot, mul_inv_rev, inv_mul_cancel_right₀ ha.ne']
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
variable {S K X Y I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Finite Y] [Fintype I] (P : Price W v)
    {L : Layout S X} {s : Finset S}
lemma direct_tags [DecidableEq Y] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {M : Layout S Y} (hM : M.supp ⊆ s)
    {f : I → Y} (hf : ∀ a ∈ s, ∀ i j, M.rel a (f i) (f j) → i = j)
    (T : I → X → K) :
    P.val (L.prod M) (∑ i, tmul (T i) (fun y => if y = f i then 1 else 0)) =
      soft (W s) (fun i => P.val L (T i)) := by
  rw [P.direct hs ((L.supp_prod M).trans (Set.union_subset hL hM))]
  · simp [P.val_tmul, P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rw [← hx.1, ← hy.1]
    exact h.2
lemma val_sum_le_soft (hs : s.Nonempty) (hL : L.supp ⊆ s) (T : I → X → K) :
    P.val L (∑ i, T i) ≤ soft (W s) (fun i => P.val L (T i)) := by
  let M := Layout.shared (Subtype.val : s → S) I
  let f (i : I) : s → I := fun _ => i
  have hM : M.supp ⊆ s :=
    (Layout.supp_pi _).trans (Set.iUnion_subset fun a =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr a.property))
  rw [← P.direct_tags hs hL hM (f := f) (fun a ha i j h => h ⟨a,ha⟩ rfl) T]
  refine (P.val_contract_le L M _).trans_eq' ?_
  congr 1
  funext x
  simp only [Finset.sum_apply, tmul_apply]
  rw [Finset.sum_comm]
  simp
lemma val_label_soft [DecidableEq X] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {f : I → X} (hf : ∀ a ∈ s, ∀ i j, L.rel a (f i) (f j) → i = j) :
    P.val L (∑ i, fun x => if x = f i then 1 else 0) =
      soft (W s) (fun _ : I => 0) := by
  rw [P.direct hs hL]
  · simp [P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rwa [← hx, ← hy]
lemma val_shared_soft [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Fintype X] :
    P.val (Layout.shared f X) (shared I X K) =
      soft (W (Finset.univ.image f)) (fun _ : X => 0) := by
  let g (x : X) : I → X := fun _ => x
  have hd : shared I X K = ∑ x, fun y => if y = g x then 1 else 0 := by
    funext y
    rw [Finset.sum_apply]
    let i : I := Classical.arbitrary I
    rw [Finset.sum_eq_single (y i)]
    · unfold shared
      have : (∀ i j, y i = y j) ↔ y = g (y i) :=
        ⟨fun h => funext (fun _ => h ..),
         fun h i j => (congrFun h i).trans (congrFun h j).symm⟩
      simp only [this]
    · exact fun x _ hx => if_neg (fun h => hx (congrFun h i).symm)
    · simp
  rw [hd]
  apply P.val_label_soft (Finset.univ_nonempty.image f)
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact fun _ _ h => h i rfl
lemma val_wire_soft [DecidableEq S] (a b : S) (X : Type) [Fintype X] :
    P.val (Layout.wire a b X) (wire X K) =
      soft (W {a,b}) (fun _ : X => 0) := by
  have hd : wire X K = ∑ x, fun y => if y = (x,x) then 1 else 0 := by
    funext ⟨y,z⟩
    simp [wire, ite_and, eq_comm]
  rw [hd]
  apply P.val_label_soft (by simp)
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp)))
  · intro c hc x y h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    exact hc.elim h.1 h.2
lemma val_shared [DecidableEq S] [Nonempty I]
    (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.shared f X) (shared I X K) =
      ↑(W (Finset.univ.image f) * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_shared_soft, soft_const, zero_add, Nat.card_eq_fintype_card]
lemma val_wire [DecidableEq S] (a b : S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X K) =
      ↑(W {a,b} * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_wire_soft, soft_const, zero_add, Nat.card_eq_fintype_card]
lemma val_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, P.val L (T i) ≤ b) :
    P.val L (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) :=
  (P.val_sum_le_soft hs hL T).trans (soft_le_add_log_card (P.width_nonneg _ hs) h)
lemma exists_term [Nonempty I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → K) :
    ∃ i, P.val L (∑ j, T j) ≤ P.val L (T i) + ↑(W s * Real.log (Fintype.card I)) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => P.val L (T j)) Finset.univ_nonempty
  exact ⟨i,P.val_sum_le hs hL (fun j => hi j (Finset.mem_univ _))⟩
lemma exists_term_real (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : I → X → K} (hT : ∑ i, T i ≠ 0) :
    ∃ i, T i ≠ 0 ∧ P.real L (∑ j, T j) ≤ P.real L (T i) + W s * Real.log (Fintype.card I) := by
  have : Nonempty I := not_isEmpty_iff.mp fun _ => hT (by simp)
  obtain ⟨i, hi⟩ := P.exists_term hs hL T
  rw [P.val_eq_real _ hT] at hi
  have hn : T i ≠ 0 := fun h => by simp [h] at hi
  exact ⟨i, hn, by rwa [P.val_eq_real _ hn, ← WithBot.coe_add, WithBot.coe_le_coe] at hi⟩
lemma val_add_le (hs : s.Nonempty) (hL : L.supp ⊆ s) (T U : X → K) :
    P.val L (T + U) ≤ max (P.val L T) (P.val L U) + ↑(W s * Real.log 2) := by
  simpa [Fin.sum_univ_succ] using
    P.val_sum_le hs hL (T := ![T,U]) (b := max (P.val L T) (P.val L U))
      (by intro i; fin_cases i <;> simp)
lemma val_le_of_entry_le (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, logBot (v (T x)) ≤ b) :
    P.val L T ≤ b + ↑(W s * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  let E (x : X) := T x • fun y => if y = x then (1 : K) else 0
  have hsum : T = ∑ x, E x := funext fun y => by simp [E]
  rw [hsum, Nat.card_eq_fintype_card]
  refine P.val_sum_le hs hL (fun x => ?_)
  simpa [E, P.val_smul, P.val_delta] using h x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Amp ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField Real
public def toll (s : Finset Plane) : ℝ := Flat.width s * log 2
variable {K X : Type} [Field K] {n : ℕ}
private def count (f : Fin n → Bool) : ℝ := ∑ i, cond (f i) (1 : ℝ) 0
private lemma sum_letters (f : Fin n → Bool) (a d : ℝ) :
    ∑ i, cond (f i) (a + d) a = n * a + count f * d := by
  have h (b : Bool) : cond b (a + d) a = a + cond b 1 0 * d := by cases b <;> simp
  simp_rw [h]
  simp only [Finset.sum_add_distrib, count, Finset.sum_mul, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
section
variable (E Z : X → K)
private def part (P : (Fin n → Bool) → Prop) [DecidablePred P] :
    (Fin n → X) → K :=
  ∑ f, if P f then tpi (fun i => cond (f i) Z E) else 0
public def low (n : ℕ) (θ : ℝ) : (Fin n → X) → K :=
  part E Z (fun f => count f < n * θ)
public def high (n : ℕ) (θ : ℝ) : (Fin n → X) → K :=
  part E Z (fun f => ¬ count f < n * θ)
lemma tpow_split (n : ℕ) (θ : ℝ) :
    tpow (E + Z) n = low E Z n θ + high E Z n θ := by
  unfold low high part
  rw [← Finset.sum_add_distrib]
  funext x
  rw [Finset.sum_apply]
  have h (i : Fin n) : (E + Z) (x i) = ∑ b, cond b Z E (x i) := by simp [add_comm]
  simp_rw [tpow_apply, h, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : count f < n * θ <;> simp [hf]
end
variable {E Z : X → K} {a d : ℝ}
private lemma cost_low {θ : ℝ} {f : Fin n → Bool} (hf : count f < n * θ) (hd : 0 ≤ d) :
    n * a + count f * d ≤ n * (a + θ * d) := by
  rw [mul_add, ← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hf.le hd)
lemma fin_low [NumberField K] (n : ℕ) (θ : ℝ) (v : FinPlace K) (hd : 0 ≤ d)
    (hE : ∀ x, v.abv (E x) ≤ exp a)
    (hZ : ∀ x, v.abv (Z x) ≤ exp (a + d)) (x) :
    v.abv (low E Z n θ x) ≤ exp (n * (a + θ * d)) := by
  rw [low, part, Finset.sum_apply]
  refine abv_sum_le v (fun f _ => ?_)
  split
  · rename_i hf
    refine le_trans ?_ (exp_le_exp.mpr (cost_low hf hd))
    rw [← sum_letters, exp_sum, tpi_apply, map_prod]
    refine Finset.prod_le_prod (fun _ _ => v.abv.nonneg _) (fun i _ => ?_)
    cases f i
    · exact hE _
    · exact hZ _
  · simpa using (exp_pos _).le
variable [Finite X]
private lemma arch_part (w : InfinitePlace K)
    (P : (Fin n → Bool) → Prop) [DecidablePred P]
    (hE : archEu w E ≤ exp a) (hZ : archEu w Z ≤ exp (a + d))
    {r : ℝ} (hr : ∀ f, P f → n * a + count f * d ≤ n * r) :
    archEu w (part E Z P) ≤ exp (n * (r + log 2)) := by
  refine (archEu_sum_le w _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (exp (n * r)) ?_).trans_eq ?_
  · intro f _
    split
    · rename_i hf
      refine le_trans ?_ (exp_le_exp.mpr (hr f hf))
      rw [← sum_letters, exp_sum, archEu_tpi]
      refine Finset.prod_le_prod (fun _ _ => archEu_nonneg ..) (fun i _ => ?_)
      cases f i
      · exact hE
      · exact hZ
    · simpa using (exp_pos _).le
  · rw [add_comm, mul_add, exp_add, exp_nat_mul (log 2), exp_log (by norm_num)]
    simp
lemma arch_low (n : ℕ) (θ : ℝ) (w : InfinitePlace K) (hd : 0 ≤ d)
    (hE : archEu w E ≤ exp a) (hZ : archEu w Z ≤ exp (a + d)) :
    archEu w (low E Z n θ) ≤ exp (n * (a + θ * d + log 2)) :=
  arch_part _ _ hE hZ (fun _ hf => cost_low hf hd)
lemma arch_high (n : ℕ) (θ : ℝ) (w : InfinitePlace K)
    (hE : archEu w E ≤ exp a) (hZ : archEu w Z ≤ exp a) :
    archEu w (high E Z n θ) ≤ exp (n * (a + log 2)) :=
  arch_part (d := 0) _ _ hE (by simpa) (by simp)
lemma val_high (n : ℕ) (θ : ℝ) {s : Finset Plane}
    {H : ColdPrice K} {L : Layout Plane X}
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {p g : ℝ} (hg : 0 ≤ g) (hE : H.val L E ≤ ↑p) (hZ : H.val L Z ≤ ↑(p - g)) :
    H.val (L.pow n) (high E Z n θ) ≤ ↑((n : ℝ) * (p - θ * g + toll s)) := by
  unfold high part
  refine (H.val_sum_le hs ((L.supp_pow n).trans hL)
    (b := ↑((n : ℝ) * (p - θ * g))) ?_).trans_eq ?_
  · intro f
    split
    · rename_i hf
      have h : n * p + count f * (-g) ≤ n * (p - θ * g) := by
        linarith only [mul_le_mul_of_nonneg_right (not_lt.mp hf) hg]
      refine le_trans ?_ (WithBot.coe_le_coe.mpr h)
      rw [← sum_letters, WithBot.coe_sum, Layout.pow, H.val_tpi]
      refine Finset.sum_le_sum (fun i _ => ?_)
      cases f i
      · exact hE
      · exact hZ
    · simp
  · rw [← WithBot.coe_add, WithBot.coe_eq_coe]
    simp [log_pow, toll]
    ring
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Obstruction ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
open Real NumberField Filter Topology
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
variable {K X : Type} [Field K] [Finite X]
  {H : ColdPrice K} {L : Layout Plane X} {S : Finset Plane}
  {T Z : X → K} {r : Place K → ℝ} {h g θ μ : ℝ}
private lemma val_smul_eq (H : ColdPrice K) (L : Layout Plane X)
    {c : K} (hc : c ≠ 0) (T) : H.val L (c • T) = H.val L T := by
  rw [H.val_smul, trivAV_eq_one hc, logBot_one, zero_add]
private lemma val_smul_le (H : ColdPrice K) (L : Layout Plane X)
    (c : K) (T) : H.val L (c • T) ≤ H.val L T := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (val_smul_eq _ _ hc _).le
private lemma val_tpow_eq (n : ℕ) (hp : H.val L T = ↑h) :
    H.val (L.pow n) (tpow T n) = ↑(n * h) := by
  rw [H.val_tpow, hp, ← WithBot.coe_nsmul, nsmul_eq_mul]
private lemma arch_tpow_le (n : ℕ) {w : InfinitePlace K} {a : ℝ} (ha : archEu w T ≤ exp a) :
    archEu w (tpow T n) ≤ exp (n * a) := by
  rw [archEu_tpow, exp_nat_mul]
  exact pow_le_pow_left₀ (archEu_nonneg ..) ha _
private lemma gap_gt (hθ : θ ∈ Set.Ioo 0 1) {b : ℝ} (hb : 0 ≤ b)
    (hg : 2 * b + 1 ≤ θ * g) : b < g :=
  lt_of_mul_lt_mul_left (by
    linarith only [hg, hb, mul_le_mul_of_nonneg_right hθ.2.le hb]) hθ.1.le
private lemma stability (hs : S.Nonempty) (hL : L.supp ⊆ S) (hb : 0 ≤ toll S)
    (hp : H.val L T = ↑h) (hz : H.val L Z ≤ ↑(h - g)) (hg : toll S < g) :
    ↑(h - toll S) ≤ H.val L (T - Z) ∧ H.val L (T - Z) ≤ ↑(h + toll S) := by
  constructor
  · have hbound : ↑(h - toll S) ≤ max (H.val L (T - Z)) (H.val L Z) := by
      have h' := H.val_add_le hs hL (T - Z) Z
      rw [sub_add_cancel, hp] at h'
      apply WithBot.le_of_add_le_add_right (z := ↑(toll S)) (by simp)
      rw [← WithBot.coe_add, sub_add_cancel]
      exact h'
    have hlt : H.val L Z < ↑(h - toll S) :=
      hz.trans_lt (WithBot.coe_lt_coe.mpr (by linarith only [hg]))
    exact (le_max_iff.mp hbound).resolve_right hlt.not_ge
  · rw [sub_eq_add_neg, ← neg_one_smul K Z, WithBot.coe_add]
    refine (H.val_add_le hs hL ..).trans (add_le_add (max_le hp.le ?_) le_rfl)
    exact (val_smul_le ..).trans (hz.trans (WithBot.coe_le_coe.mpr (by linarith only [hg, hb])))
variable [NumberField K]
private structure Pair (H : ColdPrice K) (L : Layout Plane X)
    (T Z : X → K) (r : Place K → ℝ) (h g : ℝ) : Prop where
  price : H.val L T = ↑h
  cheap : H.val L Z ≤ ↑(h - g)
  fin (v : FinPlace K) (x : X) : v.abv ((T - Z) x) ≤ exp (r (.fin v))
  arch (w : InfinitePlace K) : archEu w T ≤ exp (r (.inf w))
private lemma Pair.amplify (p : Pair H L T Z r h g)
    (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (hθ : θ ∈ Set.Ioo 0 1) (hgap : 2 * toll S + 1 ≤ θ * g)
    (hi : ∀ x, IsIntegral ℤ (T x)) (n : ℕ) :
    Pair H (L.pow n) (tpow T n) (high (T - Z) Z n θ)
      (fun v => n * (r v + θ * |r v|)) (n * h) n where
  price := val_tpow_eq n p.price
  arch w := arch_tpow_le n ((p.arch w).trans (exp_le_exp.mpr
    (le_add_of_nonneg_right (mul_nonneg hθ.1.le (abs_nonneg _)))))
  fin v x := by
    have he := tpow_split (T - Z) Z n θ
    rw [sub_add_cancel] at he
    rw [he, add_sub_cancel_right]
    refine fin_low _ _ _ (abs_nonneg _) (p.fin v) (fun y => ?_) _
    rw [show Z y = T y + -((T - Z) y) by simp]
    refine (v.isNonarchimedean ..).trans (max_le ?_ ?_)
    · exact ((FinPlace.isIntegral_iff _).mp (hi y) v).trans
        (one_le_exp_iff.mpr (by linarith only [neg_le_abs (r (.fin v))]))
    · rw [map_neg_eq_map]
      exact (p.fin v y).trans (exp_le_exp.mpr (le_add_of_nonneg_right (abs_nonneg _)))
  cheap := by
    have hb : 0 ≤ toll S := mul_nonneg (H.width_nonneg _ hs) (log_nonneg (by norm_num))
    have hg := gap_gt hθ hb hgap
    have hu := (stability hs hL hb p.price p.cheap hg).2
    have hz : H.val L Z ≤ ↑(h + toll S - g) :=
      p.cheap.trans (WithBot.coe_le_coe.mpr (by linarith only [hb]))
    refine (val_high n θ hs hL (hb.trans hg.le) hu hz).trans (WithBot.coe_le_coe.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n)]
private lemma Pair.endgame (p : Pair H L T Z r h g) (ho : ArchOnly H)
    (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (hθ : θ ∈ Set.Ioo 0 1) (hgap : 2 * toll S + 1 ≤ θ * g)
    {D : ℝ} (hD : 0 ≤ D) (hz : ∀ w, archEu w Z ≤ exp (r (.inf w) + D))
    (hr : HasMean r μ) (hμ : μ + (θ * D + log 2 + 1) < -cost K) : False := by
  have hb : 0 ≤ toll S := mul_nonneg (H.width_nonneg _ hs) (log_nonneg (by norm_num))
  have hg := gap_gt hθ hb hgap
  have hexpensive := (stability hs hL hb p.price p.cheap hg).1
  have hnz : T - Z ≠ 0 := fun e => by simp [e] at hexpensive
  let extra := θ * D + log 2 + 1
  obtain ⟨c, hc, hi, hw⟩ := rescale hnz (hr.add (hasMean_arch extra)) hμ (by
    simpa [Gauge.arch] using p.fin)
  let Y := c • (T - Z)
  have hy : h - toll S ≤ H.real L Y := by
    refine WithBot.coe_le_coe.mp (le_trans ?_ (H.val_le_real L Y))
    rwa [val_smul_eq H L hc]
  apply ho L (T := Y) (smul_ne_zero hc hnz) hi
  intro n
  refine ⟨_, _, (show Y = c • T + (-c) • Z by simp [Y, smul_sub, sub_eq_add_neg]) ▸
    tpow_split (c • T) ((-c) • Z) n θ, ?_, ?_⟩
  · intro w
    have hc' : w c ≤ exp (-(r (.inf w) + extra)) := by simpa [Gauge.arch] using hw w
    have he : archEu w (c • T) ≤ exp (-extra) := by
      rw [archEu_smul]
      refine (mul_le_mul hc' (p.arch w) (archEu_nonneg ..) (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      congr 1
      ring
    have he' : archEu w ((-c) • Z) ≤ exp (-extra + D) := by
      rw [neg_smul, archEu_neg, archEu_smul]
      refine (mul_le_mul hc' (hz w) (archEu_nonneg ..) (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      congr 1
      ring
    exact (arch_low n θ w hD he he').trans_eq (congrArg exp (by dsimp [extra]; ring))
  · refine (val_high n θ hs hL (hb.trans hg.le)
      ((val_smul_le ..).trans p.price.le) ((val_smul_le ..).trans p.cheap)).trans ?_
    exact WithBot.coe_le_coe.mpr
      (mul_le_mul_of_nonneg_left (by linarith only [hy, hgap]) (Nat.cast_nonneg n))
private lemma small (hμ : μ < 0) (x : ℝ) : ∃ t ∈ Set.Ioo (0 : ℝ) 1, μ + t * x < 0 := by
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have ht : Tendsto (fun t => μ + t * x) (𝓝[>] 0) (𝓝 (μ + 0 * x)) :=
    (continuous_const.add (continuous_id'.mul continuous_const)).continuousAt.continuousWithinAt
  rw [zero_mul, add_zero] at ht
  exact (h₁.and (ht.eventually (gt_mem_nhds hμ))).exists
private lemma large {a : ℝ} (ha : 0 < a) (b : ℝ) : ∀ᶠ n : ℕ in atTop, b < n * a :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const ha).eventually_gt_atTop b
omit [Finite X] in
private lemma arch_bound (r : Place K → ℝ) (E Z : X → K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w,
      max (archEu w E) (archEu w Z) ≤ exp (r (.inf w) + D) := by
  obtain ⟨d, hd⟩ := (Set.finite_range fun w =>
    max (archEu w E) (archEu w Z) - r (.inf w)).bddAbove
  refine ⟨max d 0, le_max_right .., fun w => le_trans ?_ (add_one_le_exp _)⟩
  linarith only [hd (Set.mem_range_self w), le_max_left d 0]
private lemma Pair.obstruction (p : Pair H L T Z r h g) (ho : ArchOnly H)
    (hs : S.Nonempty) (hL : L.supp ⊆ S)
    (hθ : θ ∈ Set.Ioo 0 1) (hgap : 2 * toll S + 1 ≤ θ * g)
    (hi : ∀ x, IsIntegral ℤ (T x))
    (hr : HasMean (fun v => r v + θ * |r v|) μ) (hμ : μ < 0) : False := by
  obtain ⟨D, hD, hw⟩ := arch_bound r (T - Z) Z
  obtain ⟨θ', hθ', hμ'⟩ := small hμ (D + log 2)
  obtain ⟨n, hgap', hn⟩ := ((large hθ'.1 (2 * toll S + 1)).and
    (large (neg_pos.mpr hμ') (cost K + log 2 + 1))).exists
  rw [mul_comm _ θ'] at hgap'
  have hD' : 0 ≤ n * (D + log 2) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg hD (log_nonneg (by norm_num)))
  refine (p.amplify hs hL hθ hgap hi n).endgame ho hs ((L.supp_pow n).trans hL)
    hθ' hgap'.le hD' ?_ (hr.const_mul n) (by linarith only [hn])
  intro w
  obtain ⟨he, hz⟩ := max_le_iff.mp (hw w)
  refine (arch_high n θ w he hz).trans (exp_le_exp.mpr ?_)
  linarith only [mul_nonneg (Nat.cast_nonneg n)
    (mul_nonneg hθ.1.le (abs_nonneg (r (.inf w))))]
theorem archOnly_height (ho : ArchOnly H) : H.height := by
  classical
  intro X _ L T hT hi s a δ hδ hfreq
  let r : Place K → ℝ
    | .inf w => log (archEu w T)
    | .fin v => if hv : v ∈ s then a ⟨v, hv⟩ else 0
  have rin (v : s) : r (.fin v) = a v := dif_pos v.property
  have rout (v : FinPlace K) (hv : v ∉ s) : r (.fin v) = 0 := dif_neg hv
  have hr := hasMean_of_support s rout
  simp_rw [rin] at hr
  apply le_of_not_gt
  intro hneg
  obtain ⟨θ, hθ, hsmall⟩ := small hneg (mean fun v => |r v|)
  let S := insert 0 L.finite_supp.toFinset
  have hs : S.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ S := by simp [S]
  let C := Flat.width S * log (Fintype.card s)
  have he : ∀ᶠ n : ℕ in atTop, 2 * toll S + 1 ≤ θ * (n * δ - C) := by
    filter_upwards [large (mul_pos hθ.1 hδ) (2 * toll S + 1 + θ * C)] with n hn
    linarith only [hn]
  obtain ⟨n, ha, hgap, hn⟩ := (hfreq.and_eventually (he.and (eventually_gt_atTop 0))).exists
  have hL' := (L.supp_pow n).trans hL
  have hi' (x) : IsIntegral ℤ (tpow T n x) :=
    IsIntegral.prod _ (fun i _ => hi (x i))
  choose Z hz hf using ha
  obtain ⟨d, hd⟩ := glue (Z := Z) (r := fun v => n * r (.fin v))
    (fun v hv => by rw [rout v hv, mul_zero]) hi' (by simpa only [rin])
  have p : Pair H (L.pow n) (tpow T n) (∑ v, d v • Z v)
      (fun v => n * r v) (n * H.real L T) (n * δ - C) := by
    refine ⟨val_tpow_eq n (H.val_eq_real L hT), ?_, hd, ?_⟩
    · refine (H.val_sum_le hs hL' (fun v => (val_smul_le ..).trans (hz v))).trans_eq ?_
      rw [← WithBot.coe_add, WithBot.coe_eq_coe]
      dsimp only [C]
      ring
    · exact fun w => arch_tpow_le n (exp_log (archEu_pos w hT)).symm.le
  have hr' := hr.add (hr.light.abs.hasMean.const_mul θ)
  refine p.obstruction ho hs hL' hθ hgap hi' ?_
    (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn) hsmall)
  have heq : (fun v => n * r v + θ * |n * r v|) = (fun v => n * (r v + θ * |r v|)) := by
    funext v
    rw [abs_mul, Nat.abs_cast]
    ring
  rw [heq]
  exact hr'.const_mul n
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Limit ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor Filter Topology
variable {A : Type} [Field A] {I : Type*} {F : I → Type} [∀ i, Field (F i)]
public structure Model (l : Filter I) (φ : ∀ i, A → F i) : Prop where
  zero : ∀ᶠ i in l, φ i 0 = 0
  one : ∀ᶠ i in l, φ i 1 = 1
  add (x y : A) : ∀ᶠ i in l, φ i (x + y) = φ i x + φ i y
  mul (x y : A) : ∀ᶠ i in l, φ i (x * y) = φ i x * φ i y
variable {l : Filter I} {φ : ∀ i, A → F i}
variable {S X Y : Type} {W : Finset S → ℝ}
namespace Model
variable (m : Model l φ)
include m
lemma sum {J : Type*} (s : Finset J) (f : J → A) :
    ∀ᶠ i in l, φ i (∑ j ∈ s, f j) = ∑ j ∈ s, φ i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.zero
  | insert a s ha ih =>
    filter_upwards [ih, m.add (f a) (∑ j ∈ s, f j)] with i hi h
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h, hi]
lemma prod {J : Type*} (s : Finset J) (f : J → A) :
    ∀ᶠ i in l, φ i (∏ j ∈ s, f j) = ∏ j ∈ s, φ i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.one
  | insert a s ha ih =>
    filter_upwards [ih, m.mul (f a) (∏ j ∈ s, f j)] with i hi h
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h, hi]
lemma eq_zero (x : A) : ∀ᶠ i in l, φ i x = 0 ↔ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using m.zero
  filter_upwards [m.mul x x⁻¹, m.one] with i h h1
  rw [mul_inv_cancel₀ hx, h1] at h
  exact iff_of_false (left_ne_zero_of_mul_eq_one h.symm) hx
lemma comp_zero : ∀ᶠ i in l, φ i ∘ (0 : X → A) = 0 :=
  m.zero.mono fun _ h => funext fun _ => h
lemma pure [Finite X] {L : Layout S X} {T : X → A} (h : L.Pure T) :
    ∀ᶠ i in l, L.Pure (φ i ∘ T) := by
  obtain ⟨s, c, f, hf, h⟩ := h
  have eqn (x : X) : ∀ᶠ i in l, φ i (T x) = φ i c * ∏ a ∈ s, φ i (f a x) := by
    filter_upwards [m.mul c (∏ a ∈ s, f a x), m.prod s (fun a => f a x)] with i h₁ h₂
    rw [h, h₁, h₂]
  filter_upwards [eventually_all.mpr eqn] with i hi
  exact ⟨s, φ i c, fun a x => φ i (f a x),
    fun a x y e => congrArg (φ i) (hf a x y e), hi⟩
lemma transfer [Fintype X] [Finite Y] {T : X → A} {U : Y → A} {f : X × Y → A}
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    ∀ᶠ i in l, ∀ y, φ i (U y) = ∑ x, φ i (T x) * φ i (f (x, y)) := by
  rw [eventually_all]
  intro y
  filter_upwards [m.sum Finset.univ (fun x => T x * f (x, y)),
    eventually_all.mpr fun x => m.mul (T x) (f (x, y))] with i h₁ h₂
  simp only [h, h₁, h₂]
end Model
public def Tracks (l : Filter I) (φ : ∀ i, A → F i)
    (w : ∀ i, AbsoluteValue (F i) ℝ) (v : AbsoluteValue A ℝ) : Prop :=
  ∀ x, ∀ᶠ i in l, w i (φ i x) = v x
variable {v : AbsoluteValue A ℝ} {w : ∀ i, AbsoluteValue (F i) ℝ}
lemma Tracks.all (h : Tracks l φ w v) [Finite X] (T : X → A) :
    ∀ᶠ i in l, ∀ x, w i (φ i (T x)) = v (T x) :=
  eventually_all.mpr fun x => h (T x)
namespace Model
lemma tracks_triv (m : Model l φ) :
    Tracks l φ (fun _ => trivAV _) (trivAV A) := by
  intro x
  filter_upwards [m.eq_zero x] with i h
  rw [trivAV_apply, trivAV_apply]
  classical
  exact if_congr h rfl rfl
lemma track_of_stable [l.NeBot] (m : Model l φ)
    (h : ∀ x, ∃ a, ∀ᶠ i in l, w i (φ i x) = a) :
    ∃ v, Tracks l φ w v := by
  choose f hf using h
  refine ⟨⟨⟨f, ?_⟩, ?_, ?_, ?_⟩, hf⟩
  · intro x y
    obtain ⟨i, hx, hy, hxy, e⟩ := ((hf x).and ((hf y).and ((hf (x*y)).and (m.mul x y)))).exists
    rw [← hxy, ← hx, ← hy, e, map_mul]
  · intro x
    obtain ⟨i, hi⟩ := (hf x).exists
    change 0 ≤ f x
    rw [← hi]
    exact (w i).nonneg _
  · intro x
    obtain ⟨i, hi, e⟩ := ((hf x).and (m.eq_zero x)).exists
    change f x = 0 ↔ _
    rw [← hi, (w i).eq_zero, e]
  · intro x y
    obtain ⟨i, hx, hy, hxy, e⟩ := ((hf x).and ((hf y).and ((hf (x+y)).and (m.add x y)))).exists
    change f (x + y) ≤ f x + f y
    rw [← hxy, ← hx, ← hy, e]
    exact (w i).add_le _ _
public def flexPrice [l.NeBot] (m : Model l φ) (tr : Tracks l φ w v)
    (P : ∀ i, FlexPrice S (w i))
    (p : ∀ {X : Type} [Finite X], Layout S X → (X → A) → WithBot ℝ)
    (hp : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → A),
      Tendsto (fun i => (P i).val L (φ i ∘ T)) l (𝓝 (p L T))) :
    FlexPrice S v where
  val := p
  ultra x y := by
    obtain ⟨i, hx, hy, hxy, e⟩ := ((tr x).and ((tr y).and ((tr (x+y)).and (m.add x y)))).exists
    rw [← hxy, ← hx, ← hy, e]
    exact (P i).ultra _ _
  val_eq_bot := by
    intro X _ L T
    constructor
    · intro hb
      funext x
      have h : logBot (v (T x)) ≤ p L T := by
        refine ge_of_tendsto (hp L T) ?_
        filter_upwards [tr (T x)] with i hi
        rw [← hi]
        exact (P i).entry_le_val L (φ i ∘ T) x
      simpa [hb, logBot] using h
    · rintro rfl
      exact tendsto_nhds_unique_of_eventuallyEq (hp L 0) tendsto_const_nhds
        (m.comp_zero.mono fun i hi => (P i).val_eq_bot.mpr hi)
  val_tmul := by
    intro X Y _ _ L M T U
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).add (hp M U)) ?_
    filter_upwards [eventually_all.mpr fun z : X × Y => m.mul (T z.1) (U z.2)] with i hi
    have he : φ i ∘ tmul T U = tmul (φ i ∘ T) (φ i ∘ U) := funext hi
    rw [he, (P i).val_tmul]
  val_smul L c T := by
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).const_add _) ?_
    filter_upwards [tr c, eventually_all.mpr fun x => m.mul c (T x)] with i hi h
    have he : φ i ∘ (c • T) = φ i c • (φ i ∘ T) := funext h
    rw [he, (P i).val_smul, hi]
  mono_kernel := by
    intro X Y _ _ L M T U f hf hv h
    refine le_of_tendsto_of_tendsto (hp M U) (hp L T) ?_
    filter_upwards [m.pure hf, tr.all f, m.transfer h] with i hi htr h'
    exact (P i).mono_kernel hi (fun z => (htr z).le.trans (hv z)) h'
end Model
public def Converges (l : Filter I) (φ : ∀ i, A → F i)
    (P : ∀ i, FlexPrice S (w i)) (Q : FlexPrice S v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → A),
    Tendsto (fun i => (P i).val L (φ i ∘ T)) l (𝓝 (Q.val L T))
lemma Converges.real {P : ∀ i, FlexPrice S (w i)} {Q : FlexPrice S v}
    (h : Converges l φ P Q) (m : Model l φ)
    [Finite X] (L : Layout S X) (T : X → A) :
    Tendsto (fun i => (P i).real L (φ i ∘ T)) l (𝓝 (Q.real L T)) := by
  rcases eq_or_ne T 0 with rfl | hn
  · refine tendsto_const_nhds.congr' ((m.comp_zero (X := X)).mono fun i hi => ?_)
    simp [hi]
  rw [WithBot.isEmbedding_coe.tendsto_nhds_iff, ← Q.val_eq_real _ hn]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  refine (h L T).congr' ((m.eq_zero (T x)).mono fun i hi => (P i).val_eq_real _ ?_)
  exact Function.ne_iff.mpr ⟨x, hi.not.mpr hx⟩
namespace Model
theorem price_limit [Nonempty S] {u : Ultrafilter I} (m : Model u φ)
    (tr : Tracks u φ w v) (P : ∀ i, Price W (w i)) :
    ∃ Q : Price W v, Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  classical
  let p {X : Type} [Finite X] (L : Layout S X) (T : X → A) :=
    limUnder u fun i => (P i).val L (φ i ∘ T)
  have hp {X : Type} [Finite X] (L : Layout S X) (T : X → A) :
      Tendsto (fun i => (P i).val L (φ i ∘ T)) u (𝓝 (p L T)) := by
    apply tendsto_nhds_limUnder
    let s := insert (Classical.arbitrary S) L.finite_supp.toFinset
    have hs : s.Nonempty := Finset.insert_nonempty ..
    have hL : L.supp ⊆ s := by simp [s]
    obtain ⟨b, hb⟩ := (Set.finite_range (fun x => logBot (v (T x)))).bddAbove
    let B := b + ↑(W s * Real.log (Nat.card X))
    let g i := (P i).val L (φ i ∘ T)
    have he : ∀ᶠ i in u, g i ∈ Set.Icc ⊥ B := by
      filter_upwards [tr.all T] with i hi
      exact ⟨bot_le, (P i).val_le_of_entry_le hs hL (fun x =>
        hb ⟨x, congrArg logBot (hi x).symm⟩)⟩
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map g)
      (le_principal_iff.mpr he)
    exact ⟨a, ha⟩
  obtain ⟨i₀, _⟩ := (u : Filter I).eventually_true.exists
  refine ⟨{
    toFlexPrice := m.flexPrice tr (fun i => (P i).toFlexPrice) p hp
    width_nonneg := (P i₀).width_nonneg
    width_singleton := (P i₀).width_singleton
    direct := ?_
  }, hp⟩
  intro X J _ _ s L T hs hL hT
  have hc := continuous_soft (I := J) ((P i₀).width_nonneg _ hs)
  refine tendsto_nhds_unique_of_eventuallyEq (hp L (∑ j, T j))
    ((hc.tendsto _).comp (tendsto_pi_nhds.mpr fun j => hp L (T j))) ?_
  filter_upwards [m.zero, eventually_all.mpr fun x => m.sum Finset.univ (fun j => T j x)]
    with i hi hsum
  have he : φ i ∘ (∑ j, T j) = ∑ j, φ i ∘ T j := funext fun x => by simp [hsum]
  rw [he]
  exact (P i).direct hs hL (fun a ha j k x y h hx hy =>
    hT a ha j k x y h (fun e => hx (by simp [e, hi])) (fun e => hy (by simp [e, hi])))
theorem cold_limit {u : Ultrafilter I} (m : Model u φ) (P : ∀ i, ColdPrice (F i)) :
    ∃ Q : ColdPrice A, Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  obtain ⟨Q, hQ⟩ := m.price_limit m.tracks_triv fun i => (P i).toPrice
  refine ⟨⟨Q, ?_⟩, hQ⟩
  intro X _ L T a ha
  exact tendsto_nhds_unique_of_eventuallyEq (hQ _ T)
    (((continuous_scaleBot ha).tendsto _).comp (hQ L T))
    (.of_forall fun i => (P i).hom _ _ ha)
end Model
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Descent ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
variable {K F X : Type} [Field K] [NumberField K] [Field F] [NumberField F]
namespace Price
private def logArch (T : X → K) : Place K → ℝ
  | .inf v => Real.log (archEu v T)
  | .fin _ => 0
private lemma finite_arch (T : X → K) : Function.HasFiniteSupport (logArch T) :=
  (Set.finite_range Place.inf).subset (by
    rintro (_ | _) h
    · exact ⟨_, rfl⟩
    · exact (h rfl).elim)
private lemma arch_eq (T : X → K) :
    arch T = ∑ᶠ v, v.weight * logArch T v := by
  have hf : Function.HasFiniteSupport (fun v => v.weight * logArch T v) :=
    (finite_arch T).mul_right Place.weight
  rw [Place.finsum_split hf]
  simp [logArch, arch]
lemma arch_map (i : K →+* F) (T : X → K) : arch (i ∘ T) = arch T := by
  rw [arch_eq, arch_eq, ← Place.weighted_comap i (finite_arch T)]
  exact finsum_congr fun w => by cases w <;> rfl
end Price
namespace ColdPrice
variable [Finite X] {A : Type} [Field A]
private lemma weight_above (i : K →+* F) (v : FinPlace K) :
    ∑ w : FinPlace.Above i v, w.val.place.weight = v.place.weight := by
  rw [← Place.sum_weight_above i v.place, ← (FinPlace.aboveEquiv i v).sum_comp]
  rfl
theorem ProductFormulaAt.from_subfield {H : ColdPrice A} {j : F →+* A}
    (h : H.ProductFormulaAt j) (i : K →+* F) (L : Layout Plane X) {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (FinPlace K)) {t : ℝ} (ht : 0 < t) :
    ∃ P : s → (Σ w, Sample H j t w),
      (∀ v : s, ∀ x : K, (P v).2.av (j (i x)) = v.val.abv x ^ t) ∧
      0 ≤ (∑ v : s, v.val.place.weight *
        ((P v).2.price.real L (j ∘ i ∘ T) - H.real L (j ∘ i ∘ T))) + t * Price.arch T := by
  have hinj : Function.Injective
      (fun k : (Σ v : s, FinPlace.Above i v) => k.2.val) := by
    rintro ⟨v, w⟩ ⟨v', w'⟩ (e : w.val = w'.val)
    have ev : v = v' := Subtype.ext (by rw [← w.property, ← w'.property, e])
    subst v'
    cases Subtype.ext e
    rfl
  have hn' : i ∘ T ≠ 0 := by simpa [funext_iff] using hn
  have hi' : ∀ x, IsIntegral ℤ ((i ∘ T) x) := fun x =>
    (hi x).map_of_comp_eq (.id ℤ) i (Subsingleton.elim ..)
  obtain ⟨P, hP⟩ := h.query L hn' hi' hinj ht
  rw [Price.arch_map, Fintype.sum_sigma] at hP
  choose w hw using fun v : s => Finite.exists_max (fun w =>
    (P ⟨v, w⟩).price.real L (j ∘ i ∘ T))
  refine ⟨fun v => ⟨_, P ⟨v, w v⟩⟩, fun v x => ?_, ?_⟩
  · refine ((P ⟨v, w v⟩).av_map _).trans ?_
    change (w v).val.abv (i x) ^ t = _
    rw [← FinPlace.abv_comap, (w v).property]
  · refine hP.trans (add_le_add (Finset.sum_le_sum fun v _ => ?_) le_rfl)
    rw [← weight_above i v, Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (sub_le_sub (hw v z) le_rfl) z.val.place.weight_pos.le
end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence Tensor Arith Filter Topology IntermediateField
variable {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
namespace Tower
variable {I : Type} {F : I → Type} [∀ i, Field (F i)]
public def Grows (u : Ultrafilter I) (φ : ∀ i, A → F i) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (j : K →+* A),
    ∀ᶠ i in u, ∃ e : K →+* F i, φ i ∘ j = e
variable {u : Ultrafilter I} {φ : ∀ i, A → F i}
lemma in_number_field (x y : A) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* A) (a b : K),
      x = j a ∧ y = j b := by
  let K := adjoin ℚ ({x, y} : Set A)
  have : FiniteDimensional ℚ K :=
    finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  exact ⟨K, inferInstance, .mk, K.val.toRingHom,
    ⟨x, subset_adjoin _ _ (by simp)⟩, ⟨y, subset_adjoin _ _ (by simp)⟩, rfl, rfl⟩
lemma Grows.model (g : Grows u φ) : Model u φ := by
  have aux (x y : A) : ∀ᶠ i in u,
      φ i 0 = 0 ∧ φ i 1 = 1 ∧
      φ i (x+y) = φ i x + φ i y ∧ φ i (x*y) = φ i x * φ i y := by
    obtain ⟨K, _, _, j, a, b, rfl, rfl⟩ := in_number_field x y
    filter_upwards [g j] with i ⟨e, h⟩
    have h' (z : K) : φ i (j z) = e z := congrFun h z
    rw [← map_zero j, ← map_one j, ← map_add j, ← map_mul j]
    simp only [h']
    simp
  exact ⟨(aux 0 0).mono fun _ => And.left,
    (aux 0 0).mono fun _ h => h.2.1,
    fun x y => (aux x y).mono fun _ h => h.2.2.1,
    fun x y => (aux x y).mono fun _ h => h.2.2.2⟩
variable {K : Type} [Field K] [NumberField K]
lemma finite_range (x : K) :
    (Set.range (fun v : Place K => v.abv x)).Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact (Set.finite_singleton 0).subset (by rintro _ ⟨v, rfl⟩; simp)
  have hs := eventually_cofinite.mp (Place.eventually_one hx)
  apply ((hs.image (fun v => v.abv x)).insert 1).subset
  rintro _ ⟨v, rfl⟩
  exact (eq_or_ne (v.abv x) 1).imp id (fun h => ⟨v, h, rfl⟩)
variable [∀ i, NumberField (F i)]
lemma Grows.stable (g : Grows u φ) (w : ∀ i, FinPlace (F i)) (x : A) :
    ∃ b, ∀ᶠ i in u, (w i).abv (φ i x) = b := by
  obtain ⟨E, _, _, j, a, _, rfl, _⟩ := in_number_field x 0
  let s := Set.range (fun v : Place E => v.abv a)
  have : Finite s := (finite_range a).to_subtype
  have h : ∀ᶠ i in u, ∃ b : s, (w i).abv (φ i (j a)) = b := by
    filter_upwards [g j] with i ⟨e, h⟩
    rw [show φ i (j a) = e a from congrFun h a, ← FinPlace.abv_comap]
    exact ⟨⟨_, Place.fin _, rfl⟩, rfl⟩
  obtain ⟨b, hb⟩ := frequently_exists.mp h.frequently
  exact ⟨b, Ultrafilter.frequently_iff_eventually.mp hb⟩
public abbrev Local (p : ColdPrice K) (t : ℝ) :=
  Σ w, p.Sample (.id K) t w
lemma local_nonempty (p : ColdPrice K) (hp : p.ProductFormulaAt (.id K)) {t : ℝ} (ht : 0 < t) :
    Nonempty (Local p t) := by
  obtain ⟨w, h⟩ := Place.base_surjective (K := K) (some ⟨2, Nat.prime_two⟩)
  cases w with
  | inf => cases h
  | fin w => exact ⟨⟨w, (hp.sample_nonempty ht w).some⟩⟩
variable {p : ∀ i, ColdPrice (F i)} {H : ColdPrice A} {j : K →+* A} {t : ℝ}
lemma Grows.sample (g : Grows u φ)
    (hH : Converges u φ (fun i => (p i).toFlexPrice) H.toFlexPrice)
    (P : ∀ i, Local (p i) t) {v : FinPlace K}
    (hv : ∀ᶠ i in u, ∀ x : K, (P i).2.av (φ i (j x)) = v.abv x ^ t) :
    ∃ Q : H.Sample j t v,
      Converges u φ (fun i => (P i).2.price.toFlexPrice) Q.price.toFlexPrice := by
  obtain ⟨av, tr⟩ : ∃ av, Tracks u φ (fun i => (P i).2.av) av := by
    apply g.model.track_of_stable
    intro x
    obtain ⟨b, hb⟩ := g.stable (fun i => (P i).1) x
    refine ⟨b ^ t, hb.mono fun i hi => ?_⟩
    exact ((P i).2.av_map _).trans (congrArg (· ^ t) hi)
  obtain ⟨Q, hQ⟩ := g.model.price_limit tr fun i => (P i).2.price
  refine ⟨⟨av, Q, ?_, ?_⟩, hQ⟩
  · intro x
    obtain ⟨i, hi, h⟩ := (hv.and (tr (j x))).exists
    exact h.symm.trans (hi x)
  · intro X _ L T h
    refine le_of_tendsto_of_tendsto (hQ L T) (hH L T) ?_
    filter_upwards [tr.all T] with i hi
    exact (P i).2.upper L fun x => (hi x).le.trans (h x)
lemma Grows.pf (g : Grows u φ)
    (h : ∀ i, ∃ q : ColdPrice (F i), q.ProductFormulaAt (.id _)) :
    ∃ q : ColdPrice A, q.ProductFormula := by
  choose p hp using h
  obtain ⟨H, hH⟩ := g.model.cold_limit p
  refine ⟨H, ?_⟩
  intro K _ _ j X _ L T hn hi s t ht
  have stage : ∀ᶠ i in u, ∃ P : s → Local (p i) t,
      (∀ v : s, ∀ x, (P v).2.av ((φ i ∘ j) x) = v.val.abv x ^ t) ∧
      0 ≤ (∑ v : s, v.val.place.weight *
        ((P v).2.price.real L (φ i ∘ j ∘ T) - (p i).real L (φ i ∘ j ∘ T))) + t * arch T := by
    filter_upwards [g j] with i ⟨e, he⟩
    rw [← Function.comp_assoc, he]
    exact ColdPrice.ProductFormulaAt.from_subfield (hp i) e L hn hi s ht
  obtain ⟨B, hB, h⟩ := eventually_iff_exists_mem.mp stage
  have : ∀ i, Nonempty (Local (p i) t) := fun i => local_nonempty (p i) (hp i) ht
  choose! P hP using h
  choose Q hQ using fun v : s =>
    g.sample hH (fun i => P i v) (v := v.val) (j := j)
      (mem_of_superset hB fun i hi => (hP i hi).1 v)
  exact ⟨Q, ge_of_tendsto ((tendsto_finsetSum _ fun v _ =>
    ((Converges.real (hQ v) g.model L _).sub (hH.real g.model L _)).const_mul _).add_const _)
    (mem_of_superset hB fun i hi => (hP i hi).2)⟩
end Tower
namespace Tower
open scoped Classical
public structure Stage where
  field : IntermediateField ℚ ℂ
  [fd : FiniteDimensional ℚ field]
  mem : Complex.I ∈ field
local instance _inst_stage_fd (s : Stage) : FiniteDimensional ℚ s.field := s.fd
public instance : Nonempty Stage := by
  have hI : IsIntegral ℚ Complex.I := ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 two_ne_zero, by simp⟩
  have := adjoin.finiteDimensional hI
  exact ⟨⟨ℚ⟮Complex.I⟯, mem_adjoin_simple_self _ _⟩⟩
public instance : Preorder Stage := Preorder.lift Stage.field
public def Stage.enlarge (s : Stage) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] : Stage :=
  ⟨s.field ⊔ E, (le_sup_left : s.field ≤ s.field ⊔ E) s.mem⟩
public instance : IsDirectedOrder Stage :=
  ⟨fun s t => ⟨s.enlarge t.field,
    (le_sup_left : s.field ≤ s.field ⊔ t.field),
    (le_sup_right : t.field ≤ s.field ⊔ t.field)⟩⟩
public def project (σ : A →+* ℂ) (s : Stage) (x : A) : s.field.toSubfield :=
  if h : σ x ∈ s.field then ⟨σ x, h⟩ else 0
omit [CharZero A] [Algebra.IsAlgebraic ℚ A] in
lemma grows_project (σ : A →+* ℂ) : Grows (Ultrafilter.of atTop) (project σ) := by
  intro K _ _ j
  let f := (σ.comp j).toRatAlgHom
  have := f.equivFieldRange.toLinearEquiv.finiteDimensional
  let s₀ := (Classical.arbitrary Stage).enlarge f.fieldRange
  filter_upwards [(eventually_ge_atTop s₀).filter_mono (Ultrafilter.of_le _)] with s hs
  have hr : f.fieldRange ≤ s₀.field := le_sup_right
  have h (x : K) : σ (j x) ∈ s.field :=
    (hr.trans hs) (show f x ∈ f.fieldRange from ⟨x, rfl⟩)
  exact ⟨(σ.comp j).codRestrict _ h, funext fun x => dif_pos (h x)⟩
public instance (s : Stage) : NumberField s.field.toSubfield :=
  @NumberField.mk _ _ _ s.fd
end Tower
open Tower
theorem LocalProductFormula.global (h : LocalProductFormula) : ∃ H : ColdPrice A, H.ProductFormula := by
  let σ : A →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact Grows.pf (grows_project σ.toRingHom) fun s => h _ s.mem
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.FlexTopology ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Set Topology
variable {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
public def pointwise (P : FlexPrice S v) (T : Raw K S) : WithBot ℝ := P.val T.lay T.val
public instance : TopologicalSpace (FlexPrice S v) :=
  .induced pointwise inferInstance
lemma isEmbedding_pointwise : IsEmbedding (pointwise (S := S) (v := v)) :=
  ⟨⟨rfl⟩, by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    suffices @f = @g by cases this; rfl
    funext X _ L T
    exact congrFun h (.of L T)⟩
public instance : T2Space (FlexPrice S v) :=
  isEmbedding_pointwise.t2Space
lemma continuous_val [Finite X] (L : Layout S X) (T : X → K) :
    Continuous (fun P : FlexPrice S v => P.val L T) :=
  (continuous_apply (.of L T)).comp isEmbedding_pointwise.continuous
lemma continuous_of_val {Y : Type*} [TopologicalSpace Y] {p : Y → FlexPrice S v}
    (h : ∀ {X : Type} [Finite X] (L : Layout S X) T, Continuous fun y => (p y).val L T) :
    Continuous p :=
  isEmbedding_pointwise.continuous_iff.2 (continuous_pi fun _ => h _ _)
lemma continuous_real [Finite X] (L : Layout S X) (T : X → K) :
    Continuous (fun P : FlexPrice S v => P.real L T) := by
  by_cases h : T = 0
  · exact continuous_const.congr (f := fun _ => (⊥ : WithBot ℝ).unbotD 0)
      (fun P => congrArg (WithBot.unbotD 0) (P.val_eq_bot.2 h).symm)
  exact (WithBot.continuousOn_unbotD 0).comp_continuous
    (continuous_val L T) fun P => mt P.val_eq_bot.1 h
open Filter
lemma isClosedEmbedding_pointwise :
    IsClosedEmbedding (pointwise (S := S) (v := v)) where
  toIsEmbedding := isEmbedding_pointwise
  isClosed_range := by
    refine isClosed_iff_frequently.mpr fun y hy => ?_
    let l := comap (pointwise (v := v)) (𝓝 y)
    have : l.NeBot := comap_neBot_iff_frequently.2 hy
    have t : Tendsto pointwise l (𝓝 y) := tendsto_comap
    have m : Price.Model l (fun _ => @id K) := by constructor <;> simp
    exact ⟨m.flexPrice (w := fun _ => v) (fun _ => .of_forall fun _ => rfl) id
      (fun L T => y (.of L T))
      (fun L T => tendsto_pi_nhds.mp t (.of L T)), rfl⟩
lemma isCompact_of_bddAbove {C : Set (FlexPrice S v)} (hc : IsClosed C)
    (h : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → K),
      ∃ z, ∀ p ∈ C, p.val L T ≤ z) :
    IsCompact C := by
  choose hi bdd using fun T : Raw K S => h T.lay T.val
  exact (isClosedEmbedding_pointwise.isCompact_preimage
    (isCompact_univ_pi fun T => isCompact_Icc (a := ⊥) (b := hi T))).of_isClosed_subset hc
      (fun p hp T _ => ⟨bot_le, bdd T p hp⟩)
end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Cost ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
variable {S K X : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) [Finite X]
public def cost (V : View S X) (T : X → K) : WithBot ℝ :=
  p.val V.layout (V.expand T)
public def center [Zero S] (V : View S X) : ℝ :=
  (p.cost V.center 1).unbotD 0
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Statement ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open NumberField OAI.NumberTheory.Transcendence.Tensor
public abbrev Bits.Idx (X : Type) (n : ℕ) (Bit : Type) (p : Params) :=
  X × Fin n × Bit × Fin p.B
public structure Bits {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (p : Params)
    (C u : ℕ) {E : Type} [Finite E] (V : View Plane E) (n : ℕ)
    {X : Type} [Fintype X] (x : X → Fin n → E → 𝓞 K) (U : X → Cell) where
  Fresh : Type
  [finite : Finite Fresh]
  [nonempty : Nonempty Fresh]
  fresh : View Plane Fresh
  freshPlus : View Plane Fresh
  Bit : Type
  [fintype : Fintype Bit]
  bit : X → Fin n → Bit → E × Fresh → 𝓞 K
  c : Bit → 𝓞 K
  card_le : Fintype.card Bit ≤ p.B ^ 3
  rep (a j e) : ∑ b, c b * bit a j b e = x a j e.1
  c_width (b) : WidthLE (c b) ((p.B : ℝ) ^ 2)
  bit_idem (a j b e) : bit a j b e = 0 ∨ bit a j b e = 1
  bit_held (a j b) : (V.prod fresh).center.HoldsOn (U a) (bit a j b)
  pad : X → Fin n → Bit → Fin p.B → E × Fresh → 𝓞 K
  pad_width (a j b i e) : WidthLE (pad a j b i e) ((p.B : ℝ) ^ 2)
  pad_held (a j b i) : (V.prod fresh).center.HoldsOn (U a) (pad a j b i)
  pad_at (a j b i) : (V.prod freshPlus).center.Has (p.V • axis) (pad a j b i)
  low : Bits.Idx X n Bit p → Low Q (E × Fresh)
  lowOK : LowOK (V.prod fresh) n low (p.m * (u : ℝ) ^ 10)
    ((p.m : ℝ) ^ (100 * (C + 1)))
  low_x (a j b i e) :
    (low (a, j, b, i)).x e = Q.β p.r * bit a j b e + pad a j b i e
  low_width (k e) : WidthLE ((low k).x e) ((p.B : ℝ) ^ 2 + p.r * Q.c)
  eta_le : p.r * Q.c ≤ (p.B : ℝ) ^ 402
  low_cell (k) : (low k).cell = U k.1
  low_v (k) : (low k).v = p.V
  cover (l : ℝ) (hl : 1 / (u : ℝ) ≤ l) (hl' : l ≤ u) :
    ∃ i, ∀ s : ℝ, p.a / 4 ≤ s → s ≤ 8 * p.b →
      (∀ a j b, l * s ∈ interior (low (a, j, b, i)).S.carrier) ∧ 1 < p.V * s
  withLows_eq : (V.prod fresh).withLows low = V.prod freshPlus
  price (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) :
    J.center freshPlus = H.center fresh + charge low
public noncomputable instance _inst_bits_fin {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {p : Params} {C u : ℕ} {E : Type} [Finite E] {V : View Plane E} {n : ℕ} {X : Type} [Fintype X] {x : X → Fin n → E → 𝓞 K} {U : X → Cell} (b : Bits Q p C u V n x U) : Finite b.Fresh := b.finite
public noncomputable instance _inst_bits_ne {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {p : Params} {C u : ℕ} {E : Type} [Finite E] {V : View Plane E} {n : ℕ} {X : Type} [Fintype X] {x : X → Fin n → E → 𝓞 K} {U : X → Cell} (b : Bits Q p C u V n x U) : Nonempty b.Fresh := b.nonempty
public noncomputable instance _inst_bits_ft {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {p : Params} {C u : ℕ} {E : Type} [Finite E] {V : View Plane E} {n : ℕ} {X : Type} [Fintype X] {x : X → Fin n → E → 𝓞 K} {U : X → Cell} (b : Bits Q p C u V n x U) : Fintype b.Bit := b.fintype
public def BitsThm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Q : DigitPrime K),
  ∃ B₀ : ℕ,
  ∀ (p : Params), B₀ ≤ p.B → Q.q = p.q →
  ∀ (C u : ℕ), p.B ^ 500 ≤ u → u ≤ p.m → p.M ≤ (p.m : ℝ) ^ C →
  ∀ (E : Type) [Finite E] (V : View Plane E) (n : ℕ),
  ∀ (X : Type) [Fintype X], Fintype.card X ≤ p.m ^ C →
  ∀ (x : X → Fin n → E → 𝓞 K) (U : X → Cell),
  (∀ a j e, WidthLE (x a j e) p.B) →
  (∀ a j, V.center.HoldsOn (U a) (x a j)) →
  (∀ P : Plane, ∃ t : Finset X, t.card ≤ 2 ∧
    ∀ a ∉ t, p.Z * ‖P‖ ≤ (U a).support P) →
  Nonempty (Bits Q p C u V n x U)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Gain ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes NumberField
variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}
variable {Q : DigitPrime K} {E ι : Type} {n : ℕ}
public def finalSite : Plane := (1 / 100 : ℝ) • axis
public def View.withFinal (V : View Plane E) [Finite ι] (lows : ι → Low Q E)
    (y : Fin n → E → 𝓞 K) : View Plane E :=
  V.withLows lows ⊔ View.copy finalSite (fun e i => y i e)
public structure Admissible (Q : DigitPrime K) (s : Scale Q.q sa) (C : ℕ)
    (V : View Plane E) [Fintype ι] (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K) : Prop where
  low : LowOK V n lows ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 50) ((s.m : ℝ) ^ C)
  height (j : Fin n) (e : E) :
    WidthLE (y j e) (s.m * Q.c + C * Real.sqrt (Real.log s.m))
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (j : Fin n) (P : Momentum) (hP : P.s = 1) : A.Pass s.m (t.eval (y j)) P
public def gain [Finite E] (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (V : View Plane E) [Fintype ι] (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K) : ℝ :=
  (J.center (V.withFinal lows y) - H.center V - charge lows) / n
public def UnboundedGain (Q : DigitPrime K) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ R : ℝ, ∀ᶠ s in Scale.large Q.q sa,
    ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
      (ι : Type) (_ : Fintype ι) (n : ℕ) (_ : NeZero n)
      (V : View Plane E) (lows : ι → Low Q E) (y : Fin n → E → 𝓞 K),
      Admissible Q s C V lows y ∧ R ≤ gain H J V lows y
public def GainLowerBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Q : DigitPrime K),
    1000000 ≤ Q.q → ∀ sa H J, UnboundedGain Q sa H J
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Statement ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor NumberField Primes
public def ArithmeticBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (_ : Chebotarev K)
    (Q : DigitPrime K),
    ∃ (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)),
    ∀ (sa : ScaleParams) (g : Gal(K/ℚ)) (C : ℕ),
    ∃ B : ℝ, ∀ᶠ s in Scale.large Q.q sa, s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      gain H J V lows y ≤ B
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter
theorem critical_line_of_comparison (excess : Primes.PrimeTarget)
    (digits : HasDigitPrimes) (upper : ArithmeticBound)
    (lower : GainLowerBound) : CriticalLine := by
  apply Classical.byContradiction
  intro failure
  obtain ⟨K, _, _, _, cheb, freq⟩ := excess failure
  obtain ⟨Q, large⟩ := digits K 1000000
  obtain ⟨g, params, often⟩ := freq Q.q Q.prime_q
  obtain ⟨H, J, bound⟩ := upper K cheb Q
  obtain ⟨C, build⟩ := lower K Q large.le params H J
  obtain ⟨B, cap⟩ := bound params g C
  obtain ⟨R, hR⟩ := exists_gt B
  apply often
  filter_upwards [build R, cap] with s exampleData bounded hExcess
  obtain ⟨E, _, _, ι, _, n, _, V, lows, y, adm, le_gain⟩ := exampleData
  exact hR.not_ge (le_gain.trans (bounded hExcess adm))
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Read ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {ι E G K : Type}
namespace View
public def read [Finite ι] [AddCommGroup G] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane) : View Plane (Shares ι x) :=
  V.comap Shares.base ⊔
    (copy 0 Shares.part ⊔
      join fun i => copies (s i) fun z => z.part i)
public def Shared [AddCommGroup G] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane) : Prop :=
  ∃ p : ι → E → G, (∀ e, ∑ᶠ i, p i e = x e) ∧
    ∀ i, V.center.HoldsOn (s i) (p i)
section
variable [Finite ι] [AddCommGroup G] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane)
@[simp]
lemma rel_read (t : Plane) (a b : Shares ι x) :
    (V.read x s).rel t a b ↔ V.rel t a.base b.base ∧
      (t = 0 → a.part = b.part) ∧ ∀ i, t ∈ s i → a.part i = b.part i :=
  Iff.rfl
lemma comap_le_read : V.comap Shares.base ≤ V.read x s :=
  le_sup_left
lemma has_read_part (i : ι) (t : Plane) (ht : t ∈ s i) :
    (V.read x s).Has t (fun z => z.part i) :=
  fun _ _ h => h.2.2 i ht
lemma shared_read :
    (V.read x s).Shared (fun z => x z.base) s :=
  ⟨fun i z => z.part i, Shares.sum_part, fun i t ht =>
    ((V.has_read_part x s i t ht).holds).mono le_sup_left⟩
lemma center_read :
    (V.read x s).center = V.center.read x s := by
  apply View.ext; intro t a b
  constructor
  · rintro ⟨⟨h, h'⟩, ht⟩
    exact ⟨⟨h, fun he => congrArg Shares.base (ht he)⟩, h'⟩
  · rintro ⟨⟨h, ht⟩, hp, h'⟩
    exact ⟨⟨h, hp, h'⟩, fun he => Shares.ext (ht he) (hp he)⟩
end
namespace Shared
variable [AddCommGroup G] {V : View Plane E} {x : E → G} {s : ι → Finset Plane}
lemma pull {F : Type} {f : F → E} {W : View Plane F}
    (hx : V.Shared x s) (h : V.comap f ≤ W.center) :
    W.Shared (fun e => x (f e)) s := by
  obtain ⟨u, hu, ht⟩ := hx
  exact ⟨fun i e => u i (f e), fun _ => hu _, fun i => (ht i).pull_center h⟩
lemma mono {W : View Plane E} (hx : V.Shared x s) (h : V ≤ W) : W.Shared x s :=
  hx.pull (f := id) (le_trans (show V.comap id ≤ W from h) le_sup_left)
lemma single (i : ι) (hx : V.center.HoldsOn (s i) x) : V.Shared x s := by
  classical
  refine ⟨fun j => if j = i then x else fun _ => 0, ?_, ?_⟩
  · intro e
    rw [finsum_eq_single _ i (by intro j hj; simp [hj])]
    simp
  · intro j
    dsimp only
    split
    · rename_i e
      exact e.symm ▸ hx
    · exact fun a _ => holds_const _ _ _
end Shared
end View
namespace Price
variable [Field K] {v : AbsoluteValue K ℝ}
public def baseline [Finite ι] (p : PlanePrice v) (G : Type) [AddCommGroup G] [Finite G]
    (s : ι → Finset Plane) : ℝ :=
  p.center ((⊥ : View Plane Unit).read (fun _ => (0 : G)) s)
public def maskCost [Finite ι] [Finite E] [AddCommGroup G] [Finite G]
    (p : PlanePrice v) (V : View Plane E) (x : E → G) (s : ι → Finset Plane) : ℝ :=
  p.center (V.read x s) - p.center V - p.baseline G s
end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

namespace OAI.ERH
public def _m9 : Prop := ∀ (S X Y I : Type) [PseudoMetricSpace S] [Finite I] [Finite Y] (f : I → S) (p : ℝ), OAI.NumberTheory.Transcendence.Tensor.TP (OAI.NumberTheory.Transcendence.Tensor.Layout.shared f Y) (OAI.NumberTheory.Transcendence.Tensor.shared I Y ℂ) p → (X ↪ Y) → OAI.NumberTheory.Transcendence.Tensor.TP (OAI.NumberTheory.Transcendence.Tensor.Layout.shared f X) (OAI.NumberTheory.Transcendence.Tensor.shared I X ℂ) p
end OAI.ERH

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.ERH._m9
def H2 : Prop := OAI.ERH._m1 → OAI.ERH._m2 → OAI.ERH._m3 → OAI.ERH._m4 → OAI.ERH._m5 → OAI.ERH._m6 → OAI.ERH._m7 → OAI.ERH._m8 → OAI.ERH._m9 → ∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧ (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

theorem main : H1 → H2 → OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 => h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 h1

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
