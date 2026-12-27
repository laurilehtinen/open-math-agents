import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
-- === MOD: OAI.Analysis.PDE.Concentration.PatchVolume ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
theorem physical_patch_volume_change {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {P : Set (Option (Fin d) → ℂ)}
    (hP : MeasurableSet P) (hsub : P ⊆ OAI.Analysis.Calculus.Current.fiberParameterBall d) :
    volume.real (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ '' P) =
      ∫ u in P, |OAI.Analysis.Calculus.Current.physicalInverseJacobian a τ u| := by
  have hd : ∀ u ∈ P, HasFDerivWithinAt (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ)
      (fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ) u) P u := by
    intro u hu
    exact (((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse a τ u
      (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator (hsub hu))).restrict_scalars ℝ).differentiableAt
        (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hP hd
    ((OAI.Analysis.PDE.Green.physicalFiberInverse_injOn_parameter_ball a τ ha ht).mono hsub) (fun _ => (1 : ℝ))
  simpa only [OAI.Analysis.Calculus.Current.physicalInverseJacobian, smul_eq_mul, mul_one, integral_const,
    measureReal_restrict_apply_univ, smul_eq_mul] using he
theorem physical_patch_volume_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ), 0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a →
      ∀ (P : Set (Option (Fin d) → ℂ)), IsCompact P → P ⊆ OAI.Analysis.Calculus.Current.fiberParameterBall d →
      c * a ^ (2 * (d + 1)) * volume.real P ≤ volume.real (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ '' P) := by
  obtain ⟨c, C, hc, hC, hb⟩ := OAI.Analysis.Calculus.Current.physicalInverseJacobian_small_time_bounds d
  refine ⟨c, hc, ?_⟩
  intro a τ ha ht ht' P hP hsub
  rw [physical_patch_volume_change a τ ha ht hP.measurableSet hsub]
  have hcont : ContinuousOn (fun u => |OAI.Analysis.Calculus.Current.physicalInverseJacobian a τ u|) P := by
    intro u hu
    exact ((OAI.Analysis.Calculus.Current.continuousAt_physicalInverseJacobian a τ u (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator (hsub hu))).comp
      (continuous_const.prodMk continuous_id).continuousAt).abs.continuousWithinAt
  have hi := hcont.integrableOn_compact (μ := volume) hP
  have hle := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => mul_nonneg hc.le (pow_nonneg ha.le _)) hi
    (by
      filter_upwards [ae_restrict_mem hP.measurableSet] with u hu
      exact (hb a τ u ha ht ht' (hsub hu)).1)
  simpa only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, mul_comm] using hle
public def outputParameterPatch (d : ℕ) (γ : ℝ) : Set (Option (Fin d) → ℂ) :=
  Set.pi univ (fun i => Metric.closedBall 0 (i.elim (1 / 400) (fun _ => γ / (d + 1))))
theorem outputParameterPatch_mem {d : ℕ} {γ : ℝ} {u : Option (Fin d) → ℂ} :
    u ∈ outputParameterPatch d γ ↔
      ‖u none‖ ≤ 1 / 400 ∧ ∀ i, ‖u (some i)‖ ≤ γ / (d + 1) := by
  simp only [outputParameterPatch, Set.mem_pi, Set.mem_univ, forall_const,
    Option.forall, Metric.mem_closedBall, dist_zero_right, Option.elim]
theorem isCompact_outputParameterPatch (d : ℕ) (γ : ℝ) :
    IsCompact (outputParameterPatch d γ) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
theorem outputParameterPatch_transverse_bound {d : ℕ} {γ : ℝ} (_ : 0 ≤ γ)
    {u : Option (Fin d) → ℂ} (hu : u ∈ outputParameterPatch d γ) :
    (∑ i : Fin d, ‖u (some i)‖ ^ 2) ≤ γ ^ 2 := by
  have hb := (outputParameterPatch_mem.mp hu).2
  have hs : (∑ i : Fin d, ‖u (some i)‖ ^ 2) ≤ (d : ℝ) * (γ / (d + 1)) ^ 2 := by
    have he := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      pow_le_pow_left₀ (norm_nonneg _) (hb i) 2)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using he
  apply hs.trans
  rw [div_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((d : ℝ) + 1) ^ 2)).mpr
  have hd : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hd (sq_nonneg γ)
theorem outputParameterPatch_subset {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 100) :
    outputParameterPatch d γ ⊆ OAI.Analysis.PDE.Green.openFiberParameterBall d := by
  intro u hu
  have hn := (outputParameterPatch_mem.mp hu).1
  have ht := outputParameterPatch_transverse_bound hγ hu
  change (∑ i, ‖u i‖ ^ 2) < (1 / 100 : ℝ)
  rw [Fintype.sum_option]
  nlinarith [norm_nonneg (u none)]
theorem outputParameterPatch_volume (d : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    volume.real (outputParameterPatch d γ) =
      ((1 / 400 : ℝ) ^ 2 * Real.pi) * ((γ / (d + 1)) ^ 2 * Real.pi) ^ d := by
  unfold Measure.real outputParameterPatch
  rw [volume_pi_pi, Fintype.prod_option]
  simp only [Complex.volume_closedBall, Option.elim, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 400),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ γ / ((d : ℝ) + 1))]
  rfl
theorem outputParameterPatch_volume_scale (d : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    volume.real (outputParameterPatch d γ) =
      ((1 / 400 : ℝ) ^ 2 * Real.pi * (Real.pi / (d + 1) ^ 2) ^ d) * γ ^ (2 * d) := by
  rw [outputParameterPatch_volume d hγ]
  have he : ((γ / (d + 1)) ^ 2 * Real.pi) ^ d =
      γ ^ (2 * d) * (Real.pi / (d + 1) ^ 2) ^ d := by
    rw [show (γ / (d + 1)) ^ 2 * Real.pi = γ ^ 2 * (Real.pi / (d + 1) ^ 2) by rw [div_pow]; ring,
      mul_pow, ← pow_mul]
  rw [he]
  ring
public def physicalOutputPatch {d : ℕ} (a : ℝ) (τ : ℂ) (γ : ℝ) : Set (Option (Fin d) → ℂ) :=
  OAI.Analysis.Calculus.Current.physicalFiberInverse a τ '' outputParameterPatch d γ
theorem physicalOutputPatch_subset {d : ℕ} (a : ℝ) (τ : ℂ) (γ : ℝ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 100) :
    physicalOutputPatch (d := d) a τ γ ⊆ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} := by
  rw [← OAI.Analysis.PDE.Green.physicalFiberInverse_image_open_ball a τ ha ht]
  exact Set.image_mono (outputParameterPatch_subset hγ hγ1)
theorem physicalOutputPatch_volume_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ) (γ : ℝ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a → 0 ≤ γ → γ ≤ 1 / 100 →
      c * a ^ (2 * (d + 1)) * γ ^ (2 * d) ≤ volume.real (physicalOutputPatch (d := d) a τ γ) := by
  obtain ⟨c, hc, hb⟩ := physical_patch_volume_lower d
  let v : ℝ := (1 / 400 : ℝ) ^ 2 * Real.pi * (Real.pi / (d + 1) ^ 2) ^ d
  have hv : 0 < v := by dsimp only [v]; positivity
  refine ⟨c * v, mul_pos hc hv, ?_⟩
  intro a τ γ ha ht ht' hγ hγ1
  have hh := hb a τ ha ht ht' (outputParameterPatch d γ) (isCompact_outputParameterPatch d γ)
    ((outputParameterPatch_subset hγ hγ1).trans (OAI.Analysis.PDE.Green.openFiberParameterBall_subset d))
  rw [outputParameterPatch_volume_scale d hγ] at hh
  change c * a ^ (2 * (d + 1)) * (v * γ ^ (2 * d)) ≤ _ at hh
  calc
    _ = c * a ^ (2 * (d + 1)) * (v * γ ^ (2 * d)) := by ring
    _ ≤ _ := hh
theorem output_patch_scale (d : ℕ) (h : ℝ) {L : ℝ} (hL : 0 < L) :
    (h * L) ^ (2 * (d + 1)) * ((Real.sqrt L)⁻¹) ^ (2 * d) =
      h ^ (2 * (d + 1)) * L ^ (d + 2) := by
  rw [mul_pow, inv_pow, pow_mul (Real.sqrt L) 2 d, Real.sq_sqrt hL.le]
  rw [show 2 * (d + 1) = d + (d + 2) by omega, pow_add]
  field_simp
  rw [pow_add]
  ring
theorem physicalOutputPatch_volume_semiclassical (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (h L : ℝ) (τ : ℂ), 0 < h → 10000 ≤ L →
      h * L ≤ ‖τ‖ → ‖τ‖ ≤ 4 * (h * L) →
      c * h ^ (2 * (d + 1)) * L ^ (d + 2) ≤
        volume.real (physicalOutputPatch (d := d) (h * L) τ (Real.sqrt L)⁻¹) := by
  obtain ⟨c, hc, hb⟩ := physicalOutputPatch_volume_lower d
  refine ⟨c, hc, ?_⟩
  intro h L τ hh hL ht ht'
  have hL0 : 0 < L := by linarith
  have hs : 100 ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by norm_num) hL0.le]
    norm_num
    linarith
  have hγ : (Real.sqrt L)⁻¹ ≤ (1 / 100 : ℝ) := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) hs
  have ho := hb (h * L) τ (Real.sqrt L)⁻¹ (mul_pos hh hL0) ht ht'
    (inv_nonneg.mpr (Real.sqrt_nonneg _)) hγ
  rw [mul_assoc c, output_patch_scale d h hL0, ← mul_assoc] at ho
  exact ho
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.ParameterStability ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
theorem transverse_sum_sq_bound {d : ℕ} {v : Fin d → ℂ} {r : ℝ}
    (hb : ∀ i, ‖v i‖ ≤ r / (d + 1)) : (∑ i, ‖v i‖ ^ 2) ≤ r ^ 2 := by
  have hs : (∑ i, ‖v i‖ ^ 2) ≤ (d : ℝ) * (r / (d + 1)) ^ 2 := by
    have he := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      pow_le_pow_left₀ (norm_nonneg _) (hb i) 2)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using he
  apply hs.trans
  rw [div_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((d : ℝ) + 1) ^ 2)).mpr
  have hd : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hd (sq_nonneg r)
theorem outputParameterPatch_stable {d : ℕ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 100) {u v : Option (Fin d) → ℂ}
    (hu : u ∈ outputParameterPatch d γ)
    (hclose : ‖v - u‖ ≤ γ / (4 * ((d : ℝ) + 1))) :
    ‖v none‖ ≤ 1 / 100 ∧ (∑ i : Fin d, ‖v (some i)‖ ^ 2) ≤ 4 * γ ^ 2 ∧
      v ∈ OAI.Analysis.PDE.Green.openFiberParameterBall d := by
  have hnorm (i : Option (Fin d)) : ‖v i‖ ≤ ‖u i‖ + ‖v - u‖ := by
    calc
      _ = ‖(v i - u i) + u i‖ := by rw [sub_add_cancel]
      _ ≤ ‖v i - u i‖ + ‖u i‖ := norm_add_le _ _
      _ ≤ ‖v - u‖ + ‖u i‖ := by
        have he : ‖v i - u i‖ ≤ ‖v - u‖ := norm_le_pi_norm (v - u) i
        linarith
      _ = _ := add_comm _ _
  have hden : 0 < (d : ℝ) + 1 := by positivity
  have hsmall : γ / (4 * ((d : ℝ) + 1)) ≤ 1 / 400 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hden)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hsmaller : γ / (4 * ((d : ℝ) + 1)) ≤ γ / ((d : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left hγ hden
    nlinarith
  have hn : ‖v none‖ ≤ 1 / 100 := by
    have := (outputParameterPatch_mem.mp hu).1
    linarith [hnorm none, hclose.trans hsmall]
  have hv : ∀ i : Fin d, ‖v (some i)‖ ≤ (2 * γ) / ((d : ℝ) + 1) := by
    intro i
    have hi := (outputParameterPatch_mem.mp hu).2 i
    have hm := hnorm (some i)
    have hh := hclose.trans hsmaller
    rw [mul_div_assoc]
    linarith
  have hs : (∑ i : Fin d, ‖v (some i)‖ ^ 2) ≤ 4 * γ ^ 2 := by
    have he := transverse_sum_sq_bound hv
    nlinarith
  refine ⟨hn, hs, ?_⟩
  change (∑ i, ‖v i‖ ^ 2) < (1 / 100 : ℝ)
  rw [Fintype.sum_option]
  nlinarith [norm_nonneg (v none)]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Output.Threshold ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
theorem output_log_threshold (d : ℕ) {δ C D : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hD : 0 < D) :
    ∃ L₀ : ℝ, 10000 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      0 < L ∧ (Real.sqrt L)⁻¹ ≤ 1 / 100 ∧ D ≤ L * δ ∧
        C * D / L ≤ (Real.sqrt L)⁻¹ / (4 * ((d : ℝ) + 1)) := by
  let Q := 4 * ((d : ℝ) + 1) * C * D
  let L₀ := max 10000 (max (D / δ) (Q ^ 2))
  refine ⟨L₀, le_max_left _ _, ?_⟩
  intro L hL
  have hLbig : 10000 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hLd : D / δ ≤ L := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL
  have hLQ : Q ^ 2 ≤ L := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL
  have hs : 100 ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by norm_num) hL0.le]
    norm_num
    exact hLbig
  have hgamma : (Real.sqrt L)⁻¹ ≤ (1 / 100 : ℝ) := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) hs
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hQsqrt : Q ≤ Real.sqrt L := (Real.le_sqrt hQ hL0.le).mpr hLQ
  refine ⟨hL0, hgamma, (div_le_iff₀ hδ).mp hLd, ?_⟩
  have hn : 0 < 4 * ((d : ℝ) + 1) := by positivity
  have hsq := mul_le_mul_of_nonneg_right hQsqrt (Real.sqrt_nonneg L)
  rw [Real.mul_self_sqrt hL0.le] at hsq
  rw [show (Real.sqrt L)⁻¹ / (4 * ((d : ℝ) + 1)) =
      1 / (Real.sqrt L * (4 * ((d : ℝ) + 1))) by field_simp]
  apply (div_le_div_iff₀ hL0 (mul_pos (Real.sqrt_pos.mpr hL0) hn)).mpr
  dsimp only [Q] at hsq
  nlinarith
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.CompactLipschitz ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Metric
open scoped ContDiff
theorem compact_uniform_local_lipschitz
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ x ∈ K, ∀ y, ‖y - x‖ ≤ δ →
      y ∈ U ∧ ‖f y - f x‖ ≤ C * ‖y - x‖ := by
  obtain ⟨δ, hδ, hth⟩ := hK.exists_cthickening_subset_open hU hKU
  have hcompact : IsCompact (cthickening δ K) := hK.cthickening
  obtain ⟨g, hg, heq⟩ := exists_global_smooth_extension_near_compact hcompact hU hth hf
  obtain ⟨R, hR⟩ := hcompact.isBounded.subset_closedBall (0 : E)
  obtain ⟨C, hC⟩ := hg.contDiffOn.exists_lipschitzOnWith (by simp : (∞ : ℕ∞ω) ≠ 0)
    (convex_closedBall (0 : E) R) (isCompact_closedBall (0 : E) R)
  refine ⟨δ, (C : ℝ) + 1, hδ, by positivity, ?_⟩
  intro x hx y hy
  have hxx : x ∈ cthickening δ K :=
    closedBall_subset_cthickening hx δ (mem_closedBall_self hδ.le)
  have hyx : y ∈ cthickening δ K := closedBall_subset_cthickening hx δ
    (by simpa only [mem_closedBall, dist_eq_norm] using hy)
  refine ⟨hth hyx, ?_⟩
  have he := hC.norm_sub_le (hR hyx) (hR hxx)
  rw [(heq y hyx).self_of_nhds, (heq x hxx).self_of_nhds] at he
  exact he.trans (by nlinarith [norm_nonneg (y - x)])
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Lipschitz ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
open scoped ContDiff
public def normalizedPhysicalFiber (d : ℕ) : Set (ℂ × (Option (Fin d) → ℂ)) :=
  (fun p : ℂ × (Option (Fin d) → ℂ) => (p.1, OAI.Analysis.Calculus.Current.physicalFiberInverse 1 p.1 p.2)) ''
    OAI.Analysis.Calculus.Current.normalizedInverseParameters d
theorem isCompact_normalizedPhysicalFiber (d : ℕ) : IsCompact (normalizedPhysicalFiber d) := by
  apply (OAI.Analysis.Calculus.Current.isCompact_normalizedInverseParameters d).image_of_continuousOn
  intro p hp
  exact (continuousAt_fst.prodMk
    (((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint 1 p.1 p.2
      (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hp.2)).restrict_scalars ℝ).continuousAt)).continuousWithinAt
theorem normalizedPhysicalFiber_subset (d : ℕ) :
    normalizedPhysicalFiber d ⊆ OAI.Analysis.PDE.Green.physicalJointRegularDomain d := by
  rintro p ⟨q, hq, rfl⟩
  change OAI.Analysis.Calculus.Current.physicalEmbedding q.1 (OAI.Analysis.Calculus.Current.physicalFiberInverse 1 q.1 q.2) none ≠ 0
  rw [OAI.Analysis.Calculus.Current.physicalEmbedding_inverse]
  exact OAI.Analysis.Calculus.Current.fiberInverse_Y_ne_zero _ _ _
    (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator 1 q.1 (by norm_num) hq.1.1 hq.2)
    (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hq.2)
theorem contDiffOn_physicalCoordinates_joint (d : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalFiberCoordinates 1 p.1 p.2)
      (OAI.Analysis.PDE.Green.physicalJointRegularDomain d) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro i
  cases i with
  | none =>
    simpa only [OAI.Analysis.Calculus.Current.physicalFiberCoordinates, Complex.ofReal_one, div_one, Function.comp_def] using
      ((OAI.Analysis.Calculus.Current.contDiffAt_phi_real _ hp).of_le (by norm_cast)).comp p (OAI.Analysis.PDE.Green.contDiff_physicalEmbedding_joint d ∞).contDiffAt
  | some i =>
    exact ((OAI.Analysis.Calculus.Current.contDiffAt_ratio _ hp i).of_le (by norm_cast)).comp p (OAI.Analysis.PDE.Green.contDiff_physicalEmbedding_joint d ∞).contDiffAt
theorem normalized_physical_coordinates_lipschitz (d : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (τ : ℂ) (u q : Option (Fin d) → ℂ),
      1 ≤ ‖τ‖ → ‖τ‖ ≤ 4 → u ∈ OAI.Analysis.Calculus.Current.fiberParameterBall d →
      ‖q - OAI.Analysis.Calculus.Current.physicalFiberInverse 1 τ u‖ ≤ δ →
      OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0 ∧
        ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates 1 τ q - u‖ ≤ C * ‖q - OAI.Analysis.Calculus.Current.physicalFiberInverse 1 τ u‖ := by
  obtain ⟨δ, C, hδ, hC, hb⟩ := compact_uniform_local_lipschitz
    (isCompact_normalizedPhysicalFiber d) (OAI.Analysis.PDE.Green.isOpen_physicalJointRegularDomain d)
    (normalizedPhysicalFiber_subset d) (contDiffOn_physicalCoordinates_joint d)
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro τ u q ht ht' hu hq
  have he : ‖(τ, q) - (τ, OAI.Analysis.Calculus.Current.physicalFiberInverse 1 τ u)‖ = ‖q - OAI.Analysis.Calculus.Current.physicalFiberInverse 1 τ u‖ := by
    simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  have hpair : (τ, OAI.Analysis.Calculus.Current.physicalFiberInverse 1 τ u) ∈ normalizedPhysicalFiber d :=
    ⟨(τ, u), ⟨⟨ht, ht'⟩, hu⟩, rfl⟩
  have hh := hb _ hpair (τ, q) (he.symm ▸ hq)
  dsimp only at hh
  rw [OAI.Analysis.Calculus.Current.physicalCoordinates_right_inverse 1 τ u (by norm_num)
    (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator 1 τ (by norm_num) ht hu) (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu), he] at hh
  exact hh
theorem physicalEmbedding_smul {d : ℕ} (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) :
    OAI.Analysis.Calculus.Current.physicalEmbedding (a • τ) (a • q) = a • OAI.Analysis.Calculus.Current.physicalEmbedding τ q := by
  have he : OAI.Analysis.Calculus.Current.physicalTimeOffset (d := d) (a • τ) = a • OAI.Analysis.Calculus.Current.physicalTimeOffset τ := by
    ext i
    cases i with
    | none => simp [OAI.Analysis.Calculus.Current.physicalTimeOffset]; ring
    | some i => cases i <;> simp [OAI.Analysis.Calculus.Current.physicalTimeOffset] ; ring
  simp only [OAI.Analysis.Calculus.Current.physicalEmbedding, map_smul, he, smul_add]
theorem physicalFiberCoordinates_smul {d : ℕ} (a : ℝ) (ha : a ≠ 0)
    (τ : ℂ) (q : Option (Fin d) → ℂ) :
    OAI.Analysis.Calculus.Current.physicalFiberCoordinates a (a • τ) (a • q) = OAI.Analysis.Calculus.Current.physicalFiberCoordinates 1 τ q := by
  ext i
  cases i with
  | none =>
    change OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding (a • τ) (a • q)) / (a : ℂ) = OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) / 1
    rw [physicalEmbedding_smul, OAI.Analysis.Calculus.Current.phi_smul_real a ha]
    simp only [Complex.real_smul, div_one]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast ha : (a : ℂ) ≠ 0)
  | some i =>
    simp only [OAI.Analysis.Calculus.Current.physicalFiberCoordinates, physicalEmbedding_smul, OAI.Analysis.Calculus.Current.ratio_smul_real a ha]
theorem physical_coordinates_lipschitz (d : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (a : ℝ) (τ : ℂ) (u q : Option (Fin d) → ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a → u ∈ OAI.Analysis.Calculus.Current.fiberParameterBall d →
      ‖q - OAI.Analysis.Calculus.Current.physicalFiberInverse a τ u‖ ≤ a * δ →
      OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0 ∧
        ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q - u‖ ≤ (C / a) * ‖q - OAI.Analysis.Calculus.Current.physicalFiberInverse a τ u‖ := by
  obtain ⟨δ, C, hδ, hC, hb⟩ := normalized_physical_coordinates_lipschitz d
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro a τ u q ha ht ht' hu hq
  have hτ : ‖a⁻¹ • τ‖ = ‖τ‖ / a := by
    simp [Real.norm_eq_abs, abs_of_pos ha, div_eq_mul_inv, mul_comm]
  have ht1 : 1 ≤ ‖a⁻¹ • τ‖ := by rw [hτ]; exact (le_div_iff₀ ha).mpr (by simpa using ht)
  have ht4 : ‖a⁻¹ • τ‖ ≤ 4 := by rw [hτ]; exact (div_le_iff₀ ha).mpr (by nlinarith)
  have hq0 := OAI.Analysis.Calculus.Current.physicalFiberInverse_scale a (a⁻¹ • τ) u
  rw [smul_inv_smul₀ ha.ne'] at hq0
  have he : ‖a⁻¹ • q - OAI.Analysis.Calculus.Current.physicalFiberInverse 1 (a⁻¹ • τ) u‖ =
      ‖q - OAI.Analysis.Calculus.Current.physicalFiberInverse a τ u‖ / a := by
    have hv : a⁻¹ • q - OAI.Analysis.Calculus.Current.physicalFiberInverse 1 (a⁻¹ • τ) u =
        a⁻¹ • (q - OAI.Analysis.Calculus.Current.physicalFiberInverse a τ u) := by
      rw [hq0, smul_sub, inv_smul_smul₀ ha.ne']
    rw [hv]
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos ha, div_eq_mul_inv, mul_comm]
  have hin : ‖a⁻¹ • q - OAI.Analysis.Calculus.Current.physicalFiberInverse 1 (a⁻¹ • τ) u‖ ≤ δ := by
    rw [he]
    exact (div_le_iff₀ ha).mpr (by simpa only [mul_comm] using hq)
  have hh := hb (a⁻¹ • τ) u (a⁻¹ • q) ht1 ht4 hu hin
  have hcoords := physicalFiberCoordinates_smul a ha.ne' (a⁻¹ • τ) (a⁻¹ • q)
  rw [smul_inv_smul₀ ha.ne', smul_inv_smul₀ ha.ne'] at hcoords
  have hemp := physicalEmbedding_smul a (a⁻¹ • τ) (a⁻¹ • q)
  rw [smul_inv_smul₀ ha.ne', smul_inv_smul₀ ha.ne'] at hemp
  constructor
  · rw [hemp, Pi.smul_apply]
    exact smul_ne_zero ha.ne' hh.1
  · rw [← hcoords, he] at hh
    convert hh.2 using 1 ; ring
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Output.BallGeometry ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
theorem output_full_ball_geometry (d : ℕ) :
    ∃ L₀ : ℝ, 10000 ≤ L₀ ∧ ∀ (h L : ℝ) (τ : ℂ), 0 < h → L₀ ≤ L →
      h * L ≤ ‖τ‖ → ‖τ‖ ≤ 4 * (h * L) →
      ∀ (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (u : Option (Fin d) → ℂ),
      u ∈ outputParameterPatch d (Real.sqrt L)⁻¹ →
      ∀ x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3,
      ‖x - spatialPacketEmbedding d y (OAI.Analysis.Calculus.Current.physicalFiberInverse (h * L) τ u)‖ ≤ h →
      spatialDefiningFunction d (h * L) τ x < 0 ∧
      OAI.Analysis.Calculus.Current.physicalEmbedding τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) none ≠ 0 ∧
      ‖OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)) / (h * L : ℝ)‖ ≤ 1 / 100 ∧
      ‖transverseRatio (OAI.Analysis.Calculus.Current.physicalEmbedding τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x))‖ ≤ 2 * (Real.sqrt L)⁻¹ := by
  obtain ⟨δ, C, hδ, hC, hlip⟩ := physical_coordinates_lipschitz d
  let D : ℝ := ‖OAI.Analysis.PDE.Green.physicalSpatialProjection d‖ + 1
  have hD : 0 < D := by dsimp only [D]; positivity
  obtain ⟨L₀, hL₀, hth⟩ := output_log_threshold d hδ hC hD
  refine ⟨L₀, hL₀, ?_⟩
  intro h L τ hh hL ht ht' y u hu x hx
  obtain ⟨hL0, hγ1, hDδ, hCD⟩ := hth L hL
  have ha : 0 < h * L := mul_pos hh hL0
  have hγ : 0 ≤ (Real.sqrt L)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg L)
  have hup : u ∈ OAI.Analysis.Calculus.Current.fiberParameterBall d := OAI.Analysis.PDE.Green.openFiberParameterBall_subset d
    (outputParameterPatch_subset hγ hγ1 hu)
  let center := spatialPacketEmbedding d y (OAI.Analysis.Calculus.Current.physicalFiberInverse (h * L) τ u)
  have hq : ‖OAI.Analysis.PDE.Green.physicalSpatialProjection d x - OAI.Analysis.Calculus.Current.physicalFiberInverse (h * L) τ u‖ ≤ D * h := by
    have he := (OAI.Analysis.PDE.Green.physicalSpatialProjection d).le_opNorm (x - center)
    rw [map_sub, spatialPacketEmbedding_projection] at he
    have hmul := mul_le_mul_of_nonneg_left hx (norm_nonneg (OAI.Analysis.PDE.Green.physicalSpatialProjection d))
    apply (he.trans hmul).trans
    dsimp only [D]
    nlinarith
  have hqδ : ‖OAI.Analysis.PDE.Green.physicalSpatialProjection d x - OAI.Analysis.Calculus.Current.physicalFiberInverse (h * L) τ u‖ ≤ h * L * δ :=
    hq.trans (by nlinarith)
  have hcoord := hlip (h * L) τ u (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) ha ht ht' hup hqδ
  have hdiff : ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates (h * L) τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) - u‖ ≤
      (Real.sqrt L)⁻¹ / (4 * ((d : ℝ) + 1)) := by
    apply hcoord.2.trans
    calc
      _ ≤ (C / (h * L)) * (D * h) :=
        mul_le_mul_of_nonneg_left hq (div_nonneg hC.le ha.le)
      _ = C * D / L := by field_simp
      _ ≤ _ := hCD
  have hs := outputParameterPatch_stable hγ hγ1 hu hdiff
  refine ⟨?_, hcoord.1, hs.1, ?_⟩
  · change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) < 0
    rw [OAI.Analysis.PDE.Green.physical_defining_coordinates]
    have hp := hs.2.2
    change (∑ i, ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates (h * L) τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) i‖ ^ 2) <
      (1 / 100 : ℝ) at hp
    linarith
  · have he : ‖transverseRatio (OAI.Analysis.Calculus.Current.physicalEmbedding τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x))‖ ^ 2 =
        ∑ i, ‖OAI.Analysis.Calculus.Current.ratio (OAI.Analysis.Calculus.Current.physicalEmbedding τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)) i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    have ht := hs.2.1
    change (∑ i, ‖OAI.Analysis.Calculus.Current.ratio (OAI.Analysis.Calculus.Current.physicalEmbedding τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)) i‖ ^ 2) ≤
      4 * (Real.sqrt L)⁻¹ ^ 2 at ht
    nlinarith [norm_nonneg (transverseRatio (OAI.Analysis.Calculus.Current.physicalEmbedding τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)))]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Output.Sector ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Metric Filter OAI.Analysis.Calculus.Current
open scoped ContDiff Topology
theorem isOpen_small_velocity (d : ℕ) :
    IsOpen {η : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK η ∧ ‖gaussianVelocity η‖ < 1} := by
  apply isOpen_iff_mem_nhds.mpr
  intro η hη
  have hU : IsOpen {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ} :=
    isOpen_lt continuous_const continuous_gaussianFrequencyK
  have hv := ((contDiffOn_gaussianVelocity η hη.1).contDiffAt (hU.mem_nhds hη.1)).continuousAt
  filter_upwards [hU.mem_nhds hη.1, hv.norm.eventually (Iio_mem_nhds hη.2)] with ξ hξ hvξ
  exact ⟨hξ, hvξ⟩
theorem exists_recovery_sector_cutoffs {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ K, ‖gaussianVelocity η‖ < 1) (A : ℝ) :
    ∃ (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ) (Rχ : ℝ),
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) ∧
      (∀ η ∈ tsupport ρ, ‖gaussianVelocity η‖ ≤ 1) ∧
      tsupport χ ⊆ closedBall 0 Rχ ∧ (∀ η ∈ K, ρ η = 1) ∧
      (∀ W : TransverseSpace d, ‖W‖ ≤ Real.sqrt 12 * A → χ W = 1) := by
  obtain ⟨ρ, hρ, hcρ, hsρ, heρ⟩ := exists_compact_complex_cutoff hK (isOpen_small_velocity d)
    (fun η hη => ⟨hpos η hη, hv η hη⟩)
  obtain ⟨χ, hχ, hcχ, hsχ, heχ⟩ := exists_compact_complex_cutoff
    (isCompact_closedBall (0 : TransverseSpace d) (Real.sqrt 12 * A))
    (isOpen_ball : IsOpen (ball (0 : TransverseSpace d) (Real.sqrt 12 * A + 1)))
    (closedBall_subset_ball (by linarith))
  refine ⟨ρ, χ, Real.sqrt 12 * A + 1, hρ, hcρ, hχ, hcχ,
    fun η hη => (hsρ hη).1, fun η hη => (hsρ hη).2.le,
    hsχ.trans ball_subset_closedBall, heρ, ?_⟩
  intro W hW
  exact heχ W (by simpa only [mem_closedBall, dist_zero_right] using hW)
theorem output_recovery_power {d : ℕ} {h L : ℝ} (hL : 0 ≤ L) :
    (h ^ d * L ^ ((gaussianDerivativeOrder d : ℝ) / 2 + d / 2)) ^ 2 =
      h ^ (2 * d) * L ^ ((gaussianDerivativeOrder d : ℝ) + d) := by
  rw [mul_pow, ← Real.rpow_mul_natCast hL, ← pow_mul]
  congr 1
  · congr 1 ; omega
  · congr 1
    norm_num
    ring
theorem packet_sector_density_recovery {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ K, ‖gaussianVelocity η‖ < 1) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
      (h L : ℝ), 0 < h → 10000 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ), (∀ k, 0 < κ k) →
      (∀ k i, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      ∀ (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (τ : ℂ), h * L ≤ ‖τ‖ → ‖τ‖ ≤ 4 * (h * L) →
      ∀ q : Option (Fin d) → ℂ, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q ≤ 0 →
      ‖OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) / (h * L : ℝ)‖ ≤ 1 / 100 →
      ‖transverseRatio (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)‖ ≤ 2 * (Real.sqrt L)⁻¹ →
      ∀ y y' : OAI.Analysis.Calculus.Current.SpatialSpace d, ‖y - y'‖ ≤ h →
      ‖packetBaseWave κ cR cI v x y‖ ^ 2 ≤
        C * h ^ (2 * d) * L ^ ((gaussianDerivativeOrder d : ℝ) + d) *
          OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h (h * L) κ cR cI v
            (x - nullSpatialShift y') (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)) := by
  obtain ⟨ρ, χ, Rχ, hρ, hcρ, hχ, hcχ, hpρ, hvρ, hsχ, heρ, heχ⟩ :=
    exists_recovery_sector_cutoffs hK hpos hv A
  obtain ⟨C, hC, hb⟩ := packet_density_recovery hρ hcρ hχ hcχ hpρ hvρ Rχ (2 * Real.sqrt 12) hsχ
  let σ : ℝ := (gaussianDerivativeOrder d : ℝ) / 2 + d / 2
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  let P : ℝ := (12 : ℝ) ^ σ
  refine ⟨C ^ 2 * P ^ 2 * 3 ^ (d + 3) + 1, by positivity, ?_⟩
  intro R h L hh hL ι _ κ cR cI v hκ hm hf hs x τ ht ht' q hr hp hW y y' hy
  have hL0 : 0 < L := by linarith
  have ha : 0 < h * L := mul_pos hh hL0
  obtain ⟨hyl, hyu⟩ := physical_input_height (h * L) τ q ha ht ht' hr
  let ℓ := ‖OAI.Analysis.Calculus.Current.physicalEmbedding τ q none‖ / h
  have hl : L ≤ ℓ := (le_div_iff₀ hh).mpr (by nlinarith)
  have hu : ℓ ≤ 12 * L := (div_le_iff₀ hh).mpr (by nlinarith)
  have he : ‖OAI.Analysis.Calculus.Current.physicalEmbedding τ q none‖ = h * ℓ := by dsimp [ℓ]; field_simp
  have hsqrt : Real.sqrt ℓ ≤ Real.sqrt 12 * Real.sqrt L := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12)]
    exact Real.sqrt_le_sqrt hu
  have hRW : Real.sqrt ℓ * ‖transverseRatio (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)‖ ≤ 2 * Real.sqrt 12 := by
    calc
      _ ≤ (Real.sqrt 12 * Real.sqrt L) * (2 * (Real.sqrt L)⁻¹) :=
        mul_le_mul hsqrt hW (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hcut (k : ι) : radialAngularCutoff ρ χ (Real.sqrt ℓ)
      (h • packetSpatialFrequency (κ k) (v k)) = 1 :=
    scaled_sector_cutoff_eq_one hA hL0 (hL0.le.trans hl) hu heχ (heρ _ (hf k)) (hs k)
  have hraw := hb R h ℓ (h * L) hh (by linarith) ha.ne' κ cR cI v hκ x
    (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) he (transverseRatio_norm_le_one (h * L) _ hr) hRW hcut hm hr hp y y' hy
  have hμ : 0 ≤ OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h (h * L) κ cR cI v
      (x - nullSpatialShift y') (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)) := by
    have hh' := smoothed_gaussian_zero_le_density R ρ χ hh (by linarith) (h * L) ha.ne'
      κ cR cI v hκ x (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) he hcut hm hr hp y'
    exact (smoothedSquare_nonneg hh _ _).trans hh'
  have hpow : ℓ ^ σ ≤ P * L ^ σ := by
    calc
      _ ≤ (12 * L) ^ σ := Real.rpow_le_rpow (hL0.le.trans hl) hu hσ
      _ = _ := Real.mul_rpow (by norm_num) hL0.le
  have hbpow : (C * h ^ d * ℓ ^ σ) ^ 2 ≤ C ^ 2 * P ^ 2 * (h ^ d * L ^ σ) ^ 2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ C * h ^ d * ℓ ^ σ by positivity)
      (mul_le_mul_of_nonneg_left hpow (show 0 ≤ C * h ^ d by positivity)) 2
    exact (le_trans (le_of_eq (by ring)) h).trans_eq (by ring)
  apply hraw.trans
  have hmain := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbpow (show 0 ≤ (3 : ℝ) ^ (d + 3) by positivity)) hμ
  dsimp only [σ] at hmain
  rw [output_recovery_power hL0.le] at hmain
  nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hh.le (2 * d))
    (Real.rpow_nonneg hL0.le ((gaussianDerivativeOrder d : ℝ) + d))) hμ]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Output.Recovery ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Metric OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
theorem packet_output_full_ball {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ K, ‖gaussianVelocity η‖ < 1) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C L₀ : ℝ, 0 < C ∧ 10000 ≤ L₀ ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h L : ℝ), 0 < h → L₀ ≤ L →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ),
      (∀ k, 0 < κ k) →
      (∀ k i, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3, h * L ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ →
      ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      ∀ (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ),
      q ∈ physicalOutputPatch (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) (Real.sqrt L)⁻¹ →
      closedBall (spatialPacketEmbedding d y q) h ⊆
        {x | spatialDefiningFunction d (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0} ∧
      ∀ x ∈ closedBall (spatialPacketEmbedding d y q) h,
      ‖packetBaseWave κ cR cI v (physicalNullTime d (z (0, 0))) y‖ ^ 2 ≤
        C * h ^ (2 * d) * L ^ ((gaussianDerivativeOrder d : ℝ) + d) *
          (physicalLatticeCurrent R h (h * L) κ cR cI v
            (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z x) 0 0).re := by
  obtain ⟨C, hC, hb⟩ := packet_sector_density_recovery hK hpos hv A hA
  obtain ⟨L₀, hL₀, hgeom⟩ := output_full_ball_geometry d
  refine ⟨C, L₀, hC, hL₀, ?_⟩
  intro R h L hh hL ι _ κ cR cI v hκ hm hf hs z ht ht' y q hq
  obtain ⟨p, hp, rfl⟩ := hq
  have hg (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
      (hx : x ∈ closedBall (spatialPacketEmbedding d y
        (OAI.Analysis.Calculus.Current.physicalFiberInverse (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) p)) h) :=
    hgeom h L (OAI.Analysis.PDE.Green.energyComplexTime z) hh hL ht ht' y p hp x
      (show ‖x - spatialPacketEmbedding d y (OAI.Analysis.Calculus.Current.physicalFiberInverse (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) p)‖ ≤ h from
        by simpa only [mem_closedBall, dist_eq_norm] using hx)
  refine ⟨fun x hx => (hg x hx).1, ?_⟩
  intro x hx
  have hdist : ‖y - physicalSpatialRealVector d x‖ ≤ h := by
    rw [norm_sub_rev]
    have hd := physicalSpatialRealVector_distance d x
      (spatialPacketEmbedding d y (OAI.Analysis.Calculus.Current.physicalFiberInverse (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) p))
    rw [spatialPacketEmbedding_real] at hd
    exact hd.trans (by simpa only [mem_closedBall, dist_eq_norm] using hx)
  rw [physicalLatticeCurrent_output_density]
  apply hb R h L hh (hL₀.trans hL) κ cR cI v hκ hm hf hs
    (physicalNullTime d (z (0, 0))) (OAI.Analysis.PDE.Green.energyComplexTime z) ht ht'
    (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) (hg x hx).1.le (hg x hx).2.2.1 (hg x hx).2.2.2
    y (physicalSpatialRealVector d x) hdist
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.BallBarrier ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
theorem quaternionHessian_three_norm_sq {n : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 => ‖y‖ ^ 2) x =
      (6 : ℝ) • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
  have he (α : Fin 3) : OAI.Analysis.Calculus.Quaternion.threeSlots α * star (OAI.Analysis.Calculus.Quaternion.threeSlots α) = 1 := by
    fin_cases α <;> ext <;> norm_num [OAI.Analysis.Calculus.Quaternion.threeSlots, Quaternion.re_mul]
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian
  rw [OAI.Analysis.PDE.Dirichlet.realHessian_norm_sq, OAI.Analysis.Calculus.Quaternion.hessianMap_smul, OAI.Analysis.PDE.Dirichlet.hessianMap_one OAI.Analysis.Calculus.Quaternion.threeSlots he]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num
theorem quaternionHessian_three_ball {n : ℕ} (x₀ x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3) (h : ℝ) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => ‖y - x₀‖ ^ 2 - h ^ 2) x =
      (6 : ℝ) • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
  have ht : (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 => ‖y - x₀‖ ^ 2) =
      (fun y => ‖-x₀ + y‖ ^ 2) := by ext y; rw [sub_eq_add_neg, add_comm]
  have hc : ContDiff ℝ 2 (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 => ‖y - x₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have he : (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 => ‖y - x₀‖ ^ 2 - h ^ 2) =
      (fun y => ‖y - x₀‖ ^ 2 + (-1 : ℝ) • h ^ 2) := by ext y; simp only [smul_eq_mul]; ring
  rw [he, OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.threeSlots hc contDiff_const,
    OAI.Analysis.PDE.Dirichlet.quaternionHessian_const, smul_zero, add_zero, ht]
  exact (OAI.Analysis.PDE.Dirichlet.quaternionHessian_translation OAI.Analysis.Calculus.Quaternion.threeSlots (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 => ‖y‖ ^ 2)
    (-x₀) x).trans (quaternionHessian_three_norm_sq _)
theorem ball_barrier_comparison {n : ℕ} (hn : 1 ≤ n)
    (x₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3) (h α : ℝ) (hh : 0 < h)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 → ℝ}
    (hB : ContDiffOn ℝ 2 B (Metric.ball x₀ h))
    (hu : ContDiffOn ℝ 2 u (Metric.ball x₀ h))
    (hBc : ContinuousOn B (Metric.closedBall x₀ h))
    (huc : ContinuousOn u (Metric.closedBall x₀ h))
    (hpos : ∀ x ∈ Metric.ball x₀ h,
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => B y + u y) x)).PosDef)
    (hdet : ∀ x ∈ Metric.ball x₀ h,
      OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => B y + α * (‖y - x₀‖ ^ 2 - h ^ 2)) x) ≤
      OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => B y + u y) x))
    (hbd : ∀ x, ‖x - x₀‖ = h → u x ≤ 0) :
    ∀ x ∈ Metric.closedBall x₀ h, u x ≤ α * (‖x - x₀‖ ^ 2 - h ^ 2) := by
  let r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 → ℝ := fun x => ‖x - x₀‖ ^ 2 - h ^ 2
  have hr : ContDiff ℝ 2 r :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  have hb : {x | r x < 0} = Metric.ball x₀ h := by
    ext x
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm, r, sub_lt_zero]
    exact sq_lt_sq₀ (norm_nonneg _) hh.le
  have hcb : {x | r x ≤ 0} = Metric.closedBall x₀ h := by
    ext x
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm, r, sub_nonpos]
    exact sq_le_sq₀ (norm_nonneg _) hh.le
  have hcomp := slots_dirichlet_comparison_representatives hn OAI.Analysis.Calculus.Quaternion.threeSlots
    (r := r) (f := fun y => B y + u y) (g := fun y => B y + α * r y)
    (K := Metric.closedBall x₀ h) id (isCompact_closedBall x₀ h)
    (by rw [hcb]) (by rw [hb]; exact hB.add hu)
    (by rw [hb]; exact hB.add (contDiffOn_const.mul hr.contDiffOn)) hr
    (by rw [hcb]; exact hBc.add huc)
    (by rw [hcb]; exact hBc.add (continuousOn_const.mul hr.continuous.continuousOn))
    (by intro x hx; exact hcb ▸ hx) (by intros; rfl) (by intros; rfl) (by intros; rfl)
    (by
      intro x hx
      rw [quaternionHessian_three_ball]
      rw [OAI.LinearAlgebra.Moore.complexify_real_smul, OAI.LinearAlgebra.Moore.complexify_one]
      exact (Matrix.PosDef.one).smul (by norm_num))
    (by
      intro x hx
      have hx' : x ∈ {x | r x < 0} := hx
      rw [hb] at hx'
      exact hpos x hx')
    (by
      intro x hx
      have hx' : x ∈ {x | r x < 0} := hx
      rw [hb] at hx'
      exact hdet x hx')
    (by
      intro x hx
      have he : ‖x - x₀‖ = h := (sq_eq_sq₀ (norm_nonneg _) hh.le).mp (sub_eq_zero.mp hx)
      have hu0 := hbd x he
      dsimp only [r] at hx ⊢
      rw [hx, mul_zero]
      linarith)
  intro x hx
  have hx' : x ∈ {x | r x ≤ 0} := hcb.symm ▸ hx
  have hi := hcomp x hx'
  exact (add_le_add_iff_left (B x)).mp hi
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.BallDeterminant ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
theorem rank_one_quadratic_determinant_upper (n : ℕ)
    (v : Fin (n + 2) → Quaternion ℝ) {α lam C : ℝ}
    (hα : 0 ≤ α) (hal : α ≤ lam)
    (htrace : (∑ i, (OAI.Analysis.Calculus.Quaternion.outer v i i).re) ≤ C) :
    OAI.LinearAlgebra.Moore.mooreDet (n + 2) (lam • OAI.Analysis.Calculus.Quaternion.outer v + (6 * α) • 1) ≤
      (6 ^ (n + 2) + 6 ^ (n + 1) * C) * lam * α ^ (n + 1) := by
  rw [add_comm (lam • OAI.Analysis.Calculus.Quaternion.outer v), mooreDet_scalar_identity_add_outer]
  have hlam : 0 ≤ lam := hα.trans hal
  have htr := mul_le_mul_of_nonneg_left htrace
    (show 0 ≤ lam * (6 * α) ^ (n + 1) by positivity)
  have hp := mul_le_mul_of_nonneg_right hal
    (show 0 ≤ (6 : ℝ) ^ (n + 2) * α ^ (n + 1) by positivity)
  rw [mul_pow, mul_pow, pow_succ α (n + 1)]
  simp only [mul_pow] at htr
  nlinarith
theorem exists_quadratic_barrier_coefficient (n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (lam m : ℝ), 0 < lam → 0 ≤ m → m ≤ lam ^ (n + 1) →
      let α := c * m ^ (1 / ((n : ℝ) + 1))
      α ≤ lam ∧ ∀ v : Fin (n + 2) → Quaternion ℝ,
        (∑ i, (OAI.Analysis.Calculus.Quaternion.outer v i i).re) ≤ C →
        OAI.LinearAlgebra.Moore.mooreDet (n + 2) (lam • OAI.Analysis.Calculus.Quaternion.outer v + (6 * α) • 1) ≤ lam * m / 2 := by
  let D : ℝ := 6 ^ (n + 2) + 6 ^ (n + 1) * C
  have hD : 0 < D := add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  let c : ℝ := (1 / (2 * (D + 1))) ^ (1 / ((n : ℝ) + 1))
  have hden : 0 < 2 * (D + 1) := by positivity
  have hbase : 0 < 1 / (2 * (D + 1)) := one_div_pos.mpr hden
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have root_power (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / ((n : ℝ) + 1))) ^ (n + 1) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num only [Nat.cast_add, Nat.cast_one]
    rw [div_mul_cancel₀ 1 hn.ne', Real.rpow_one]
  have hcpos : 0 < c := Real.rpow_pos_of_pos hbase _
  have hcpow : c ^ (n + 1) = 1 / (2 * (D + 1)) := root_power _ hbase.le
  have hc1 : c ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by omega : n + 1 ≠ 0) zero_le_one
    rw [hcpow, one_pow]
    exact (div_le_one hden).mpr (by linarith)
  refine ⟨c, hcpos, hc1, ?_⟩
  intro lam m hlam hm hml
  dsimp only
  let α := c * m ^ (1 / ((n : ℝ) + 1))
  have hα : 0 ≤ α := mul_nonneg hcpos.le (Real.rpow_nonneg hm _)
  have hapow : α ^ (n + 1) = m / (2 * (D + 1)) := by
    dsimp only [α]
    rw [mul_pow, hcpow, root_power m hm]
    ring
  have ham : α ^ (n + 1) ≤ m := by
    rw [hapow]
    exact (div_le_iff₀ hden).mpr (by nlinarith)
  have hal : α ≤ lam := le_of_pow_le_pow_left₀ (by omega : n + 1 ≠ 0) hlam.le (ham.trans hml)
  refine ⟨hal, ?_⟩
  intro v hv
  apply (rank_one_quadratic_determinant_upper n v hα hal hv).trans
  change D * lam * α ^ (n + 1) ≤ lam * m / 2
  rw [hapow]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  have he : (D * lam * (m / (2 * (D + 1)))) * 2 =
      (D / (D + 1)) * (lam * m) := by field_simp
  rw [he]
  exact mul_le_of_le_one_left (mul_nonneg hlam.le hm)
    ((div_le_one (by positivity : 0 < D + 1)).mpr (by linarith))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.BallEnergy ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
theorem density_root_mul (n : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    m ^ (1 / ((n : ℝ) + 1)) * m = m ^ (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
  by_cases hz : m = 0
  · subst m
    rw [Real.zero_rpow (by positivity), zero_mul, Real.zero_rpow (by positivity)]
  · have hpos : 0 < m := lt_of_le_of_ne hm (Ne.symm hz)
    calc
      _ = m ^ (1 / ((n : ℝ) + 1)) * m ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = m ^ (1 / ((n : ℝ) + 1) + 1) := (Real.rpow_add hpos _ _).symm
      _ = _ := by congr 1; field_simp; ring
theorem exists_ball_energy_lower (n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3) (h lam m : ℝ),
      0 < h → 0 < lam → 0 ≤ m → m ≤ lam ^ (n + 1) →
      ∀ (B u μ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ),
      ContDiffOn ℝ 2 B (Metric.ball x₀ h) → ContDiffOn ℝ 2 u (Metric.ball x₀ h) →
      ContinuousOn B (Metric.closedBall x₀ h) → ContinuousOn u (Metric.closedBall x₀ h) →
      (∀ x ∈ Metric.ball x₀ h, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => B y + u y) x)).PosDef) →
      (∀ x ∈ Metric.ball x₀ h, ∃ v : Fin (n + 2) → Quaternion ℝ,
        OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x = lam • OAI.Analysis.Calculus.Quaternion.outer v ∧ (∑ i, (OAI.Analysis.Calculus.Quaternion.outer v i i).re) ≤ C) →
      (∀ x ∈ Metric.ball x₀ h, OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => B y + u y) x) = lam * μ x) →
      (∀ x ∈ Metric.ball x₀ h, m ≤ μ x) →
      (∀ x, ‖x - x₀‖ = h → u x ≤ 0) →
      c * h ^ 2 * m ^ (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤ (-u x₀) * μ x₀ := by
  obtain ⟨c, hc, hc1, hcoef⟩ := exists_quadratic_barrier_coefficient n hC
  refine ⟨c, hc, ?_⟩
  intro x₀ h lam m hh hlam hm hml B u μ hB hu hBc huc hpos hrank hPDE hμ hbd
  let α := c * m ^ (1 / ((n : ℝ) + 1))
  have hα : 0 ≤ α := mul_nonneg hc.le (Real.rpow_nonneg hm _)
  have hcoef' := (hcoef lam m hlam hm hml).2
  have hdet (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3) (hx : x ∈ Metric.ball x₀ h) :
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => B y + α * (‖y - x₀‖ ^ 2 - h ^ 2)) x) ≤
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => B y + u y) x) := by
    obtain ⟨v, hv, ht⟩ := hrank x hx
    have hb : ContDiffAt ℝ 2 B x := hB.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    have hr : ContDiffAt ℝ 2 (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 => ‖y - x₀‖ ^ 2 - h ^ 2) x :=
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const).contDiffAt
    have he := quaternionHessian_linear_combination_at OAI.Analysis.Calculus.Quaternion.threeSlots hb hr 1 α
    simp only [one_mul, quaternionHessian_three_ball, smul_smul, hv] at he
    rw [he, hPDE x hx]
    have hd := hcoef' v ht
    have hf : α * 6 = 6 * α := mul_comm _ _
    rw [hf]
    exact hd.trans (by nlinarith [mul_le_mul_of_nonneg_left (hμ x hx) hlam.le])
  have hb := ball_barrier_comparison (by omega) x₀ h α hh hB hu hBc huc hpos hdet hbd
  have hx₀ : x₀ ∈ Metric.ball x₀ h := Metric.mem_ball_self hh
  have hu₀ := hb x₀ (Metric.closedBall_subset_closedBall (le_refl h) (Metric.ball_subset_closedBall hx₀))
  simp only [sub_self, norm_zero, zero_pow (by omega : 2 ≠ 0), zero_sub] at hu₀
  have hneg : α * h ^ 2 ≤ -u x₀ := by nlinarith
  have hμ₀ : m ≤ μ x₀ := hμ x₀ hx₀
  calc
    c * h ^ 2 * m ^ (((n : ℝ) + 2) / ((n : ℝ) + 1)) = α * h ^ 2 * m := by
      rw [← density_root_mul n hm]
      dsimp only [α]
      ring
    _ ≤ α * h ^ 2 * μ x₀ := mul_le_mul_of_nonneg_left hμ₀ (by positivity)
    _ ≤ (-u x₀) * μ x₀ := mul_le_mul_of_nonneg_right hneg (hm.trans hμ₀)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.PositiveDeterminant ===
section
open Set Filter
open scoped Matrix ComplexOrder Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem mooreDet_sq_eq_complexify_det_of_posSemidef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q) (hA : (OAI.LinearAlgebra.Moore.complexify A).PosSemidef) :
    OAI.LinearAlgebra.Moore.mooreDet n A ^ 2 = (OAI.LinearAlgebra.Moore.complexify A).det.re := by
  have hline : Continuous (fun t : ℝ ↦ A + t • (1 : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hleft : Continuous (fun t : ℝ ↦ OAI.LinearAlgebra.Moore.mooreDet n (A + t • 1) ^ 2) :=
    ((OAI.LinearAlgebra.Moore.continuous_mooreDet n).comp hline).pow 2
  have hright : Continuous (fun t : ℝ ↦ (OAI.LinearAlgebra.Moore.complexify (A + t • 1)).det.re) := by
    apply Complex.continuous_re.comp
    apply Continuous.matrix_det
    simp only [OAI.LinearAlgebra.Moore.complexify_add, OAI.LinearAlgebra.Moore.complexify_real_smul, OAI.LinearAlgebra.Moore.complexify_one]
    fun_prop
  have hclosed := isClosed_eq hleft hright
  have hsub : Ioi (0 : ℝ) ⊆ {t | OAI.LinearAlgebra.Moore.mooreDet n (A + t • 1) ^ 2 = (OAI.LinearAlgebra.Moore.complexify (A + t • 1)).det.re} := by
    intro t ht
    exact OAI.LinearAlgebra.Moore.mooreDet_sq_eq_complexify_det_of_posDef _ (OAI.LinearAlgebra.Moore.complexify_add_pos_identity A hA ht)
  have hzero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp
  have heq : OAI.LinearAlgebra.Moore.mooreDet n (A + (0 : ℝ) • 1) ^ 2 = (OAI.LinearAlgebra.Moore.complexify (A + (0 : ℝ) • 1)).det.re :=
    closure_minimal hsub hclosed hzero
  simpa only [zero_smul, add_zero] using heq
theorem complex_posDef_of_posSemidef_det_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (hdet : 0 < A.det.re) : A.PosDef := by
  have hd : A.det.re = ∏ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    rfl
  rw [hd] at hdet
  apply hA.isHermitian.posDef_iff_eigenvalues_pos.mpr
  intro i
  have hi : hA.isHermitian.eigenvalues i ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hdet.ne') i (Finset.mem_univ i)
  exact lt_of_le_of_ne (hA.eigenvalues_nonneg i) hi.symm
theorem complexify_posDef_of_posSemidef_mooreDet_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q) (hA : (OAI.LinearAlgebra.Moore.complexify A).PosSemidef)
    (hdet : 0 < OAI.LinearAlgebra.Moore.mooreDet n A) : (OAI.LinearAlgebra.Moore.complexify A).PosDef := by
  apply complex_posDef_of_posSemidef_det_pos _ hA
  rw [← mooreDet_sq_eq_complexify_det_of_posSemidef A hA]
  positivity
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.BallEnergy ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
theorem spatial_background_trace_upper (d : ℕ) (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ)
    (hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0)
    (hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    (∑ i, (spatialBackgroundMatrix d τ q i i).re) ≤ 3 := by
  have he := (finSuccEquiv d).sum_comp (fun i => (OAI.Analysis.Calculus.Current.physicalBackgroundHessian τ q i i).re)
  simpa only [spatialBackgroundMatrix, Matrix.submatrix_apply, he] using
    (OAI.Analysis.Calculus.Current.physicalBackgroundHessian_trace_bounds a τ q hY hr).2
theorem exists_physical_ball_energy_lower (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
      (h a : ℝ), 0 < h → 0 < a → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3), a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ →
      ∀ (x₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3) (lam m : ℝ), 0 < lam → 0 ≤ m → m ≤ lam ^ (n + 1) →
      Metric.closedBall x₀ h ⊆
        {y | spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0} →
      ∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ),
      ContDiffOn ℝ 2 u (Metric.ball x₀ h) → ContinuousOn u (Metric.closedBall x₀ h) →
      (∀ x ∈ Metric.closedBall x₀ h, u x ≤ 0) →
      (∀ x ∈ Metric.ball x₀ h, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y + u y) x)).PosSemidef) →
      (∀ x ∈ Metric.ball x₀ h, OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y + u y) x) =
        lam * (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re) →
      (∀ x ∈ Metric.ball x₀ h,
        m ≤ (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re) →
      c * h ^ 2 * m ^ (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤
        (-u x₀) * (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x₀) 0 0).re := by
  obtain ⟨c, hc, hb⟩ := exists_ball_energy_lower n (C := 3) (by norm_num)
  refine ⟨c, hc, ?_⟩
  intro R h a hh ha ι _ κ cR cI v z ht x₀ lam m hlam hm hml hball u hu huc hu0 hPSD hPDE hμ
  let B := fun y => lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y
  let μ := fun y => (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re
  have hreg (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3) (hx : x ∈ Metric.closedBall x₀ h) :
      OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) x ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain (OAI.Analysis.PDE.Green.energyComplexTime z) :=
    OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht
      ((show spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 from hball hx).le.trans (by norm_num))
  have hBa (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3) (hx : x ∈ Metric.closedBall x₀ h) :
      ContDiffAt ℝ 2 B x := contDiffAt_const.mul
        (spatial_functions_contDiffAt (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x (hreg x hx)).2
  apply hb x₀ h lam m hh hlam hm hml B u μ
    (fun x hx => (hBa x (Metric.ball_subset_closedBall hx)).contDiffWithinAt) hu
    (fun x hx => (hBa x hx).continuousAt.continuousWithinAt) huc
  · intro x hx
    apply OAI.Analysis.PDE.Dirichlet.complexify_posDef_of_posSemidef_mooreDet_pos _ (hPSD x hx)
    rw [hPDE x hx]
    apply mul_pos hlam
    apply physicalLatticeCurrent_time_pos R h a hh ha.ne' κ cR cI v
    · rw [physicalToNullCurrentPoint_fiber_imaginary]
      exact (hreg x (Metric.ball_subset_closedBall hx)).1
    · rw [physicalToNullCurrentPoint_fiber_imaginary]
      exact (show spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 from
        hball (Metric.ball_subset_closedBall hx)).le
  · intro x hx
    have hr := hreg x (Metric.ball_subset_closedBall hx)
    obtain ⟨w, hw⟩ := spatial_background_outer (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z)
      (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) x) hr.1
    refine ⟨w, ?_, ?_⟩
    · have hs := (spatial_functions_contDiffAt (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x hr).2
      have he := quaternionHessian_linear_combination_at OAI.Analysis.Calculus.Quaternion.threeSlots
        (f := fun _ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 => (0 : ℝ)) contDiffAt_const hs 0 lam
      simp only [zero_mul, zero_add, zero_smul] at he
      change OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => lam * spatialBackgroundFunction (n + 1)
        (OAI.Analysis.PDE.Green.energyComplexTime z) y) x = _
      rw [he, quaternionHessian_spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) x hr.1, hw]
    · rw [← hw]
      exact spatial_background_trace_upper (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) _ hr.1
        (show spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 from
          (show spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 from
            hball (Metric.ball_subset_closedBall hx)).le)
  · exact hPDE
  · exact hμ
  · intro x hx
    exact hu0 x (by simpa only [Metric.mem_closedBall, dist_eq_norm, hx] using (le_refl h))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Output.Pointwise ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Metric OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
theorem packet_output_pointwise_gain {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ K, ‖gaussianVelocity η‖ < 1) (A N F B : ℝ)
    (hA : 0 ≤ A) (hN : 0 ≤ N) (hF : 0 ≤ F) (hB : 0 ≤ B) :
    ∃ c C h₀ L₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 10000 ≤ L₀ ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
      (h L : ℝ), 0 < h → h ≤ h₀ → L₀ ≤ L →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ),
      (∀ k, 0 < κ k) →
      (∀ k i, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (Fintype.card ι : ℝ) ≤ N / h ^ (n + 2) →
      (∀ k, κ k ≤ F / h) → (∀ k, ‖(⟨cR k, cI k⟩ : ℂ)‖ ≤ B) →
      (∀ k, (∑ i, |v k i| ^ 2) ≤ 1 / 1600) →
      ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3, h * L ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ →
      ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      ∀ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ,
      ContDiffOn ℝ 2 u {x | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0} →
      ContinuousOn u {x | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0} →
      (∀ x, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 → u x ≤ 0) →
      (∀ x, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 →
        (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
          largeBackground (n + 1) h * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) x)).PosSemidef) →
      (∀ x, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 →
        OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
          largeBackground (n + 1) h * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) x) =
        largeBackground (n + 1) h *
          (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re) →
      ∀ (y : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)) (q : Option (Fin (n + 1)) → ℂ),
      q ∈ physicalOutputPatch (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) (Real.sqrt L)⁻¹ →
      c * h ^ 2 * (‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) (z (0, 0))) y‖ ^ 2 /
        (C * h ^ (2 * (n + 1)) * L ^ ((gaussianDerivativeOrder (n + 1) : ℝ) + (n + 1)))) ^
          (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤
        (-u (spatialPacketEmbedding (n + 1) y q)) *
          (physicalLatticeCurrent R h (h * L) κ cR cI v
            (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z (spatialPacketEmbedding (n + 1) y q)) 0 0).re := by
  obtain ⟨C, L₀, hC, hL₀, hrec⟩ := packet_output_full_ball hK hpos hv A hA
  obtain ⟨h₀, hh₀, hh₀1, hupper⟩ := physical_density_le_largeBackground n N F B hN hF hB
  obtain ⟨c, hc, hbar⟩ := exists_physical_ball_energy_lower n
  refine ⟨c, C, h₀, L₀, hc, hC, hh₀, hh₀1, hL₀, ?_⟩
  intro R h L hh hhsmall hL ι _ κ cR cI v hκ hm hf hs hcount hfreq hcoeff hvel
    z ht ht' u hu huc hu0 hPSD hPDE y q hq
  have hL0 : 0 < L := by linarith
  have hha : h ≤ h * L := by nlinarith
  let x₀ := spatialPacketEmbedding (n + 1) y q
  let den : ℝ := C * h ^ (2 * (n + 1)) * L ^ ((gaussianDerivativeOrder (n + 1) : ℝ) + (n + 1))
  let m : ℝ := ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) (z (0, 0))) y‖ ^ 2 / den
  have hden : 0 < den := by dsimp [den]; positivity
  have hm0 : 0 ≤ m := div_nonneg (sq_nonneg _) hden.le
  obtain ⟨hball, hlower⟩ := hrec R h L hh hL κ cR cI v hκ hm hf hs z ht ht' y q hq
  have hmlower (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3) (hx : x ∈ closedBall x₀ h) :
      m ≤ (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re := by
    apply (div_le_iff₀ hden).mpr
    simpa only [den, mul_comm, Nat.cast_add, Nat.cast_one, Nat.add_assoc] using hlower x hx
  have hx₀ : x₀ ∈ closedBall x₀ h := mem_closedBall_self hh.le
  have hml : m ≤ largeBackground (n + 1) h ^ (n + 1) :=
    (hmlower x₀ hx₀).trans (hupper R h (h * L) κ cR cI v z x₀ hh hhsmall hha ht
      hκ hcount hfreq hcoeff hvel (hball hx₀).le)
  exact hbar R h (h * L) hh (mul_pos hh hL0) κ cR cI v z ht x₀
    (largeBackground (n + 1) h) m (largeBackground_pos (n + 1) hh) hm0 hml hball u
    (hu.mono (fun x hx => hball (ball_subset_closedBall hx)))
    (huc.mono (fun x hx => show spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 from
      (show spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 from hball hx).le))
    (fun x hx => hu0 x (hball hx).le)
    (fun x hx => hPSD x (hball (ball_subset_closedBall hx)))
    (fun x hx => hPDE x (hball (ball_subset_closedBall hx)))
    (fun x hx => hmlower x (ball_subset_closedBall hx))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Output.Scale ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
theorem output_normalized_power (n : ℕ) {C h L w : ℝ}
    (hC : 0 < C) (hh : 0 < h) (hL : 0 < L) (hw : 0 ≤ w) :
    (w ^ 2 / (C * h ^ (2 * (n + 1)) *
      L ^ ((gaussianDerivativeOrder (n + 1) : ℝ) + (n + 1)))) ^
        (((n : ℝ) + 2) / ((n : ℝ) + 1)) =
    (C ^ (((n : ℝ) + 2) / ((n : ℝ) + 1)))⁻¹ * (h ^ (2 * (n + 2)))⁻¹ *
      L ^ (-(((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        ((gaussianDerivativeOrder (n + 1) : ℝ) + (n + 1))) *
      w ^ (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))) := by
  let q : ℝ := ((n : ℝ) + 2) / ((n : ℝ) + 1)
  let M : ℝ := gaussianDerivativeOrder (n + 1)
  have hwq : (w ^ 2) ^ q = w ^ (2 * q) := by
    rw [← Real.rpow_natCast w 2, ← Real.rpow_mul hw]
    norm_num
  have hhq : (h ^ (2 * (n + 1))) ^ q = h ^ (2 * (n + 2)) := by
    rw [← Real.rpow_natCast h (2 * (n + 1)), ← Real.rpow_mul hh.le, ← Real.rpow_natCast h (2 * (n + 2))]
    congr 1
    dsimp [q]
    push_cast
    field_simp
  have hLq : (L ^ (M + (n + 1))) ^ q = L ^ ((M + (n + 1)) * q) :=
    (Real.rpow_mul hL.le _ _).symm
  change (w ^ 2 / (C * h ^ (2 * (n + 1)) * L ^ (M + (n + 1)))) ^ q =
    (C ^ q)⁻¹ * (h ^ (2 * (n + 2)))⁻¹ * L ^ (-q * (M + (n + 1))) * w ^ (2 * q)
  rw [Real.div_rpow (sq_nonneg _) (by positivity), hwq,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC.le (by positivity), hhq, hLq]
  rw [show -q * (M + (n + 1)) = -((M + (n + 1)) * q) by ring, Real.rpow_neg hL.le]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
theorem output_logarithmic_scale (n : ℕ) {L : ℝ} (hL : 0 < L) :
    L ^ (n + 3) *
      L ^ (-(((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        ((gaussianDerivativeOrder (n + 1) : ℝ) + (n + 1))) =
      L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (gaussianDerivativeOrder (n + 1) : ℝ)) := by
  rw [← Real.rpow_natCast L (n + 3), ← Real.rpow_add hL]
  congr 1
  push_cast
  field_simp
  ring
theorem output_volume_weight_scale (n : ℕ) (c v C : ℝ) {h L : ℝ}
    (hh : 0 < h) (hL : 0 < L) :
    (c * h ^ 2) * (v * h ^ (2 * (n + 2)) * L ^ (n + 3)) *
      ((C ^ (((n : ℝ) + 2) / ((n : ℝ) + 1)))⁻¹ * (h ^ (2 * (n + 2)))⁻¹ *
        L ^ (-(((n : ℝ) + 2) / ((n : ℝ) + 1)) *
          ((gaussianDerivativeOrder (n + 1) : ℝ) + (n + 1)))) =
      (c * v / C ^ (((n : ℝ) + 2) / ((n : ℝ) + 1))) * h ^ 2 *
        L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
          (gaussianDerivativeOrder (n + 1) : ℝ)) := by
  calc
    _ = (c * v / C ^ (((n : ℝ) + 2) / ((n : ℝ) + 1))) * h ^ 2 *
      (L ^ (n + 3) * L ^ (-(((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        ((gaussianDerivativeOrder (n + 1) : ℝ) + (n + 1)))) := by
      field_simp
    _ = _ := by rw [output_logarithmic_scale n hL]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Compact ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Matrix Matrix.Norms.Elementwise
local instance {ι : Type*} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance {ι : Type*} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))
theorem continuous_spatialPacketEmbedding (d : ℕ) :
    Continuous (fun p : OAI.Analysis.Calculus.Current.SpatialSpace d × (Option (Fin d) → ℂ) =>
      spatialPacketEmbedding d p.1 p.2) := by
  simp only [spatialPacketEmbedding_eq_coordinates]
  change Continuous (fun p : OAI.Analysis.Calculus.Current.SpatialSpace d × (Option (Fin d) → ℂ) =>
    (physicalSpatialSplit d).symm (spatialPiCoordinates d p.1, p.2))
  exact (physicalSpatialSplit d).symm.continuous.comp
    (((spatialPiCoordinates d).continuous.comp continuous_fst).prodMk continuous_snd)
theorem isCompact_packetClosedCell {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    IsCompact ((physicalPacketSplit d) ⁻¹' (closedPhysicalSpatialCell R ×ˢ
      {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0})) := by
  have h := ((isCompact_closedPhysicalSpatialCell R).prod
    (OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel a τ ha ht 0 (by norm_num))).image
      (continuous_spatialPacketEmbedding d)
  convert h using 1
  ext y
  constructor
  · intro hy
    refine ⟨physicalPacketSplit d y, hy, ?_⟩
    dsimp only
    rw [← physicalPacketSplit_symm, MeasurableEquiv.symm_apply_apply]
  · rintro ⟨p, hp, rfl⟩
    change physicalPacketSplit d (spatialPacketEmbedding d p.1 p.2) ∈
      closedPhysicalSpatialCell R ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0}
    rw [← physicalPacketSplit_symm, MeasurableEquiv.apply_symm_apply]
    exact hp
theorem integrable_packet_weighted_physicalCell {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ}
    (hu : ContinuousOn u {y | spatialDefiningFunction d a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0}) :
    IntegrableOn (fun y => (-u y) *
      (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) 0 0).re)
      (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z)) := by
  let S := (physicalPacketSplit d) ⁻¹' (closedPhysicalSpatialCell R ×ˢ
    {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q ≤ 0})
  have hS := isCompact_packetClosedCell R a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht
  have hp (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hy : y ∈ S) :
      spatialDefiningFunction d a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 := by
    change physicalPacketSplit d y ∈ closedPhysicalSpatialCell R ×ˢ
      {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q ≤ 0} at hy
    rw [physicalPacketSplit_apply] at hy
    exact hy.2
  have huc : ContinuousOn u S := hu.mono (fun y hy => hp y hy)
  have hAc : ContinuousOn (fun y =>
      (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) 0 0).re) S := by
    intro y hy
    have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht
      ((hp y hy).trans (show (0 : ℝ) ≤ 1 by norm_num))
    have hn : physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ∈
        OAI.Analysis.Calculus.Current.currentNonzeroDomain d := by
      change (physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)).2 none ≠ 0
      rw [physicalToNullCurrentPoint_fiber_imaginary]
      exact hreg.1
    have hc := (latticeRegularizedCurrent_contDiffAt R h a hh κ cR cI v _ hn).continuousAt
    have hf : Continuous (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z) :=
      (OAI.Analysis.PDE.Green.continuous_fiberEmbedding (d + 1) 3).comp (continuous_const.prodMk continuous_id)
    have htc : Continuous (OAI.Analysis.Calculus.Current.timeComponent (d := d)) := by
      unfold OAI.Analysis.Calculus.Current.timeComponent
      apply Continuous.div_const
      apply Quaternion.continuous_re.comp
      fun_prop
    have hpnull : Continuous (physicalToNullCurrentPoint d) := by
      unfold physicalToNullCurrentPoint
      fun_prop
    simp only [physicalLatticeCurrent_time_entry]
    exact (htc.continuousAt.comp (hc.comp (x := y)
      (f := fun y => physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y))
      (hpnull.comp hf).continuousAt)).continuousWithinAt
  apply ((huc.neg.mul hAc).integrableOn_compact (μ := volume) hS).mono_set
  rw [physicalPacketSplit_latticeCell]
  exact preimage_mono (Set.prod_mono subset_rfl (fun q hq =>
    show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q ≤ 0 from
      (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q < 0 from hq).le))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.PatchIntegral ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
theorem integrableOn_packet_product {d : ℕ} {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    {T : Set (Option (Fin d) → ℂ)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ}
    (hf : IntegrableOn f ((physicalPacketSplit d) ⁻¹' (S ×ˢ T))) :
    IntegrableOn (fun p : OAI.Analysis.Calculus.Current.SpatialSpace d × (Option (Fin d) → ℂ) =>
      f (spatialPacketEmbedding d p.1 p.2)) (S ×ˢ T) := by
  let e := physicalPacketSplit d
  have hST := hS.prod hT
  have hpre : MeasurableSet (e ⁻¹' (S ×ˢ T)) := hST.preimage e.measurable
  have hi := (measurePreserving_physicalPacketSplit d).symm.integrable_comp_of_integrable
    ((integrable_indicator_iff hpre).mpr hf)
  have heq : (fun p => ((e ⁻¹' (S ×ˢ T)).indicator f) (e.symm p)) =
      (S ×ˢ T).indicator (fun p => f (spatialPacketEmbedding d p.1 p.2)) := by
    ext p
    have hp : e.symm p ∈ e ⁻¹' (S ×ˢ T) ↔ p ∈ S ×ˢ T := by
      change e (e.symm p) ∈ S ×ˢ T ↔ _
      rw [e.apply_symm_apply]
    by_cases h : p ∈ S ×ˢ T
    · rw [Set.indicator_of_mem (hp.mpr h), Set.indicator_of_mem h]
      congr 1
      exact physicalPacketSplit_symm d p.1 p.2
    · rw [Set.indicator_of_notMem (fun hc => h (hp.mp hc)), Set.indicator_of_notMem h]
  change Integrable (fun p => ((e ⁻¹' (S ×ˢ T)).indicator f) (e.symm p)) volume at hi
  rw [heq] at hi
  exact (integrable_indicator_iff hST).mp hi
theorem product_patch_integral_lower {d : ℕ} {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    {T P : Set (Option (Fin d) → ℂ)} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hP : MeasurableSet P) (hPT : P ⊆ T) (hPf : volume P ≠ ⊤)
    {f : OAI.Analysis.Calculus.Current.SpatialSpace d × (Option (Fin d) → ℂ) → ℝ} {g : OAI.Analysis.Calculus.Current.SpatialSpace d → ℝ}
    (hf : IntegrableOn f (S ×ˢ T)) (hg : IntegrableOn g S)
    (hf0 : ∀ p ∈ S ×ˢ T, 0 ≤ f p) (c : ℝ)
    (hlower : ∀ y ∈ S, ∀ q ∈ P, c * g y ≤ f (y, q)) :
    c * volume.real P * (∫ y in S, g y) ≤ ∫ p in S ×ˢ T, f p := by
  have hpconst : Integrable (fun _ : Option (Fin d) → ℂ => (1 : ℝ)) (volume.restrict P) :=
    integrableOn_const hPf
  have hgprod : IntegrableOn (fun p : OAI.Analysis.Calculus.Current.SpatialSpace d × (Option (Fin d) → ℂ) => c * g p.1)
      (S ×ˢ P) := by
    have hh := (hg.const_mul c).mul_prod hpconst
    change Integrable _ (volume.restrict (S ×ˢ P))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [mul_one] using hh
  have hsub : S ×ˢ P ⊆ S ×ˢ T := Set.prod_mono subset_rfl hPT
  have hlow := setIntegral_mono_on hgprod (hf.mono_set hsub) (hS.prod hP)
    (fun p hp => hlower p.1 hp.1 p.2 hp.2)
  have hmono := setIntegral_mono_set hf ((ae_restrict_iff' (hS.prod hT)).mpr
    (Filter.Eventually.of_forall hf0)) (Filter.Eventually.of_forall hsub)
  have he : (∫ p in S ×ˢ P, c * g p.1) = c * volume.real P * (∫ y in S, g y) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    calc
      _ = (∫ y in S, c * g y) * (∫ _ in P, (1 : ℝ)) := by
        simpa only [mul_one] using integral_prod_mul (fun y => c * g y)
          (fun _ : Option (Fin d) → ℂ => (1 : ℝ))
      _ = _ := by
        rw [integral_const_mul, integral_const]
        simp only [smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
        ring
  rw [he] at hlow
  exact hlow.trans hmono
theorem physical_patch_integral_lower {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (τ : ℂ)
    {P : Set (Option (Fin d) → ℂ)}
    (hT : MeasurableSet {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0})
    (hP : MeasurableSet P) (hPT : P ⊆ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0})
    (hPf : volume P ≠ ⊤) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ} {g : OAI.Analysis.Calculus.Current.SpatialSpace d → ℝ}
    (hf : IntegrableOn f (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber d a τ)) (hg : IntegrableOn g (closedPhysicalSpatialCell R))
    (hf0 : ∀ y, spatialDefiningFunction d a τ y < 0 → 0 ≤ f y) (c : ℝ)
    (hlower : ∀ y ∈ closedPhysicalSpatialCell R, ∀ q ∈ P, c * g y ≤ f (spatialPacketEmbedding d y q)) :
    c * volume.real P * (∫ y in physicalSpatialCell R, g y) ≤
      ∫ y in spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) '' OAI.Analysis.PDE.Green.physicalSpatialFiber d a τ, f y := by
  rw [physicalPacketSplit_latticeCell] at hf ⊢
  have hS := (isCompact_closedPhysicalSpatialCell R).measurableSet
  have hprod := integrableOn_packet_product hS hT hf
  have hl := product_patch_integral_lower hS hT hP hPT hPf hprod hg
    (fun p hp => hf0 _ (by rw [spatialPacketEmbedding_defining]; exact hp.2)) c hlower
  rw [integral_closedPhysicalSpatialCell R] at hl
  apply hl.trans_eq
  rw [physicalPacketSplit_setIntegral hS hT hf]
  rw [Measure.volume_eq_prod] at hprod ⊢
  rw [setIntegral_prod _ hprod]
  exact integral_integral_swap
    (by simpa only [Measure.prod_restrict, IntegrableOn, Function.uncurry_def] using hprod)
theorem isCompact_physicalOutputPatch {d : ℕ} (a : ℝ) (τ : ℂ) (γ : ℝ)
    (_ : 0 < a) (_ : a ≤ ‖τ‖) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 100) :
    IsCompact (physicalOutputPatch (d := d) a τ γ) := by
  apply (isCompact_outputParameterPatch d γ).image_of_continuousOn
  intro u hu
  exact (OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse a τ u (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator
    (OAI.Analysis.PDE.Green.openFiberParameterBall_subset d (outputParameterPatch_subset hγ hγ1 hu)))).continuousAt.continuousWithinAt
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Output.X0 ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Metric _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
theorem packet_output_X0_lower {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ K, ‖gaussianVelocity η‖ < 1) (A N F B : ℝ)
    (hA : 0 ≤ A) (hN : 0 ≤ N) (hF : 0 ≤ F) (hB : 0 ≤ B) :
    ∃ c h₀ L₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 10000 ≤ L₀ ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
      (h L : ℝ), 0 < h → h ≤ h₀ → L₀ ≤ L →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ),
      (∀ k, 0 < κ k) →
      (∀ k i, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (Fintype.card ι : ℝ) ≤ N / h ^ (n + 2) →
      (∀ k, κ k ≤ F / h) → (∀ k, ‖(⟨cR k, cI k⟩ : ℂ)‖ ≤ B) →
      (∀ k, (∑ i, |v k i| ^ 2) ≤ 1 / 1600) →
      ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3, h * L ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ →
      ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      ∀ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ,
      ContDiffOn ℝ 2 u {x | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0} →
      ContinuousOn u {x | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0} →
      (∀ x, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 → u x ≤ 0) →
      (∀ x, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 →
        (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
          largeBackground (n + 1) h * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) x)).PosSemidef) →
      (∀ x, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 →
        OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
          largeBackground (n + 1) h * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) x) =
        largeBackground (n + 1) h *
          (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re) →
      c * h ^ 2 * L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (gaussianDerivativeOrder (n + 1) : ℝ)) *
        (∫ y in physicalSpatialCell R,
          ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) (z (0, 0))) y‖ ^
            (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
      ∫ x in spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z),
        (-u x) * (physicalLatticeCurrent R h (h * L) κ cR cI v
          (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re := by
  obtain ⟨c, C, h₀, L₀, hc, hC, hh₀, hh₀1, hL₀, hpoint⟩ :=
    packet_output_pointwise_gain hK hpos hv A N F B hA hN hF hB
  obtain ⟨v₀, hv₀, hvol⟩ := physicalOutputPatch_volume_semiclassical (n + 1)
  let p : ℝ := ((n : ℝ) + 2) / ((n : ℝ) + 1)
  have hp : 0 < p := by dsimp [p]; positivity
  refine ⟨c * v₀ / C ^ p, h₀, L₀, by positivity, hh₀, hh₀1, hL₀, ?_⟩
  intro R h L hh hsmall hL ι _ κ cR cI v hκ hm hf hs hcount hfreq hcoeff hvel
    z ht ht' u hu huc hu0 hPSD hPDE
  have hL0 : 0 < L := by linarith
  have ha : 0 < h * L := mul_pos hh hL0
  let τ := OAI.Analysis.PDE.Green.energyComplexTime z
  let P := physicalOutputPatch (d := n + 1) (h * L) τ (Real.sqrt L)⁻¹
  have hγ0 : 0 ≤ (Real.sqrt L)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg L)
  have hγ1 : (Real.sqrt L)⁻¹ ≤ (1 / 100 : ℝ) := by
    have h100 : 100 ≤ Real.sqrt L := by
      rw [Real.le_sqrt (by norm_num) hL0.le]
      norm_num
      linarith
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) h100
  have hPc : IsCompact P := isCompact_physicalOutputPatch (h * L) τ (Real.sqrt L)⁻¹ ha ht hγ0 hγ1
  have hPT := physicalOutputPatch_subset (d := n + 1) (h * L) τ (Real.sqrt L)⁻¹ ha ht hγ0 hγ1
  let den : ℝ := C * h ^ (2 * (n + 1)) * L ^ ((gaussianDerivativeOrder (n + 1) : ℝ) + (n + 1))
  let w := packetBaseWave κ cR cI v (physicalNullTime (n + 1) (z (0, 0)))
  let g : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) → ℝ := fun y => (‖w y‖ ^ 2 / den) ^ p
  have hden : 0 < den := by dsimp [den]; positivity
  have hw : Continuous w := continuous_finiteWave _ _
  have hgc : Continuous g :=
    ((hw.norm.pow 2).div_const den).rpow_const (fun _ => Or.inr hp.le)
  let f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ := fun x => (-u x) *
    (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re
  have hfi := integrable_packet_weighted_physicalCell R h (h * L) hh ha κ cR cI v z ht huc
  have hf0 (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hx : spatialDefiningFunction (n + 1) (h * L) τ x < 0) : 0 ≤ f x := by
    apply mul_nonneg (neg_nonneg.mpr (hu0 x hx.le))
    apply le_of_lt
    apply physicalLatticeCurrent_time_pos R h (h * L) hh ha.ne' κ cR cI v
    · rw [physicalToNullCurrentPoint_fiber_imaginary]
      exact (OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular (h * L) τ ha ht
        (hx.le.trans (by norm_num))).1
    · rw [physicalToNullCurrentPoint_fiber_imaginary]
      exact hx.le
  have hlow (y : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)) (_hy : y ∈ closedPhysicalSpatialCell R)
      (q : Option (Fin (n + 1)) → ℂ) (hq : q ∈ P) :
      (c * h ^ 2) * g y ≤ f (spatialPacketEmbedding (n + 1) y q) :=
    hpoint R h L hh hsmall hL κ cR cI v hκ hm hf hs hcount hfreq hcoeff hvel
      z ht ht' u hu huc hu0 hPSD hPDE y q hq
  have hraw := physical_patch_integral_lower R (h * L) τ
    (OAI.Analysis.PDE.Green.isOpen_physical_fiber (h * L) τ ha ht).measurableSet
    hPc.measurableSet hPT hPc.measure_ne_top hfi
    (hgc.continuousOn.integrableOn_compact (isCompact_closedPhysicalSpatialCell R)) hf0
    (c * h ^ 2) hlow
  have hg0 : 0 ≤ ∫ y in physicalSpatialCell R, g y :=
    integral_nonneg (fun y => Real.rpow_nonneg (div_nonneg (sq_nonneg _) hden.le) p)
  have hvbound := hvol h L τ hh (hL₀.trans hL) ht ht'
  have hsmallvol := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hvbound (mul_nonneg hc.le (sq_nonneg h))) hg0
  have hbound := hsmallvol.trans hraw
  let D : ℝ := (C ^ p)⁻¹ * (h ^ (2 * (n + 2)))⁻¹ *
    L ^ (-p * ((gaussianDerivativeOrder (n + 1) : ℝ) + (n + 1)))
  have hgeq : g = fun y => D * ‖w y‖ ^ (2 * p) := by
    funext y
    exact output_normalized_power n hC hh hL0 (norm_nonneg (w y))
  rw [hgeq, integral_const_mul] at hbound
  change (c * h ^ 2) * (v₀ * h ^ (2 * (n + 2)) * L ^ (n + 3)) *
    (D * (∫ y in physicalSpatialCell R, ‖w y‖ ^ (2 * p))) ≤ _ at hbound
  rw [← mul_assoc, output_volume_weight_scale n c v₀ C hh hL0] at hbound
  exact hbound
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Output.Normalized ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Metric _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
theorem packet_output_X0_normalized {n : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hcap : ∀ η ∈ K, ‖gaussianVelocity η‖ ≤ 1 / 40) (A : ℝ) (hA : 0 ≤ A) :
    ∃ c h₀ L₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ 10000 ≤ L₀ ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)),
      (∀ j, ‖R (EuclideanSpace.single j 1)‖ ≤ 1) →
      ∀ (h L : ℝ), 0 < h → h ≤ h₀ → L₀ ≤ L →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (m : ι → Option (Fin (n + 1)) → ℤ), Function.Injective m →
      (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      (∀ y, ‖packetBaseWave κ cR cI v 0 y‖ ≤ 1) →
      ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3, h * L ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ →
      ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      ∀ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ,
      ContDiffOn ℝ 2 u {x | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0} →
      ContinuousOn u {x | spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0} →
      (∀ x, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 → u x ≤ 0) →
      (∀ x, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 →
        (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
          largeBackground (n + 1) h * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) x)).PosSemidef) →
      (∀ x, spatialDefiningFunction (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 →
        OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
          largeBackground (n + 1) h * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) x) =
        largeBackground (n + 1) h *
          (physicalLatticeCurrent R h (h * L) κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re) →
      c * h ^ 2 * L ^ (1 - (((n : ℝ) + 2) / ((n : ℝ) + 1)) *
        (gaussianDerivativeOrder (n + 1) : ℝ)) *
        (∫ y in physicalSpatialCell R,
          ‖packetBaseWave κ cR cI v (physicalNullTime (n + 1) (z (0, 0))) y‖ ^
            (2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)))) ≤
      ∫ x in spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z),
        (-u x) * (physicalLatticeCurrent R h (h * L) κ cR cI v
          (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re := by
  obtain ⟨N, hN, hcount⟩ := compact_angular_frequency_count hK
  obtain ⟨F, hF, hfreq⟩ := compact_packet_frequency_bound hK
  have hv : ∀ η ∈ K, ‖gaussianVelocity η‖ < 1 := by
    intro η hη
    linarith [hcap η hη]
  obtain ⟨c, h₀, L₀, hc, hh₀, hh₀1, hL₀, hbound⟩ :=
    packet_output_X0_lower hK hpos hv A N F 1 hA hN.le hF.le (by norm_num)
  refine ⟨c, h₀, L₀, hc, hh₀, hh₀1, hL₀, ?_⟩
  intro R hR h L hh hsmall hL ι _ κ cR cI v m hinj hκ hm hf hs hnorm
  apply hbound R h L hh hsmall hL κ cR cI v hκ (fun k i => ⟨m k i, hm k i⟩) hf hs
  · apply (le_div_iff₀ (pow_pos hh (n + 2))).mpr
    exact hcount R hR h hh (hsmall.trans hh₀1) _ m hinj hf hm
  · intro k
    exact hfreq (v k) hh (hκ k) (hf k)
  · exact packet_coefficient_le_one R κ cR cI v m hinj hm hnorm
  · intro k
    exact packet_velocity_bound (v k) hh (hκ k) (hcap _ (hf k))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.WeakLaplacian ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory InnerProductSpace Laplacian Filter
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem continuous_laplacian_of_contDiff_two {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Δ f) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply continuous_finsetSum
  intro i _
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdd : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := hd.fderiv_right (by norm_num)
  exact (hdd.continuous.clm_apply continuous_const).clm_apply continuous_const
omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E] in
theorem second_directional_eq_hessian {f : E → ℝ} (hf : ContDiff ℝ 2 f) (v x : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x v = (fderiv ℝ (fderiv ℝ f) x v) v := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  rw [fderiv_clm_apply (hd.differentiable (by norm_num) x) (differentiableAt_const v)]
  simp
theorem integral_second_directional_test {f η : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hη : ContDiff ℝ 2 η) (hs : HasCompactSupport η) (v : E) :
    (∫ x, f x * fderiv ℝ (fun y => fderiv ℝ η y v) x v) =
      ∫ x, η x * fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  have hdf : ContDiff ℝ 1 (fun x => fderiv ℝ f x v) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hdη : ContDiff ℝ 1 (fun x => fderiv ℝ η x v) :=
    (hη.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hddf : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x v) :=
    (hdf.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply continuous_const
  have hddη : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ η y v) x v) :=
    (hdη.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply continuous_const
  have hsη := hs.fderiv_apply ℝ v
  have hssη := hsη.fderiv_apply ℝ v
  have hfirst := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure E))
    ((hddf.mul hη.continuous).integrable_of_hasCompactSupport hs.mul_left)
    ((hdf.continuous.mul hdη.continuous).integrable_of_hasCompactSupport hsη.mul_left)
    ((hdf.continuous.mul hη.continuous).integrable_of_hasCompactSupport hs.mul_left)
    (fun x _ => hdf.differentiable (by norm_num) x)
    (fun x _ => hη.differentiable (by norm_num) x)
  have hsecond := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure E))
    ((hdf.continuous.mul hdη.continuous).integrable_of_hasCompactSupport hsη.mul_left)
    ((hf.continuous.mul hddη).integrable_of_hasCompactSupport hssη.mul_left)
    ((hf.continuous.mul hdη.continuous).integrable_of_hasCompactSupport hsη.mul_left)
    (fun x _ => hf.differentiable (by norm_num) x)
    (fun x _ => hdη.differentiable (by norm_num) x)
  rw [hsecond, hfirst, neg_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  exact mul_comm _ _
theorem integral_laplacian_test {f η : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hη : ContDiff ℝ 2 η) (hs : HasCompactSupport η) :
    (∫ x, (Δ η) x * f x) = ∫ x, η x * (Δ f) x := by
  let v := stdOrthonormalBasis ℝ E
  have hformula (g : E → ℝ) (hg : ContDiff ℝ 2 g) (x : E) :
      Δ g x = ∑ i, fderiv ℝ (fun y => fderiv ℝ g y (v i)) x (v i) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g v]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      second_directional_eq_hessian hg]
  simp_rw [hformula η hη, hformula f hf, Finset.sum_mul, Finset.mul_sum]
  have hL (i) : Integrable (fun x =>
      fderiv ℝ (fun y => fderiv ℝ η y (v i)) x (v i) * f x) := by
    have hd : ContDiff ℝ 1 (fun y => fderiv ℝ η y (v i)) :=
      (hη.fderiv_right (by norm_num)).clm_apply contDiff_const
    have hdd : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ η y (v i)) x (v i)) :=
      (hd.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply continuous_const
    exact (hdd.mul hf.continuous).integrable_of_hasCompactSupport
      ((hs.fderiv_apply ℝ (v i)).fderiv_apply ℝ (v i)).mul_right
  have hR (i) : Integrable (fun x =>
      η x * fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i)) := by
    have hd : ContDiff ℝ 1 (fun y => fderiv ℝ f y (v i)) :=
      (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
    have hdd : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i)) :=
      (hd.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply continuous_const
    exact (hη.continuous.mul hdd).integrable_of_hasCompactSupport hs.mul_right
  rw [integral_finsetSum _ (fun i _ => hL i), integral_finsetSum _ (fun i _ => hR i)]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [mul_comm] using integral_second_directional_test hf hη hs (v i)
theorem laplacian_eq_of_weak_identity {f g : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : Continuous g)
    (hweak : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∫ x, (Δ η) x * f x) = ∫ x, η x * g x) : Δ f = g := by
  have hΔ := continuous_laplacian_of_contDiff_two hf
  apply Measure.eq_of_ae_eq (μ := volume) _ hΔ hg
  apply ae_eq_of_integral_contDiff_smul_eq hΔ.locallyIntegrable hg.locallyIntegrable
  intro η hη hs
  simp only [smul_eq_mul]
  rw [← integral_laplacian_test hf (hη.of_le (by norm_cast)) hs]
  exact hweak η hη hs
theorem nonpos_of_nonpositive_test_integrals {g : E → ℝ} (hg : Continuous g)
    {U : Set E} (hU : IsOpen U)
    (htest : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∀ x, 0 ≤ η x) → (∫ x, η x * g x) ≤ 0) :
    ∀ x ∈ U, g x ≤ 0 := by
  intro x hx
  by_contra! hpos
  have hnb : U ∩ {y | 0 < g y} ∈ nhds x :=
    inter_mem (hU.mem_nhds hx) ((isOpen_lt continuous_const hg).mem_nhds hpos)
  obtain ⟨η, hsU, hs, hη, hrange, hxη⟩ := exists_contDiff_tsupport_subset (n := ⊤) hnb
  have hηnonneg (y : E) : 0 ≤ η y := (hrange ⟨y, rfl⟩).1
  have hnonneg (y : E) : 0 ≤ η y * g y := by
    by_cases hy : η y = 0
    · simp [hy]
    · exact mul_nonneg (hηnonneg y) (hsU (subset_tsupport η hy)).2.le
  have hprod : Continuous (fun y => η y * g y) := hη.continuous.mul hg
  have hpositive : 0 < ∫ y, η y * g y :=
    hprod.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x) hs.mul_right hnonneg
      (by simpa only [hxη, one_mul] using hpos.ne')
  exact (htest η hη hs (hsU.trans Set.inter_subset_left) hηnonneg).not_gt hpositive
theorem laplacian_le_of_weak_inequality {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {U : Set E} (hU : IsOpen U) {δ : ℝ}
    (hweak : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∀ x, 0 ≤ η x) →
      (∫ x, (Δ η) x * f x) ≤ δ * ∫ x, η x) :
    ∀ x ∈ U, Δ f x ≤ δ := by
  have hΔ := continuous_laplacian_of_contDiff_two hf
  have hnonpos : ∀ x ∈ U, Δ f x - δ ≤ 0 :=
    nonpos_of_nonpositive_test_integrals (g := fun x => Δ f x - δ)
      (hΔ.sub continuous_const) hU (by
    intro η hη hs hsU hn
    have hi₁ : Integrable (fun x => η x * Δ f x) :=
      (hη.continuous.mul hΔ).integrable_of_hasCompactSupport hs.mul_right
    have hi₂ : Integrable (fun x => η x * δ) :=
      (hη.continuous.mul continuous_const).integrable_of_hasCompactSupport hs.mul_right
    simp_rw [mul_sub]
    rw [integral_sub hi₁ hi₂, integral_mul_const,
      ← integral_laplacian_test hf (hη.of_le (by norm_cast)) hs]
    linarith [hweak η hη hs hsU hn])
  intro x hx
  exact sub_nonpos.mp (hnonpos x hx)
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.LocalLaplacian ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory InnerProductSpace Laplacian Filter Set Metric
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem exists_global_contDiff_two_eq_near {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : x ∈ U) :
    ∃ F : E → ℝ, ∃ V : Set E, ContDiff ℝ 2 F ∧ IsOpen V ∧ x ∈ V ∧
      V ⊆ U ∧ EqOn F f V := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let b : ContDiffBump x :=
    { rIn := r / 4, rOut := r / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hs : tsupport b ⊆ U := by
    rw [b.tsupport_eq]
    intro y hy
    apply hball
    have hy' : dist y x ≤ r / 2 := hy
    exact lt_of_le_of_lt hy' (by linarith)
  refine ⟨fun y => b y * f y, ball x (r / 4), ?_, isOpen_ball, mem_ball_self (by positivity),
    ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport b
    · exact b.contDiffAt.mul ((hf y (hs hy)).contDiffAt (hU.mem_nhds (hs hy)))
    · apply (show ContDiffAt ℝ 2 (fun _ : E => (0 : ℝ)) y from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp only [hz, Pi.zero_apply, zero_mul]
  · intro y hy
    exact hball (lt_trans (show dist y x < r / 4 from hy) (by linarith))
  · intro y hy
    dsimp only
    rw [b.one_of_mem_closedBall (show dist y x ≤ b.rIn from
      (show dist y x < r / 4 from hy).le), one_mul]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
theorem laplacian_le_of_weak_inequality_on {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {δ : ℝ}
    (hweak : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∀ x, 0 ≤ η x) →
      (∫ x, (Δ η) x * f x) ≤ δ * ∫ x, η x) :
    ∀ x ∈ U, Δ f x ≤ δ := by
  intro x hx
  obtain ⟨F, V, hF, hV, hxV, hVU, heq⟩ := exists_global_contDiff_two_eq_near hU hf hx
  have hbound : ∀ y ∈ V, Δ F y ≤ δ := laplacian_le_of_weak_inequality hF hV (by
    intro η hη hs hsV hn
    have he : (∫ y, Δ η y * F y) = ∫ y, Δ η y * f y := by
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : y ∈ V
      · rw [heq hy]
      · have hys : y ∉ tsupport η := fun h => hy (hsV h)
        have hz : Δ η y = 0 := by
          rw [(laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hys)).self_of_nhds]
          simp only [Pi.zero_def, laplacian_const, Pi.zero_apply]
        simp only [hz, zero_mul]
    rw [he]
    exact hweak η hη hs (hsV.trans hVU) hn)
  have he : F =ᶠ[𝓝 x] f := eventuallyEq_of_mem (hV.mem_nhds hxV) heq
  simpa only [(laplacian_congr_nhds he).self_of_nhds] using hbound x hxV
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem continuous_mul_of_support_inside {a g : E → ℝ} (ha : Continuous a)
    {U : Set E} (hU : IsOpen U) (hg : ContinuousOn g U) (hs : tsupport a ⊆ U) :
    Continuous (fun x => a x * g x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport a
  · exact ha.continuousAt.mul ((hg x (hs hx)).continuousAt (hU.mem_nhds (hs hx)))
  · apply (show ContinuousAt (fun _ : E => (0 : ℝ)) x from continuousAt_const).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [hy, Pi.zero_apply, zero_mul]
theorem laplacian_le_of_weak_forcing_on {f g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContinuousOn g U) {δ : ℝ}
    (hbound : ∀ x ∈ U, g x ≤ δ)
    (hweak : ∀ η : E → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∫ x, Δ η x * f x) = ∫ x, η x * g x) :
    ∀ x ∈ U, Δ f x ≤ δ := by
  apply laplacian_le_of_weak_inequality_on hU hf
  intro η hη hs hsU hn
  rw [hweak η hη hs hsU]
  have hi : Integrable (fun x => η x * g x) :=
    (continuous_mul_of_support_inside hη.continuous hU hg hsU).integrable_of_hasCompactSupport
      hs.mul_right
  have hc : Integrable (fun x => η x * δ) :=
    (hη.continuous.mul continuous_const).integrable_of_hasCompactSupport hs.mul_right
  calc
    _ ≤ ∫ x, η x * δ := integral_mono hi hc (fun x => by
      by_cases hx : x ∈ tsupport η
      · exact mul_le_mul_of_nonneg_left (hbound x (hsU hx)) (hn x)
      · have hz : η x = 0 := by
          by_contra h
          exact hx (subset_tsupport η h)
        simp only [hz, zero_mul, le_refl])
    _ = _ := by rw [integral_mul_const, mul_comm]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.MeanKernel ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Filter Metric InnerProductSpace
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public noncomputable def meanPotential (x : E) : ℝ := expNegInvGlue (1 - ‖x‖ ^ 2)
public noncomputable def meanWeight (x : E) : ℝ := 2 * deriv expNegInvGlue (1 - ‖x‖ ^ 2)
omit [FiniteDimensional ℝ E] in
theorem contDiff_meanPotential : ContDiff ℝ ∞ (meanPotential : E → ℝ) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
omit [FiniteDimensional ℝ E] in
theorem contDiff_meanWeight : ContDiff ℝ ∞ (meanWeight : E → ℝ) := by
  have hd : ContDiff ℝ ∞ (deriv expNegInvGlue) :=
    (contDiff_infty_iff_deriv.mp expNegInvGlue.contDiff).2
  exact contDiff_const.mul (hd.comp (contDiff_const.sub (contDiff_norm_sq ℝ)))
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanPotential_nonneg (x : E) : 0 ≤ meanPotential x := expNegInvGlue.nonneg _
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanWeight_nonneg (x : E) : 0 ≤ meanWeight x :=
  mul_nonneg (by norm_num) expNegInvGlue.monotone.deriv_nonneg
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanPotential_zero {x : E} (hx : 1 ≤ ‖x‖) : meanPotential x = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  nlinarith
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanWeight_zero {x : E} (hx : 1 < ‖x‖) : meanWeight x = 0 := by
  have hs : 1 - ‖x‖ ^ 2 < 0 := by nlinarith
  have he : expNegInvGlue =ᶠ[𝓝 (1 - ‖x‖ ^ 2)] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
    exact expNegInvGlue.zero_of_nonpos (le_of_lt ht)
  simp only [meanWeight, he.deriv_eq, deriv_const, mul_zero]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanPotential_support : tsupport (meanPotential : E → ℝ) ⊆ closedBall 0 1 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  simp only [mem_closedBall, dist_zero_right]
  by_contra hn
  exact hx (meanPotential_zero (le_of_lt (lt_of_not_ge hn)))
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem meanWeight_support : tsupport (meanWeight : E → ℝ) ⊆ closedBall 0 1 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  simp only [mem_closedBall, dist_zero_right]
  by_contra hn
  exact hx (meanWeight_zero (lt_of_not_ge hn))
theorem hasCompactSupport_meanPotential : HasCompactSupport (meanPotential : E → ℝ) :=
  (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _) meanPotential_support
theorem hasCompactSupport_meanWeight : HasCompactSupport (meanWeight : E → ℝ) :=
  (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _) meanWeight_support
omit [FiniteDimensional ℝ E] in
theorem fderiv_meanPotential (x y : E) :
    fderiv ℝ meanPotential x y = -meanWeight x * ⟪x, y⟫_ℝ := by
  have hs := ((show ContDiff ℝ ∞ expNegInvGlue from
    expNegInvGlue.contDiff).differentiable (by simp) (1 - ‖x‖ ^ 2)).hasDerivAt
  have hi := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1
  have h := hs.comp_hasFDerivAt x hi
  change HasFDerivAt (meanPotential : E → ℝ) _ x at h
  rw [h.fderiv]
  simp [meanWeight]
  ring
variable [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
theorem integrable_meanWeight : Integrable (meanWeight : E → ℝ) :=
  contDiff_meanWeight.continuous.integrable_of_hasCompactSupport hasCompactSupport_meanWeight
theorem integral_meanWeight_pos [Nontrivial E] : 0 < ∫ x : E, meanWeight x := by
  have hd : deriv expNegInvGlue 1 = expNegInvGlue 1 := by
    simpa using (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) 1).deriv
  apply contDiff_meanWeight.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := (0 : E)) hasCompactSupport_meanWeight meanWeight_nonneg
  simp only [meanWeight, norm_zero, zero_pow two_ne_zero, sub_zero, hd]
  exact ne_of_gt (mul_pos (by norm_num) (expNegInvGlue.pos_of_pos (by norm_num)))
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E)] in
theorem meanWeight_pos {x : E} (hx : ‖x‖ < 1) : 0 < meanWeight x := by
  have ht : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hd (t : ℝ) : deriv expNegInvGlue t = (t⁻¹) ^ 2 * expNegInvGlue t := by
    simpa using (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) t).deriv
  rw [meanWeight, hd]
  exact mul_pos (by norm_num) (mul_pos (sq_pos_of_pos (inv_pos.mpr ht)) (expNegInvGlue.pos_of_pos ht))
omit [MeasureSpace E] [BorelSpace E] [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E)] in
theorem meanWeight_lower_on_half_ball : ∃ c : ℝ, 0 < c ∧
    ∀ x ∈ closedBall (0 : E) (1 / 2), c ≤ meanWeight x := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall (0 : E) (1 / 2)).exists_isMinOn
    ⟨0, by simp⟩ contDiff_meanWeight.continuous.continuousOn
  refine ⟨meanWeight x, meanWeight_pos ?_, hmin⟩
  have hn : ‖x‖ ≤ 1 / 2 := by simpa using hx
  linarith
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.MeanIdentity ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set InnerProductSpace Laplacian
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
theorem integral_mean_radial_derivative {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    (∫ x, meanWeight x * fderiv ℝ f x x) = ∫ x, meanPotential x * Δ f x := by
  let v := stdOrthonormalBasis ℝ E
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD (i) : ContDiff ℝ 1 (fun x => fderiv ℝ f x (v i)) :=
    hdf.clm_apply contDiff_const
  have hDD (i) : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i)) :=
    ((hD i).fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.clm_apply
      continuous_const
  have hL (i) : Integrable (fun x => meanWeight x * ⟪x, v i⟫_ℝ * fderiv ℝ f x (v i)) :=
    ((contDiff_meanWeight.continuous.mul (continuous_id.inner continuous_const)).mul
      (hD i).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_meanWeight.mul_right.mul_right)
  have hR (i) : Integrable (fun x => meanPotential x *
      fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i)) :=
    (contDiff_meanPotential.continuous.mul (hDD i)).integrable_of_hasCompactSupport
      hasCompactSupport_meanPotential.mul_right
  have hIBP (i) :
      (∫ x, meanWeight x * ⟪x, v i⟫_ℝ * fderiv ℝ f x (v i)) =
        ∫ x, meanPotential x * fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i) := by
    have hpD : Continuous (fun x : E => fderiv ℝ meanPotential x (v i)) :=
      (contDiff_meanPotential.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ ∞ by simp)).continuous.clm_apply
        continuous_const
    have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure E))
      ((hpD.mul (hD i).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_meanPotential.fderiv_apply ℝ (v i)).mul_right)
      (hR i)
      ((contDiff_meanPotential.continuous.mul (hD i).continuous).integrable_of_hasCompactSupport
        hasCompactSupport_meanPotential.mul_right)
      (fun x _ => contDiff_meanPotential.differentiable (by simp) x)
      (fun x _ => (hD i).differentiable (by norm_num) x)
    simp_rw [fderiv_meanPotential, neg_mul, integral_neg, neg_neg] at hh
    exact hh.symm
  have he (x : E) : meanWeight x * fderiv ℝ f x x =
      ∑ i, meanWeight x * ⟪x, v i⟫_ℝ * fderiv ℝ f x (v i) := by
    have hsum := congrArg (fderiv ℝ f x) (v.sum_repr' x)
    simp only [map_sum, map_smul, smul_eq_mul] at hsum
    rw [← hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm]
    ring
  have hΔ (x : E) : meanPotential x * Δ f x =
      ∑ i, meanPotential x * fderiv ℝ (fun y => fderiv ℝ f y (v i)) x (v i) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f v, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [second_directional_eq_hessian hf]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [he, hΔ]
  rw [integral_finsetSum _ (fun i _ => hL i), integral_finsetSum _ (fun i _ => hR i)]
  exact Finset.sum_congr rfl (fun i _ => hIBP i)
omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem laplacian_affine_dilate {f : E → ℝ} (hf : ContDiff ℝ 2 f) (a : E) (r : ℝ) (x : E) :
    Δ (fun y => f (a + r • y)) x = r ^ 2 * Δ f (a + r • x) := by
  have hg : ContDiff ℝ 2 (fun y => f (a + y)) := hf.comp (contDiff_const.add contDiff_id)
  have hh := iteratedFDeriv_comp_const_smul r hg
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  rw [show (fun y => f (a + r • y)) = (fun y => (fun z => f (a + z)) (r • y)) from rfl, hh]
  simp only [iteratedFDeriv_comp_add_left, smul_apply, smul_eq_mul,
    Finset.mul_sum]
theorem mean_radial_derivative_nonpos {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hΔ : ∀ x ∈ Metric.closedBall (0 : E) 1, Δ f x ≤ 0) :
    (∫ x, meanWeight x * fderiv ℝ f x x) ≤ 0 := by
  rw [integral_mean_radial_derivative hf]
  apply integral_nonpos
  intro x
  change meanPotential x * Δ f x ≤ 0
  by_cases hx : x ∈ Metric.closedBall (0 : E) 1
  · exact mul_nonpos_of_nonneg_of_nonpos (meanPotential_nonneg x) (hΔ x hx)
  · have hn : 1 < ‖x‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    rw [meanPotential_zero hn.le, zero_mul]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.WeightedAverage ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Filter Metric InnerProductSpace
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
public noncomputable def weightedBallAverage (f : E → ℝ) (x : E) (r : ℝ) : ℝ :=
  ∫ y, meanWeight y * f (x + r • y)
theorem hasDerivAt_weightedBallAverage {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) (r : ℝ) :
    HasDerivAt (weightedBallAverage f x)
      (∫ y, meanWeight y * fderiv ℝ f (x + r • y) y) r := by
  have hdf := (hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).continuous
  have hc : Continuous (fun p : ℝ × E => meanWeight p.2 * fderiv ℝ f (x + p.1 • p.2) p.2) :=
    (contDiff_meanWeight.continuous.comp continuous_snd).mul
      ((hdf.comp (continuous_const.add (continuous_fst.smul continuous_snd))).clm_apply continuous_snd)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r 1).prod
    (isCompact_closedBall (0 : E) 1)).exists_bound_of_continuousOn hc.continuousOn
  let D := max C 0
  have hD : 0 ≤ D := le_max_right _ _
  let β : ContDiffBump (0 : E) :=
    {rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num}
  have hb : Integrable (fun y : E => D * β y) :=
    (continuous_const.mul β.continuous).integrable_of_hasCompactSupport β.hasCompactSupport.mul_left
  have hd (s : ℝ) (y : E) : HasDerivAt (fun t : ℝ => meanWeight y * f (x + t • y))
      (meanWeight y * fderiv ℝ f (x + s • y) y) s := by
    have hg : HasDerivAt (fun t : ℝ => x + t • y) y s :=
      by simpa using ((hasDerivAt_id s).smul_const y).const_add x
    exact ((hf.differentiable (by norm_num) (x + s • y)).hasFDerivAt.comp_hasDerivAt s hg).const_mul
      (meanWeight y)
  have hF (s : ℝ) : Continuous (fun y : E => meanWeight y * f (x + s • y)) :=
    contDiff_meanWeight.continuous.mul (hf.continuous.comp (continuous_const.add (continuous_id.const_smul s)))
  have hcont' : Continuous (fun y : E => meanWeight y * fderiv ℝ f (x + r • y) y) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure E)) (F := fun s y => meanWeight y * f (x + s • y))
    (F' := fun s y => meanWeight y * fderiv ℝ f (x + s • y) y)
    (closedBall_mem_nhds r (by norm_num : (0 : ℝ) < 1))
    (Filter.Eventually.of_forall (fun s => (hF s).aestronglyMeasurable))
    ((hF r).integrable_of_hasCompactSupport hasCompactSupport_meanWeight.mul_right)
    hcont'.aestronglyMeasurable (bound := fun y => D * β y) ?_ hb
    (Filter.Eventually.of_forall (fun y s _ => hd s y))
  · exact h.2
  · apply Filter.Eventually.of_forall
    intro y s hs
    by_cases hy : y ∈ closedBall (0 : E) 1
    · have he : β y = 1 := β.one_of_mem_closedBall hy
      rw [he, mul_one]
      exact (hC (s, y) ⟨hs, hy⟩).trans (le_max_left _ _)
    · have hw : meanWeight y = 0 := by
        apply meanWeight_zero
        simpa only [mem_closedBall, dist_zero_right, not_le] using hy
      rw [hw, zero_mul, norm_zero]
      exact mul_nonneg hD β.nonneg
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.LocalSupermean ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
theorem derivative_weightedBallAverage_nonpos {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (x : E) {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hΔ : ∀ y ∈ closedBall x R, Δ f y ≤ 0) :
    deriv (weightedBallAverage f x) r ≤ 0 := by
  let g : E → ℝ := fun y => f (x + r • y)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_const.add (contDiff_id.const_smul r))
  have hnonpos : (∫ y, meanWeight y * fderiv ℝ g y y) ≤ 0 :=
    mean_radial_derivative_nonpos hg (by
      intro y hy
      change Δ (fun y => f (x + r • y)) y ≤ 0
      rw [laplacian_affine_dilate hf]
      apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hΔ _ _)
      simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
      have hy' : ‖y‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hy
      exact (mul_le_of_le_one_right hr.le hy').trans hrR)
  have hdg (y : E) : fderiv ℝ g y y = r * fderiv ℝ f (x + r • y) y := by
    have hin : HasFDerivAt (fun z : E => x + r • z) (r • ContinuousLinearMap.id ℝ E) y :=
      (((ContinuousLinearMap.id ℝ E).hasFDerivAt).const_smul r).const_add x
    have h := (hf.differentiable (by norm_num) (x + r • y)).hasFDerivAt.comp y hin
    change HasFDerivAt g _ y at h
    rw [h.fderiv]
    simp
  have he : r * deriv (weightedBallAverage f x) r = ∫ y, meanWeight y * fderiv ℝ g y y := by
    rw [(hasDerivAt_weightedBallAverage hf x r).deriv, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [hdg]
    ring
  have hprod : r * deriv (weightedBallAverage f x) r ≤ 0 := he.symm ▸ hnonpos
  nlinarith
theorem weightedBallAverage_le {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (x : E) {R : ℝ} (hR : 0 ≤ R) (hΔ : ∀ y ∈ closedBall x R, Δ f y ≤ 0) :
    weightedBallAverage f x R ≤ f x * ∫ y : E, meanWeight y := by
  have hd : Differentiable ℝ (weightedBallAverage f x) :=
    fun r => (hasDerivAt_weightedBallAverage hf x r).differentiableAt
  have hm : AntitoneOn (weightedBallAverage f x) (Icc 0 R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hd.continuous.continuousOn hd.differentiableOn
    intro r hr
    rw [interior_Icc] at hr
    exact derivative_weightedBallAverage_nonpos hf x hr.1 hr.2.le hΔ
  have he : weightedBallAverage f x 0 = f x * ∫ y : E, meanWeight y := by
    simp [weightedBallAverage, integral_const_mul, mul_comm]
  rw [← he]
  exact hm ⟨le_rfl, hR⟩ ⟨hR, le_rfl⟩ hR
theorem normalized_weightedBallAverage_le [Nontrivial E] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (x : E) {R : ℝ} (hR : 0 ≤ R)
    (hΔ : ∀ y ∈ closedBall x R, Δ f y ≤ 0) :
    weightedBallAverage f x R / (∫ y : E, meanWeight y) ≤ f x :=
  (div_le_iff₀ integral_meanWeight_pos).mpr (weightedBallAverage_le hf x hR hΔ)
theorem weightedBallAverage_le_of_contDiffOn {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (x : E) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hball : closedBall x R ⊆ U) (hΔ : ∀ y ∈ closedBall x r, Δ f y ≤ 0) :
    weightedBallAverage f x r ≤ f x * ∫ y : E, meanWeight y := by
  let β : ContDiffBump x :=
    {rIn := (r + R) / 2, rOut := R, rIn_pos := by linarith,
      rIn_lt_rOut := by linarith}
  let F : E → ℝ := fun y => β y * f y
  have hsupport : tsupport β ⊆ U := by
    rw [β.tsupport_eq]
    exact hball
  have hF : ContDiff ℝ 2 F := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport β
    · exact β.contDiffAt.mul ((hf y (hsupport hy)).contDiffAt (hU.mem_nhds (hsupport hy)))
    · apply (show ContDiffAt ℝ 2 (fun _ : E => (0 : ℝ)) y from contDiffAt_const).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [F, hz]
  have he (y : E) (hy : y ∈ closedBall x r) : F =ᶠ[nhds y] f := by
    have hyn : y ∈ ball x β.rIn := by
      change dist y x < (r + R) / 2
      have hy' : dist y x ≤ r := hy
      linarith
    filter_upwards [β.eventuallyEq_one_of_mem_ball hyn] with z hz
    change β z = 1 at hz
    simp [F, hz]
  have hFF : weightedBallAverage F x r = weightedBallAverage f x r := by
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hw : meanWeight y = 0
    · simp only [hw, zero_mul]
    · have hy : y ∈ closedBall (0 : E) 1 := meanWeight_support (subset_tsupport _ hw)
      have hp : x + r • y ∈ closedBall x r := by
        simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hr]
        have hy' : ‖y‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hy
        exact mul_le_of_le_one_right hr hy'
      rw [(he _ hp).self_of_nhds]
  have hbound := weightedBallAverage_le hF x hr (fun y hy => by
    rw [(laplacian_congr_nhds (he y hy)).self_of_nhds]
    exact hΔ y hy)
  rw [hFF, (he x (mem_closedBall_self hr)).self_of_nhds] at hbound
  exact hbound
theorem normalized_weightedBallAverage_le_of_contDiffOn [Nontrivial E]
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : E) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hball : closedBall x R ⊆ U)
    (hΔ : ∀ y ∈ closedBall x r, Δ f y ≤ 0) :
    weightedBallAverage f x r / (∫ y : E, meanWeight y) ≤ f x :=
  (div_le_iff₀ integral_meanWeight_pos).mpr
    (weightedBallAverage_le_of_contDiffOn hU hf x hr hrR hball hΔ)
theorem weightedBallAverage_eq_of_harmonic {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (x : E) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hball : closedBall x R ⊆ U)
    (hΔ : ∀ y ∈ closedBall x r, Δ f y = 0) :
    weightedBallAverage f x r = f x * ∫ y : E, meanWeight y := by
  apply le_antisymm (weightedBallAverage_le_of_contDiffOn hU hf x hr hrR hball
    (fun y hy => (hΔ y hy).le))
  have hneg := weightedBallAverage_le_of_contDiffOn hU hf.neg x hr hrR hball (by
    intro y hy
    change Δ (-f) y ≤ 0
    rw [laplacian_neg]
    simp [hΔ y hy])
  have he : weightedBallAverage (-f) x r = -weightedBallAverage f x r := by
    simp only [weightedBallAverage, Pi.neg_apply, mul_neg, integral_neg]
  change weightedBallAverage (-f) x r ≤ (-f) x * ∫ y : E, meanWeight y at hneg
  rw [he] at hneg
  simp only [Pi.neg_apply, neg_mul] at hneg
  linarith
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Annulus ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped Topology ContDiff
public noncomputable def annulusLog (a b : ℝ) (z : ℂ) : ℝ :=
  (Real.log ‖z‖ - Real.log a) / (Real.log b - Real.log a)
theorem harmonicAt_annulusLog (a b : ℝ) {z : ℂ} (hz : z ≠ 0) :
    HarmonicAt (annulusLog a b) z := by
  have hlog : HarmonicAt (fun z : ℂ => Real.log ‖z‖) z :=
    analyticAt_id.harmonicAt_log_norm hz
  have h := (hlog.sub (harmonicAt_const (Real.log a))).const_smul
    (c := (Real.log b - Real.log a)⁻¹)
  convert h using 1
  funext w
  simp [annulusLog, div_eq_mul_inv, mul_comm]
theorem annulusLog_inner (a b : ℝ) {z : ℂ} (hz : ‖z‖ = a) : annulusLog a b z = 0 := by
  simp [annulusLog, hz]
theorem annulusLog_outer {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {z : ℂ} (hz : ‖z‖ = b) : annulusLog a b z = 1 := by
  have hd : 0 < Real.log b - Real.log a := sub_pos.mpr (Real.log_lt_log ha hab)
  simp [annulusLog, hz, hd.ne']
theorem annulusLog_mem_Icc {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {z : ℂ} (haz : a ≤ ‖z‖) (hzb : ‖z‖ ≤ b) : annulusLog a b z ∈ Icc 0 1 := by
  have hd : 0 < Real.log b - Real.log a := sub_pos.mpr (Real.log_lt_log ha hab)
  have hla : Real.log a ≤ Real.log ‖z‖ := Real.log_le_log ha haz
  have hlb : Real.log ‖z‖ ≤ Real.log b := Real.log_le_log (ha.trans_le haz) hzb
  constructor
  · exact div_nonneg (sub_nonneg.mpr hla) hd.le
  · exact (div_le_one hd).mpr (sub_le_sub_right hlb _)
theorem annulusLog_weighted_mean (a b : ℝ) (z : ℂ) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hR : R < ‖z‖) :
    weightedBallAverage (annulusLog a b) z r =
      annulusLog a b z * ∫ y : ℂ, meanWeight y := by
  have hU : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hh : HarmonicOnNhd (annulusLog a b) ({0}ᶜ : Set ℂ) := by
    intro w hw
    exact harmonicAt_annulusLog a b (by simpa using hw)
  have hball : closedBall z R ⊆ ({0}ᶜ : Set ℂ) := by
    intro w hw
    simp only [mem_compl_iff, mem_singleton_iff]
    intro hz
    subst w
    have hn : ‖z‖ ≤ R := by simpa only [mem_closedBall, dist_zero_left] using hw
    linarith
  apply weightedBallAverage_eq_of_harmonic hU hh.contDiffOn z hr hrR hball
  intro w hw
  exact (hh w (hball (closedBall_subset_closedBall hrR.le hw))).2.self_of_nhds
theorem annulusLog_at_four_a {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ = 4 * a) :
    annulusLog (2 * a) 1 z = Real.log 2 / Real.log (1 / (2 * a)) := by
  have h2a : (2 * a : ℝ) ≠ 0 := by positivity
  have ha0 := ha.ne'
  have hnum : Real.log (4 * a) - Real.log (2 * a) = Real.log 2 := by
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) ha0,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ha0]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num,
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    rw [h4]
    ring
  rw [annulusLog, hz, hnum, Real.log_div one_ne_zero h2a, Real.log_one]
theorem annulusLog_complement {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {z : ℂ} (hz : z ≠ 0) :
    1 - annulusLog a b z = Real.log (b / ‖z‖) / Real.log (b / a) := by
  have hb := ha.trans hab
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hd : Real.log b - Real.log a ≠ 0 := (sub_pos.mpr (Real.log_lt_log ha hab)).ne'
  rw [annulusLog, Real.log_div hb.ne' hn, Real.log_div hb.ne' ha.ne']
  field_simp
  ring
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.RadialBarrier ===
section
namespace OAI.Analysis.PDE.Concentration
open Set
public noncomputable def cylinderRadialBarrier (r : ℝ) : ℝ :=
  (1 + r ^ 2 / 100) * (Real.log 3 - Real.log r) + (r ^ 2 - 9) / 100
public noncomputable def cylinderRadialBarrierDeriv (r : ℝ) : ℝ :=
  r / 50 * (Real.log 3 - Real.log r) + r / 100 - 1 / r
theorem contDiffOn_cylinderRadialBarrier :
    ContDiffOn ℝ 2 cylinderRadialBarrier (Ioi 0) := by
  have hl : ContDiffOn ℝ 2 Real.log (Ioi 0) :=
    fun r hr => (Real.contDiffAt_log.mpr hr.ne').contDiffWithinAt
  exact ((contDiffOn_const.add ((contDiffOn_id.pow 2).div_const 100)).mul
    (contDiffOn_const.sub hl)).add (((contDiffOn_id.pow 2).sub contDiffOn_const).div_const 100)
theorem hasDerivAt_cylinderRadialBarrier {r : ℝ} (hr : 0 < r) :
    HasDerivAt cylinderRadialBarrier (cylinderRadialBarrierDeriv r) r := by
  have hlog := (Real.hasDerivAt_log hr.ne').const_sub (Real.log 3)
  have hsq := (hasDerivAt_id r).pow 2
  have h := (((hsq.div_const 100).const_add 1).mul hlog).add
    ((hsq.sub_const 9).div_const 100)
  exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp [cylinderRadialBarrier])).congr_deriv (by
    dsimp [cylinderRadialBarrierDeriv]; field_simp; ring)
theorem hasDerivAt_cylinderRadialBarrierDeriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt cylinderRadialBarrierDeriv
      ((Real.log 3 - Real.log r) / 50 - 1 / 100 + 1 / r ^ 2) r := by
  have hlog := (Real.hasDerivAt_log hr.ne').const_sub (Real.log 3)
  have h := ((((hasDerivAt_id r).div_const 50).mul hlog).add
    ((hasDerivAt_id r).div_const 100)).sub ((hasDerivAt_id r).inv hr.ne')
  exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp [cylinderRadialBarrierDeriv, one_div])).congr_deriv (by
    dsimp only [id_eq]; field_simp; ring)
theorem cylinderRadialBarrier_radial_laplacian {r : ℝ} (hr : 0 < r) :
    deriv (deriv cylinderRadialBarrier) r + deriv cylinderRadialBarrier r / r =
      (Real.log 3 - Real.log r) / 25 := by
  have he : deriv cylinderRadialBarrier =ᶠ[nhds r] cylinderRadialBarrierDeriv := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
    exact (hasDerivAt_cylinderRadialBarrier hx).deriv
  rw [he.deriv_eq, (hasDerivAt_cylinderRadialBarrierDeriv hr).deriv,
    (hasDerivAt_cylinderRadialBarrier hr).deriv]
  dsimp [cylinderRadialBarrierDeriv]
  field_simp
  ring
@[simp] theorem cylinderRadialBarrier_three : cylinderRadialBarrier 3 = 0 := by
  norm_num [cylinderRadialBarrier]
theorem cylinderRadialBarrier_bounds {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 3) :
    (Real.log 3 - Real.log r) / 2 ≤ cylinderRadialBarrier r ∧
      cylinderRadialBarrier r ≤ 2 * (Real.log 3 - Real.log r) := by
  let t := Real.log 3 - Real.log r
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hr hr3)
  have hl : Real.log (r / 3) ≤ r / 3 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hr.ne' (by norm_num : (3 : ℝ) ≠ 0)] at hl
  have hquad : 9 - r ^ 2 ≤ 18 * t := by
    dsimp [t]
    nlinarith [sq_nonneg (r - 3)]
  have hr2 : r ^ 2 ≤ 9 := by nlinarith
  have hmul : r ^ 2 * t ≤ 9 * t := mul_le_mul_of_nonneg_right hr2 ht
  have hnonneg : 0 ≤ r ^ 2 * t := mul_nonneg (sq_nonneg r) ht
  change t / 2 ≤ (1 + r ^ 2 / 100) * t + (r ^ 2 - 9) / 100 ∧
    (1 + r ^ 2 / 100) * t + (r ^ 2 - 9) / 100 ≤ 2 * t
  constructor <;> nlinarith
theorem cylinderRadialBarrier_pos {r : ℝ} (hr : 0 < r) (hr3 : r < 3) :
    0 < cylinderRadialBarrier r := by
  have hl : 0 < Real.log 3 - Real.log r := sub_pos.mpr (Real.log_lt_log hr hr3)
  exact (half_pos hl).trans_le (cylinderRadialBarrier_bounds hr hr3.le).1
theorem cylinderRadialBarrier_subsolution {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 3) :
    cylinderRadialBarrier r / 100 ≤
      deriv (deriv cylinderRadialBarrier) r + deriv cylinderRadialBarrier r / r := by
  rw [cylinderRadialBarrier_radial_laplacian hr]
  have hb := (cylinderRadialBarrier_bounds hr hr3).2
  have hl := sub_nonneg.mpr (Real.log_le_log hr hr3)
  linarith
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.RadialComparison ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter
open scoped Topology ContDiff
public noncomputable def radialHelmholtz (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r + deriv f r / r - f r / 100
theorem radialHelmholtz_maximum {f : ℝ → ℝ} {a b : ℝ} (_ : a < b)
    (hct : ContinuousOn f (Icc a b)) (hf : ContDiffOn ℝ 2 f (Ioo a b))
    (hL : ∀ r ∈ Ioo a b, 0 ≤ radialHelmholtz f r) (ha : f a ≤ 0) (hb : f b ≤ 0) :
    ∀ r ∈ Icc a b, f r ≤ 0 := by
  intro r hr
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hr⟩ hct
  by_cases hzi : z ∈ Ioo a b
  · have hlocal : IsLocalMax f z := hmax.isLocalMax
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hzi) Ioo_subset_Icc_self)
    obtain ⟨F, V, hF, hV, hzV, _, hEq⟩ :=
      exists_global_contDiff_two_eq_near isOpen_Ioo hf hzi
    have he : F =ᶠ[nhds z] f := eventuallyEq_of_mem (hV.mem_nhds hzV) hEq
    have hlocalF : IsLocalMax F z := by
      filter_upwards [he, hlocal] with y hy hfy
      rw [hy, he.self_of_nhds]
      exact hfy
    have hdd : deriv (deriv f) z ≤ 0 := by
      rw [← he.deriv.deriv_eq]
      exact OAI.Analysis.PDE.Dirichlet.second_deriv_nonpos_of_localMax hF hlocalF
    have hfirst : deriv f z = 0 := hlocal.deriv_eq_zero
    have hh := hL z hzi
    dsimp [radialHelmholtz] at hh
    rw [hfirst, zero_div, add_zero] at hh
    exact (hmax hr).trans (by linarith)
  · have hze : z = a ∨ z = b := by
      rcases hz with ⟨hza, hzb⟩
      simp only [mem_Ioo, not_and_or, not_lt] at hzi
      rcases hzi with h | h
      · exact Or.inl (le_antisymm h hza)
      · exact Or.inr (le_antisymm hzb h)
    exact (hmax hr).trans (hze.elim (fun h => h ▸ ha) (fun h => h ▸ hb))
theorem radialHelmholtz_sub {f g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U) {r : ℝ} (hr : r ∈ U) :
    radialHelmholtz (fun x => f x - g x) r = radialHelmholtz f r - radialHelmholtz g r := by
  have hfd (x : ℝ) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
    ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hgd (x : ℝ) (hx : x ∈ U) : DifferentiableAt ℝ g x :=
    ((hg x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have he : deriv (fun x => f x - g x) =ᶠ[nhds r] (fun x => deriv f x - deriv g x) := by
    filter_upwards [hU.mem_nhds hr] with x hx
    exact deriv_fun_sub (hfd x hx) (hgd x hx)
  have hdf : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have hdg : ContDiffOn ℝ 1 (deriv g) U := hg.deriv_of_isOpen hU (by norm_num)
  have hdfd : DifferentiableAt ℝ (deriv f) r :=
    ((hdf r hr).contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num)
  have hdgd : DifferentiableAt ℝ (deriv g) r :=
    ((hdg r hr).contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num)
  dsimp [radialHelmholtz]
  rw [he.deriv_eq, he.self_of_nhds, deriv_fun_sub hdfd hdgd]
  ring
theorem radialHelmholtz_const_mul {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (c : ℝ) {r : ℝ} (hr : r ∈ U) :
    radialHelmholtz (fun x => c * f x) r = c * radialHelmholtz f r := by
  have hfd (x : ℝ) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
    ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have he : deriv (fun x => c * f x) =ᶠ[nhds r] (fun x => c * deriv f x) := by
    filter_upwards [hU.mem_nhds hr] with x hx
    exact deriv_const_mul c (hfd x hx)
  have hdf : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have hdfd : DifferentiableAt ℝ (deriv f) r :=
    ((hdf r hr).contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num)
  dsimp [radialHelmholtz]
  rw [he.deriv_eq, he.self_of_nhds, deriv_const_mul c hdfd]
  ring
theorem radialHelmholtz_comparison {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfct : ContinuousOn f (Icc a b)) (hgct : ContinuousOn g (Icc a b))
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) (hg : ContDiffOn ℝ 2 g (Ioo a b))
    (hL : ∀ r ∈ Ioo a b, radialHelmholtz g r ≤ radialHelmholtz f r)
    (ha : f a ≤ g a) (hb : f b ≤ g b) : ∀ r ∈ Icc a b, f r ≤ g r := by
  have hh := radialHelmholtz_maximum hab (hfct.sub hgct) (hf.sub hg)
    (fun r hr => by
      change 0 ≤ radialHelmholtz (fun x => f x - g x) r
      rw [radialHelmholtz_sub isOpen_Ioo hf hg hr]
      exact sub_nonneg.mpr (hL r hr))
    (sub_nonpos.mpr ha) (sub_nonpos.mpr hb)
  intro r hr
  exact sub_nonpos.mp (hh r hr)
theorem radialHelmholtz_logarithmic_lower {H : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (ha3 : a < 3) (hct : ContinuousOn H (Icc a 3))
    (hH : ContDiffOn ℝ 2 H (Ioo a 3))
    (hL : ∀ r ∈ Ioo a 3, radialHelmholtz H r ≤ 0)
    (hHa : 0 ≤ H a) (hH3 : 0 ≤ H 3) :
    ∀ r ∈ Icc a 3,
      H a / cylinderRadialBarrier a * cylinderRadialBarrier r ≤ H r := by
  let c := H a / cylinderRadialBarrier a
  have hRpos := cylinderRadialBarrier_pos ha ha3
  have hc : 0 ≤ c := div_nonneg hHa hRpos.le
  have hsub : Icc a 3 ⊆ Ioi 0 := fun r hr => ha.trans_le hr.1
  have hRc : ContinuousOn cylinderRadialBarrier (Icc a 3) :=
    contDiffOn_cylinderRadialBarrier.continuousOn.mono hsub
  have hRd : ContDiffOn ℝ 2 cylinderRadialBarrier (Ioo a 3) :=
    contDiffOn_cylinderRadialBarrier.mono (Ioo_subset_Icc_self.trans hsub)
  apply radialHelmholtz_comparison ha3 (continuousOn_const.mul hRc) hct
    (contDiffOn_const.mul hRd) hH
  · intro r hr
    change radialHelmholtz H r ≤ radialHelmholtz (fun x => c * cylinderRadialBarrier x) r
    rw [radialHelmholtz_const_mul isOpen_Ioo hRd c hr]
    apply (hL r hr).trans
    apply mul_nonneg hc
    exact sub_nonneg.mpr (cylinderRadialBarrier_subsolution (ha.trans hr.1) hr.2.le)
  · change c * cylinderRadialBarrier a ≤ H a
    dsimp [c]
    rw [div_mul_cancel₀ _ hRpos.ne']
  · change c * cylinderRadialBarrier 3 ≤ H 3
    simpa only [cylinderRadialBarrier_three, mul_zero] using hH3
theorem radialHelmholtz_unit_lower {H : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hct : ContinuousOn H (Icc a 3))
    (hH : ContDiffOn ℝ 2 H (Ioo a 3))
    (hL : ∀ r ∈ Ioo a 3, radialHelmholtz H r ≤ 0)
    (hHa : 0 ≤ H a) (hH3 : 0 ≤ H 3) :
    H a * (Real.log 3 / (4 * (Real.log 3 - Real.log a))) ≤ H 1 := by
  have ha3 : a < 3 := by linarith
  have hb := radialHelmholtz_logarithmic_lower ha ha3 hct hH hL hHa hH3 1
    ⟨ha1.le, by norm_num⟩
  have hRa := cylinderRadialBarrier_pos ha ha3
  have hR1 := cylinderRadialBarrier_pos (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3)
  have hlog : 0 < Real.log 3 - Real.log a := sub_pos.mpr (Real.log_lt_log ha ha3)
  have hlow : Real.log 3 / 2 ≤ cylinderRadialBarrier 1 := by
    simpa using (cylinderRadialBarrier_bounds (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) ≤ 3)).1
  have hupper := (cylinderRadialBarrier_bounds ha ha3.le).2
  apply le_trans _ hb
  calc
    _ = H a * ((Real.log 3 / 2) / (2 * (Real.log 3 - Real.log a))) := by
      field_simp
      ; ring
    _ ≤ H a * (cylinderRadialBarrier 1 / cylinderRadialBarrier a) := by
      apply mul_le_mul_of_nonneg_left _ hHa
      exact div_le_div₀ (by positivity) hlow hRa hupper
    _ = _ := by ring
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.Calculus ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Laplacian InnerProductSpace
open scoped Topology ContDiff
public abbrev CylinderSpace := EuclideanSpace ℝ (Fin 3)
public noncomputable def cylinderAxis (i : Fin 3) : CylinderSpace :=
  EuclideanSpace.basisFun (Fin 3) ℝ i
public noncomputable def cylinderRadial (θ : ℝ) : CylinderSpace :=
  Real.cos θ • cylinderAxis 1 + Real.sin θ • cylinderAxis 2
public noncomputable def cylinderAngular (θ : ℝ) : CylinderSpace :=
  -Real.sin θ • cylinderAxis 1 + Real.cos θ • cylinderAxis 2
public noncomputable def cylinderPoint (t r θ : ℝ) : CylinderSpace :=
  t • cylinderAxis 0 + r • cylinderRadial θ
theorem hasDerivAt_cylinderRadial (θ : ℝ) :
    HasDerivAt cylinderRadial (cylinderAngular θ) θ := by
  exact ((Real.hasDerivAt_cos θ).smul_const _).add ((Real.hasDerivAt_sin θ).smul_const _)
theorem hasDerivAt_cylinderAngular (θ : ℝ) :
    HasDerivAt cylinderAngular (-cylinderRadial θ) θ := by
  exact ((((Real.hasDerivAt_sin θ).neg).smul_const (cylinderAxis 1)).add
    ((Real.hasDerivAt_cos θ).smul_const (cylinderAxis 2))).congr_deriv (by
    simp [cylinderRadial, neg_smul, add_comm])
theorem hasDerivAt_cylinderPoint_time (t r θ : ℝ) :
    HasDerivAt (fun s => cylinderPoint s r θ) (cylinderAxis 0) t := by
  simpa [cylinderPoint] using ((hasDerivAt_id t).smul_const (cylinderAxis 0)).add_const (r • cylinderRadial θ)
theorem hasDerivAt_cylinderPoint_radius (t r θ : ℝ) :
    HasDerivAt (fun s => cylinderPoint t s θ) (cylinderRadial θ) r := by
  simpa [cylinderPoint] using ((hasDerivAt_id r).smul_const (cylinderRadial θ)).const_add (t • cylinderAxis 0)
theorem hasDerivAt_cylinderPoint_angle (t r θ : ℝ) :
    HasDerivAt (fun s => cylinderPoint t r s) (r • cylinderAngular θ) θ := by
  exact ((hasDerivAt_cylinderRadial θ).const_smul r).const_add _
theorem cylinderPoint_add_two_pi (t r θ : ℝ) :
    cylinderPoint t r (θ + 2 * Real.pi) = cylinderPoint t r θ := by
  simp [cylinderPoint, cylinderRadial]
theorem cylinderAngular_add_two_pi (θ : ℝ) :
    cylinderAngular (θ + 2 * Real.pi) = cylinderAngular θ := by
  simp [cylinderAngular]
theorem contDiff_cylinderPoint :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => cylinderPoint p.1 p.2.1 p.2.2) := by
  exact (contDiff_fst.smul contDiff_const).add
    ((contDiff_fst.comp contDiff_snd).smul
      ((((Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd)).smul contDiff_const).add
        ((Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).smul contDiff_const))))
section Curve
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem second_deriv_along_curve {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {γ v : ℝ → E} (hγ : ∀ s, HasDerivAt γ (v s) s) {s : ℝ} {a : E}
    (hv : HasDerivAt v a s) :
    deriv (deriv (fun s => f (γ s))) s =
      (fderiv ℝ (fderiv ℝ f) (γ s) (v s)) (v s) + fderiv ℝ f (γ s) a := by
  have he : deriv (fun s => f (γ s)) = fun s => fderiv ℝ f (γ s) (v s) := by
    funext t
    exact (((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (hγ t)).deriv
  rw [he]
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact (((hdf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt s
    (hγ s)).clm_apply hv).deriv
end Curve
theorem cylinder_second_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) :
    deriv (deriv (fun s => f (cylinderPoint t s θ))) r =
      (fderiv ℝ (fderiv ℝ f) (cylinderPoint t r θ) (cylinderRadial θ)) (cylinderRadial θ) := by
  simpa using second_deriv_along_curve hf (fun s => hasDerivAt_cylinderPoint_radius t s θ)
    (hasDerivAt_const r (cylinderRadial θ))
theorem cylinder_second_time {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) :
    deriv (deriv (fun s => f (cylinderPoint s r θ))) t =
      (fderiv ℝ (fderiv ℝ f) (cylinderPoint t r θ) (cylinderAxis 0)) (cylinderAxis 0) := by
  simpa using second_deriv_along_curve hf (fun s => hasDerivAt_cylinderPoint_time s r θ)
    (hasDerivAt_const t (cylinderAxis 0))
theorem cylinder_second_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) :
    deriv (deriv (fun s => f (cylinderPoint t r s))) θ =
      r ^ 2 * ((fderiv ℝ (fderiv ℝ f) (cylinderPoint t r θ) (cylinderAngular θ)) (cylinderAngular θ)) -
        r * fderiv ℝ f (cylinderPoint t r θ) (cylinderRadial θ) := by
  rw [second_deriv_along_curve hf (fun s => hasDerivAt_cylinderPoint_angle t r s)
    ((hasDerivAt_cylinderAngular θ).const_smul r)]
  simp only [map_smul, map_neg, smul_apply, smul_eq_mul]
  ring
theorem cylinder_first_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) :
    deriv (fun s => f (cylinderPoint t s θ)) r =
      fderiv ℝ f (cylinderPoint t r θ) (cylinderRadial θ) := by
  exact (((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt r
    (hasDerivAt_cylinderPoint_radius t r θ)).deriv
theorem cylinder_hessian_rotation (B : CylinderSpace →L[ℝ] CylinderSpace →L[ℝ] ℝ) (θ : ℝ) :
    B (cylinderRadial θ) (cylinderRadial θ) + B (cylinderAngular θ) (cylinderAngular θ) =
      B (cylinderAxis 1) (cylinderAxis 1) + B (cylinderAxis 2) (cylinderAxis 2) := by
  simp only [cylinderRadial, cylinderAngular, map_add, map_smul,
    add_apply, smul_apply, smul_eq_mul]
  calc
    _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
      (B (cylinderAxis 1) (cylinderAxis 1) + B (cylinderAxis 2) (cylinderAxis 2)) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]
theorem cylinder_laplacian_identity {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) (hr : r ≠ 0) :
    deriv (deriv (fun s => f (cylinderPoint t s θ))) r +
      deriv (fun s => f (cylinderPoint t s θ)) r / r +
      deriv (deriv (fun s => f (cylinderPoint t r s))) θ / r ^ 2 +
      deriv (deriv (fun s => f (cylinderPoint s r θ))) t = Δ f (cylinderPoint t r θ) := by
  rw [cylinder_second_radius hf, cylinder_first_radius hf, cylinder_second_angle hf,
    cylinder_second_time hf]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Fin.sum_univ_three]
  have he := cylinder_hessian_rotation (fderiv ℝ (fderiv ℝ f) (cylinderPoint t r θ)) θ
  dsimp [cylinderAxis] at he ⊢
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * r ^ 2) he]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.IntervalAverage ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set OAI.Analysis.PDE.Green
open scoped ContDiff Topology
section Smooth
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
theorem contDiff_intervalAverage {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a ≤ b) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..b, f (x, t)) := by
  have hh := OAI.Analysis.PDE.Green.contDiffOn_compact_setIntegral volume (K := Icc a b) (S := Ioc a b)
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self (by simp)
    isOpen_univ isOpen_univ f hf.contDiffOn (fun _ _ _ _ => mem_univ _)
  simp only [← intervalIntegral.integral_of_le hab] at hh
  exact contDiffOn_univ.mp hh
end Smooth
theorem deriv_intervalAverage {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    deriv (fun x => ∫ t in a..b, f (x, t)) x =
      ∫ t in a..b, deriv (fun y => f (y, t)) x := by
  let K := Icc a b
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let ν : Measure K := (volume.restrict (Ioc a b)).comap Subtype.val
  have hh := OAI.Analysis.PDE.Green.hasFDerivAt_compact_parametric_integral (μ := ν) isOpen_univ isOpen_univ
    f hf.contDiffOn (fun t : K => (t : ℝ)) continuous_subtype_val
    (fun _ _ _ => mem_univ _) (mem_univ x)
  have hint (g : ℝ → ℝ) : (∫ t : K, g t ∂ν) = ∫ t in a..b, g t := by
    have h := integral_subtype_comap (s := Icc a b) (μ := volume.restrict (Ioc a b))
      measurableSet_Icc g
    simpa only [ν, K, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_right.mpr Ioc_subset_Icc_self, intervalIntegral.integral_of_le hab] using! h
  have he : (fun y => ∫ t : K, f (y, t) ∂ν) = (fun y => ∫ t in a..b, f (y, t)) := by
    funext y
    exact hint (fun t => f (y, t))
  rw [he] at hh
  rw [hh.hasDerivAt.deriv]
  have hd : Continuous (fun t : K => OAI.Analysis.PDE.Green.partialFirstDerivative f (x, t)) := by
    exact ((contDiffOn_univ.mp (OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative isOpen_univ hf.contDiffOn)).continuous).comp
      (continuous_const.prodMk continuous_subtype_val)
  rw [ContinuousLinearMap.integral_apply
    (hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  rw [← hint]
  apply integral_congr_ae
  filter_upwards [] with t
  exact (OAI.Analysis.PDE.Green.hasFDerivAt_first_section isOpen_univ hf.contDiffOn x t (mem_univ _)).hasDerivAt.deriv.symm
theorem contDiff_firstPartial {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) := by
  have he : (fun p : ℝ × ℝ => deriv (fun x => f (x, p.2)) p.1) =
      (fun p => OAI.Analysis.PDE.Green.partialFirstDerivative f p 1) := by
    funext p
    exact (OAI.Analysis.PDE.Green.hasFDerivAt_first_section isOpen_univ hf.contDiffOn p.1 p.2 (mem_univ _)).hasDerivAt.deriv
  rw [he]
  exact (contDiffOn_univ.mp (OAI.Analysis.PDE.Green.contDiffOn_partialFirstDerivative isOpen_univ hf.contDiffOn)).clm_apply contDiff_const
theorem continuous_firstPartial_slice {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    Continuous (fun t => deriv (fun y => f (y, t)) x) :=
  (contDiff_firstPartial hf).continuous.comp (continuous_const.prodMk continuous_id)
theorem continuous_secondPartial_slice {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    Continuous (fun t => deriv (deriv (fun y => f (y, t))) x) :=
  (contDiff_firstPartial (contDiff_firstPartial hf)).continuous.comp (continuous_const.prodMk continuous_id)
theorem second_deriv_intervalAverage {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    deriv (deriv (fun x => ∫ t in a..b, f (x, t))) x =
      ∫ t in a..b, deriv (deriv (fun y => f (y, t))) x := by
  have he : deriv (fun x => ∫ t in a..b, f (x, t)) =
      (fun x => ∫ t in a..b, deriv (fun y => f (y, t)) x) := by
    funext x
    exact deriv_intervalAverage hf hab x
  rw [he, deriv_intervalAverage (contDiff_firstPartial hf) hab]
theorem deriv_weighted_intervalAverage {f : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w)
    {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    deriv (fun x => ∫ t in a..b, w t * f (x, t)) x =
      ∫ t in a..b, w t * deriv (fun y => f (y, t)) x := by
  have hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => w p.2 * f p) :=
    (hw.comp contDiff_snd).mul hf
  rw [deriv_intervalAverage hF hab]
  apply intervalIntegral.integral_congr
  intro t _
  exact deriv_const_mul (w t)
    ((hf.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x)
theorem second_deriv_weighted_intervalAverage {f : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hw : ContDiff ℝ ∞ w)
    {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    deriv (deriv (fun x => ∫ t in a..b, w t * f (x, t))) x =
      ∫ t in a..b, w t * deriv (deriv (fun y => f (y, t))) x := by
  have he : deriv (fun x => ∫ t in a..b, w t * f (x, t)) =
      (fun x => ∫ t in a..b, w t * deriv (fun y => f (y, t)) x) := by
    funext x
    exact deriv_weighted_intervalAverage hf hw hab x
  rw [he, deriv_weighted_intervalAverage (contDiff_firstPartial hf) hw hab]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.AngularAverage ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Laplacian InnerProductSpace
open scoped ContDiff
public noncomputable def cylinderAngularAverage (f : CylinderSpace → ℝ) (t r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), f (cylinderPoint t r θ)
theorem contDiff_cylinderAngularAverage {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderAngularAverage f p.1 p.2) := by
  apply contDiff_intervalAverage (f := fun p : (ℝ × ℝ) × ℝ => f (cylinderPoint p.1.1 p.1.2 p.2))
    (a := 0) (b := 2 * Real.pi) _ (by positivity)
  exact hf.comp (contDiff_cylinderPoint.comp
    ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))
theorem contDiff_cylinder_radius_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => f (cylinderPoint t p.1 p.2)) :=
  hf.comp (contDiff_cylinderPoint.comp (contDiff_const.prodMk contDiff_id))
theorem contDiff_cylinder_time_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => f (cylinderPoint p.1 r p.2)) :=
  hf.comp (contDiff_cylinderPoint.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
theorem cylinder_integral_second_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint t r s))) θ) = 0 := by
  let g : ℝ → ℝ := fun θ => f (cylinderPoint t r θ)
  have hg : ContDiff ℝ ∞ g := (contDiff_cylinder_radius_angle hf t).comp (contDiff_const.prodMk contDiff_id)
  have hgd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hgdd : Continuous (deriv (deriv g)) := (contDiff_infty_iff_deriv.mp hgd).2.continuous
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv g) θ) = 0
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun _ _ => hgd.differentiable (by simp) _) (hgdd.intervalIntegrable _ _)]
  have hd (θ : ℝ) : deriv g θ = fderiv ℝ f (cylinderPoint t r θ) (r • cylinderAngular θ) :=
    ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_cylinderPoint_angle t r θ)).deriv
  rw [hd, hd]
  have he := cylinderPoint_add_two_pi t r 0
  have ha := cylinderAngular_add_two_pi 0
  simp only [zero_add] at he ha
  rw [he, ha, sub_self]
theorem cylinderAngularAverage_first_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : deriv (fun s => cylinderAngularAverage f t s) r =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun s => f (cylinderPoint t s θ)) r :=
  deriv_intervalAverage (contDiff_cylinder_radius_angle hf t) (by positivity) r
theorem cylinderAngularAverage_second_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : deriv (deriv (fun s => cylinderAngularAverage f t s)) r =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint t s θ))) r :=
  second_deriv_intervalAverage (contDiff_cylinder_radius_angle hf t) (by positivity) r
theorem cylinderAngularAverage_second_time {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : deriv (deriv (fun s => cylinderAngularAverage f s r)) t =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint s r θ))) t :=
  second_deriv_intervalAverage (contDiff_cylinder_time_angle hf r) (by positivity) t
private theorem integral_four_sum {A B C D : ℝ → ℝ} {a b : ℝ}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hD : Continuous D) :
    (∫ x in a..b, A x + B x + C x + D x) =
      (∫ x in a..b, A x) + (∫ x in a..b, B x) +
        (∫ x in a..b, C x) + (∫ x in a..b, D x) := by
  have hAB : Continuous (fun x => A x + B x) := hA.add hB
  have hABC : Continuous (fun x => A x + B x + C x) := hAB.add hC
  rw [intervalIntegral.integral_add (hABC.intervalIntegrable a b) (hD.intervalIntegrable a b)]
  rw [intervalIntegral.integral_add (hAB.intervalIntegrable a b) (hC.intervalIntegrable a b)]
  rw [intervalIntegral.integral_add (hA.intervalIntegrable a b) (hB.intervalIntegrable a b)]
theorem continuous_cylinder_first_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : Continuous (fun θ => deriv (fun s => f (cylinderPoint t s θ)) r) :=
  continuous_firstPartial_slice (contDiff_cylinder_radius_angle hf t) r
theorem continuous_cylinder_second_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : Continuous (fun θ => deriv (deriv (fun s => f (cylinderPoint t s θ))) r) :=
  continuous_secondPartial_slice (contDiff_cylinder_radius_angle hf t) r
theorem continuous_cylinder_second_time {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : Continuous (fun θ => deriv (deriv (fun s => f (cylinderPoint s r θ))) t) :=
  continuous_secondPartial_slice (contDiff_cylinder_time_angle hf r) t
theorem continuous_cylinder_second_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : Continuous (deriv (deriv (fun θ => f (cylinderPoint t r θ)))) := by
  have hang : ContDiff ℝ ∞ (fun θ => f (cylinderPoint t r θ)) :=
    (contDiff_cylinder_radius_angle hf t).comp (contDiff_const.prodMk contDiff_id)
  exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hang).2).2.continuous
private theorem integrated_cylinder_laplacian {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) (hr : r ≠ 0) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint t s θ))) r) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun s => f (cylinderPoint t s θ)) r) / r +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint s r θ))) t) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Δ f (cylinderPoint t r θ) := by
  have hrad1 := continuous_cylinder_first_radius hf t r
  have hrad2 := continuous_cylinder_second_radius hf t r
  have htime2 := continuous_cylinder_second_time hf t r
  have hang2 := continuous_cylinder_second_angle hf t r
  have he : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (deriv (fun s => f (cylinderPoint t s θ))) r +
        deriv (fun s => f (cylinderPoint t s θ)) r / r +
        deriv (deriv (fun s => f (cylinderPoint t r s))) θ / r ^ 2 +
        deriv (deriv (fun s => f (cylinderPoint s r θ))) t) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Δ f (cylinderPoint t r θ) :=
    intervalIntegral.integral_congr (fun θ _ => cylinder_laplacian_identity
      (hf.of_le (by norm_cast)) t r θ hr)
  rw [integral_four_sum hrad2 (hrad1.div_const r) (hang2.div_const (r ^ 2)) htime2,
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    cylinder_integral_second_angle hf, zero_div, add_zero] at he
  exact he
theorem cylinderAngularAverage_laplacian {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) (hr : r ≠ 0) :
    deriv (deriv (fun s => cylinderAngularAverage f t s)) r +
      deriv (fun s => cylinderAngularAverage f t s) r / r +
      deriv (deriv (fun s => cylinderAngularAverage f s r)) t =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Δ f (cylinderPoint t r θ) := by
  rw [cylinderAngularAverage_second_radius hf, cylinderAngularAverage_first_radius hf,
    cylinderAngularAverage_second_time hf]
  exact integrated_cylinder_laplacian hf t r hr
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.Coordinates ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set
public noncomputable def cylinderCartesianEquiv : CylinderSpace ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))))
theorem cylinderCartesianEquiv_apply (x : CylinderSpace) :
    cylinderCartesianEquiv x = (x 0, x 1, x 2) := by
  rfl
theorem cylinderCartesianEquiv_point (t r θ : ℝ) :
    cylinderCartesianEquiv (cylinderPoint t r θ) = (t, r * Real.cos θ, r * Real.sin θ) := by
  rw [cylinderCartesianEquiv_apply]
  simp [cylinderPoint, cylinderRadial, cylinderAxis, EuclideanSpace.basisFun_apply]
theorem cylinderCartesianEquiv_measurePreserving : MeasurePreserving cylinderCartesianEquiv := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))
  exact h3.comp (h2.comp h1)
theorem cylinderAngularAverage_eq_centered (f : CylinderSpace → ℝ) (t r : ℝ) :
    cylinderAngularAverage f t r = ∫ θ in (-Real.pi)..Real.pi, f (cylinderPoint t r θ) := by
  have hp : Function.Periodic (fun θ => f (cylinderPoint t r θ)) (2 * Real.pi) := by
    intro θ
    dsimp only
    rw [cylinderPoint_add_two_pi]
  have he := hp.intervalIntegral_add_eq 0 (-Real.pi)
  have he' : -Real.pi + 2 * Real.pi = Real.pi := by ring
  simpa only [zero_add, he', cylinderAngularAverage] using he
theorem cylinderCartesianEquiv_symm_apply (p : ℝ × ℝ × ℝ) :
    cylinderCartesianEquiv.symm p = p.1 • cylinderAxis 0 +
      p.2.1 • cylinderAxis 1 + p.2.2 • cylinderAxis 2 := by
  apply cylinderCartesianEquiv.injective
  simp [cylinderCartesianEquiv_apply, cylinderAxis, EuclideanSpace.basisFun_apply]
theorem continuous_cylinderCartesianEquiv_symm : Continuous cylinderCartesianEquiv.symm := by
  simp_rw [show (fun p => cylinderCartesianEquiv.symm p) =
      (fun p : ℝ × ℝ × ℝ => p.1 • cylinderAxis 0 + p.2.1 • cylinderAxis 1 + p.2.2 • cylinderAxis 2) by
    funext p; exact cylinderCartesianEquiv_symm_apply p]
  fun_prop
public noncomputable def cylinderComplexEquiv : CylinderSpace ≃ᵐ ℝ × ℂ :=
  cylinderCartesianEquiv.trans ((MeasurableEquiv.refl ℝ).prodCongr Complex.measurableEquivRealProd.symm)
theorem cylinderComplexEquiv_apply (x : CylinderSpace) :
    cylinderComplexEquiv x = (x 0, (x 1 : ℂ) + (x 2 : ℂ) * Complex.I) := by
  apply Prod.ext
  · rfl
  · apply Complex.ext
    · change x 1 = ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I).re
      simp
    · change x 2 = ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I).im
      simp
theorem cylinderComplexEquiv_measurePreserving : MeasurePreserving cylinderComplexEquiv :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod Complex.volume_preserving_equiv_real_prod.symm).comp
    cylinderCartesianEquiv_measurePreserving
theorem cylinderComplexEquiv_symm_apply (t : ℝ) (z : ℂ) :
    cylinderComplexEquiv.symm (t, z) = cylinderCartesianEquiv.symm (t, z.re, z.im) := rfl
theorem continuous_cylinderComplexEquiv_symm : Continuous cylinderComplexEquiv.symm :=
  continuous_cylinderCartesianEquiv_symm.comp
    (continuous_fst.prodMk ((Complex.continuous_re.comp continuous_snd).prodMk
      (Complex.continuous_im.comp continuous_snd)))
theorem cylinderComplexEquiv_symm_polar (t r θ : ℝ) :
    cylinderComplexEquiv.symm (t, Complex.polarCoord.symm (r, θ)) = cylinderPoint t r θ := by
  rw [cylinderComplexEquiv_symm_apply]
  apply cylinderCartesianEquiv.injective
  simp [cylinderCartesianEquiv_point, Complex.polarCoord_symm_apply,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]
theorem cylinderComplexEquiv_point (t r θ : ℝ) :
    cylinderComplexEquiv (cylinderPoint t r θ) = (t, Complex.polarCoord.symm (r, θ)) := by
  rw [← cylinderComplexEquiv_symm_polar t r θ, MeasurableEquiv.apply_symm_apply]
theorem cylinderComplexCoordinate_dist_le (x y : CylinderSpace) :
    dist (cylinderComplexEquiv x).2 (cylinderComplexEquiv y).2 ≤ 2 * dist x y := by
  have h := Complex.norm_le_abs_re_add_abs_im ((cylinderComplexEquiv x).2 - (cylinderComplexEquiv y).2)
  have h1 := PiLp.norm_apply_le (x - y) (1 : Fin 3)
  have h2 := PiLp.norm_apply_le (x - y) (2 : Fin 3)
  simp only [cylinderComplexEquiv_apply, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.add_im, Complex.mul_im, mul_zero, sub_zero,
    add_zero, zero_add, mul_one, PiLp.sub_apply, Real.norm_eq_abs] at h h1 h2
  rw [dist_eq_norm, dist_eq_norm, cylinderComplexEquiv_apply, cylinderComplexEquiv_apply]
  linarith
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.PolarIntegral ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Filter
theorem complex_annulus_integral {f : ℂ → ℝ} (hf : Continuous f)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc a b}, f z) =
      ∫ r in a..b, r * ∫ θ in (-Real.pi)..Real.pi, f (Complex.polarCoord.symm (r, θ)) := by
  classical
  let A : Set ℂ := {z | ‖z‖ ∈ Icc a b}
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ Icc a b}
  let g : ℝ × ℝ → ℝ := fun p => p.1 * f (Complex.polarCoord.symm p)
  have hAm : MeasurableSet A := measurableSet_Icc.preimage continuous_norm.measurable
  have hTm : MeasurableSet T := measurableSet_Icc.preimage measurable_fst
  have hg : Continuous g := by
    apply continuous_fst.mul
    apply hf.comp
    change Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have hpull : (fun p : ℝ × ℝ => p.1 • A.indicator f (Complex.polarCoord.symm p)) =ᵐ[
      volume.restrict polarCoord.target] T.indicator g := by
    filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
    have hpos : 0 < p.1 := hp.1
    have he : Complex.polarCoord.symm p ∈ A ↔ p ∈ T := by
      simp only [A, T, Set.mem_ofPred_eq, Complex.norm_polarCoord_symm, abs_of_pos hpos]
    by_cases hpt : p ∈ T
    · simp only [indicator_of_mem hpt, indicator_of_mem (he.mpr hpt), smul_eq_mul, g]
    · simp only [indicator_of_notMem hpt, indicator_of_notMem (mt he.mp hpt), smul_zero]
  have hset : polarCoord.target ∩ T = Icc a b ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    change ((0 < p.1 ∧ p.2 ∈ Ioo (-Real.pi) Real.pi) ∧ p.1 ∈ Icc a b) ↔
      p.1 ∈ Icc a b ∧ p.2 ∈ Ioo (-Real.pi) Real.pi
    constructor
    · exact fun h => ⟨h.2, h.1.2⟩
    · exact fun h => ⟨⟨ha.trans_le h.1.1, h.2⟩, h.1⟩
  have hgi : IntegrableOn g (Icc a b ×ˢ Ioo (-Real.pi) Real.pi) :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono_right Ioo_subset_Icc_self)
  calc
    _ = ∫ z, A.indicator f z := (integral_indicator hAm).symm
    _ = ∫ p in polarCoord.target, p.1 • A.indicator f (Complex.polarCoord.symm p) :=
      (Complex.integral_comp_polarCoord_symm _).symm
    _ = ∫ p in polarCoord.target, T.indicator g p := integral_congr_ae hpull
    _ = ∫ p in Icc a b ×ˢ Ioo (-Real.pi) Real.pi, g p := by
      rw [setIntegral_indicator hTm, hset]
    _ = ∫ r in Icc a b, ∫ θ in Ioo (-Real.pi) Real.pi, g (r, θ) := setIntegral_prod g hgi
    _ = ∫ r in a..b, r * ∫ θ in (-Real.pi)..Real.pi, f (Complex.polarCoord.symm (r, θ)) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      apply intervalIntegral.integral_congr
      intro r _
      change (∫ θ in Ioo (-Real.pi) Real.pi, r * f (Complex.polarCoord.symm (r, θ))) = _
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.Volume ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set
public noncomputable def cylinderShell (t₀ t₁ a b : ℝ) : Set CylinderSpace :=
  cylinderComplexEquiv ⁻¹' (Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b})
theorem cylinderPoint_mem_shell {t₀ t₁ a b t r θ : ℝ}
    (ht : t ∈ Icc t₀ t₁) (hr : r ∈ Icc a b) (hr0 : 0 ≤ r) :
    cylinderPoint t r θ ∈ cylinderShell t₀ t₁ a b := by
  change cylinderComplexEquiv (cylinderPoint t r θ) ∈ Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}
  rw [cylinderComplexEquiv_point]
  exact ⟨ht, by simpa only [Set.mem_ofPred_eq, Complex.norm_polarCoord_symm, abs_of_nonneg hr0] using hr⟩
theorem isCompact_complexAnnulus (a b : ℝ) : IsCompact {z : ℂ | ‖z‖ ∈ Icc a b} := by
  apply (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm)
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2
theorem isCompact_cylinderShell (t₀ t₁ a b : ℝ) : IsCompact (cylinderShell t₀ t₁ a b) := by
  have he : cylinderShell t₀ t₁ a b = cylinderComplexEquiv.symm ''
      (Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}) := by
    exact (cylinderComplexEquiv.toEquiv.image_symm_eq_preimage _).symm
  rw [he]
  exact (isCompact_Icc.prod (isCompact_complexAnnulus a b)).image continuous_cylinderComplexEquiv_symm
theorem cylinderShell_integral {f : CylinderSpace → ℝ} (hf : Continuous f)
    {t₀ t₁ a b : ℝ} (ht : t₀ ≤ t₁) (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in cylinderShell t₀ t₁ a b, f x) =
      ∫ t in t₀..t₁, ∫ r in a..b, r * cylinderAngularAverage f t r := by
  let F : ℝ × ℂ → ℝ := fun p => f (cylinderComplexEquiv.symm p)
  have hF : Continuous F := hf.comp continuous_cylinderComplexEquiv_symm
  have hi : IntegrableOn F (Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_complexAnnulus a b))
  have he := cylinderComplexEquiv_measurePreserving.setIntegral_preimage_emb
    cylinderComplexEquiv.measurableEmbedding F (Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b})
  have he' : (∫ x in cylinderShell t₀ t₁ a b, f x) =
      ∫ p in Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}, F p := by
    simpa only [F, cylinderShell, MeasurableEquiv.symm_apply_apply] using he
  have hp : (∫ p in Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}, F p) =
      ∫ t in Icc t₀ t₁, ∫ z in {z : ℂ | ‖z‖ ∈ Icc a b}, F (t, z) := setIntegral_prod F hi
  rw [he', hp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  have hFt : Continuous (fun z : ℂ => F (t, z)) := hF.comp (continuous_const.prodMk continuous_id)
  rw [complex_annulus_integral hFt ha hab]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  congr 1
  rw [cylinderAngularAverage_eq_centered]
  apply intervalIntegral.integral_congr
  intro θ _
  exact congrArg f (cylinderComplexEquiv_symm_polar t r θ)
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.BallMean ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped ContDiff Pointwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
theorem halfBall_integral_le_weighted {f : E → ℝ} (hf : Continuous f)
    (x : E) {r c : ℝ} (hr : 0 ≤ r)
    (hc : ∀ y ∈ closedBall (0 : E) (1 / 2), c ≤ meanWeight y)
    (hn : ∀ y ∈ closedBall x r, 0 ≤ f y) :
    c * (∫ y in closedBall (0 : E) (1 / 2), f (x + r • y)) ≤
      weightedBallAverage f x r := by
  have hcont : Continuous (fun y : E => f (x + r • y)) :=
    hf.comp (continuous_const.add (continuous_id.const_smul r))
  have hi := hcont.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_closedBall (0 : E) (1 / 2))
  have hwi : Integrable (fun y : E => meanWeight y * f (x + r • y)) :=
    (contDiff_meanWeight.continuous.mul hcont).integrable_of_hasCompactSupport
      hasCompactSupport_meanWeight.mul_right
  have hnonneg {y : E} (hy : ‖y‖ ≤ 1) : 0 ≤ f (x + r • y) := by
    apply hn
    simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr hy
  rw [← integral_const_mul, ← integral_indicator measurableSet_closedBall]
  apply integral_mono ((integrable_indicator_iff measurableSet_closedBall).mpr (hi.const_mul c)) hwi
  intro y
  dsimp only
  by_cases hy : y ∈ closedBall (0 : E) (1 / 2)
  · rw [indicator_of_mem hy]
    apply mul_le_mul_of_nonneg_right (hc y hy)
    apply hnonneg
    have h : ‖y‖ ≤ 1 / 2 := by simpa using hy
    linarith
  · rw [indicator_of_notMem hy]
    by_cases hy1 : ‖y‖ ≤ 1
    · exact mul_nonneg (meanWeight_nonneg y) (hnonneg hy1)
    · rw [meanWeight_zero (lt_of_not_ge hy1), zero_mul]
theorem exists_uniform_halfBall_mean_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (f : E → ℝ), ContDiff ℝ 2 f → ∀ (x : E) (r : ℝ), 0 ≤ r →
      (∀ y ∈ closedBall x r, 0 ≤ f y) → (∀ y ∈ closedBall x r, Δ f y ≤ 0) →
      (∫ y in closedBall (0 : E) (1 / 2), f (x + r • y)) ≤ C * f x := by
  obtain ⟨c, hc, hminor⟩ := meanWeight_lower_on_half_ball (E := E)
  let C : ℝ := (∫ y : E, meanWeight y) / c + 1
  have hm : 0 ≤ ∫ y : E, meanWeight y := integral_nonneg meanWeight_nonneg
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro f hf x r hr hn hΔ
  have h1 := halfBall_integral_le_weighted hf.continuous x hr hminor hn
  have h2 := weightedBallAverage_le hf x hr hΔ
  have hfx := hn x (mem_closedBall_self hr)
  have h3 : (∫ y in closedBall (0 : E) (1 / 2), f (x + r • y)) ≤
      ((∫ y : E, meanWeight y) / c) * f x := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).mpr
    nlinarith [h1.trans h2]
  dsimp [C]
  nlinarith
theorem halfBall_affine_integral (f : E → ℝ) (x : E) {r : ℝ} (hr : 0 < r) :
    (∫ y in closedBall (0 : E) (1 / 2), f (x + r • y)) =
      (r ^ Module.finrank ℝ E)⁻¹ * ∫ y in closedBall x (r / 2), f y := by
  classical
  let g : E → ℝ := (closedBall x (r / 2)).indicator f
  have he (y : E) : (closedBall (0 : E) (1 / 2)).indicator
      (fun y => f (x + r • y)) y = g (x + r • y) := by
    have hm : x + r • y ∈ closedBall x (r / 2) ↔ y ∈ closedBall (0 : E) (1 / 2) := by
      simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
      rw [div_eq_mul_inv r 2]
      simpa using (mul_le_mul_iff_right₀ hr : r * ‖y‖ ≤ r * (1 / 2) ↔ ‖y‖ ≤ 1 / 2)
    by_cases hy : y ∈ closedBall (0 : E) (1 / 2)
    · simp only [indicator_of_mem hy, g, indicator_of_mem (hm.mpr hy)]
    · simp only [indicator_of_notMem hy, g, indicator_of_notMem (mt hm.mp hy)]
  rw [← integral_indicator measurableSet_closedBall]
  simp_rw [he]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun z => g (x + z)) r (hR := hr.le),
    integral_add_left_eq_self g x]
  rw [integral_indicator measurableSet_closedBall]
  rfl
theorem exists_uniform_ball_mean_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (f : E → ℝ), ContDiff ℝ 2 f → ∀ (x : E) (r : ℝ), 0 < r →
      (∀ y ∈ closedBall x r, 0 ≤ f y) → (∀ y ∈ closedBall x r, Δ f y ≤ 0) →
      (∫ y in closedBall x (r / 2), f y) ≤ C * r ^ Module.finrank ℝ E * f x := by
  obtain ⟨C, hC, hmean⟩ := exists_uniform_halfBall_mean_constant (E := E)
  refine ⟨C, hC, ?_⟩
  intro f hf x r hr hn hΔ
  have h := hmean f hf x r hr.le hn hΔ
  rw [halfBall_affine_integral f x hr] at h
  have hp : 0 < r ^ Module.finrank ℝ E := pow_pos hr _
  have h' := (mul_le_mul_iff_right₀ hp).mpr h
  simpa only [mul_inv_cancel_left₀ hp.ne', mul_left_comm, mul_assoc] using h'
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.CompactChain ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Metric
theorem compact_convex_image_uniform_chain
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : Type*} [PseudoMetricSpace F] {K : Set P} (hK : IsCompact K)
    (hc : Convex ℝ K) {φ : P → F} (hφ : ContinuousOn φ K)
    {s : ℝ} (hs : 0 < s) : ∃ N : ℕ, 0 < N ∧
      ∀ p ∈ K, ∀ q ∈ K, ∃ γ : ℕ → F,
        γ 0 = φ p ∧ γ N = φ q ∧ (∀ k ≤ N, γ k ∈ φ '' K) ∧
        (∀ k < N, dist (γ (k + 1)) (γ k) ≤ s) := by
  obtain ⟨δ, hδ, hδmap⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hφ) s hs
  obtain ⟨M, hM, hMb⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / δ)
  have hNr : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 2 * M / δ).trans hN
  have hNn : 0 < N := by exact_mod_cast hNr
  refine ⟨N, hNn, ?_⟩
  intro p hp q hq
  let v : ℕ → P := fun k => AffineMap.lineMap p q ((k : ℝ) / N)
  refine ⟨fun k => φ (v k), ?_, ?_, ?_, ?_⟩
  · simp [v]
  · simp [v, hNn.ne']
  · intro k hk
    refine ⟨v k, ?_, rfl⟩
    apply hc.lineMap_mem hp hq
    constructor
    · positivity
    · exact (div_le_one hNr).mpr (by exact_mod_cast hk)
  · intro k hk
    have hv (j : ℕ) (hj : j ≤ N) : v j ∈ K := by
      apply hc.lineMap_mem hp hq
      exact ⟨by positivity, (div_le_one hNr).mpr (by exact_mod_cast hj)⟩
    apply le_of_lt (hδmap _ (hv _ (Nat.succ_le_of_lt hk)) _ (hv _ hk.le) ?_)
    have hpq : dist p q ≤ 2 * M := by
      have hd := norm_sub_le p q
      rw [dist_eq_norm]
      linarith [hMb p hp, hMb q hq]
    have he : dist (((k + 1 : ℕ) : ℝ) / N) ((k : ℝ) / N) = 1 / N := by
      rw [Real.dist_eq]
      have ha : (((k + 1 : ℕ) : ℝ) / N) - ((k : ℝ) / N) = 1 / N := by
        push_cast
        ring
      rw [ha, abs_of_pos (by positivity)]
    change dist (AffineMap.lineMap p q _) (AffineMap.lineMap p q _) < δ
    rw [dist_lineMap_lineMap, he]
    calc
      1 / (N : ℝ) * dist p q ≤ 1 / (N : ℝ) * (2 * M) :=
        mul_le_mul_of_nonneg_left hpq (by positivity)
      _ < δ := by
        have h := (div_lt_iff₀ hδ).mp hN
        rw [div_mul_eq_mul_div, one_mul]
        apply (div_lt_iff₀ hNr).mpr
        nlinarith
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.SmoothExtension ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_global_smooth_eq_near_closed {f : E → ℝ} {K U : Set E}
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ ∀ x ∈ K, F =ᶠ[nhds x] f := by
  obtain ⟨W, hW, hKW, hWU⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨V, hV, hKV, hVW⟩ := normal_exists_closure_subset hK hW hKW
  obtain ⟨g, hgs, hg, hgr⟩ := hW.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  obtain ⟨k, hks, hk, hkr⟩ := (isClosed_closure (s := V)).isOpen_compl.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hpos : ∀ x, 0 < g x + k x := fun x => by
    have hg0 : 0 ≤ g x := (hgr (mem_range_self x)).1
    have hk0 : 0 ≤ k x := (hkr (mem_range_self x)).1
    by_cases hx : x ∈ closure V
    · have : g x ≠ 0 := Function.mem_support.mp (hgs.symm ▸ hVW hx)
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hg0 (Ne.symm this)) hk0
    · have : k x ≠ 0 := Function.mem_support.mp (hks.symm ▸ hx)
      exact add_pos_of_nonneg_of_pos hg0 (lt_of_le_of_ne hk0 (Ne.symm this))
  let β : E → ℝ := fun x => g x / (g x + k x)
  have hβ : ContDiff ℝ ∞ β := (hg.of_le (by norm_cast)).div (hg.add hk |>.of_le (by norm_cast)) (fun x => (hpos x).ne')
  have hβsupp : Function.support β = W := by
    ext x
    simp only [β, Function.mem_support, ne_eq, div_eq_zero_iff, (hpos x).ne', or_false]
    rw [← ne_eq, ← Function.mem_support, hgs]
  have hβts : tsupport β ⊆ U := by simpa [tsupport, hβsupp] using hWU
  refine ⟨fun x => β x * f x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport β
    · exact hβ.contDiffAt.mul ((hf x (hβts hx)).contDiffAt (hU.mem_nhds (hβts hx)))
    · have he : (fun y => β y * f y) =ᶠ[nhds x] (fun _ => 0) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · intro x hx
    filter_upwards [hV.mem_nhds (hKV hx)] with y hy
    have hky : k y = 0 := by
      by_contra hne
      exact (hks ▸ Function.mem_support.mpr hne) (subset_closure hy)
    have hgy : g y ≠ 0 := Function.mem_support.mp (hgs.symm ▸ hVW (subset_closure hy))
    simp [β, hky, div_self hgy]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.BallChain ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
theorem exists_ball_overlap_constant {s : ℝ} (hs : 0 < s) : ∃ D : ℝ, 0 < D ∧
    ∀ (f : E → ℝ), ContDiff ℝ 2 f → ∀ (x x' : E), dist x' x ≤ s →
      (∀ y ∈ closedBall x (7 * s), 0 ≤ f y) →
      (∀ y ∈ closedBall x (7 * s), Δ f y ≤ 0) →
      (∫ y in closedBall x' s, f y) ≤ D * ∫ y in closedBall x s, f y := by
  obtain ⟨C, hC, hmean⟩ := exists_uniform_ball_mean_constant (E := E)
  let V : ℝ := volume.real (closedBall (0 : E) s)
  have hV : 0 < V := ENNReal.toReal_pos (measure_closedBall_pos volume 0 hs).ne'
    measure_closedBall_lt_top.ne
  let D : ℝ := C * (6 * s) ^ Module.finrank ℝ E / V
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro f hf x x' hdist hn hΔ
  have hsub {y : E} (hy : y ∈ closedBall x s) : closedBall y (6 * s) ⊆ closedBall x (7 * s) := by
    intro z hz
    have hzy : dist z y ≤ 6 * s := hz
    have hyx : dist y x ≤ s := hy
    change dist z x ≤ 7 * s
    linarith [dist_triangle z y x]
  have hpoint (y : E) (hy : y ∈ closedBall x s) :
      (∫ z in closedBall x' s, f z) ≤ C * (6 * s) ^ Module.finrank ℝ E * f y := by
    have ht : closedBall x' s ⊆ closedBall y (3 * s) := by
      intro z hz
      have hzx : dist z x' ≤ s := hz
      have hxy : dist x y ≤ s := by simpa only [mem_closedBall, dist_comm] using hy
      change dist z y ≤ 3 * s
      linarith [dist_triangle z x' y, dist_triangle x' x y]
    have hnb : ∀ z ∈ closedBall y (3 * s), 0 ≤ f z := by
      intro z hz
      apply hn z (hsub hy ?_)
      exact closedBall_subset_closedBall (by linarith) hz
    have hle : (∫ z in closedBall x' s, f z) ≤ ∫ z in closedBall y (3 * s), f z := by
      apply setIntegral_mono_set
        (hf.continuous.continuousOn.integrableOn_compact (isCompact_closedBall y (3 * s)))
      · filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
        exact hnb z hz
      · exact Eventually.of_forall ht
    have hb := hmean f hf y (6 * s) (by positivity)
      (fun z hz => hn z (hsub hy hz)) (fun z hz => hΔ z (hsub hy hz))
    have hhalf : 6 * s / 2 = 3 * s := by ring
    rw [hhalf] at hb
    exact hle.trans hb
  have hi : IntegrableOn f (closedBall x s) :=
    hf.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x s)
  have : IsFiniteMeasure (volume.restrict (closedBall x s)) :=
    ⟨by simpa using (measure_closedBall_lt_top (μ := (volume : Measure E)) (x := x) (r := s))⟩
  have hmain := integral_mono_ae (μ := volume.restrict (closedBall x s))
    (integrable_const (∫ z in closedBall x' s, f z))
    (hi.const_mul (C * (6 * s) ^ Module.finrank ℝ E))
    (by filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy; exact hpoint y hy)
  rw [integral_const, integral_const_mul, smul_eq_mul] at hmain
  simp only [measureReal_def, Measure.restrict_apply_univ] at hmain
  rw [← measureReal_def, Measure.addHaar_real_closedBall_center] at hmain
  change V * (∫ z in closedBall x' s, f z) ≤
    C * (6 * s) ^ Module.finrank ℝ E * ∫ y in closedBall x s, f y at hmain
  dsimp [D]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hV).mpr
  nlinarith [hmain]
theorem exists_uniform_compact_ball_mixing
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) (hc : Convex ℝ K)
    {φ : P → E} (hφ : ContinuousOn φ K) {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : E → ℝ, ContDiff ℝ 2 f →
      (∀ x ∈ φ '' K, ∀ y ∈ closedBall x (7 * s), 0 ≤ f y) →
      (∀ x ∈ φ '' K, ∀ y ∈ closedBall x (7 * s), Δ f y ≤ 0) →
      ∀ x ∈ φ '' K, ∀ z ∈ φ '' K, (∫ y in closedBall z s, f y) ≤ M * f x := by
  obtain ⟨N, _, hchains⟩ := compact_convex_image_uniform_chain hK hc hφ hs
  obtain ⟨D, hD, hover⟩ := exists_ball_overlap_constant (E := E) hs
  obtain ⟨C, hC, hmean⟩ := exists_uniform_ball_mean_constant (E := E)
  refine ⟨D ^ N * (C * (2 * s) ^ Module.finrank ℝ E), by positivity, ?_⟩
  intro f hf hn hΔ x hx z hz
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hz
  obtain ⟨γ, hγ0, hγN, hγK, hγdist⟩ := hchains p hp q hq
  have hiter : ∀ j ≤ N, (∫ y in closedBall (γ j) s, f y) ≤
      D ^ j * ∫ y in closedBall (γ 0) s, f y := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hjN : j < N := Nat.lt_of_succ_le hj
      have hstep := hover f hf (γ j) (γ (j + 1)) (hγdist j hjN)
        (hn _ (hγK j hjN.le)) (hΔ _ (hγK j hjN.le))
      calc
        _ ≤ D * ∫ y in closedBall (γ j) s, f y := hstep
        _ ≤ D * (D ^ j * ∫ y in closedBall (γ 0) s, f y) :=
          mul_le_mul_of_nonneg_left (ih hjN.le) hD.le
        _ = _ := by rw [pow_succ]; ring
  have hstart := hmean f hf (φ p) (2 * s) (by positivity)
    (fun y hy => hn _ ⟨p, hp, rfl⟩ y (closedBall_subset_closedBall (by linarith) hy))
    (fun y hy => hΔ _ ⟨p, hp, rfl⟩ y (closedBall_subset_closedBall (by linarith) hy))
  have htwo : 2 * s / 2 = s := by ring
  rw [htwo] at hstart
  have hend := hiter N le_rfl
  rw [hγ0, hγN] at hend
  exact hend.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hstart (pow_nonneg hD.le N))
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.CompactMixing ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
theorem compact_integral_le_ball_sum {A : Set E} (hA : IsCompact A)
    {f : E → ℝ} (hf : Continuous f) {s : ℝ} (S : Finset E)
    (hcover : A ⊆ ⋃ z ∈ S, closedBall z s)
    (hn : ∀ z ∈ S, ∀ y ∈ closedBall z s, 0 ≤ f y) :
    (∫ y in A, f y) ≤ ∑ z ∈ S, ∫ y in closedBall z s, f y := by
  classical
  have hi (z : E) : Integrable ((closedBall z s).indicator f) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (hf.continuousOn.integrableOn_compact (isCompact_closedBall z s))
  have hnonneg (z : E) (hz : z ∈ S) (y : E) : 0 ≤ (closedBall z s).indicator f y := by
    by_cases hy : y ∈ closedBall z s
    · simpa only [indicator_of_mem hy] using hn z hz y hy
    · simp only [indicator_of_notMem hy, le_refl]
  have hpoint (y : E) : A.indicator f y ≤ ∑ z ∈ S, (closedBall z s).indicator f y := by
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcover hy)
      calc
        f y = (closedBall z s).indicator f y := (indicator_of_mem hyz f).symm
        _ ≤ ∑ w ∈ S, (closedBall w s).indicator f y :=
          Finset.single_le_sum (fun w hw => hnonneg w hw y) hz
    · rw [indicator_of_notMem hy]
      exact Finset.sum_nonneg (fun z hz => hnonneg z hz y)
  have hh := integral_mono
    ((integrable_indicator_iff hA.measurableSet).mpr (hf.continuousOn.integrableOn_compact hA))
    (MeasureTheory.integrable_finsetSum S (fun z _ => hi z)) hpoint
  rw [integral_indicator hA.measurableSet, MeasureTheory.integral_finsetSum S (fun z _ => hi z)] at hh
  simpa only [integral_indicator measurableSet_closedBall] using hh
theorem exists_uniform_compact_volume_mixing
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) (hc : Convex ℝ K)
    {φ : P → E} (hφ : ContinuousOn φ K) {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : E → ℝ, ContDiff ℝ 2 f →
      (∀ x ∈ φ '' K, ∀ y ∈ closedBall x (7 * s), 0 ≤ f y) →
      (∀ x ∈ φ '' K, ∀ y ∈ closedBall x (7 * s), Δ f y ≤ 0) →
      ∀ x ∈ φ '' K, (∫ y in φ '' K, f y) ≤ M * f x := by
  classical
  have hA : IsCompact (φ '' K) := hK.image_of_continuousOn hφ
  obtain ⟨S, hSA, hS, hcover⟩ := hA.elim_finite_subcover_image
    (b := φ '' K) (c := fun z => ball z s) (fun _ _ => isOpen_ball)
    (fun z hz => mem_iUnion₂.mpr ⟨z, hz, mem_ball_self hs⟩)
  obtain ⟨M, hM, hmix⟩ := exists_uniform_compact_ball_mixing hK hc hφ hs
  refine ⟨(hS.toFinset.card : ℝ) * M + 1, by positivity, ?_⟩
  intro f hf hn hΔ x hx
  have hfx : 0 ≤ f x := hn x hx x (mem_closedBall_self (by positivity))
  have hh := compact_integral_le_ball_sum hA hf.continuous hS.toFinset
    (fun y hy => by
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcover hy)
      exact mem_iUnion₂.mpr ⟨z, hS.mem_toFinset.mpr hz, ball_subset_closedBall hyz⟩)
    (fun z hz y hy => hn z (hSA (hS.mem_toFinset.mp hz)) y
      (closedBall_subset_closedBall (by linarith) hy))
  have hb : (∑ z ∈ hS.toFinset, ∫ y in closedBall z s, f y) ≤
      (hS.toFinset.card : ℝ) * (M * f x) := by
    calc
      _ ≤ ∑ _z ∈ hS.toFinset, M * f x := Finset.sum_le_sum (fun z hz =>
        hmix f hf hn hΔ x hx z (hSA (hS.mem_toFinset.mp hz)))
      _ = _ := by simp
  nlinarith [hh.trans hb]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.LocalMixing ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
theorem exists_uniform_local_compact_volume_mixing
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) (hc : Convex ℝ K)
    {φ : P → E} (hφ : ContinuousOn φ K) {s : ℝ} (hs : 0 < s)
    {U : Set E} (hU : IsOpen U)
    (hdom : ∀ x ∈ φ '' K, closedBall x (7 * s) ⊆ U) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : E → ℝ, ContDiffOn ℝ ∞ f U →
      (∀ y ∈ U, 0 ≤ f y) → (∀ y ∈ U, Δ f y ≤ 0) →
      ∀ x ∈ φ '' K, (∫ y in φ '' K, f y) ≤ M * f x := by
  obtain ⟨M, hM, hmix⟩ := exists_uniform_compact_volume_mixing hK hc hφ hs
  refine ⟨M, hM, ?_⟩
  intro f hf hn hΔ
  let A := φ '' K
  let B := (fun p : E × E => p.1 + p.2) '' (A ×ˢ closedBall (0 : E) (7 * s))
  have hA : IsCompact A := hK.image_of_continuousOn hφ
  have hB : IsCompact B := (hA.prod (isCompact_closedBall 0 (7 * s))).image
    (continuous_fst.add continuous_snd)
  have hBU : B ⊆ U := by
    rintro y ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
    apply hdom x hx
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using hz
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed hB.isClosed hU hBU hf
  have hball {x y : E} (hx : x ∈ A) (hy : y ∈ closedBall x (7 * s)) : y ∈ B := by
    refine ⟨(x, y - x), ⟨hx, ?_⟩, ?_⟩
    · simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hy
    · simp
  have hAB : A ⊆ B := fun x hx => hball hx (mem_closedBall_self (by positivity))
  have hbound := hmix F (hF.of_le (by norm_cast))
    (fun x hx y hy => by rw [(he y (hball hx hy)).self_of_nhds]; exact hn y (hdom x hx hy))
    (fun x hx y hy => by
      rw [(laplacian_congr_nhds (he y (hball hx hy))).self_of_nhds]
      exact hΔ y (hdom x hx hy))
  have hint : (∫ y in A, F y) = ∫ y in A, f y :=
    setIntegral_congr_fun hA.measurableSet (fun y hy => (he y (hAB hy)).self_of_nhds)
  intro x hx
  have hh := hbound x hx
  change (∫ y in A, F y) ≤ M * F x at hh
  rw [hint, (he x (hAB hx)).self_of_nhds] at hh
  exact hh
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.OuterRegion ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped ContDiff
theorem cylinderShell_eq_image {t₀ t₁ a b : ℝ} (ha : 0 ≤ a) :
    cylinderShell t₀ t₁ a b =
      (fun p : ℝ × ℝ × ℝ => cylinderPoint p.1 p.2.1 p.2.2) ''
        (Icc t₀ t₁ ×ˢ (Icc a b ×ˢ Icc (-Real.pi) Real.pi)) := by
  ext x
  constructor
  · intro hx
    let z := (cylinderComplexEquiv x).2
    refine ⟨((cylinderComplexEquiv x).1, ‖z‖, Complex.arg z), ?_, ?_⟩
    · exact ⟨hx.1, hx.2, (Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
    · apply cylinderComplexEquiv.injective
      rw [cylinderComplexEquiv_point]
      apply Prod.ext
      · rfl
      · change Complex.polarCoord.symm (‖z‖, Complex.arg z) = z
        simpa only [Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin]
          using Complex.norm_mul_cos_add_sin_mul_I z
  · rintro ⟨⟨t, r, θ⟩, ⟨ht, hr, hθ⟩, rfl⟩
    change cylinderComplexEquiv (cylinderPoint t r θ) ∈
      Icc t₀ t₁ ×ˢ {z : ℂ | ‖z‖ ∈ Icc a b}
    rw [cylinderComplexEquiv_point]
    exact ⟨ht, by simpa only [Set.mem_ofPred_eq, Complex.norm_polarCoord_symm,
      abs_of_nonneg (ha.trans hr.1)] using hr⟩
public noncomputable def outerAnnulus : Set CylinderSpace :=
  {x | 1 / 2 < ‖(cylinderComplexEquiv x).2‖ ∧ ‖(cylinderComplexEquiv x).2‖ < 4}
theorem continuous_cylinderComplexCoordinate : Continuous (fun x => (cylinderComplexEquiv x).2) := by
  simp only [cylinderComplexEquiv_apply]
  fun_prop
theorem isOpen_outerAnnulus : IsOpen outerAnnulus :=
  isOpen_Ioo.preimage continuous_cylinderComplexCoordinate.norm
theorem outerShell_ball_subset {t₀ t₁ : ℝ} {x : CylinderSpace}
    (hx : x ∈ cylinderShell t₀ t₁ 1 2) : closedBall x (7 * (1 / 64)) ⊆ outerAnnulus := by
  intro y hy
  have hxy := cylinderComplexCoordinate_dist_le y x
  have hnorm := abs_norm_sub_norm_le ((cylinderComplexEquiv y).2) ((cylinderComplexEquiv x).2)
  have hd : dist y x ≤ 7 * (1 / 64) := hy
  rw [← dist_eq_norm] at hnorm
  have hlo : (1 : ℝ) ≤ ‖(cylinderComplexEquiv x).2‖ := hx.2.1
  have hhi : ‖(cylinderComplexEquiv x).2‖ ≤ (2 : ℝ) := hx.2.2
  change 1 / 2 < ‖(cylinderComplexEquiv y).2‖ ∧ ‖(cylinderComplexEquiv y).2‖ < 4
  constructor <;> linarith [(abs_le.mp hnorm).1, (abs_le.mp hnorm).2]
theorem exists_outerShell_mixing_constant (t₀ t₁ : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : CylinderSpace → ℝ, ContDiffOn ℝ ∞ f outerAnnulus →
      (∀ y ∈ outerAnnulus, 0 ≤ f y) → (∀ y ∈ outerAnnulus, Δ f y ≤ 0) →
      ∀ x ∈ cylinderShell t₀ t₁ 1 2,
        (∫ y in cylinderShell t₀ t₁ 1 2, f y) ≤ M * f x := by
  let K : Set (ℝ × ℝ × ℝ) := Icc t₀ t₁ ×ˢ (Icc 1 2 ×ˢ Icc (-Real.pi) Real.pi)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hconv : Convex ℝ K := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have he := cylinderShell_eq_image (t₀ := t₀) (t₁ := t₁) (a := 1) (b := 2) (by norm_num)
  obtain ⟨M, hM, hm⟩ := exists_uniform_local_compact_volume_mixing hK hconv
    contDiff_cylinderPoint.continuous.continuousOn (show (0 : ℝ) < 1 / 64 by norm_num)
    isOpen_outerAnnulus (fun x hx => outerShell_ball_subset (by rw [he]; exact hx))
  refine ⟨M, hM, ?_⟩
  intro f hf hn hΔ x hx
  rw [he] at hx ⊢
  exact hm f hf hn hΔ x hx
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.Boundary ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter
open scoped Topology
theorem cylinderShell_mem_interior {t₀ t₁ a b : ℝ} {x : CylinderSpace}
    (ht : (cylinderComplexEquiv x).1 ∈ Ioo t₀ t₁)
    (hr : ‖(cylinderComplexEquiv x).2‖ ∈ Ioo a b) :
    x ∈ interior (cylinderShell t₀ t₁ a b) := by
  let S : Set CylinderSpace := {y | (cylinderComplexEquiv y).1 ∈ Ioo t₀ t₁ ∧
    ‖(cylinderComplexEquiv y).2‖ ∈ Ioo a b}
  have htime : Continuous (fun y : CylinderSpace => (cylinderComplexEquiv y).1) := by
    simp only [cylinderComplexEquiv_apply]
    fun_prop
  have hS : IsOpen S := (isOpen_Ioo.preimage htime).inter
    (isOpen_Ioo.preimage continuous_cylinderComplexCoordinate.norm)
  have hsub : S ⊆ cylinderShell t₀ t₁ a b := fun y hy =>
    ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hS.mem_nhds ⟨ht, hr⟩) hsub)
theorem cylinderShell_boundary {t₀ t₁ a b : ℝ} {x : CylinderSpace}
    (hx : x ∈ cylinderShell t₀ t₁ a b) (hi : x ∉ interior (cylinderShell t₀ t₁ a b)) :
    (cylinderComplexEquiv x).1 = t₀ ∨ (cylinderComplexEquiv x).1 = t₁ ∨
      ‖(cylinderComplexEquiv x).2‖ = a ∨ ‖(cylinderComplexEquiv x).2‖ = b := by
  by_cases h0 : (cylinderComplexEquiv x).1 = t₀
  · exact Or.inl h0
  by_cases h1 : (cylinderComplexEquiv x).1 = t₁
  · exact Or.inr (Or.inl h1)
  by_cases h2 : ‖(cylinderComplexEquiv x).2‖ = a
  · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : ‖(cylinderComplexEquiv x).2‖ = b
  · exact Or.inr (Or.inr (Or.inr h3))
  exact False.elim (hi (cylinderShell_mem_interior
    ⟨lt_of_le_of_ne hx.1.1 (fun h => h0 h.symm), lt_of_le_of_ne hx.1.2 h1⟩
    ⟨lt_of_le_of_ne hx.2.1 (fun h => h2 h.symm), lt_of_le_of_ne hx.2.2 h3⟩))
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.EscapeBarrier ===
section
namespace OAI.Analysis.PDE.Concentration
open Set
open scoped ContDiff
public noncomputable def cylinderEscapeBarrier (ρ r : ℝ) : ℝ :=
  Real.log r - Real.log ρ + (-Real.log ρ) * (r ^ 2 - ρ ^ 2)
public noncomputable def cylinderEscapeBarrierDeriv (ρ r : ℝ) : ℝ :=
  1 / r + 2 * (-Real.log ρ) * r
theorem contDiffOn_cylinderEscapeBarrier (ρ : ℝ) :
    ContDiffOn ℝ ∞ (cylinderEscapeBarrier ρ) (Ioi 0) := by
  have hl : ContDiffOn ℝ ∞ Real.log (Ioi 0) :=
    fun r hr => (Real.contDiffAt_log.mpr hr.ne').contDiffWithinAt
  exact (hl.sub contDiffOn_const).add
    (contDiffOn_const.mul ((contDiffOn_id.pow 2).sub contDiffOn_const))
theorem hasDerivAt_cylinderEscapeBarrier (ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cylinderEscapeBarrier ρ) (cylinderEscapeBarrierDeriv ρ r) r := by
  exact (((Real.hasDerivAt_log hr.ne').sub_const (Real.log ρ)).add
    ((((hasDerivAt_id r).pow 2).sub_const (ρ ^ 2)).const_mul (-Real.log ρ))).congr_deriv (by
    dsimp [cylinderEscapeBarrierDeriv]; ring)
theorem hasDerivAt_cylinderEscapeBarrierDeriv (ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cylinderEscapeBarrierDeriv ρ) (-1 / r ^ 2 + 2 * (-Real.log ρ)) r := by
  exact (((hasDerivAt_id r).inv hr.ne').add
    ((hasDerivAt_id r).const_mul (2 * (-Real.log ρ)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by simp [cylinderEscapeBarrierDeriv, one_div]) |>.congr_deriv (by simp)
theorem cylinderEscapeBarrier_radial_laplacian (ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (cylinderEscapeBarrier ρ)) r + deriv (cylinderEscapeBarrier ρ) r / r =
      4 * (-Real.log ρ) := by
  have he : deriv (cylinderEscapeBarrier ρ) =ᶠ[nhds r] cylinderEscapeBarrierDeriv ρ := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
    exact (hasDerivAt_cylinderEscapeBarrier ρ hx).deriv
  rw [he.deriv_eq, (hasDerivAt_cylinderEscapeBarrierDeriv ρ hr).deriv,
    (hasDerivAt_cylinderEscapeBarrier ρ hr).deriv]
  dsimp [cylinderEscapeBarrierDeriv]
  field_simp
  ring
@[simp] theorem cylinderEscapeBarrier_inner (ρ : ℝ) : cylinderEscapeBarrier ρ ρ = 0 := by
  simp [cylinderEscapeBarrier]
theorem cylinderEscapeBarrier_bounds {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) (hr1 : r ≤ 1) :
    0 ≤ cylinderEscapeBarrier ρ r ∧ cylinderEscapeBarrier ρ r ≤ 2 * (-Real.log ρ) := by
  have hr := hρ.trans_le hρr
  have hρ1 := hρr.trans hr1
  have hL : 0 ≤ -Real.log ρ := neg_nonneg.mpr (Real.log_nonpos hρ.le hρ1)
  have hloglo := Real.log_le_log hρ hρr
  have hloghi := Real.log_nonpos hr.le hr1
  have hsq : 0 ≤ r ^ 2 - ρ ^ 2 := by nlinarith
  have hsq1 : r ^ 2 - ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
  have hlo := mul_nonneg hL hsq
  have hhi := mul_le_mul_of_nonneg_left hsq1 hL
  dsimp [cylinderEscapeBarrier]
  constructor <;> nlinarith
theorem cylinderEscapeBarrier_subsolution {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r) (hr1 : r ≤ 1) :
    cylinderEscapeBarrier ρ r / 100 ≤
      deriv (deriv (cylinderEscapeBarrier ρ)) r + deriv (cylinderEscapeBarrier ρ) r / r := by
  rw [cylinderEscapeBarrier_radial_laplacian ρ (hρ.trans_le hρr)]
  have hb := (cylinderEscapeBarrier_bounds hρ hρr hr1).2
  have hL : 0 ≤ -Real.log ρ := neg_nonneg.mpr (Real.log_nonpos hρ.le (hρr.trans hr1))
  linarith
theorem cylinderEscapeBarrier_outer_pos {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    0 < cylinderEscapeBarrier ρ 1 := by
  have hL : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ1)
  have hsq : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  simp only [cylinderEscapeBarrier, Real.log_one, zero_sub, one_pow]
  exact add_pos_of_pos_of_nonneg hL (mul_nonneg hL.le hsq)
theorem cylinderEscapeBarrier_double_lower {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    Real.log 2 ≤ cylinderEscapeBarrier ρ (2 * ρ) := by
  have hL : 0 ≤ -Real.log ρ := neg_nonneg.mpr (Real.log_nonpos hρ.le hρ1.le)
  have hsq : 0 ≤ (2 * ρ) ^ 2 - ρ ^ 2 := by nlinarith [sq_nonneg ρ]
  rw [cylinderEscapeBarrier, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hρ.ne']
  nlinarith [mul_nonneg hL hsq]
theorem cylinderEscapeBarrier_ratio_lower {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    Real.log 2 / (2 * (-Real.log ρ)) ≤ cylinderEscapeBarrier ρ (2 * ρ) / cylinderEscapeBarrier ρ 1 := by
  exact div_le_div₀ ((Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans
    (cylinderEscapeBarrier_double_lower hρ hρ1)) (cylinderEscapeBarrier_double_lower hρ hρ1)
    (cylinderEscapeBarrier_outer_pos hρ hρ1) (cylinderEscapeBarrier_bounds hρ hρ1.le le_rfl).2
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Maximum ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology
theorem laplacian_maximum {f : CylinderSpace → ℝ} {K : Set CylinderSpace} {M : ℝ}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f)
    (hΔ : ∀ x ∈ interior K, 0 ≤ Δ f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  apply OAI.Analysis.PDE.Dirichlet.maximum_principle (a := fun _ (_ : Fin 3) => (1 : ℝ))
    (v := fun _ => EuclideanSpace.basisFun (Fin 3) ℝ) hK hf
  · intro x hx i
    norm_num
  · intro x hx
    simp only [OrthonormalBasis.norm_eq_one, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  · intro x hx
    have h := hΔ x hx
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)] at h
    simpa only [OAI.Analysis.PDE.Dirichlet.ellipticValue, one_mul, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] using h
  · exact hbd
theorem laplacian_maximum_on {f : CylinderSpace → ℝ} {K U : Set CylinderSpace} {M : ℝ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hΔ : ∀ x ∈ interior K, 0 ≤ Δ f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed hK.isClosed hU hKU hf
  have hbound := laplacian_maximum hK (hF.of_le (by norm_cast)) (fun x hx => by
    rw [(laplacian_congr_nhds (he x (interior_subset hx))).self_of_nhds]
    exact hΔ x hx) (fun x hx hxi => by rw [(he x hx).self_of_nhds]; exact hbd x hx hxi)
  intro x hx
  have h := hbound x hx
  rwa [(he x hx).self_of_nhds] at h
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.LocalCalculus ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology
theorem cylinder_laplacian_identity_on {f : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (t r θ : ℝ) (hr : r ≠ 0)
    (hp : cylinderPoint t r θ ∈ U) :
    deriv (deriv (fun s => f (cylinderPoint t s θ))) r +
      deriv (fun s => f (cylinderPoint t s θ)) r / r +
      deriv (deriv (fun s => f (cylinderPoint t r s))) θ / r ^ 2 +
      deriv (deriv (fun s => f (cylinderPoint s r θ))) t = Δ f (cylinderPoint t r θ) := by
  obtain ⟨F, V, hF, hV, hpV, _, hEq⟩ := exists_global_contDiff_two_eq_near hU hf hp
  have he : F =ᶠ[nhds (cylinderPoint t r θ)] f := eventuallyEq_of_mem (hV.mem_nhds hpV) hEq
  have her := he.comp_tendsto (hasDerivAt_cylinderPoint_radius t r θ).continuousAt
  have hea := he.comp_tendsto (hasDerivAt_cylinderPoint_angle t r θ).continuousAt
  have het := he.comp_tendsto (hasDerivAt_cylinderPoint_time t r θ).continuousAt
  simp only [Function.comp_def] at her hea het
  have h := cylinder_laplacian_identity hF t r θ hr
  rw [her.deriv.deriv_eq, her.deriv_eq, hea.deriv.deriv_eq, het.deriv.deriv_eq,
    (laplacian_congr_nhds he).self_of_nhds] at h
  exact h
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Separable ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology
public noncomputable def cylinderAxisComplement : Set CylinderSpace :=
  {x | (cylinderComplexEquiv x).2 ≠ 0}
theorem contDiff_cylinderComplexCoordinate : ContDiff ℝ ∞ (fun x => (cylinderComplexEquiv x).2) := by
  simp only [cylinderComplexEquiv_apply]
  have h₁ : ContDiff ℝ ∞ (fun x : CylinderSpace => x 1) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun x : CylinderSpace => x 2) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h₁).add
    ((Complex.ofRealCLM.contDiff.comp h₂).mul contDiff_const)
theorem isOpen_cylinderAxisComplement : IsOpen cylinderAxisComplement :=
  isOpen_ne_fun contDiff_cylinderComplexCoordinate.continuous continuous_const
public noncomputable def cylinderSeparable (w S : ℝ → ℝ) (x : CylinderSpace) : ℝ :=
  w (x 0) * S ‖(cylinderComplexEquiv x).2‖
theorem contDiffOn_cylinderSeparable {w S : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hS : ContDiffOn ℝ ∞ S (Ioi 0)) :
    ContDiffOn ℝ ∞ (cylinderSeparable w S) cylinderAxisComplement := by
  intro x hx
  have hz : (cylinderComplexEquiv x).2 ≠ 0 := hx
  have hn : ContDiffAt ℝ ∞ (fun y => ‖(cylinderComplexEquiv y).2‖) x :=
    ContDiffAt.norm (𝕜 := ℝ) contDiff_cylinderComplexCoordinate.contDiffAt hz
  have hSc : ContDiffAt ℝ ∞ S ‖(cylinderComplexEquiv x).2‖ :=
    (hS _ (norm_pos_iff.mpr hz)).contDiffAt (isOpen_Ioi.mem_nhds (norm_pos_iff.mpr hz))
  have ht : ContDiff ℝ ∞ (fun y : CylinderSpace => y 0) := by fun_prop
  exact ((hw.contDiffAt.comp x ht.contDiffAt).mul (hSc.comp x hn)).contDiffWithinAt
theorem cylinderSeparable_apply (w S : ℝ → ℝ) (t r θ : ℝ) (hr : 0 ≤ r) :
    cylinderSeparable w S (cylinderPoint t r θ) = w t * S r := by
  have ht : (cylinderPoint t r θ) 0 = t := by
    simp [cylinderPoint, cylinderRadial, cylinderAxis, EuclideanSpace.basisFun_apply]
  simp only [cylinderSeparable, ht, cylinderComplexEquiv_point, Complex.norm_polarCoord_symm,
    abs_of_nonneg hr]
theorem laplacian_cylinderSeparable {w S : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hS : ContDiffOn ℝ ∞ S (Ioi 0)) (t r θ : ℝ) (hr : 0 < r) :
    Δ (cylinderSeparable w S) (cylinderPoint t r θ) =
      w t * (deriv (deriv S) r + deriv S r / r) + deriv (deriv w) t * S r := by
  have hp : cylinderPoint t r θ ∈ cylinderAxisComplement := by
    change (cylinderComplexEquiv (cylinderPoint t r θ)).2 ≠ 0
    apply norm_pos_iff.mp
    simpa only [cylinderComplexEquiv_point, Complex.norm_polarCoord_symm, abs_of_pos hr] using hr
  have h := cylinder_laplacian_identity_on isOpen_cylinderAxisComplement
    ((contDiffOn_cylinderSeparable hw hS).of_le (by norm_cast)) t r θ hr.ne' hp
  have her : (fun s => cylinderSeparable w S (cylinderPoint t s θ)) =ᶠ[nhds r]
      (fun s => w t * S s) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    exact cylinderSeparable_apply w S t s θ hs.le
  have hea : (fun s => cylinderSeparable w S (cylinderPoint t r s)) = (fun _ => w t * S r) :=
    funext (fun s => cylinderSeparable_apply w S t r s hr.le)
  have het : (fun s => cylinderSeparable w S (cylinderPoint s r θ)) = (fun s => w s * S r) :=
    funext (fun s => cylinderSeparable_apply w S s r θ hr.le)
  rw [her.deriv.deriv_eq, her.deriv_eq, hea, het] at h
  simp only [deriv_const_mul_field', deriv_const_mul_field, deriv_mul_const_field',
    deriv_mul_const_field, deriv_const] at h
  rw [← h]
  ring
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.TimeWeight ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set
open scoped ContDiff
public noncomputable def cylinderTimeWeight (t : ℝ) : ℝ := Real.cos (t / 10)
public noncomputable def cylinderTimeWeightDeriv (t : ℝ) : ℝ := -Real.sin (t / 10) / 10
public noncomputable def cylinderTimeEnd : ℝ := 5 * Real.pi
theorem contDiff_cylinderTimeWeight : ContDiff ℝ ∞ cylinderTimeWeight :=
  Real.contDiff_cos.comp (contDiff_id.div_const 10)
theorem contDiff_cylinderTimeWeightDeriv : ContDiff ℝ ∞ cylinderTimeWeightDeriv :=
  ((Real.contDiff_sin.comp (contDiff_id.div_const 10)).neg).div_const 10
theorem hasDerivAt_cylinderTimeWeight (t : ℝ) :
    HasDerivAt cylinderTimeWeight (cylinderTimeWeightDeriv t) t := by
  exact ((Real.hasDerivAt_cos (t / 10)).comp t ((hasDerivAt_id t).div_const 10)).congr_deriv (by
    dsimp [cylinderTimeWeightDeriv]; ring)
theorem hasDerivAt_cylinderTimeWeightDeriv (t : ℝ) :
    HasDerivAt cylinderTimeWeightDeriv (-cylinderTimeWeight t / 100) t := by
  have h := (((Real.hasDerivAt_sin (t / 10)).comp t ((hasDerivAt_id t).div_const 10)).neg.div_const 10)
  exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by
    dsimp [cylinderTimeWeight]; ring)
theorem cylinderTimeWeight_end :
    cylinderTimeWeight cylinderTimeEnd = 0 ∧ cylinderTimeWeight (-cylinderTimeEnd) = 0 := by
  have h : cylinderTimeEnd / 10 = Real.pi / 2 := by dsimp [cylinderTimeEnd]; ring
  simp [cylinderTimeWeight, neg_div, h]
theorem cylinderTimeWeightDeriv_end :
    cylinderTimeWeightDeriv cylinderTimeEnd = -(1 / 10 : ℝ) ∧
      cylinderTimeWeightDeriv (-cylinderTimeEnd) = (1 / 10 : ℝ) := by
  have h : cylinderTimeEnd / 10 = Real.pi / 2 := by dsimp [cylinderTimeEnd]; ring
  simp [cylinderTimeWeightDeriv, neg_div, h]
theorem cylinderTimeWeight_nonneg {t : ℝ}
    (ht : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd) : 0 ≤ cylinderTimeWeight t := by
  apply Real.cos_nonneg_of_mem_Icc
  dsimp [cylinderTimeEnd] at ht
  constructor <;> linarith [ht.1, ht.2]
theorem cylinderTimeWeight_second_deriv_integral {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    (∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
      cylinderTimeWeight t * deriv (deriv g) t) =
      (g cylinderTimeEnd + g (-cylinderTimeEnd)) / 10 -
        (∫ t in (-cylinderTimeEnd)..cylinderTimeEnd, cylinderTimeWeight t * g t) / 100 := by
  have hgd : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv (n := 1) |>.mp hg).2.2
  have hgdd : Continuous (deriv (deriv g)) :=
    (contDiff_succ_iff_deriv (n := 0) |>.mp hgd).2.2.continuous
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -cylinderTimeEnd) (b := cylinderTimeEnd)
    contDiff_cylinderTimeWeight.continuous.continuousOn hgd.continuous.continuousOn
    (fun t _ => hasDerivAt_cylinderTimeWeight t)
    (fun t _ => (hgd.differentiable (by norm_num) t).hasDerivAt)
    (contDiff_cylinderTimeWeightDeriv.continuous.intervalIntegrable _ _)
    (hgdd.intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -cylinderTimeEnd) (b := cylinderTimeEnd)
    contDiff_cylinderTimeWeightDeriv.continuous.continuousOn hg.continuous.continuousOn
    (fun t _ => hasDerivAt_cylinderTimeWeightDeriv t)
    (fun t _ => (hg.differentiable (by norm_num) t).hasDerivAt)
    (((contDiff_cylinderTimeWeight.continuous.neg).div_const 100).intervalIntegrable _ _)
    (hgd.continuous.intervalIntegrable _ _)
  rw [h1, h2, cylinderTimeWeight_end.1, cylinderTimeWeight_end.2,
    cylinderTimeWeightDeriv_end.1, cylinderTimeWeightDeriv_end.2]
  have he : (fun t => -cylinderTimeWeight t / 100 * g t) =
      (fun t => (-1 / 100 : ℝ) * (cylinderTimeWeight t * g t)) := by funext t; ring
  rw [he, intervalIntegral.integral_const_mul]
  ring
theorem cylinderTimeWeight_second_deriv_lower {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hleft : 0 ≤ g (-cylinderTimeEnd)) (hright : 0 ≤ g cylinderTimeEnd) :
    -(∫ t in (-cylinderTimeEnd)..cylinderTimeEnd, cylinderTimeWeight t * g t) / 100 ≤
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
        cylinderTimeWeight t * deriv (deriv g) t := by
  rw [cylinderTimeWeight_second_deriv_integral hg]
  linarith
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.EscapeFunction ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology
theorem cylinderTimeWeight_second_deriv (t : ℝ) :
    deriv (deriv cylinderTimeWeight) t = -cylinderTimeWeight t / 100 := by
  have he : deriv cylinderTimeWeight = cylinderTimeWeightDeriv :=
    funext (fun s => (hasDerivAt_cylinderTimeWeight s).deriv)
  rw [he, (hasDerivAt_cylinderTimeWeightDeriv t).deriv]
public noncomputable def cylinderEscapeFunction (ρ : ℝ) : CylinderSpace → ℝ :=
  cylinderSeparable cylinderTimeWeight (cylinderEscapeBarrier ρ)
theorem contDiffOn_cylinderEscapeFunction (ρ : ℝ) :
    ContDiffOn ℝ ∞ (cylinderEscapeFunction ρ) cylinderAxisComplement :=
  contDiffOn_cylinderSeparable contDiff_cylinderTimeWeight (contDiffOn_cylinderEscapeBarrier ρ)
theorem laplacian_cylinderEscapeFunction_nonneg {ρ : ℝ} (hρ : 0 < ρ)
    {x : CylinderSpace} (hx : x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1) :
    0 ≤ Δ (cylinderEscapeFunction ρ) x := by
  rw [cylinderShell_eq_image hρ.le] at hx
  obtain ⟨⟨t, r, θ⟩, hp, rfl⟩ := hx
  have ht := hp.1
  have hr := hp.2.1
  change 0 ≤ Δ (cylinderSeparable cylinderTimeWeight (cylinderEscapeBarrier ρ))
    (cylinderPoint t r θ)
  rw [laplacian_cylinderSeparable contDiff_cylinderTimeWeight
    (contDiffOn_cylinderEscapeBarrier ρ) t r θ (hρ.trans_le hr.1),
    cylinderTimeWeight_second_deriv]
  have h := mul_nonneg (cylinderTimeWeight_nonneg ht)
    (sub_nonneg.mpr (cylinderEscapeBarrier_subsolution hρ hr.1 hr.2))
  nlinarith
theorem cylinder_escape_lower {ρ m : ℝ} {f : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hρ : 0 < ρ) (hρ2 : 2 * ρ ≤ 1) (hm : 0 ≤ m)
    (hU : IsOpen U)
    (hKU : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1 ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hn : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1, 0 ≤ f x)
    (hΔ : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1, Δ f x ≤ 0)
    (houter : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1,
      ‖(cylinderComplexEquiv x).2‖ = 1 → m ≤ f x) (θ : ℝ) :
    m * (Real.log 2 / (2 * (-Real.log ρ))) ≤ f (cylinderPoint 0 (2 * ρ) θ) := by
  let K := cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1
  let b := cylinderEscapeFunction ρ
  let c := m / cylinderEscapeBarrier ρ 1
  let v : CylinderSpace → ℝ := c • b - f
  have hρ1 : ρ < 1 := by linarith
  have hS := cylinderEscapeBarrier_outer_pos hρ hρ1
  have hc : 0 ≤ c := div_nonneg hm hS.le
  have hKA : K ⊆ cylinderAxisComplement := by
    intro x hx
    apply norm_pos_iff.mp
    exact hρ.trans_le hx.2.1
  have hKV : K ⊆ U ∩ cylinderAxisComplement := fun x hx => ⟨hKU hx, hKA hx⟩
  have hb : ContDiffOn ℝ ∞ b cylinderAxisComplement := contDiffOn_cylinderEscapeFunction ρ
  have hv : ContDiffOn ℝ ∞ v (U ∩ cylinderAxisComplement) :=
    ((contDiffOn_const.smul (hb.mono inter_subset_right)).sub (hf.mono inter_subset_left))
  have hbound : ∀ x ∈ K, v x ≤ 0 := by
    apply laplacian_maximum_on (isCompact_cylinderShell _ _ _ _)
      (hU.inter isOpen_cylinderAxisComplement) hKV hv
    · intro x hx
      have hxK : x ∈ K := interior_subset hx
      have hbx : ContDiffAt ℝ 2 b x :=
        ((hb x (hKA hxK)).contDiffAt
          (isOpen_cylinderAxisComplement.mem_nhds (hKA hxK))).of_le (by norm_cast)
      have hfx : ContDiffAt ℝ 2 f x :=
        ((hf x (hKU hxK)).contDiffAt (hU.mem_nhds (hKU hxK))).of_le (by norm_cast)
      have hcb : ContDiffAt ℝ 2 (c • b) x := contDiffAt_const.smul hbx
      change 0 ≤ Δ (c • b - f) x
      rw [hcb.laplacian_sub hfx, laplacian_smul c hbx]
      exact sub_nonneg.mpr (le_trans (hΔ x hxK)
        (mul_nonneg hc (laplacian_cylinderEscapeFunction_nonneg hρ hxK)))
    · intro x hx hi
      have hnonneg := hn x hx
      have hxTime : (cylinderComplexEquiv x).1 = x 0 := by
        simp only [cylinderComplexEquiv_apply]
      change c * cylinderSeparable cylinderTimeWeight (cylinderEscapeBarrier ρ) x - f x ≤ 0
      rcases cylinderShell_boundary hx hi with ht | ht | hr | hr
      · rw [hxTime] at ht
        simp only [cylinderSeparable, ht, cylinderTimeWeight_end.2, zero_mul, mul_zero]
        linarith
      · rw [hxTime] at ht
        simp only [cylinderSeparable, ht, cylinderTimeWeight_end.1, zero_mul, mul_zero]
        linarith
      · simp only [cylinderSeparable, hr, cylinderEscapeBarrier_inner, mul_zero]
        linarith
      · have hmf := houter x hx hr
        have hw : cylinderTimeWeight (x 0) ≤ 1 := Real.cos_le_one _
        have he : c * (cylinderTimeWeight (x 0) * cylinderEscapeBarrier ρ 1) =
            m * cylinderTimeWeight (x 0) := by
          dsimp [c]
          field_simp
        simp only [cylinderSeparable, hr, he]
        nlinarith [mul_le_mul_of_nonneg_left hw hm]
  have ht : (0 : ℝ) ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd := by
    dsimp [cylinderTimeEnd]
    constructor <;> nlinarith [Real.pi_pos]
  have hp : cylinderPoint 0 (2 * ρ) θ ∈ K :=
    cylinderPoint_mem_shell ht ⟨by linarith, hρ2⟩ (by positivity)
  have hpoint := hbound _ hp
  change c * cylinderSeparable cylinderTimeWeight (cylinderEscapeBarrier ρ)
    (cylinderPoint 0 (2 * ρ) θ) - f (cylinderPoint 0 (2 * ρ) θ) ≤ 0 at hpoint
  rw [cylinderSeparable_apply _ _ _ _ _ (by positivity)] at hpoint
  have hw0 : cylinderTimeWeight 0 = 1 := by simp [cylinderTimeWeight]
  rw [hw0, one_mul] at hpoint
  have hlo := mul_le_mul_of_nonneg_left (cylinderEscapeBarrier_ratio_lower hρ hρ1) hm
  dsimp [c] at hpoint
  nlinarith [show m * (cylinderEscapeBarrier ρ (2 * ρ) / cylinderEscapeBarrier ρ 1) =
    (m / cylinderEscapeBarrier ρ 1) * cylinderEscapeBarrier ρ (2 * ρ) by ring]
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.Average ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Laplacian InnerProductSpace
open scoped ContDiff
public noncomputable def cylinderAverage (f : CylinderSpace → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
    cylinderTimeWeight t * cylinderAngularAverage f t r
theorem cylinderTimeEnd_pos : 0 < cylinderTimeEnd := by
  dsimp [cylinderTimeEnd]
  positivity
theorem contDiff_cylinderAverage {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cylinderAverage f) := by
  have hA : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      cylinderTimeWeight p.2 * cylinderAngularAverage f p.2 p.1) :=
    (contDiff_cylinderTimeWeight.comp contDiff_snd).mul
      ((contDiff_cylinderAngularAverage hf).comp (contDiff_snd.prodMk contDiff_fst))
  exact contDiff_intervalAverage hA (by linarith [cylinderTimeEnd_pos])
theorem cylinderAngularAverage_nonneg {f : CylinderSpace → ℝ} {t r : ℝ}
    (hf : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t r θ)) :
    0 ≤ cylinderAngularAverage f t r :=
  intervalIntegral.integral_nonneg (by positivity) hf
theorem cylinderAverage_nonneg {f : CylinderSpace → ℝ} {r : ℝ}
    (hf : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t r θ)) :
    0 ≤ cylinderAverage f r := by
  apply intervalIntegral.integral_nonneg (by linarith [cylinderTimeEnd_pos])
  intro t ht
  exact mul_nonneg (cylinderTimeWeight_nonneg ht) (cylinderAngularAverage_nonneg (hf t ht))
theorem cylinderAverage_first_deriv {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    deriv (cylinderAverage f) r =
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
        cylinderTimeWeight t * deriv (fun s => cylinderAngularAverage f t s) r := by
  have hA : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderAngularAverage f p.2 p.1) :=
    (contDiff_cylinderAngularAverage hf).comp (contDiff_snd.prodMk contDiff_fst)
  exact deriv_weighted_intervalAverage hA contDiff_cylinderTimeWeight
    (by linarith [cylinderTimeEnd_pos]) r
theorem cylinderAverage_second_deriv {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    deriv (deriv (cylinderAverage f)) r =
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
        cylinderTimeWeight t * deriv (deriv (fun s => cylinderAngularAverage f t s)) r := by
  have hA : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderAngularAverage f p.2 p.1) :=
    (contDiff_cylinderAngularAverage hf).comp (contDiff_snd.prodMk contDiff_fst)
  exact second_deriv_weighted_intervalAverage hA contDiff_cylinderTimeWeight
    (by linarith [cylinderTimeEnd_pos]) r
theorem cylinderAverage_radialHelmholtz_nonpos {f : CylinderSpace → ℝ}
    (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : r ≠ 0)
    (hΔ : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Δ f (cylinderPoint t r θ) ≤ 0)
    (hleft : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint (-cylinderTimeEnd) r θ))
    (hright : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint cylinderTimeEnd r θ)) :
    radialHelmholtz (cylinderAverage f) r ≤ 0 := by
  have hA := contDiff_cylinderAngularAverage hf
  have hswap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderAngularAverage f p.2 p.1) :=
    hA.comp (contDiff_snd.prodMk contDiff_fst)
  have hA1 : Continuous (fun t => deriv (fun s => cylinderAngularAverage f t s) r) :=
    continuous_firstPartial_slice hswap r
  have hA2 : Continuous (fun t => deriv (deriv (fun s => cylinderAngularAverage f t s)) r) :=
    continuous_secondPartial_slice hswap r
  have hAt : ContDiff ℝ ∞ (fun t => cylinderAngularAverage f t r) :=
    hA.comp (contDiff_id.prodMk contDiff_const)
  have hAt2 : Continuous (deriv (deriv (fun t => cylinderAngularAverage f t r))) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hAt).2).2.continuous
  have hpoint : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      deriv (deriv (fun s => cylinderAngularAverage f t s)) r +
        deriv (fun s => cylinderAngularAverage f t s) r / r ≤
          -deriv (deriv (fun s => cylinderAngularAverage f s r)) t := by
    intro t ht
    have hn := intervalIntegral.integral_nonneg (μ := volume) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (fun θ hθ => neg_nonneg.mpr (hΔ t ht θ hθ))
    rw [intervalIntegral.integral_neg] at hn
    have he := cylinderAngularAverage_laplacian hf t r hr
    linarith
  have hweight := contDiff_cylinderTimeWeight.continuous
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith [cylinderTimeEnd_pos] : -cylinderTimeEnd ≤ cylinderTimeEnd)
    ((hweight.mul (hA2.add (hA1.div_const r))).intervalIntegrable _ _)
    ((hweight.mul hAt2.neg).intervalIntegrable _ _)
    (fun t ht => mul_le_mul_of_nonneg_left (hpoint t ht) (cylinderTimeWeight_nonneg ht))
  have heleft : (fun t => cylinderTimeWeight t *
      (deriv (deriv (fun s => cylinderAngularAverage f t s)) r +
        deriv (fun s => cylinderAngularAverage f t s) r / r)) =
      (fun t => cylinderTimeWeight t * deriv (deriv (fun s => cylinderAngularAverage f t s)) r +
        (cylinderTimeWeight t * deriv (fun s => cylinderAngularAverage f t s) r) / r) := by
    funext t; ring
  have heright : (fun t => cylinderTimeWeight t *
      -deriv (deriv (fun s => cylinderAngularAverage f s r)) t) =
      (fun t => -(cylinderTimeWeight t * deriv (deriv (fun s => cylinderAngularAverage f s r)) t)) := by
    funext t; ring
  simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply] at hmono
  rw [heleft, heright, intervalIntegral.integral_add
    (f := fun t => cylinderTimeWeight t * deriv (deriv (fun s => cylinderAngularAverage f t s)) r)
    (g := fun t => (cylinderTimeWeight t * deriv (fun s => cylinderAngularAverage f t s) r) / r)
    ((hweight.mul hA2).intervalIntegrable _ _)
    (((hweight.mul hA1).div_const r).intervalIntegrable _ _),
    intervalIntegral.integral_div, intervalIntegral.integral_neg,
    ← cylinderAverage_second_deriv hf, ← cylinderAverage_first_deriv hf] at hmono
  have htime := cylinderTimeWeight_second_deriv_lower (hAt.of_le (by norm_cast))
    (cylinderAngularAverage_nonneg hleft) (cylinderAngularAverage_nonneg hright)
  change -(cylinderAverage f r) / 100 ≤ _ at htime
  dsimp [radialHelmholtz]
  linarith
theorem cylinderAverage_logarithmic_lower {f : CylinderSpace → ℝ}
    (hf : ContDiff ℝ ∞ f) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hnonneg : ∀ r ∈ Icc a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t r θ))
    (hΔ : ∀ r ∈ Ioo a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Δ f (cylinderPoint t r θ) ≤ 0) :
    cylinderAverage f a * (Real.log 3 / (4 * (Real.log 3 - Real.log a))) ≤
      cylinderAverage f 1 := by
  have ha3 : a ≤ 3 := by linarith
  have htime : -cylinderTimeEnd ≤ cylinderTimeEnd := by linarith [cylinderTimeEnd_pos]
  apply radialHelmholtz_unit_lower ha ha1 (contDiff_cylinderAverage hf).continuous.continuousOn
    ((contDiff_cylinderAverage hf).of_le (by norm_cast)).contDiffOn
  · intro r hr
    exact cylinderAverage_radialHelmholtz_nonpos hf (ha.trans hr.1).ne' (hΔ r hr)
      (hnonneg r (Ioo_subset_Icc_self hr) _ ⟨le_rfl, htime⟩)
      (hnonneg r (Ioo_subset_Icc_self hr) _ ⟨htime, le_rfl⟩)
  · exact cylinderAverage_nonneg (hnonneg a ⟨le_rfl, ha3⟩)
  · exact cylinderAverage_nonneg (hnonneg 3 ⟨ha3, le_rfl⟩)
theorem cylinderAverage_congr {f g : CylinderSpace → ℝ} {r : ℝ}
    (he : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), f (cylinderPoint t r θ) = g (cylinderPoint t r θ)) :
    cylinderAverage f r = cylinderAverage g r := by
  unfold cylinderAverage cylinderAngularAverage
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by linarith [cylinderTimeEnd_pos] : -cylinderTimeEnd ≤ cylinderTimeEnd)] at ht
  dsimp only
  congr 1
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
  exact he t ht θ hθ
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.LocalCylinder ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology
theorem cylinderAverage_logarithmic_lower_on {f : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hdom : ∀ r ∈ Icc a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), cylinderPoint t r θ ∈ U)
    (hnonneg : ∀ r ∈ Icc a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t r θ))
    (hΔ : ∀ r ∈ Ioo a 3, ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), Δ f (cylinderPoint t r θ) ≤ 0) :
    cylinderAverage f a * (Real.log 3 / (4 * (Real.log 3 - Real.log a))) ≤
      cylinderAverage f 1 := by
  let P : Set (ℝ × ℝ × ℝ) := Icc (-cylinderTimeEnd) cylinderTimeEnd ×ˢ
    (Icc a 3 ×ˢ Icc (0 : ℝ) (2 * Real.pi))
  let K : Set CylinderSpace := (fun p : ℝ × ℝ × ℝ => cylinderPoint p.1 p.2.1 p.2.2) '' P
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
    contDiff_cylinderPoint.continuous
  have hKU : K ⊆ U := by
    rintro x ⟨p, hp, rfl⟩
    exact hdom p.2.1 hp.2.1 p.1 hp.1 p.2.2 hp.2.2
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed hK.isClosed hU hKU hf
  have hpoint {r t θ : ℝ} (hr : r ∈ Icc a 3) (ht : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd)
      (hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi)) : F =ᶠ[nhds (cylinderPoint t r θ)] f :=
    he _ ⟨(t, r, θ), ⟨ht, hr, hθ⟩, rfl⟩
  have hresult := cylinderAverage_logarithmic_lower hF ha ha1
    (fun r hr t ht θ hθ => by rw [(hpoint hr ht hθ).self_of_nhds]; exact hnonneg r hr t ht θ hθ)
    (fun r hr t ht θ hθ => by
      rw [(laplacian_congr_nhds (hpoint (Ioo_subset_Icc_self hr) ht hθ)).self_of_nhds]
      exact hΔ r hr t ht θ hθ)
  have heavg (r : ℝ) (hr : r ∈ Icc a 3) : cylinderAverage F r = cylinderAverage f r :=
    cylinderAverage_congr (fun _ ht _ hθ => (hpoint hr ht hθ).self_of_nhds)
  rw [heavg a ⟨le_rfl, by linarith⟩, heavg 1 ⟨ha1.le, by norm_num⟩] at hresult
  exact hresult
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.RadialVolume ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set
open scoped ContDiff
theorem exists_radial_trace_integral_constant : ∃ c : ℝ, 0 < c ∧
    ∀ H : ℝ → ℝ, ContinuousOn H (Icc 1 3) → ContDiffOn ℝ 2 H (Ioo 1 3) →
      (∀ r ∈ Ioo 1 3, radialHelmholtz H r ≤ 0) → 0 ≤ H 1 → 0 ≤ H 3 →
      c * H 1 ≤ ∫ r in (1 : ℝ)..2, H r := by
  have hRct : ContinuousOn cylinderRadialBarrier (Icc 1 2) :=
    contDiffOn_cylinderRadialBarrier.continuousOn.mono (fun r hr => by
      change 0 < r
      linarith [hr.1])
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, by constructor <;> norm_num⟩ hRct
  have hRz : 0 < cylinderRadialBarrier z := cylinderRadialBarrier_pos (by linarith [hz.1])
    (by linarith [hz.2])
  have hR1 : 0 < cylinderRadialBarrier 1 := cylinderRadialBarrier_pos (by norm_num) (by norm_num)
  refine ⟨cylinderRadialBarrier z / cylinderRadialBarrier 1, div_pos hRz hR1, ?_⟩
  intro H hct hH hL h1 h3
  have hbound := radialHelmholtz_logarithmic_lower (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 3) hct hH hL h1 h3
  have hle (r : ℝ) (hr : r ∈ Icc (1 : ℝ) 2) :
      cylinderRadialBarrier z / cylinderRadialBarrier 1 * H 1 ≤ H r := by
    calc
      _ = H 1 / cylinderRadialBarrier 1 * cylinderRadialBarrier z := by ring
      _ ≤ H 1 / cylinderRadialBarrier 1 * cylinderRadialBarrier r :=
        mul_le_mul_of_nonneg_left (hmin hr) (div_nonneg h1 hR1.le)
      _ ≤ H r := hbound r ⟨hr.1, by linarith [hr.2]⟩
  have hi : IntervalIntegrable H volume 1 2 :=
    (hct.mono (by intro r hr; exact ⟨hr.1, by linarith [hr.2]⟩)).intervalIntegrable_of_Icc (by norm_num)
  have hh := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 : ℝ) ≤ 2)
    intervalIntegrable_const hi hle
  simpa only [intervalIntegral.integral_const, sub_self, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num,
    one_smul] using hh
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.Trace ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Laplacian InnerProductSpace
open scoped ContDiff
theorem integral_cylinderAverage_le_volume {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (hn : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, 0 ≤ f x) :
    (∫ r in (1 : ℝ)..2, cylinderAverage f r) ≤
      ∫ x in cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, f x := by
  have htime : -cylinderTimeEnd ≤ cylinderTimeEnd := by linarith [cylinderTimeEnd_pos]
  have hA := contDiff_cylinderAngularAverage hf
  have hW : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderTimeWeight p.1 * cylinderAngularAverage f p.1 p.2) :=
    (contDiff_cylinderTimeWeight.comp contDiff_fst).mul hA
  have hR : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.2 * cylinderAngularAverage f p.1 p.2) :=
    contDiff_snd.mul hA
  have hWi := (contDiff_intervalAverage hW (show (1 : ℝ) ≤ 2 by norm_num)).continuous
  have hRi := (contDiff_intervalAverage hR (show (1 : ℝ) ≤ 2 by norm_num)).continuous
  have hswap : (∫ r in (1 : ℝ)..2, cylinderAverage f r) =
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd,
        ∫ r in (1 : ℝ)..2, cylinderTimeWeight t * cylinderAngularAverage f t r := by
    apply intervalIntegral_intervalIntegral_swap
    exact ((hW.comp (contDiff_snd.prodMk contDiff_fst)).continuous.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [hswap, cylinderShell_integral hf.continuous htime (by norm_num) (by norm_num)]
  apply intervalIntegral.integral_mono_on htime
    (hWi.intervalIntegrable _ _) (hRi.intervalIntegrable _ _)
  intro t ht
  dsimp only
  have hAslice : Continuous (fun r => cylinderAngularAverage f t r) :=
    hA.continuous.comp (continuous_const.prodMk continuous_id)
  have hWslice : Continuous (fun r => cylinderTimeWeight t * cylinderAngularAverage f t r) :=
    continuous_const.mul hAslice
  have hRslice : Continuous (fun r => r * cylinderAngularAverage f t r) := continuous_id.mul hAslice
  apply intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 : ℝ) ≤ 2)
    (hWslice.intervalIntegrable _ _) (hRslice.intervalIntegrable _ _)
  intro r hr
  have hnonneg : 0 ≤ cylinderAngularAverage f t r := by
    apply cylinderAngularAverage_nonneg
    intro θ _
    apply hn
    change cylinderComplexEquiv (cylinderPoint t r θ) ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd ×ˢ
      {z : ℂ | ‖z‖ ∈ Icc 1 2}
    rw [cylinderComplexEquiv_point]
    exact ⟨ht, by simpa only [Set.mem_ofPred_eq, Complex.norm_polarCoord_symm,
      abs_of_nonneg (by linarith [hr.1] : 0 ≤ r)] using hr⟩
  apply mul_le_mul_of_nonneg_right _ hnonneg
  exact (Real.cos_le_one (t / 10)).trans hr.1
theorem exists_cylinder_trace_volume_constant : ∃ C : ℝ, 0 < C ∧
    ∀ f : CylinderSpace → ℝ, ContDiff ℝ ∞ f →
      (∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 3, 0 ≤ f x) →
      (∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 3, Δ f x ≤ 0) →
      cylinderAverage f 1 ≤ C * ∫ x in cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, f x := by
  obtain ⟨c, hc, htrace⟩ := exists_radial_trace_integral_constant
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  intro f hf hn hΔ
  have htime : -cylinderTimeEnd ≤ cylinderTimeEnd := by linarith [cylinderTimeEnd_pos]
  have hH := contDiff_cylinderAverage hf
  have hnonneg (r : ℝ) (hr : r ∈ Icc (1 : ℝ) 3) : 0 ≤ cylinderAverage f r := by
    apply cylinderAverage_nonneg
    intro t ht θ _
    exact hn _ (cylinderPoint_mem_shell ht hr (by linarith [hr.1]))
  have hradial (r : ℝ) (hr : r ∈ Ioo (1 : ℝ) 3) : radialHelmholtz (cylinderAverage f) r ≤ 0 := by
    apply cylinderAverage_radialHelmholtz_nonpos hf (by linarith [hr.1] : r ≠ 0)
    · intro t ht θ _
      exact hΔ _ (cylinderPoint_mem_shell ht (Ioo_subset_Icc_self hr) (by linarith [hr.1]))
    · intro θ _
      exact hn _ (cylinderPoint_mem_shell ⟨le_rfl, htime⟩ (Ioo_subset_Icc_self hr) (by linarith [hr.1]))
    · intro θ _
      exact hn _ (cylinderPoint_mem_shell ⟨htime, le_rfl⟩ (Ioo_subset_Icc_self hr) (by linarith [hr.1]))
  have ht := htrace (cylinderAverage f) hH.continuous.continuousOn (hH.of_le (by norm_cast)).contDiffOn
    hradial (hnonneg 1 ⟨le_rfl, by norm_num⟩) (hnonneg 3 ⟨by norm_num, le_rfl⟩)
  have hv := integral_cylinderAverage_le_volume hf (fun x hx => hn x
    ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩)
  have hh := mul_le_mul_of_nonneg_left (ht.trans hv) (inv_nonneg.mpr hc.le)
  simpa only [inv_mul_cancel_left₀ hc.ne'] using hh
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.OuterTrace ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Filter
open scoped ContDiff Topology
theorem exists_outer_trace_constant : ∃ D : ℝ, 0 < D ∧
    ∀ f : CylinderSpace → ℝ, ContDiffOn ℝ ∞ f outerAnnulus →
      (∀ x ∈ outerAnnulus, 0 ≤ f x) → (∀ x ∈ outerAnnulus, Δ f x ≤ 0) →
      ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2,
        cylinderAverage f 1 ≤ D * f x := by
  obtain ⟨C, hC, htrace⟩ := exists_cylinder_trace_volume_constant
  obtain ⟨M, hM, hmix⟩ := exists_outerShell_mixing_constant (-cylinderTimeEnd) cylinderTimeEnd
  refine ⟨C * M, mul_pos hC hM, ?_⟩
  intro f hf hn hΔ
  let K := cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 3
  have hK : IsCompact K := isCompact_cylinderShell _ _ _ _
  have hKU : K ⊆ outerAnnulus := by
    intro x hx
    have hlo := hx.2.1
    have hhi := hx.2.2
    change 1 / 2 < ‖(cylinderComplexEquiv x).2‖ ∧ ‖(cylinderComplexEquiv x).2‖ < 4
    constructor <;> linarith
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed hK.isClosed isOpen_outerAnnulus hKU hf
  have hpoint {t r θ : ℝ} (ht : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd) (hr : r ∈ Icc (1 : ℝ) 3) :
      F (cylinderPoint t r θ) = f (cylinderPoint t r θ) :=
    (he _ (cylinderPoint_mem_shell ht hr (by linarith [hr.1]))).self_of_nhds
  have havg : cylinderAverage F 1 = cylinderAverage f 1 :=
    cylinderAverage_congr (fun t ht θ _ => hpoint ht ⟨le_rfl, by norm_num⟩)
  have hsmall : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2 ⊆ K := by
    intro x hx
    exact ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
  have hint : (∫ x in cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, F x) =
      ∫ x in cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2, f x :=
    setIntegral_congr_fun (isCompact_cylinderShell _ _ _ _).measurableSet
      (fun x hx => (he x (hsmall hx)).self_of_nhds)
  have hbound := htrace F hF
    (fun x hx => by rw [(he x hx).self_of_nhds]; exact hn x (hKU hx))
    (fun x hx => by
      rw [(laplacian_congr_nhds (he x hx)).self_of_nhds]
      exact hΔ x (hKU hx))
  rw [havg, hint] at hbound
  intro x hx
  exact hbound.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hmix f hf hn hΔ x hx) hC.le)
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.Lower ===
section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology
public noncomputable def cylinderAnnulus (a : ℝ) : Set CylinderSpace :=
  {x | a < ‖(cylinderComplexEquiv x).2‖ ∧ ‖(cylinderComplexEquiv x).2‖ < 4}
theorem isOpen_cylinderAnnulus (a : ℝ) : IsOpen (cylinderAnnulus a) :=
  (isOpen_Ioi.preimage continuous_cylinderComplexCoordinate.norm).inter
    (isOpen_Iio.preimage continuous_cylinderComplexCoordinate.norm)
theorem cylinderPoint_mem_annulus {a t r θ : ℝ} (hr : 0 ≤ r) (har : a < r) (hr4 : r < 4) :
    cylinderPoint t r θ ∈ cylinderAnnulus a := by
  change a < ‖(cylinderComplexEquiv (cylinderPoint t r θ)).2‖ ∧
    ‖(cylinderComplexEquiv (cylinderPoint t r θ)).2‖ < 4
  simpa only [cylinderComplexEquiv_point, Complex.norm_polarCoord_symm, abs_of_nonneg hr]
    using And.intro har hr4
theorem exists_cylinder_logarithmic_lower_constant : ∃ D : ℝ, 0 < D ∧
    ∀ (ρ : ℝ), 0 < ρ → 2 * ρ ≤ 1 → ∀ f : CylinderSpace → ℝ,
      ContDiffOn ℝ ∞ f (cylinderAnnulus (ρ / 2)) →
      (∀ x ∈ cylinderAnnulus (ρ / 2), 0 ≤ f x) →
      (∀ x ∈ cylinderAnnulus (ρ / 2), Δ f x ≤ 0) → ∀ θ : ℝ,
      cylinderAverage f ρ * (Real.log 3 / (4 * (Real.log 3 - Real.log ρ))) *
        (Real.log 2 / (2 * (-Real.log ρ))) ≤ D * f (cylinderPoint 0 (2 * ρ) θ) := by
  obtain ⟨D, hD, hmix⟩ := exists_outer_trace_constant
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρ2 f hf hn hΔ θ
  have hρ1 : ρ < 1 := by linarith
  have hOU : outerAnnulus ⊆ cylinderAnnulus (ρ / 2) := by
    intro x hx
    exact ⟨by dsimp [outerAnnulus] at hx; linarith [hx.1], hx.2⟩
  have hKU : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ 1 ⊆
      cylinderAnnulus (ρ / 2) := by
    intro x hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hmean : 0 ≤ cylinderAverage f 1 := by
    apply cylinderAverage_nonneg
    intro t ht θ hθ
    exact hn _ (cylinderPoint_mem_annulus (by norm_num) (by linarith) (by norm_num))
  have hescape := cylinder_escape_lower hρ hρ2 (div_nonneg hmean hD.le)
    (isOpen_cylinderAnnulus (ρ / 2)) hKU hf
    (fun x hx => hn x (hKU hx)) (fun x hx => hΔ x (hKU hx))
    (m := cylinderAverage f 1 / D) (fun x hx hr => by
      apply (div_le_iff₀ hD).mpr
      have hx' : x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd 1 2 :=
        ⟨hx.1, by change ‖(cylinderComplexEquiv x).2‖ ∈ Icc (1 : ℝ) 2; rw [hr]; norm_num⟩
      simpa only [mul_comm] using hmix f (hf.mono hOU)
        (fun y hy => hn y (hOU hy)) (fun y hy => hΔ y (hOU hy)) x hx') θ
  have hprop := cylinderAverage_logarithmic_lower_on (isOpen_cylinderAnnulus (ρ / 2))
    hf hρ hρ1
    (fun r hr t ht θ hθ => cylinderPoint_mem_annulus (by linarith [hr.1])
      (by linarith [hr.1]) (by linarith [hr.2]))
    (fun r hr t ht θ hθ => hn _ (cylinderPoint_mem_annulus (by linarith [hr.1])
      (by linarith [hr.1]) (by linarith [hr.2])))
    (fun r hr t ht θ hθ => hΔ _ (cylinderPoint_mem_annulus (by linarith [hr.1])
      (by linarith [hr.1]) (by linarith [hr.2])))
  have hB : 0 ≤ Real.log 2 / (2 * (-Real.log ρ)) := by
    apply div_nonneg (Real.log_nonneg (by norm_num))
    exact mul_nonneg (by norm_num) (neg_nonneg.mpr (Real.log_nonpos hρ.le hρ1.le))
  have h1 := mul_le_mul_of_nonneg_right hprop hB
  have h2 := mul_le_mul_of_nonneg_left hescape hD.le
  have he : D * (cylinderAverage f 1 / D * (Real.log 2 / (2 * (-Real.log ρ)))) =
      cylinderAverage f 1 * (Real.log 2 / (2 * (-Real.log ρ))) := by
    field_simp
  rw [he] at h2
  exact h1.trans h2
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.LogLoss ===
section
namespace OAI.Analysis.PDE.Concentration
theorem logarithmic_factors_upper {ρ D H v : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hD : 0 ≤ D) (hv : 0 ≤ v)
    (h : H * (Real.log 3 / (4 * (Real.log 3 - Real.log ρ))) *
      (Real.log 2 / (2 * (-Real.log ρ))) ≤ D * v) :
    H ≤ (8 * D / (Real.log 3 * Real.log 2)) * (Real.log 3 - Real.log ρ) ^ 2 * v := by
  have hp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hr : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ1)
  have hL : 0 < Real.log 3 - Real.log ρ := by linarith
  have hden : 0 < 8 * (Real.log 3 - Real.log ρ) * (-Real.log ρ) := by positivity
  have he : H * (Real.log 3 / (4 * (Real.log 3 - Real.log ρ))) *
      (Real.log 2 / (2 * (-Real.log ρ))) =
      (H * (Real.log 3 * Real.log 2)) /
        (8 * (Real.log 3 - Real.log ρ) * (-Real.log ρ)) := by
    field_simp
    ring
  rw [he] at h
  have hh := (div_le_iff₀ hden).mp h
  have hs : 8 * (Real.log 3 - Real.log ρ) * (-Real.log ρ) ≤
      8 * (Real.log 3 - Real.log ρ) ^ 2 := by nlinarith
  have hh' := hh.trans (mul_le_mul_of_nonneg_left hs (mul_nonneg hD hv))
  have hfinal := (le_div_iff₀ (mul_pos hp hr)).mpr hh'
  exact hfinal.trans_eq (by ring)
theorem logarithmic_factors_cubic_upper {ρ D H v : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hD : 0 ≤ D) (hv : 0 ≤ v)
    (h : H * (Real.log 3 / (4 * (Real.log 3 - Real.log ρ))) *
      (Real.log 2 / (2 * (-Real.log ρ))) ≤ D * v) :
    H ≤ (8 * D / (Real.log 3 * Real.log 2) * (Real.log 3 + 1) ^ 2) *
      (1 + |Real.log ρ|) ^ 3 * v := by
  have hp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hr : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ1)
  have hL : 0 ≤ Real.log 3 - Real.log ρ := by linarith
  have habs : |Real.log ρ| = -Real.log ρ := abs_of_neg (Real.log_neg hρ hρ1)
  have hbase : Real.log 3 - Real.log ρ ≤ (Real.log 3 + 1) * (1 + |Real.log ρ|) := by
    rw [habs]
    nlinarith [mul_nonneg hp.le hq.le]
  have hs := pow_le_pow_left₀ hL hbase 2
  have hcub : (1 + |Real.log ρ|) ^ 2 ≤ (1 + |Real.log ρ|) ^ 3 := by
    nlinarith [sq_nonneg (1 + |Real.log ρ|), abs_nonneg (Real.log ρ),
      mul_nonneg (sq_nonneg (1 + |Real.log ρ|)) (abs_nonneg (Real.log ρ))]
  have hs' : (Real.log 3 - Real.log ρ) ^ 2 ≤
      (Real.log 3 + 1) ^ 2 * (1 + |Real.log ρ|) ^ 3 := by
    rw [mul_pow] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hcub (sq_nonneg _))
  have hc : 0 ≤ 8 * D / (Real.log 3 * Real.log 2) := by positivity
  exact (logarithmic_factors_upper hρ hρ1 hD hv h).trans (by
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs' hc) hv])
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.TimeTrace ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Filter
open scoped ContDiff Topology
theorem cylinderTimeWeight_half_le {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    (1 / 2 : ℝ) ≤ cylinderTimeWeight t := by
  have h := Real.one_sub_sq_div_two_le_cos (x := t / 10)
  have ht2 : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
  dsimp [cylinderTimeWeight]
  nlinarith
theorem time_integral_le_weighted_integral {g : ℝ → ℝ} (hg : Continuous g)
    (hn : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd, 0 ≤ g t) :
    (∫ t in (1 : ℝ)..2, g t) ≤
      2 * ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd, cylinderTimeWeight t * g t := by
  have hleft : -cylinderTimeEnd ≤ (1 : ℝ) := by
    dsimp [cylinderTimeEnd]; nlinarith [Real.pi_pos]
  have hright : (2 : ℝ) ≤ cylinderTimeEnd := by
    dsimp [cylinderTimeEnd]; nlinarith [Real.pi_gt_three]
  have hwg : Continuous (fun t => cylinderTimeWeight t * g t) :=
    contDiff_cylinderTimeWeight.continuous.mul hg
  have hsmall : (∫ t in (1 : ℝ)..2, g t) ≤
      ∫ t in (1 : ℝ)..2, 2 * (cylinderTimeWeight t * g t) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hg.intervalIntegrable _ _)
      ((continuous_const.mul hwg).intervalIntegrable _ _)
    intro t ht
    change g t ≤ 2 * (cylinderTimeWeight t * g t)
    have hgt := hn t ⟨hleft.trans ht.1, ht.2.trans hright⟩
    have hw := cylinderTimeWeight_half_le ht
    nlinarith [mul_le_mul_of_nonneg_right hw hgt]
  rw [intervalIntegral.integral_const_mul] at hsmall
  have hlarge : (∫ t in (1 : ℝ)..2, cylinderTimeWeight t * g t) ≤
      ∫ t in (-cylinderTimeEnd)..cylinderTimeEnd, cylinderTimeWeight t * g t := by
    apply intervalIntegral.integral_mono_interval hleft (by norm_num) hright _
      (hwg.intervalIntegrable _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (cylinderTimeWeight_nonneg ⟨ht.1.le, ht.2⟩) (hn t ⟨ht.1.le, ht.2⟩)
  linarith
theorem cylinderTimeTrace_le_average {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (ρ : ℝ)
    (hn : ∀ t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd,
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 ≤ f (cylinderPoint t ρ θ)) :
    (∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ) ≤ 2 * cylinderAverage f ρ := by
  have hg : Continuous (fun t => cylinderAngularAverage f t ρ) :=
    (contDiff_cylinderAngularAverage hf).continuous.comp (continuous_id.prodMk continuous_const)
  exact time_integral_le_weighted_integral hg
    (fun t ht => cylinderAngularAverage_nonneg (hn t ht))
theorem cylinderTimeTrace_le_average_on {f : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hKU : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ ⊆ U)
    (hn : ∀ x ∈ cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ, 0 ≤ f x) :
    (∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ) ≤ 2 * cylinderAverage f ρ := by
  let K := cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ
  obtain ⟨F, hF, he⟩ := exists_global_smooth_eq_near_closed
    (isCompact_cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ).isClosed hU hKU hf
  have hpoint {t θ : ℝ} (ht : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd) :
      F (cylinderPoint t ρ θ) = f (cylinderPoint t ρ θ) :=
    (he _ (cylinderPoint_mem_shell ht ⟨le_rfl, le_rfl⟩ hρ)).self_of_nhds
  have hbound := cylinderTimeTrace_le_average hF ρ (fun t ht θ hθ => by
    rw [hpoint ht]
    exact hn _ (cylinderPoint_mem_shell ht ⟨le_rfl, le_rfl⟩ hρ))
  have hmean : cylinderAverage F ρ = cylinderAverage f ρ :=
    cylinderAverage_congr (fun t ht θ hθ => hpoint ht)
  have htrace : (∫ t in (1 : ℝ)..2, cylinderAngularAverage F t ρ) =
      ∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (1 : ℝ) 2 := by simpa using ht
    have htL : t ∈ Icc (-cylinderTimeEnd) cylinderTimeEnd := by
      dsimp [cylinderTimeEnd]
      constructor <;> nlinarith [Real.pi_gt_three, ht'.1, ht'.2]
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact hpoint htL
  rwa [hmean, htrace] at hbound
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.Estimate ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology
theorem exists_cylinder_concentration_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (ρ : ℝ), 0 < ρ → 2 * ρ ≤ 1 → ∀ f : CylinderSpace → ℝ,
      ContDiffOn ℝ ∞ f (cylinderAnnulus (ρ / 2)) →
      (∀ x ∈ cylinderAnnulus (ρ / 2), 0 ≤ f x) →
      (∀ x ∈ cylinderAnnulus (ρ / 2), Δ f x ≤ 0) → ∀ θ : ℝ,
      (∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ) ≤
        C * (1 + |Real.log ρ|) ^ 3 * f (cylinderPoint 0 (2 * ρ) θ) := by
  obtain ⟨D, hD, hlower⟩ := exists_cylinder_logarithmic_lower_constant
  let C := 2 * (8 * D / (Real.log 3 * Real.log 2) * (Real.log 3 + 1) ^ 2)
  have hp : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hq : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ρ hρ hρ2 f hf hn hΔ θ
  have hρ1 : ρ < 1 := by linarith
  have hv : 0 ≤ f (cylinderPoint 0 (2 * ρ) θ) := hn _
    (cylinderPoint_mem_annulus (by positivity) (by linarith) (by linarith))
  have hweighted := logarithmic_factors_cubic_upper hρ hρ1 hD.le hv
    (hlower ρ hρ hρ2 f hf hn hΔ θ)
  have hKU : cylinderShell (-cylinderTimeEnd) cylinderTimeEnd ρ ρ ⊆
      cylinderAnnulus (ρ / 2) := by
    intro x hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have htime := cylinderTimeTrace_le_average_on (isOpen_cylinderAnnulus (ρ / 2)) hf hρ.le
    hKU (fun x hx => hn x (hKU hx))
  dsimp [C]
  nlinarith
theorem exists_source_cylinder_concentration_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℝ), 0 < a → 4 * a ≤ 1 → ∀ f : CylinderSpace → ℝ,
      ContDiffOn ℝ ∞ f (cylinderAnnulus a) →
      (∀ x ∈ cylinderAnnulus a, 0 ≤ f x) →
      (∀ x ∈ cylinderAnnulus a, Δ f x ≤ 0) → ∀ θ : ℝ,
      (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        f (cylinderPoint t (2 * a) φ)) ≤
        C * (1 + |Real.log (2 * a)|) ^ 3 * f (cylinderPoint 0 (4 * a) θ) := by
  obtain ⟨C, hC, hbound⟩ := exists_cylinder_concentration_constant
  refine ⟨C, hC, ?_⟩
  intro a ha ha4 f hf hn hΔ θ
  have hrad : 2 * (2 * a) = 4 * a := by ring
  have hhalf : (2 * a) / 2 = a := by ring
  have hf' : ContDiffOn ℝ ∞ f (cylinderAnnulus ((2 * a) / 2)) := by simpa only [hhalf] using hf
  have hn' : ∀ x ∈ cylinderAnnulus ((2 * a) / 2), 0 ≤ f x := by simpa only [hhalf] using hn
  have hΔ' : ∀ x ∈ cylinderAnnulus ((2 * a) / 2), Δ f x ≤ 0 := by simpa only [hhalf] using hΔ
  simpa only [hrad, cylinderAngularAverage] using
    hbound (2 * a) (by positivity) (by linarith) f hf' hn' hΔ' θ
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Cylinder.Monotone ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set Filter
open scoped ContDiff Topology
theorem cylinderTimeTrace_mono {f g : CylinderSpace → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (ρ : ℝ)
    (hfg : ∀ t ∈ Icc (1 : ℝ) 2, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      f (cylinderPoint t ρ θ) ≤ g (cylinderPoint t ρ θ)) :
    (∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ) ≤
      ∫ t in (1 : ℝ)..2, cylinderAngularAverage g t ρ := by
  have hF : Continuous (fun t => cylinderAngularAverage f t ρ) :=
    (contDiff_cylinderAngularAverage hf).continuous.comp (continuous_id.prodMk continuous_const)
  have hG : Continuous (fun t => cylinderAngularAverage g t ρ) :=
    (contDiff_cylinderAngularAverage hg).continuous.comp (continuous_id.prodMk continuous_const)
  apply intervalIntegral.integral_mono_on (by norm_num)
    (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _)
  intro t ht
  have hFt : Continuous (fun θ => f (cylinderPoint t ρ θ)) :=
    (contDiff_cylinder_time_angle hf ρ).continuous.comp (continuous_const.prodMk continuous_id)
  have hGt : Continuous (fun θ => g (cylinderPoint t ρ θ)) :=
    (contDiff_cylinder_time_angle hg ρ).continuous.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_mono_on (by positivity)
    (hFt.intervalIntegrable _ _) (hGt.intervalIntegrable _ _) (hfg t ht)
theorem cylinderTimeTrace_mono_on {f g : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hKU : cylinderShell 1 2 ρ ρ ⊆ U)
    (hfg : ∀ x ∈ cylinderShell 1 2 ρ ρ, f x ≤ g x) :
    (∫ t in (1 : ℝ)..2, cylinderAngularAverage f t ρ) ≤
      ∫ t in (1 : ℝ)..2, cylinderAngularAverage g t ρ := by
  obtain ⟨F, hF, heF⟩ := exists_global_smooth_eq_near_closed
    (isCompact_cylinderShell 1 2 ρ ρ).isClosed hU hKU hf
  obtain ⟨G, hG, heG⟩ := exists_global_smooth_eq_near_closed
    (isCompact_cylinderShell 1 2 ρ ρ).isClosed hU hKU hg
  have heq {p q : CylinderSpace → ℝ}
      (he : ∀ x ∈ cylinderShell 1 2 ρ ρ, p x = q x) :
      (∫ t in (1 : ℝ)..2, cylinderAngularAverage p t ρ) =
        ∫ t in (1 : ℝ)..2, cylinderAngularAverage q t ρ := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (1 : ℝ) 2 := by simpa using ht
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact he _ (cylinderPoint_mem_shell ht' ⟨le_rfl, le_rfl⟩ hρ)
  have hbound := cylinderTimeTrace_mono hF hG ρ (fun t ht θ hθ => by
    have hp := cylinderPoint_mem_shell (θ := θ) ht ⟨le_rfl, le_rfl⟩ hρ
    rw [(heF _ hp).self_of_nhds, (heG _ hp).self_of_nhds]
    exact hfg _ hp)
  rwa [heq (fun x hx => (heF x hx).self_of_nhds),
    heq (fun x hx => (heG x hx).self_of_nhds)] at hbound
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Basic ===
section
namespace OAI.Analysis.PDE.Concentration
public noncomputable def gaussianDensity (T s : ℝ) : ℝ :=
  Real.exp (-(T ^ 2) / (2 * s)) / Real.sqrt (2 * Real.pi * s)
theorem gaussianDensity_lower_bound {T s L : ℝ}
    (hT₀ : 1 ≤ T) (hT₁ : T ≤ 2) (hs₀ : 1 ≤ s) (hs₁ : s ≤ L ^ 2)
    (hL : 1 ≤ L) :
    Real.exp (-2) / (Real.sqrt (2 * Real.pi) * L) ≤ gaussianDensity T s := by
  have hs : 0 < s := by linarith
  have hLp : 0 < L := by linarith
  have hπ : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hden : 0 < Real.sqrt (2 * Real.pi * s) := Real.sqrt_pos.mpr (mul_pos hπ hs)
  have hdenL : 0 < Real.sqrt (2 * Real.pi) * L :=
    mul_pos (Real.sqrt_pos.mpr hπ) hLp
  have hT : T ^ 2 ≤ 4 := by nlinarith
  have harg : -2 ≤ -(T ^ 2) / (2 * s) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * s)).mpr
    nlinarith
  have hsqrt : Real.sqrt (2 * Real.pi * s) ≤ Real.sqrt (2 * Real.pi) * L := by
    calc
      Real.sqrt (2 * Real.pi * s) ≤ Real.sqrt (2 * Real.pi * L ^ 2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs₁ hπ.le)
      _ = Real.sqrt (2 * Real.pi) * L := by
        rw [Real.sqrt_mul hπ.le, Real.sqrt_sq hLp.le]
  unfold gaussianDensity
  calc
    Real.exp (-2) / (Real.sqrt (2 * Real.pi) * L) ≤
        Real.exp (-(T ^ 2) / (2 * s)) / (Real.sqrt (2 * Real.pi) * L) :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr harg) hdenL.le
    _ ≤ Real.exp (-(T ^ 2) / (2 * s)) / Real.sqrt (2 * Real.pi * s) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) hden hsqrt
theorem gaussianDensity_lower_constant_pos :
    0 < Real.exp (-2) / Real.sqrt (2 * Real.pi) := by positivity
theorem gaussian_mixture_lower_bound {ν : MeasureTheory.Measure ℝ} {T L : ℝ}
    (hT₀ : 1 ≤ T) (hT₁ : T ≤ 2) (hL : 1 ≤ L)
    (hν : ∀ᵐ s ∂ν, s ∈ Set.Icc 1 (L ^ 2)) :
    ENNReal.ofReal (Real.exp (-2) / (Real.sqrt (2 * Real.pi) * L)) * ν Set.univ ≤
      ∫⁻ s, ENNReal.ofReal (gaussianDensity T s) ∂ν := by
  calc
    _ = ∫⁻ _s, ENNReal.ofReal (Real.exp (-2) / (Real.sqrt (2 * Real.pi) * L)) ∂ν := by
      rw [MeasureTheory.lintegral_const]
    _ ≤ _ := MeasureTheory.lintegral_mono_ae (hν.mono fun s hs =>
      ENNReal.ofReal_le_ofReal (gaussianDensity_lower_bound hT₀ hT₁ hs.1 hs.2 hL))
theorem concentration_logarithmic_exponent {n : ℝ} (hn : 1 < n) :
    (n + 4 + (2 * n + 4) * (n + 1) / (n - 1)) / (2 * n / (n - 1)) =
      3 * (n + 3) / 2 := by
  have hn₀ : n ≠ 0 := by linarith
  have hd : n - 1 ≠ 0 := by linarith
  field_simp
  ring
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Harmonic ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory ProbabilityTheory
open scoped ENNReal
theorem measurable_gaussianDensity : Measurable (fun q : ℝ × ℝ => gaussianDensity q.1 q.2) := by
  unfold gaussianDensity
  fun_prop
theorem gaussianDensity_eq_gaussianPDFReal {s : ℝ} (hs : 0 ≤ s) (T : ℝ) :
    gaussianDensity T s = gaussianPDFReal 0 s.toNNReal T := by
  simp only [gaussianDensity, gaussianPDFReal, Real.coe_toNNReal s hs, sub_zero]
  ring
public noncomputable def gaussianExitMixture (ν : Measure ℝ) : Measure ℝ :=
  volume.withDensity (fun T => ∫⁻ s, ENNReal.ofReal (gaussianDensity T s) ∂ν)
theorem gaussianExitMixture_apply {ν : Measure ℝ} [SFinite ν]
    (hν : ∀ᵐ s ∂ν, 0 < s) {E : Set ℝ} (hE : MeasurableSet E) :
    gaussianExitMixture ν E = ∫⁻ s, gaussianReal 0 s.toNNReal E ∂ν := by
  rw [gaussianExitMixture, withDensity_apply _ hE]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr_ae
    filter_upwards [hν] with s hs
    rw [gaussianReal_apply _ (by exact ne_of_gt (Real.toNNReal_pos.mpr hs))]
    apply lintegral_congr
    intro T
    rw [gaussianDensity_eq_gaussianPDFReal hs.le]
    rfl
  · exact (measurable_gaussianDensity.ennreal_ofReal).aemeasurable
theorem gaussianExitMixture_mass {ν : Measure ℝ} [SFinite ν]
    (hν : ∀ᵐ s ∂ν, 0 < s) : gaussianExitMixture ν Set.univ = ν Set.univ := by
  rw [gaussianExitMixture_apply hν MeasurableSet.univ]
  simp
theorem gaussianExitMixture_dominates {ν : Measure ℝ} {L : ℝ}
    (hL : 1 ≤ L) (hν : ∀ᵐ s ∂ν, s ∈ Set.Icc 1 (L ^ 2)) :
    (ENNReal.ofReal (Real.exp (-2) / (Real.sqrt (2 * Real.pi) * L)) * ν Set.univ) •
      volume.restrict (Set.Icc (1 : ℝ) 2) ≤ gaussianExitMixture ν := by
  rw [gaussianExitMixture, ← withDensity_const, ← withDensity_indicator measurableSet_Icc]
  apply withDensity_mono
  apply Filter.Eventually.of_forall
  intro T
  by_cases hT : T ∈ Set.Icc (1 : ℝ) 2
  · rw [Set.indicator_of_mem hT]
    exact gaussian_mixture_lower_bound hT.1 hT.2 hL hν
  · rw [Set.indicator_of_notMem hT]
    exact bot_le
theorem gaussianExitMixture_dominates_cubic {ν : Measure ℝ} {L c : ℝ}
    (hL : 1 ≤ L)
    (hν : ∀ᵐ s ∂ν, s ∈ Set.Icc 1 (L ^ 2))
    (hmass : ENNReal.ofReal (c / L ^ 2) ≤ ν Set.univ) :
    ENNReal.ofReal ((Real.exp (-2) / Real.sqrt (2 * Real.pi) * c) / L ^ 3) •
      volume.restrict (Set.Icc (1 : ℝ) 2) ≤ gaussianExitMixture ν := by
  apply le_trans ?_ (gaussianExitMixture_dominates hL hν)
  suffices hcoef : ENNReal.ofReal ((Real.exp (-2) / Real.sqrt (2 * Real.pi) * c) / L ^ 3) ≤
      ENNReal.ofReal (Real.exp (-2) / (Real.sqrt (2 * Real.pi) * L)) * ν Set.univ by
    gcongr
  have he : ((Real.exp (-2) / Real.sqrt (2 * Real.pi) * c) / L ^ 3) =
      (Real.exp (-2) / (Real.sqrt (2 * Real.pi) * L)) * (c / L ^ 2) := by
    field_simp
  rw [he, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl hmass
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Supermean ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Filter InnerProductSpace Laplacian
open scoped ENNReal Topology
theorem hessian_linear_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (x v w : E) :
    (fderiv ℝ (fderiv ℝ (fun y => (L y) ^ 2)) x v) w = 2 * L v * L w := by
  simp_rw [pow_two]
  rw [OAI.Analysis.PDE.Dirichlet.hessian_mul L.contDiff L.contDiff]
  have hD : fderiv ℝ L = fun _ => L := funext fun y => L.fderiv
  rw [hD]
  have hDD : fderiv ℝ (fun _ : E => L) x = 0 := (hasFDerivAt_const L x).fderiv
  rw [hDD]
  simp only [zero_apply, mul_zero, zero_add]
  ring
theorem laplacian_coordinate_square {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) => (y i) ^ 2) x = 2 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∑ j : Fin n, (fderiv ℝ (fderiv ℝ (fun y => (y i) ^ 2)) x
    ((EuclideanSpace.basisFun (Fin n) ℝ) j)) ((EuclideanSpace.basisFun (Fin n) ℝ) j)) = 2
  have hh (v w : EuclideanSpace ℝ (Fin n)) :
      (fderiv ℝ (fderiv ℝ (fun y => (y i) ^ 2)) x v) w = 2 * v i * w i :=
    hessian_linear_square (EuclideanSpace.proj i) x v w
  simp_rw [hh]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
public def cylinderCorrection (z : EuclideanSpace ℝ (Fin 3)) : ℝ := 16 - (z 1) ^ 2 - (z 2) ^ 2
theorem contDiff_cylinderCorrection : ContDiff ℝ 2 cylinderCorrection := by
  unfold cylinderCorrection
  fun_prop
theorem laplacian_cylinderCorrection (z : EuclideanSpace ℝ (Fin 3)) :
    Δ cylinderCorrection z = -4 := by
  have h₁ : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) => 16 - (y 1) ^ 2) z := by fun_prop
  have h₂ : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) => (y 2) ^ 2) z := by fun_prop
  have hsq : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) => (y 1) ^ 2) z := by fun_prop
  change (Laplacian.laplacian ((fun y : EuclideanSpace ℝ (Fin 3) => 16 - (y 1) ^ 2) -
    (fun y : EuclideanSpace ℝ (Fin 3) => (y 2) ^ 2))) z = -4
  rw [h₁.laplacian_sub h₂]
  have hc : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 3) => (16 : ℝ)) z := contDiffAt_const
  have he := hc.laplacian_sub hsq
  simp only [Pi.sub_def] at he
  rw [he,
    laplacian_const, laplacian_coordinate_square, laplacian_coordinate_square]
  norm_num
theorem corrected_energy_superharmonic {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ) {z : EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffAt ℝ 2 F z) (hΔ : Δ F z ≤ δ) (hnonneg : 0 ≤ F z)
    (hz : (z 1) ^ 2 + (z 2) ^ 2 ≤ 16) :
    0 ≤ F z + (δ / 4) * cylinderCorrection z ∧
      Δ (fun y => F y + (δ / 4) * cylinderCorrection y) z ≤ 0 := by
  constructor
  · exact add_nonneg hnonneg (mul_nonneg (by positivity) (by dsimp [cylinderCorrection]; linarith))
  · have hC : ContDiffAt ℝ 2 cylinderCorrection z := contDiff_cylinderCorrection.contDiffAt
    have he := hF.laplacian_add (hC.const_smul (δ / 4))
    simp only [Pi.add_def] at he
    change Δ (fun y => F y + (δ / 4) • cylinderCorrection y) z ≤ 0
    rw [he]
    have hs := laplacian_smul (δ / 4) hC
    simp only [Pi.smul_def] at hs
    rw [hs, laplacian_cylinderCorrection, smul_eq_mul]
    linarith
theorem supermean_of_stopped_supermeans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : ℕ → Ω → ℝ≥0∞} {g : Ω → ℝ≥0∞} {C : ℝ≥0∞}
    (hG : ∀ j, Measurable (G j)) (hlim : ∀ᵐ ω ∂P, Tendsto (fun j => G j ω) atTop (𝓝 (g ω)))
    (hbound : ∀ j, ∫⁻ ω, G j ω ∂P ≤ C) : (∫⁻ ω, g ω ∂P) ≤ C := by
  calc
    _ = ∫⁻ ω, liminf (fun j => G j ω) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hlim] with ω hω
      exact hω.liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ ω, G j ω ∂P) atTop := lintegral_liminf_le hG
    _ ≤ C := liminf_le_of_frequently_le (Frequently.of_forall hbound)
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.CorrectedEnergy ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory InnerProductSpace Laplacian Set
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem laplacian_euclidean_coordinate_square (i : ι) (x : EuclideanSpace ℝ ι) :
    Δ (fun y : EuclideanSpace ℝ ι => (y i) ^ 2) x = 2 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun ι ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∑ j : ι, (fderiv ℝ (fderiv ℝ (fun y => (y i) ^ 2)) x
    ((EuclideanSpace.basisFun ι ℝ) j)) ((EuclideanSpace.basisFun ι ℝ) j)) = 2
  have hh (v w : EuclideanSpace ℝ ι) :
      (fderiv ℝ (fderiv ℝ (fun y => (y i) ^ 2)) x v) w = 2 * v i * w i :=
    hessian_linear_square (EuclideanSpace.proj i) x v w
  simp_rw [hh]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
public def coordinateCylinderCorrection (i j : ι) (z : EuclideanSpace ℝ ι) : ℝ :=
  16 - (z i) ^ 2 - (z j) ^ 2
omit [DecidableEq ι] in
theorem contDiff_coordinateCylinderCorrection (i j : ι) :
    ContDiff ℝ 2 (coordinateCylinderCorrection i j) := by
  unfold coordinateCylinderCorrection
  fun_prop
theorem laplacian_coordinateCylinderCorrection (i j : ι) (z : EuclideanSpace ℝ ι) :
    Δ (coordinateCylinderCorrection i j) z = -4 := by
  have h₁ : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ ι => 16 - (y i) ^ 2) z := by fun_prop
  have h₂ : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ ι => (y j) ^ 2) z := by fun_prop
  have hi : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ ι => (y i) ^ 2) z := by fun_prop
  have hc : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ ι => (16 : ℝ)) z := contDiffAt_const
  change (Laplacian.laplacian ((fun y : EuclideanSpace ℝ ι => 16 - (y i) ^ 2) -
    (fun y : EuclideanSpace ℝ ι => (y j) ^ 2)) : EuclideanSpace ℝ ι → ℝ) z = -4
  rw [h₁.laplacian_sub h₂]
  have he := hc.laplacian_sub hi
  simp only [Pi.sub_def] at he
  rw [he, laplacian_const, laplacian_euclidean_coordinate_square,
    laplacian_euclidean_coordinate_square]
  norm_num
theorem corrected_energy_of_weak_bound (i j : ι)
    {F : EuclideanSpace ℝ ι → ℝ} {U : Set (EuclideanSpace ℝ ι)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {δ : ℝ} (hδ : 0 ≤ δ)
    (hweak : ∀ η : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ U → (∀ x, 0 ≤ η x) →
      (∫ x, Δ η x * F x) ≤ δ * ∫ x, η x)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ U) (hnonneg : 0 ≤ F z)
    (hrad : (z i) ^ 2 + (z j) ^ 2 ≤ 16) :
    0 ≤ F z + (δ / 4) * coordinateCylinderCorrection i j z ∧
      Δ (fun y => F y + (δ / 4) * coordinateCylinderCorrection i j y) z ≤ 0 := by
  have hFz := (hF z hz).contDiffAt (hU.mem_nhds hz)
  have hΔ := laplacian_le_of_weak_inequality_on hU hF hweak z hz
  constructor
  · exact add_nonneg hnonneg (mul_nonneg (by positivity)
      (by dsimp [coordinateCylinderCorrection]; linarith))
  · have hC := (contDiff_coordinateCylinderCorrection i j).contDiffAt (x := z)
    have he := hFz.laplacian_add (hC.const_smul (δ / 4))
    simp only [Pi.add_def] at he
    change Δ (fun y => F y + (δ / 4) • coordinateCylinderCorrection i j y) z ≤ 0
    rw [he]
    have hs := laplacian_smul (δ / 4) hC
    simp only [Pi.smul_def] at hs
    rw [hs, laplacian_coordinateCylinderCorrection, smul_eq_mul]
    linarith
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.ActualEnergy ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian Set
open scoped ContDiff Matrix.Norms.Elementwise
public def physicalEnergyAnnulus (a : ℝ) : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :=
  {z | a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4}
theorem isOpen_physicalEnergyAnnulus (a : ℝ) : IsOpen (physicalEnergyAnnulus a) := by
  have hc := (OAI.Analysis.PDE.Green.contDiff_energyComplexTime 0).continuous.norm
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
theorem energyComplexTime_norm_sq (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2 = (z (0, 1)) ^ 2 + (z (0, 2)) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [OAI.Analysis.PDE.Green.energyComplexTime, Complex.normSq_apply, pow_two]
theorem actualEnergy_laplacian_le {d : ℕ} (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ ∞ A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) {δ : ℝ}
    (hweak : ∀ η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ physicalEnergyAnnulus a → (∀ z, 0 ≤ η z) →
      (∫ z, Δ η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Green.physicalEnergyCell d a) A B u z) ≤
        δ * ∫ z, η z)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ physicalEnergyAnnulus a) :
    Δ (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Green.physicalEnergyCell d a) A B u) z ≤ δ := by
  have hF : ContDiffOn ℝ 2 (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Green.physicalEnergyCell d a) A B u)
      (physicalEnergyAnnulus a) :=
    ((OAI.Analysis.PDE.Green.contDiffOn_physicalCombinedEnergy a ha e lam hA hB hu).of_le (by norm_cast)).mono
      (fun z hz => hz.1)
  exact laplacian_le_of_weak_inequality_on (isOpen_physicalEnergyAnnulus a) hF hweak z hz
theorem corrected_actualEnergy_superharmonic {d : ℕ} (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ ∞ A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) {δ : ℝ} (hδ : 0 ≤ δ)
    (hweak : ∀ η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ physicalEnergyAnnulus a → (∀ z, 0 ≤ η z) →
      (∫ z, Δ η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Green.physicalEnergyCell d a) A B u z) ≤
        δ * ∫ z, η z)
    (hnonneg : ∀ z ∈ physicalEnergyAnnulus a,
      0 ≤ OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Green.physicalEnergyCell d a) A B u z)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ physicalEnergyAnnulus a) :
    0 ≤ OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Green.physicalEnergyCell d a) A B u z +
      (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2) ∧
    Δ ((fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 =>
      OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Green.physicalEnergyCell d a) A B u y +
      (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime y‖ ^ 2)) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ) z ≤ 0 := by
  have hF : ContDiffOn ℝ 2 (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Green.physicalEnergyCell d a) A B u)
      (physicalEnergyAnnulus a) :=
    ((OAI.Analysis.PDE.Green.contDiffOn_physicalCombinedEnergy a ha e lam hA hB hu).of_le (by norm_cast)).mono
      (fun z hz => hz.1)
  have he (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
      16 - ‖OAI.Analysis.PDE.Green.energyComplexTime y‖ ^ 2 = coordinateCylinderCorrection (0, 1) (0, 2) y := by
    rw [energyComplexTime_norm_sq]
    unfold coordinateCylinderCorrection
    ring
  simp_rw [he]
  apply corrected_energy_of_weak_bound (0, 1) (0, 2) (isOpen_physicalEnergyAnnulus a)
    hF hδ hweak hz (hnonneg z hz)
  rw [← energyComplexTime_norm_sq]
  have hn := norm_nonneg (OAI.Analysis.PDE.Green.energyComplexTime z)
  have ht := hz.2
  nlinarith
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.EnergyCoordinates ===
section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green InnerProductSpace Laplacian Set
open scoped ContDiff
public noncomputable def cylinderEnergyEquiv : CylinderSpace ≃ₗᵢ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.uniqueProd (Fin 3) (Fin 1)).symm
@[simp] theorem cylinderEnergyEquiv_apply (x : CylinderSpace) (i : Fin 1) (j : Fin 3) :
    cylinderEnergyEquiv x (i, j) = x j := rfl
theorem energyComplexTime_cylinderEnergyEquiv (x : CylinderSpace) :
    OAI.Analysis.PDE.Green.energyComplexTime (cylinderEnergyEquiv x) = (cylinderComplexEquiv x).2 := by
  simp [OAI.Analysis.PDE.Green.energyComplexTime, cylinderComplexEquiv_apply, mul_comm]
theorem cylinderEnergyEquiv_preimage_annulus (a : ℝ) :
    cylinderEnergyEquiv ⁻¹' physicalEnergyAnnulus a = cylinderAnnulus a := by
  ext x
  simp only [mem_preimage, physicalEnergyAnnulus, cylinderAnnulus,
    energyComplexTime_cylinderEnergyEquiv, Set.mem_ofPred_eq]
theorem laplacian_comp_cylinderEnergyEquiv (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ) (x : CylinderSpace) :
    Δ (f ∘ cylinderEnergyEquiv) x = Δ f (cylinderEnergyEquiv x) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map cylinderEnergyEquiv)]
  dsimp only
  have hd : iteratedFDeriv ℝ 2 (f ∘ cylinderEnergyEquiv) x =
      (iteratedFDeriv ℝ 2 f (cylinderEnergyEquiv x)).compContinuousLinearMap
        (fun _ => cylinderEnergyEquiv.toContinuousLinearEquiv.toContinuousLinearMap) := by
    simpa only [preimage_univ, iteratedFDerivWithin_univ,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
      cylinderEnergyEquiv.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right
        f uniqueDiffOn_univ (Set.mem_univ (cylinderEnergyEquiv x)) 2
  rw [hd]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, OrthonormalBasis.map_apply]
  congr 1
  funext j
  fin_cases j <;> rfl
theorem contDiffOn_comp_cylinderEnergyEquiv {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} {a : ℝ}
    (hf : ContDiffOn ℝ ∞ f (physicalEnergyAnnulus a)) :
    ContDiffOn ℝ ∞ (f ∘ cylinderEnergyEquiv) (cylinderAnnulus a) := by
  have h := hf.comp_continuousLinearMap
    cylinderEnergyEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    cylinderEnergyEquiv_preimage_annulus a] using h
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.EnergySmooth ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Matrix.Norms.Elementwise
theorem integral_continuousLinearEquiv_image
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (L : E ≃L[ℝ] E) {S : Set E} (hS : MeasurableSet S) (f : E → ℝ) :
    (∫ x in L '' S, f x) = |L.toLinearEquiv.toLinearMap.det| * ∫ y in S, f (L y) := by
  have hh := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := fun x => L x) (f' := fun _ => L.toContinuousLinearMap) (s := S) hS
    (fun x hx => L.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
    L.injective.injOn f
  rw [hh]
  simp only [smul_eq_mul, integral_const_mul]
  rfl
theorem physicalLatticeEnergy_integral {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z =
      |(spatialFiberEquiv (sideHundredLattice (spatialFramePi R))).toLinearEquiv.toLinearMap.det| *
        ∫ y in OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z),
          OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z
            (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) y)) := by
  have hs : MeasurableSet (OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z)) :=
    (measurableSet_Icc.prod (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha hz).measurableSet).preimage
      (OAI.Analysis.PDE.Green.physicalSpatialEquiv d).measurable
  unfold OAI.Analysis.PDE.Green.setFiberCombinedEnergy
  rw [physicalLatticeEnergyCell_fiber]
  exact integral_continuousLinearEquiv_image _ hs _
theorem contDiffOn_physicalLatticeCombinedEnergy {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ ∞ A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) :
    ContDiffOn ℝ ∞ (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u)
      {z | a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖} := by
  let L := spatialFiberEquiv (sideHundredLattice (spatialFramePi R))
  have hf : ContDiff ℝ ∞ (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 =>
      OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 p.1 (L p.2))) := by
    exact (OAI.Analysis.PDE.Green.contDiff_combinedEnergyDensity e lam hA hB hu).comp
      ((OAI.Analysis.PDE.Green.contDiff_fiberEmbedding (d + 1) 3 ∞).comp
        (contDiff_fst.prodMk (L.contDiff.comp contDiff_snd)))
  have hh := OAI.Analysis.PDE.Green.contDiffOn_real_physical_fiber_integral a ha OAI.Analysis.PDE.Green.energyComplexTime
    (OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞) _ hf
  apply (contDiffOn_const.mul hh).congr
  intro z hz
  exact physicalLatticeEnergy_integral R a ha e lam A B u z hz.le
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Classical ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian Set
open scoped ContDiff Matrix.Norms.Elementwise
theorem latticeEnergy_laplacian_le {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ ∞ A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) {δ : ℝ}
    (hweak : ∀ η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ physicalEnergyAnnulus a → (∀ z, 0 ≤ η z) →
      (∫ z, Δ η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z) ≤
        δ * ∫ z, η z)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ physicalEnergyAnnulus a) :
    Δ (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u) z ≤ δ := by
  have hF : ContDiffOn ℝ 2 (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u)
      (physicalEnergyAnnulus a) :=
    ((contDiffOn_physicalLatticeCombinedEnergy R a ha e lam hA hB hu).of_le (by norm_cast)).mono
      (fun z hz => hz.1)
  exact laplacian_le_of_weak_inequality_on (isOpen_physicalEnergyAnnulus a) hF hweak z hz
theorem corrected_latticeEnergy_superharmonic {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ ∞ A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) {δ : ℝ} (hδ : 0 ≤ δ)
    (hweak : ∀ η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ physicalEnergyAnnulus a → (∀ z, 0 ≤ η z) →
      (∫ z, Δ η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z) ≤
        δ * ∫ z, η z)
    (hnonneg : ∀ z ∈ physicalEnergyAnnulus a,
      0 ≤ OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ physicalEnergyAnnulus a) :
    0 ≤ OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z +
      (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2) ∧
    Δ ((fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 =>
      OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u y +
      (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime y‖ ^ 2)) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ) z ≤ 0 := by
  have hF : ContDiffOn ℝ 2 (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u)
      (physicalEnergyAnnulus a) :=
    ((contDiffOn_physicalLatticeCombinedEnergy R a ha e lam hA hB hu).of_le (by norm_cast)).mono
      (fun z hz => hz.1)
  have he (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
      16 - ‖OAI.Analysis.PDE.Green.energyComplexTime y‖ ^ 2 = coordinateCylinderCorrection (0, 1) (0, 2) y := by
    rw [energyComplexTime_norm_sq]
    unfold coordinateCylinderCorrection
    ring
  simp_rw [he]
  apply corrected_energy_of_weak_bound (0, 1) (0, 2) (isOpen_physicalEnergyAnnulus a)
    hF hδ hweak hz (hnonneg z hz)
  rw [← energyComplexTime_norm_sq]
  have hn := norm_nonneg (OAI.Analysis.PDE.Green.energyComplexTime z)
  have ht := hz.2
  nlinarith
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Cylinder ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian InnerProductSpace Set
open scoped ContDiff Matrix.Norms.Elementwise
theorem exists_latticeEnergy_cylinder_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ), 0 < a → 4 * a ≤ 1 →
    ∀ (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
      (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)),
    ContDiff ℝ ∞ A → ∀ B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ,
    ContDiff ℝ ∞ B → ContDiff ℝ ∞ u → ∀ δ : ℝ, 0 ≤ δ →
    (∀ η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ physicalEnergyAnnulus a → (∀ z, 0 ≤ η z) →
      (∫ z, Δ η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z) ≤
        δ * ∫ z, η z) →
    (∀ z ∈ physicalEnergyAnnulus a,
      0 ≤ OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z) → ∀ θ : ℝ,
    (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u
        (cylinderEnergyEquiv (cylinderPoint t (2 * a) φ))) ≤
      C * (1 + |Real.log (2 * a)|) ^ 3 *
        (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u
          (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) + 4 * δ) := by
  obtain ⟨C, hC, hcylinder⟩ := exists_source_cylinder_concentration_constant
  refine ⟨C, hC, ?_⟩
  intro d R a ha ha4 e lam A hA B u hB hu δ hδ hweak hn θ
  let F := OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u
  let G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ := fun z => F z + (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2)
  have hF : ContDiffOn ℝ ∞ F (physicalEnergyAnnulus a) :=
    (contDiffOn_physicalLatticeCombinedEnergy R a ha e lam hA hB hu).mono (fun z hz => hz.1)
  have hQ : ContDiff ℝ ∞ (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 =>
      (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2)) := by
    simp_rw [energyComplexTime_norm_sq]
    fun_prop
  have hG : ContDiffOn ℝ ∞ G (physicalEnergyAnnulus a) := hF.add hQ.contDiffOn
  have hmem {x : CylinderSpace} (hx : x ∈ cylinderAnnulus a) :
      cylinderEnergyEquiv x ∈ physicalEnergyAnnulus a := by
    change x ∈ cylinderEnergyEquiv ⁻¹' physicalEnergyAnnulus a
    rwa [cylinderEnergyEquiv_preimage_annulus]
  have hGF {x : CylinderSpace} (hx : x ∈ cylinderAnnulus a) :
      F (cylinderEnergyEquiv x) ≤ G (cylinderEnergyEquiv x) := by
    have hz := hmem hx
    have hnorm := norm_nonneg (OAI.Analysis.PDE.Green.energyComplexTime (cylinderEnergyEquiv x))
    have hbound := hz.2
    have hnonneg : 0 ≤ (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime (cylinderEnergyEquiv x)‖ ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith)
    dsimp [G]
    linarith
  have hnonneg : ∀ x ∈ cylinderAnnulus a, 0 ≤ (G ∘ cylinderEnergyEquiv) x := by
    intro x hx
    exact (hn _ (hmem hx)).trans (hGF hx)
  have hsuper : ∀ x ∈ cylinderAnnulus a, Δ (G ∘ cylinderEnergyEquiv) x ≤ 0 := by
    intro x hx
    rw [laplacian_comp_cylinderEnergyEquiv]
    exact (corrected_latticeEnergy_superharmonic R a ha e lam hA hB hu hδ hweak hn
      _ (hmem hx)).2
  have hbound := hcylinder a ha ha4 (G ∘ cylinderEnergyEquiv)
    (contDiffOn_comp_cylinderEnergyEquiv hG) hnonneg hsuper θ
  have hKU : cylinderShell 1 2 (2 * a) (2 * a) ⊆ cylinderAnnulus a := by
    intro x hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hmono := cylinderTimeTrace_mono_on (isOpen_cylinderAnnulus a)
    (contDiffOn_comp_cylinderEnergyEquiv hF) (contDiffOn_comp_cylinderEnergyEquiv hG)
    (by positivity : 0 ≤ 2 * a) hKU (fun x hx => hGF (hKU hx))
  have hinitial : G (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) ≤
      F (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) + 4 * δ := by
    have hq := mul_nonneg (div_nonneg hδ (by norm_num : (0 : ℝ) ≤ 4))
      (sq_nonneg ‖OAI.Analysis.PDE.Green.energyComplexTime (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ))‖)
    dsimp [G]
    nlinarith
  have hlast := mul_le_mul_of_nonneg_left hinitial
    (show 0 ≤ C * (1 + |Real.log (2 * a)|) ^ 3 by positivity)
  simp only [cylinderAngularAverage, Function.comp_apply] at hmono hbound
  exact hmono.trans (hbound.trans hlast)
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Variational.Periodization ===
section
open Set Filter
open scoped ContDiff Topology
noncomputable section
namespace OAI.Analysis.PDE.Variational
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
public def discretePeriodization (L : T →+ E) (φ : E → ℝ) (x : E) : ℝ :=
  ∑' z, φ (x + L z)
omit [NormedSpace ℝ E] in
theorem locallyFinite_discrete_translates (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} (hφ : HasCompactSupport φ) :
    LocallyFinite (fun z : T ↦ Function.support (fun x ↦ φ (x + L z))) := by
  obtain ⟨R, hR, hbound⟩ := hφ.isBounded.exists_pos_norm_le
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x (by norm_num), ?_⟩
  apply (hL (R + (‖x‖+1))).subset
  rintro z ⟨y, hy, hyx⟩
  have hnorm := hbound (y + L z) (subset_tsupport _ hy)
  have hxy : ‖y-x‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hyx
  have hny : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by
    simpa only [sub_add_cancel] using norm_add_le (y-x) x
  have hz : ‖L z‖ ≤ ‖y+L z‖ + ‖y‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (y+L z) y
  change ‖L z‖ ≤ R + (‖x‖+1)
  linarith
theorem contDiff_discretePeriodization (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (discretePeriodization L φ) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨U, hU, hfin⟩ := locallyFinite_discrete_translates L hL hc x
  have heq : discretePeriodization L φ =ᶠ[𝓝 x]
      (fun y ↦ ∑ z ∈ hfin.toFinset, φ (y + L z)) := by
    filter_upwards [hU] with y hy
    apply tsum_eq_sum
    intro z hz
    by_contra hne
    exact hz (hfin.mem_toFinset.mpr ⟨y, hne, hy⟩)
  have hs : ContDiff ℝ ∞ (fun y ↦ ∑ z ∈ hfin.toFinset, φ (y + L z)) :=
    ContDiff.sum (fun z _ ↦ hφ.comp (contDiff_id.add contDiff_const))
  exact hs.contDiffAt.congr_of_eventuallyEq heq
omit [NormedSpace ℝ E] in
theorem discretePeriodization_add (L : T →+ E) (φ : E → ℝ) (k : T) (x : E) :
    discretePeriodization L φ (x + L k) = discretePeriodization L φ x := by
  classical
  simpa only [discretePeriodization, Equiv.coe_addRight, map_add, add_assoc, add_comm,
    add_left_comm] using (Equiv.addRight k).tsum_eq (fun z ↦ φ (x + L z))
omit [NormedSpace ℝ E] in
theorem discretePeriodization_eq_self (L : T →+ E) (φ : E → ℝ) (x : E)
    (hoff : ∀ z : T, z ≠ 0 → φ (x + L z) = 0) :
    discretePeriodization L φ x = φ x := by
  classical
  unfold discretePeriodization
  rw [tsum_eq_single 0 (fun z hz ↦ hoff z hz)]
  simp
end OAI.Analysis.PDE.Variational
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.Extension.Sum ===
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.PDE.Variational
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]
theorem contDiff_discretePeriodization_order (L : T →+ E)
    (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} {q : ℕ} (hφ : ContDiff ℝ q φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ q (OAI.Analysis.PDE.Variational.discretePeriodization L φ) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨U,hU,hfin⟩ := OAI.Analysis.PDE.Variational.locallyFinite_discrete_translates L hL hc x
  have heq : OAI.Analysis.PDE.Variational.discretePeriodization L φ =ᶠ[𝓝 x]
      (fun y ↦ ∑z ∈ hfin.toFinset, φ (y + L z)) := by
    filter_upwards [hU] with y hy
    apply tsum_eq_sum
    intro z hz
    by_contra hne
    exact hz (hfin.mem_toFinset.mpr ⟨y,hne,hy⟩)
  have hs : ContDiff ℝ q (fun y ↦ ∑z ∈ hfin.toFinset, φ (y + L z)) :=
    ContDiff.sum (fun z _ ↦ hφ.comp (contDiff_id.add contDiff_const))
  exact hs.contDiffAt.congr_of_eventuallyEq heq
omit [NormedSpace ℝ E] in
theorem summable_discrete_translates (L : T →+ E)
    (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} (hc : HasCompactSupport φ) (x : E) :
    Summable (fun z ↦ φ (x + L z)) := by
  have hf : (Function.support (fun z ↦ φ (x + L z))).Finite :=
    (OAI.Analysis.PDE.Variational.locallyFinite_discrete_translates L hL hc).point_finite x
  exact summable_of_hasFiniteSupport hf
public def smoothReciprocal (t : ℝ) : ℝ := Real.smoothTransition (2*t-1) / t
theorem contDiff_smoothReciprocal : ContDiff ℝ ∞ smoothReciprocal := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    have he : smoothReciprocal =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ 0) := by
      filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)] with y hy
      simp [smoothReciprocal,Real.smoothTransition.zero_of_nonpos (show 2*y-1 ≤ 0 by linarith)]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt.div
      contDiffAt_id ht)
theorem smoothReciprocal_mul {t : ℝ} (ht : 1 ≤ t) : smoothReciprocal t * t = 1 := by
  have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht)
  simp [smoothReciprocal,Real.smoothTransition.one_of_one_le (show 1 ≤ 2*t-1 by linarith),ht0]
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.LocalPeriodicExtension ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Metric OAI.Analysis.PDE.Variational OAI.Analysis.Calculus.SmoothExtension OAI.Analysis.PDE.Green
open scoped Topology ContDiff Manifold
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup T]
theorem exists_compact_localizing_weight {C U : Set E} (hC : IsCompact C)
    (hU : IsOpen U) (hCU : C ⊆ U) {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u U) :
    ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ x, 0 ≤ ρ x) ∧ (∀ x ∈ C, ρ =ᶠ[𝓝 x] (fun _ => 1)) ∧
      ContDiff ℝ ∞ (fun x => ρ x * u x) := by
  obtain ⟨χ, hχ, hχrange, hχone, hχzero⟩ :=
    OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact hC hU hCU (k := ⊤)
  obtain ⟨R, hR, hCR⟩ := hC.isBounded.exists_pos_norm_le
  have hsub : C ⊆ interior (closedBall (0 : E) (R + 1)) := by
    intro x hx
    apply isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall
    simp only [mem_ball, dist_zero_right]
    linarith [hCR x hx]
  obtain ⟨β, hβone, hβzero, hβrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, E)) hC.isClosed hsub
      (n := (⊤ : ℕ∞))
  have hβ : ContDiff ℝ ∞ β := contMDiff_iff_contDiff.mp β.contMDiff
  have hβc : HasCompactSupport β :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E) (R + 1)) hβzero
  refine ⟨fun x => χ x * β x, hχ.mul hβ, hβc.mul_left,
    fun x => mul_nonneg (hχrange x).1 (hβrange x).1, ?_, ?_⟩
  · intro x hx
    filter_upwards [hχone x hx, hβone.filter_mono (nhds_le_nhdsSet hx)] with y hy hz
    rw [hy, hz, one_mul]
  · have hf := OAI.Analysis.PDE.Green.contDiff_cutoff_smul hU hχ hχzero hu
    simpa only [smul_eq_mul, mul_right_comm] using hf.mul hβ
theorem exists_periodic_extension_near_compact
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {C U : Set E} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U)
    (u : E → ℝ) (hu : ContDiffOn ℝ ∞ u U)
    (huper : ∀ x z, u (x + L z) = u x) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x z, g (x + L z) = g x) ∧
      ∀ x, (∃ z, x + L z ∈ C) → g =ᶠ[𝓝 x] u := by
  obtain ⟨ρ, hρ, hρc, hρ0, hρone, hρu⟩ := exists_compact_localizing_weight hC hU hCU hu
  let D := OAI.Analysis.PDE.Variational.discretePeriodization L ρ
  let B := OAI.Analysis.PDE.Variational.discretePeriodization L (fun x => ρ x * u x)
  have hDc : ContDiff ℝ ∞ D := OAI.Analysis.PDE.Variational.contDiff_discretePeriodization L hL hρ hρc
  have hBc : ContDiff ℝ ∞ B := OAI.Analysis.PDE.Variational.contDiff_discretePeriodization L hL hρu hρc.mul_right
  have hB (x : E) : B x = D x * u x := by
    calc
      B x = ∑' z, ρ (x + L z) * u x := by
        apply tsum_congr
        intro z
        exact congrArg (fun t : ℝ => ρ (x + L z) * t) (huper x z)
      _ = D x * u x := by rw [tsum_mul_right]; rfl
  refine ⟨fun x => OAI.Analysis.Calculus.SmoothExtension.smoothReciprocal (D x) * B x,
    (OAI.Analysis.Calculus.SmoothExtension.contDiff_smoothReciprocal.comp hDc).mul hBc, ?_, ?_⟩
  · intro x z
    simp only [D, B, OAI.Analysis.PDE.Variational.discretePeriodization_add]
  · rintro x ⟨z, hz⟩
    have he : (fun y => ρ (y + L z)) =ᶠ[𝓝 x] (fun _ => 1) :=
      (hρone _ hz).comp_tendsto (continuous_id.add continuous_const).continuousAt
    filter_upwards [he] with y hy
    have hD1 : 1 ≤ D y := by
      rw [← hy]
      exact (OAI.Analysis.Calculus.SmoothExtension.summable_discrete_translates L hL hρc y).le_tsum z (fun j _ => hρ0 _)
    rw [hB, ← mul_assoc, OAI.Analysis.Calculus.SmoothExtension.smoothReciprocal_mul hD1, one_mul]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.LocalLatticeExtension ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Module OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def splitLatticeShift (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    Submodule.span ℤ (Set.range b) →+ E where
  toFun z := e.symm (z, 0)
  map_zero' := by simp
  map_add' z w := by
    simp only [Submodule.coe_add, ← map_add, Prod.mk_add_mk, add_zero]
omit [FiniteDimensional ℝ E] in
theorem finite_splitLatticeShift_norm (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (R : ℝ) : {z : Submodule.span ℤ (Set.range b) | ‖splitLatticeShift e b z‖ ≤ R}.Finite := by
  let A : E →L[ℝ] P := (ContinuousLinearMap.fst ℝ P V).comp e.toContinuousLinearMap
  have hf := ZSpan.setFinite_inter b (Metric.isBounded_closedBall (x := (0 : P))
    (r := ‖A‖ * R))
  apply (hf.preimage Subtype.val_injective.injOn).subset
  intro z hz
  refine ⟨?_, z.property⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hAz : A (splitLatticeShift e b z) = z := by simp [A, splitLatticeShift]
  rw [← hAz]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg A))
theorem exists_smooth_lattice_extension_near
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {U : Set E} (hU : IsOpen U)
    (hCU : ∀ x, (e x).2 ∈ C → x ∈ U)
    (u : E → ℝ) (hu : ContDiffOn ℝ ∞ u U) (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧
      ∀ x, (e x).2 ∈ C → g =ᶠ[𝓝 x] u := by
  let K := e.symm '' (parallelepiped b ×ˢ C)
  have hK : IsCompact K := (b.parallelepiped.isCompact.prod hC).image e.symm.continuous
  have hKU : K ⊆ U := by
    rintro x ⟨⟨p, v⟩, hp, rfl⟩
    exact hCU _ (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hp.2)
  have hshift (x : E) (z : Submodule.span ℤ (Set.range b)) :
      x + splitLatticeShift e b z = e.symm ((e x).1 + (z : P), (e x).2) := by
    apply e.injective
    simp only [splitLatticeShift, map_add, ContinuousLinearEquiv.apply_symm_apply]
    ext <;> simp
  obtain ⟨g, hg, hgp, hgu⟩ := exists_periodic_extension_near_compact
    (splitLatticeShift e b) (finite_splitLatticeShift_norm e b) hK hU hKU u hu
    (fun x z => by rw [hshift]; exact huper x z)
  refine ⟨g, hg, ?_, ?_⟩
  · intro x z
    rw [← hshift]
    exact hgp x z
  · intro x hx
    apply hgu
    refine ⟨-ZSpan.floor b (e x).1, ?_⟩
    rw [hshift]
    apply mem_image_of_mem
    refine ⟨?_, hx⟩
    simpa only [ZSpan.fract_apply, Submodule.coe_neg, sub_eq_add_neg] using
      ZSpan.fundamentalDomain_subset_parallelepiped b (ZSpan.fract_mem_fundamentalDomain b (e x).1)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.ExtendedEnergy ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology Matrix.Norms.Elementwise
theorem combinedEnergyDensity_congr_germ {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    {A A' : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    {B B' u u' : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s}
    (hA : A x = A' x) (hB : B =ᶠ[𝓝 x] B') (hu : u =ᶠ[𝓝 x] u') :
    OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u x = OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A' B' u' x := by
  have hH (t : ℝ) : OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B' y + t * u' y) x := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    filter_upwards [hB, hu] with y hBy huy
    rw [hBy, huy]
  simp only [OAI.Analysis.PDE.Green.combinedEnergyDensity, OAI.Analysis.PDE.Green.spatialPencilEnergyDensity, hH, hA, hu.eq_of_nhds]
theorem physicalLatticeEnergyCell_fiber_defining_neg {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3}
    (hy : y ∈ (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z) ⁻¹' physicalLatticeEnergyCell R a) :
    OAI.Analysis.PDE.Green.physicalFullDefining d a (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) < 0 := by
  rw [physicalLatticeEnergyCell_fiber, physicalPacketSplit_latticeCell] at hy
  change physicalPacketSplit d y ∈ closedPhysicalSpatialCell R ×ˢ
    {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q < 0} at hy
  rw [physicalPacketSplit_apply] at hy
  simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, Set.mem_ofPred_eq] using hy.2
theorem extendedPhysical_fields_eq_near_fiber {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3}
    (hy : y ∈ (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z) ⁻¹' physicalLatticeEnergyCell R a) :
    extendedPhysicalLatticeCurrent R h a ha κ cR cI v =ᶠ[𝓝 (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)]
      physicalLatticeCurrent R h a κ cR cI v ∧
    extendedPhysicalBackground d a ha =ᶠ[𝓝 (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)]
      physicalBackground d := by
  apply extendedPhysical_fields_eq_near R h a ha κ cR cI v
  · simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using ht
  · exact (physicalLatticeEnergyCell_fiber_defining_neg R a z hy).le
theorem extendedPhysical_energy_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (extendedPhysicalLatticeCurrent R h a ha κ cR cI v)
      (fun x => lam * extendedPhysicalBackground d a ha x) u z =
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v)
      (fun x => lam * physicalBackground d x) u z := by
  apply setIntegral_congr_fun (by
    rw [physicalLatticeEnergyCell_fiber, physicalPacketSplit_latticeCell]
    exact ((isCompact_closedPhysicalSpatialCell R).measurableSet.prod
      (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht).measurableSet).preimage
        (physicalPacketSplit d).measurable)
  intro y hy
  obtain ⟨hA, hB⟩ := extendedPhysical_fields_eq_near_fiber R h a ha κ cR cI v z ht hy
  apply combinedEnergyDensity_congr_germ e lam hA.eq_of_nhds _ Filter.EventuallyEq.rfl
  filter_upwards [hB] with x hx
  rw [hx]
theorem contDiffOn_packetCombinedEnergy {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiffOn ℝ ∞ (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) u)
      {z | a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖} := by
  apply (contDiffOn_physicalLatticeCombinedEnergy R a ha e lam
    (contDiff_extendedPhysicalLatticeCurrent R h a hh ha κ cR cI v)
    (contDiff_const.mul (contDiff_extendedPhysicalBackground d a ha)) hu).congr
  intro z hz
  exact (extendedPhysical_energy_eq R h a ha κ cR cI v e lam u z hz.le).symm
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.LatticeFaces ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
  OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology
public def physicalCellPeriod {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin (d + 1)) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 :=
  (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm
    (physicalCellLatticeMap c R (OAI.Analysis.PDE.Green.euclideanCoordinates c (OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0))))
@[simp] theorem timeProjection_physicalCellPeriod {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin (d + 1)) :
    OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 (physicalCellPeriod c R j) = 0 := by
  rw [physicalCellPeriod, physicalCellLatticeMap_timeProjection,
    ContinuousLinearEquiv.symm_apply_apply, OAI.Analysis.PDE.Green.timeProjection_coordinate_succ]
theorem physical_lattice_time_test_periodic {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (j : Fin (d + 1)) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 (x + physicalCellPeriod c R j)) =
      η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x) := by
  rw [map_add, timeProjection_physicalCellPeriod, add_zero]
theorem physical_lattice_compatible_faces {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (H : ℝ)
    (r : (ℂ × (Option (Fin d) → ℂ)) → ℝ) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (hH : ∀ z ∈ tsupport η, ∀ s, -H < z (0, s) ∧ z (0, s) < H)
    (hbounded : ∀ x, OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η →
      r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) ≤ 0 → ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2‖ ≤ 28)
    (F : (Fin (d + 2) × Fin 3) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (hperiod : ∀ p (j : Fin (d + 1)) x, F p (x + physicalCellPeriod c R j) = F p x)
    (hzero : ∀ x, OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∉ tsupport η → ∀ p, F p x = 0) :
    CompatibleLatticeFaces c (physicalCellLatticeMap c R)
      (OAI.Analysis.PDE.Green.physicalTimeBoxLower c H) (OAI.Analysis.PDE.Green.physicalTimeBoxUpper c H)
      (fun x => r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x)) F := by
  apply (compatibleLatticeFaces_iff_pullback _ _ _ _ _ _).mpr
  have hr : (fun x => r (OAI.Analysis.PDE.Green.fullPhysicalProjection d ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm
      (physicalCellLatticeMap c R (OAI.Analysis.PDE.Green.euclideanCoordinates c x))))) =
      (fun x => r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x)) := by
    funext x
    rw [physicalCellLatticeMap_fullProjection, ContinuousLinearEquiv.symm_apply_apply]
  rw [hr]
  apply OAI.Analysis.PDE.Green.physical_time_box_compatible_faces c H r η hH hbounded
  · intro p j x
    exact pulledLatticeFlux_periodic c (physicalCellLatticeMap c R) F
      (OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) (fun p x => hperiod p j x) p x
  · intro x hx p
    apply pulledLatticeFlux_zero
    intro q
    apply hzero _ _ q
    simpa only [physicalCellLatticeMap_timeProjection,
      ContinuousLinearEquiv.symm_apply_apply] using hx
theorem physical_lattice_secondGreen_faces {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (H : ℝ)
    (r : (ℂ × (Option (Fin d) → ℂ)) → ℝ) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (hH : ∀ z ∈ tsupport η, ∀ s, -H < z (0, s) ∧ z (0, s) < H)
    (hbounded : ∀ x, OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η →
      r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) ≤ 0 → ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2‖ ≤ 28)
    (K : (Fin (d + 2) × Fin 3) → (Fin (d + 2) × Fin 3) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (hK : ∀ p q j x, K p q (x + physicalCellPeriod c R j) = K p q x)
    (hu : ∀ j x, u (x + physicalCellPeriod c R j) = u x) :
    CompatibleLatticeFaces c (physicalCellLatticeMap c R)
      (OAI.Analysis.PDE.Green.physicalTimeBoxLower c H) (OAI.Analysis.PDE.Green.physicalTimeBoxUpper c H)
      (fun x => r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x))
      (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector K u (fun x => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x))) := by
  apply physical_lattice_compatible_faces c R H r η hH hbounded
  · intro p j x
    exact OAI.Analysis.PDE.Green.secondGreenFlux_periodic_add OAI.Analysis.PDE.Dirichlet.coordinateVector K u _ (physicalCellPeriod c R j)
      (fun p q => hK p q j) (hu j) (physical_lattice_time_test_periodic c R η j) p x
  · intro x hx p
    exact (OAI.Analysis.PDE.Green.secondGreenFlux_eventually_zero OAI.Analysis.PDE.Dirichlet.coordinateVector K u _ x
      (OAI.Analysis.PDE.Green.time_test_zero_off_tsupport hx)).self_of_nhds p
theorem physical_lattice_cofactor_faces {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (H : ℝ)
    (r : (ℂ × (Option (Fin d) → ℂ)) → ℝ) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (hH : ∀ z ∈ tsupport η, ∀ s, -H < z (0, s) ∧ z (0, s) < H)
    (hbounded : ∀ x, OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η →
      r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) ≤ 0 → ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2‖ ≤ 28)
    (e : Fin 3 → Quaternion ℝ) (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (hB : ∀ j x, B (x + physicalCellPeriod c R j) = B x)
    (hu : ∀ j x, u (x + physicalCellPeriod c R j) = u x) (t : ℝ) :
    CompatibleLatticeFaces c (physicalCellLatticeMap c R)
      (OAI.Analysis.PDE.Green.physicalTimeBoxLower c H) (OAI.Analysis.PDE.Green.physicalTimeBoxUpper c H)
      (fun x => r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x))
      (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
        (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor (d + 2)
          (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q)
        u (fun x => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x))) := by
  apply physical_lattice_secondGreen_faces c R H r η hH hbounded _ u _ hu
  intro p q j x
  rw [OAI.Analysis.PDE.Green.quaternionHessian_periodic_add e (fun y => B y + t * u y)
    (physicalCellPeriod c R j) (fun y => by rw [hB j y, hu j y])]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.CellPeriod ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
theorem spatialPiCoordinates_single {d : ℕ} (j : Fin (d + 1)) :
    spatialPiCoordinates d (EuclideanSpace.single (finSuccEquiv d j) 1) = Pi.single j 1 := by
  ext i
  simp [Pi.single_apply]
theorem physicalCellPeriod_eq {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin (d + 1)) :
    physicalCellPeriod c R j =
      -physicalSpatialTranslate ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1)) := by
  have hv : (fun i : Fin (d + 1) =>
      (OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, (0 : Fin 3)) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (i.succ, 0)) =
      Pi.single j 1 := by
    ext i
    simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, Pi.single_apply, eq_comm]
  have hs : sideHundredLattice (spatialFramePi R) (Pi.single j 1) =
      spatialPiCoordinates d ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1)) := by
    rw [← spatialPiCoordinates_single, sideHundredLattice_apply, spatialFramePi_apply, map_smul]
  ext ⟨i, α⟩
  rw [physicalCellPeriod, physicalCellLatticeMap_apply, ContinuousLinearEquiv.symm_apply_apply,
    physicalLatticeEquiv_apply]
  by_cases hα : α = 0
  · subst α
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, Fin.succ_ne_zero, eq_comm]
    · rw [spatialRealChange_spatial, hv, hs, spatialPiCoordinates_apply]
      simp
  · rw [spatialRealChange_other _ _ _ _ hα]
    simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, physicalSpatialTranslate_imaginary _ _ _ hα, hα]
theorem physicalLatticeCurrent_physicalCellPeriod {d m : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (j : Fin (d + 1))
    (hfreq : ∀ k, ∃ l : ℤ, inner ℝ (packetSpatialFrequency (κ k) (v k))
      (R (EuclideanSpace.single (finSuccEquiv d j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalLatticeCurrent R h a κ cR cI v (x + physicalCellPeriod c R j) =
      physicalLatticeCurrent R h a κ cR cI v x := by
  rw [physicalCellPeriod_eq]
  have hp := physicalLatticeCurrent_periodic_of_dual_lattice R h a κ cR cI v
    (finSuccEquiv d j) hfreq
    (x - physicalSpatialTranslate ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1)))
  exact hp.symm.trans (congrArg (physicalLatticeCurrent R h a κ cR cI v) (sub_add_cancel x _))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.ExtendedCurrentFacts ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem extendedPhysicalLatticeCurrent_isHermitian {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (extendedPhysicalLatticeCurrent R h a ha κ cR cI v x).IsHermitian := by
  by_cases hx : physicalNullHeight d x = 0
  · have hz := (awayZeroCutoff_eq_zero_near a ha).eq_of_nhds
    simp only [extendedPhysicalLatticeCurrent, awayZeroExtension, hx, hz, Pi.zero_apply,
      zero_smul]
    exact isHermitian_zero
  · have hA := physicalLatticeCurrent_isHermitian R h a hh κ cR cI v x hx
    change (awayZeroCutoff a ha (physicalNullHeight d x) •
      physicalLatticeCurrent R h a κ cR cI v x)ᴴ = _
    apply funext
    intro i
    apply funext
    intro j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Quaternion.star_smul]
    exact congrArg (fun q : Quaternion ℝ => awayZeroCutoff a ha (physicalNullHeight d x) • q)
      (congrFun (congrFun hA i) j)
theorem extendedPhysicalLatticeCurrent_cellPeriod {d m : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (j : Fin (d + 1))
    (hfreq : ∀ k, ∃ l : ℤ, inner ℝ (packetSpatialFrequency (κ k) (v k))
      (R (EuclideanSpace.single (finSuccEquiv d j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    extendedPhysicalLatticeCurrent R h a ha κ cR cI v (x + physicalCellPeriod c R j) =
      extendedPhysicalLatticeCurrent R h a ha κ cR cI v x := by
  rw [physicalCellPeriod_eq]
  have hp := extendedPhysicalLatticeCurrent_periodic R h a ha κ cR cI v
    (finSuccEquiv d j) hfreq
    (x - physicalSpatialTranslate ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1)))
  exact hp.symm.trans (congrArg (extendedPhysicalLatticeCurrent R h a ha κ cR cI v)
    (sub_add_cancel x _))
theorem extendedPhysicalBackground_cellPeriod {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (ha : 0 < a)
    (j : Fin (d + 1)) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    extendedPhysicalBackground d a ha (x + physicalCellPeriod c R j) =
      extendedPhysicalBackground d a ha x := by
  rw [physicalCellPeriod_eq]
  have hp := extendedPhysicalBackground_periodic d a ha
    ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1))
    (x - physicalSpatialTranslate ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1)))
  exact hp.symm.trans (congrArg (extendedPhysicalBackground d a ha) (sub_add_cancel x _))
theorem physicalNullHeight_ne_zero_on_domain {d : ℕ} {a : ℝ} (ha : 0 < a)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3} (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
    physicalNullHeight d x ≠ 0 :=
  norm_pos_iff.mp (ha.trans_le (physicalNullHeight_on_closed_fiber d a ha x hx.1.1.le hx.2.le))
theorem extendedPhysicalBackground_scaled_hessian {d : ℕ} (a : ℝ) (ha : 0 < a)
    (lam : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => lam * extendedPhysicalBackground d a ha y) x =
      lam • OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x := by
  have hg := awayZeroExtension_eq_near a ha (contDiff_physicalNullHeight d).continuous
    (physicalBackground d) (physicalNullHeight_on_closed_fiber d a ha x ht hr)
  rw [show (fun y => lam * extendedPhysicalBackground d a ha y) =
    (fun y => lam • extendedPhysicalBackground d a ha y) from rfl,
    OAI.Analysis.PDE.Dirichlet.quaternionHessian_smul OAI.Analysis.Calculus.Quaternion.threeSlots ((contDiff_extendedPhysicalBackground d a ha).of_le (by norm_cast))]
  change extendedPhysicalBackground d a ha =ᶠ[𝓝 x] physicalBackground d at hg
  rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.threeSlots hg]
theorem physicalBackground_hessian_posSemidef {d : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : physicalNullHeight d x ≠ 0) :
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x)).PosSemidef := by
  rw [physicalBackground_hessian_rank_one d x hx, OAI.LinearAlgebra.Moore.complexify_real_smul]
  exact (OAI.LinearAlgebra.Moore.complexify_outer_posSemidef _).smul (by norm_num)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Green.CellFirstGreen ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise
theorem real_operator_first_green_cell
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleCellFaces c a b r
      (fun i x => u x * realFlux (fun j => EuclideanSpace.single j 1) K v i x)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
    -(∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ i, ∑ j, K i j x * fderiv ℝ u x (EuclideanSpace.single i 1) *
        fderiv ℝ v x (EuclideanSpace.single j 1)) := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hb := (isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) ⊆ _)
  have hF := contDiff_realFlux d K hK hv
  have hQ : IntegrableOn (fun x => ∑ i, fderiv ℝ u x (d i) * realFlux d K v i x)
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (continuous_finsetSum _
      (fun i _ => (continuous_directional hu (d i)).mul (hF i).continuous))
  have hO : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (realFlux d K v i) x (d i))
      ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => continuous_directional (hF i) (d i))))
  have he := integral_divergence_euclidean_cell_zero c a b hab
    (fun i x => u x * realFlux d K v i x) (fun i => hu.mul (hF i)) hr hrne
    (fun x hx => by simp only [huz x hx, zero_mul, mul_zero, Finset.sum_const_zero]) hface
  change (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (fun y => u y * realFlux d K v i y) x (d i)) = 0 at he
  simp_rw [weightedFlux_divergence d _ hF hu] at he
  rw [integral_add hQ hO] at he
  have hquad (x : EuclideanSpace ℝ ι) :
      (∑ i, fderiv ℝ u x (d i) * realFlux d K v i x) =
        ∑ i, ∑ j, K i j x * fderiv ℝ u x (d i) * fderiv ℝ v x (d j) := by
    simp only [realFlux, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hquad, realFlux_divergence d K hK hv hdiv] at he
  exact eq_neg_of_add_eq_zero_right he
theorem quaternion_current_first_green_cell {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleCellFaces c a b r (fun p x => u x *
      realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) v p x)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    -(∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (realCoefficientCLM e p q).contDiff.comp hA
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0 := by
    simp_rw [fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have h := real_operator_first_green_cell c a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hd hrne huz hface
  have hform (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian v x p q :=
    realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian v x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hv.contDiffAt)
  simpa only [hform, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.realGradient, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Green ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise
theorem real_operator_first_green_lattice
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r
      (fun i x => u x * OAI.Analysis.PDE.Green.realFlux (fun j => EuclideanSpace.single j 1) K v i x)) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
    -(∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ i, ∑ j, K i j x * fderiv ℝ u x (EuclideanSpace.single i 1) *
        fderiv ℝ v x (EuclideanSpace.single j 1)) := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : (euclideanLatticeCell c L a b ∩ {x | r x < 0}) ⊆ _)
  have hF := OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hv
  have hQ : IntegrableOn (fun x => ∑ i, fderiv ℝ u x (d i) * OAI.Analysis.PDE.Green.realFlux d K v i x)
      (euclideanLatticeCell c L a b ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (continuous_finsetSum _
      (fun i _ => (OAI.Analysis.PDE.Green.continuous_directional hu (d i)).mul (hF i).continuous))
  have hO : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K v i) x (d i))
      (euclideanLatticeCell c L a b ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (hF i) (d i))))
  have he := integral_divergence_euclidean_lattice_zero c L a b hab
    (fun i x => u x * OAI.Analysis.PDE.Green.realFlux d K v i x) (fun i => hu.mul (hF i)) hr hrne
    (fun x hx => by simp only [huz x hx, zero_mul, mul_zero, Finset.sum_const_zero]) hface
  change (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (fun y => u y * OAI.Analysis.PDE.Green.realFlux d K v i y) x (d i)) = 0 at he
  simp_rw [OAI.Analysis.PDE.Green.weightedFlux_divergence d _ hF hu] at he
  rw [integral_add hQ hO] at he
  have hquad (x : EuclideanSpace ℝ ι) :
      (∑ i, fderiv ℝ u x (d i) * OAI.Analysis.PDE.Green.realFlux d K v i x) =
        ∑ i, ∑ j, K i j x * fderiv ℝ u x (d i) * fderiv ℝ v x (d j) := by
    simp only [OAI.Analysis.PDE.Green.realFlux, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hquad, OAI.Analysis.PDE.Green.realFlux_divergence d K hK hv hdiv] at he
  exact eq_neg_of_add_eq_zero_right he
theorem quaternion_current_first_green_lattice {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p x => u x *
      OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) v p x)) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    -(∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (OAI.Analysis.PDE.Green.realCoefficientCLM e p q).contDiff.comp hA
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0 := by
    simp_rw [OAI.Analysis.PDE.Green.fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have h := real_operator_first_green_lattice c L a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hd hrne huz hface
  have hform (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian v x p q :=
    OAI.Analysis.PDE.Green.realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian v x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hv.contDiffAt)
  simpa only [hform, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.realGradient, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h
theorem real_operator_second_green_lattice
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hKs : ∀ i j x, K i j x = K j i x)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 →
      (∑ i, ∑ j, K i j x * (fderiv ℝ r x (EuclideanSpace.single i 1) *
        fderiv ℝ r x (EuclideanSpace.single j 1))) = 0)
    (hface : CompatibleLatticeFaces c L a b r
      (OAI.Analysis.PDE.Green.secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v)) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
    ∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, v x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : (euclideanLatticeCell c L a b ∩ {x | r x < 0}) ⊆ _)
  have hvF := OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hv
  have huF := OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hu
  have hvi : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K v i) x (d i))
      (euclideanLatticeCell c L a b ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (hvF i) (d i))))
  have hui : IntegrableOn (fun x => v x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K u i) x (d i))
      (euclideanLatticeCell c L a b ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hv.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (huF i) (d i))))
  have he := integral_divergence_euclidean_lattice_zero c L a b hab (OAI.Analysis.PDE.Green.secondGreenFlux d K u v)
    (OAI.Analysis.PDE.Green.contDiff_secondGreenFlux d K hK hu hv) hr hrne
    (OAI.Analysis.PDE.Green.secondGreenFlux_tangent d K hr hu huz hnormal) hface
  change (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.secondGreenFlux d K u v i) x (d i)) = 0 at he
  simp_rw [OAI.Analysis.PDE.Green.secondGreenFlux_divergence d K hK hu hv hKs] at he
  rw [integral_sub hvi hui] at he
  have heq := sub_eq_zero.mp he
  simpa only [OAI.Analysis.PDE.Green.realFlux_divergence d K hK hv hdiv,
    OAI.Analysis.PDE.Green.realFlux_divergence d K hK hu hdiv] using heq
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Green.CellCofactor ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem moore_cofactor_first_green_cell {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleCellFaces c a b r (fun p x => u x * realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) v p x)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    -(∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hA : ContDiff ℝ 1 (fun x => OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_first_green_cell e c a b hab hA
    (fun x j => OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt j)
    hu hv hr hrne huz hface
  simpa only [OAI.LinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt)] using h
theorem moore_cofactor_energy_cell {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleCellFaces c a b r (fun p x => u x * realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u p x)) :
    (∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, (-u x) *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)) =
    ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
  have h := moore_cofactor_first_green_cell e c a b hab hψ (hu.of_le (by norm_num))
    hu hr hrne huz hface
  have he (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient u x q) =
      (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
    simp_rw [mul_assoc]
    exact realCoefficients_quadratic _ e (OAI.Analysis.PDE.Dirichlet.realGradient u x)
  simp_rw [he] at h
  simp_rw [neg_mul]
  rw [integral_neg, h, neg_neg]
theorem moore_cofactor_energy_cell_nonneg {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleCellFaces c a b r (fun p x => u x * realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u p x))
    (hpos : ∀ x ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)).PosSemidef) :
    0 ≤ ∫ x in (euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, (-u x) *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  rw [moore_cofactor_energy_cell e c a b hab hψ hu hr hrne huz hface]
  apply setIntegral_nonneg
    ((isClosed_Icc.preimage (euclideanCoordinates c).continuous).measurableSet.inter
      (isOpen_lt hr.continuous continuous_const).measurableSet)
  intro x hx
  exact (OAI.LinearAlgebra.Moore.complexify_posSemidef_iff (OAI.LinearAlgebra.Moore.mooreCofactor_isHermitian n _)).mp
    (OAI.LinearAlgebra.Moore.mooreCofactor_posSemidef _ (hpos x hx)) _
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Quaternion ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem quaternion_current_second_green_lattice {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 → (OAI.Analysis.PDE.Dirichlet.quaternionForm (A x) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)).re = 0)
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u v)) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      v x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (OAI.Analysis.PDE.Green.realCoefficientCLM e p q).contDiff.comp hA
  have hKs (p q : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q = OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) q p :=
    (congrFun (congrFun (OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm e (A x) (hAh x)) p) q).symm
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0 := by
    simp_rw [OAI.Analysis.PDE.Green.fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have hn (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hx : r x = 0) :
      (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q *
        (fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) * fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector q))) = 0 := by
    rw [OAI.Analysis.PDE.Green.realCoefficients_quadratic]
    exact hnormal x hx
  have h := real_operator_second_green_lattice c L a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hKs hd hrne huz hn hface
  have hform (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian f x p q :=
    OAI.Analysis.PDE.Green.realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian f x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hf.contDiffAt)
  simpa only [hform u hu, hform v hv, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h
theorem moore_cofactor_first_green_lattice {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) v p x)) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, u x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    -(∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient v x q) := by
  have hA : ContDiff ℝ 1 (fun x => OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_first_green_lattice e c L a b hab hA
    (fun x j => OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt j)
    hu hv hr hrne huz hface
  simpa only [OAI.LinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt)] using h
theorem moore_cofactor_energy_lattice {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u p x)) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, (-u x) *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)) =
    ∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
  have h := moore_cofactor_first_green_lattice e c L a b hab hψ (hu.of_le (by norm_num))
    hu hr hrne huz hface
  have he (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q *
        OAI.Analysis.PDE.Dirichlet.realGradient u x p * OAI.Analysis.PDE.Dirichlet.realGradient u x q) =
      (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x)).re := by
    simp_rw [mul_assoc]
    exact OAI.Analysis.PDE.Green.realCoefficients_quadratic _ e (OAI.Analysis.PDE.Dirichlet.realGradient u x)
  simp_rw [he] at h
  simp_rw [neg_mul]
  rw [integral_neg, h, neg_neg]
theorem moore_cofactor_second_green_lattice {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hnormal : ∀ x, r x = 0 → (OAI.Analysis.PDE.Dirichlet.quaternionForm
      (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)).re = 0)
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u v)) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, u x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, v x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hA : ContDiff ℝ 1 (fun x => OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_second_green_lattice e c L a b hab hA
    (fun _ => OAI.LinearAlgebra.Moore.mooreCofactor_isHermitian n _)
    (fun x j => OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt j)
    hu hv hr hrne huz hnormal hface
  simpa only [OAI.LinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt),
    OAI.LinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hu.contDiffAt)] using h
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Energy.CellComparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Energy
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
  OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem cofactor_background_bound_cell {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {B r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : OAI.Analysis.PDE.Green.CompatibleCellFaces c a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)) p q) u p x))
    (hpos : ∀ x ∈ (OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)).PosSemidef) :
    cofactorBackgroundMass e ((OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) B u ≤
      (n : ℝ) * determinantMass e ((OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0})
        (fun y => B y + u y) u := by
  let A := OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y)
  have hb := (OAI.Analysis.PDE.Green.isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) ⊆ _)
  have hXi := continuous_integrableOn_bounded hb (continuous_mass_integrand e (hB.add hu) hu.continuous)
  have hYi := continuous_integrableOn_bounded hb (continuous_background_integrand e hB hu)
  have hp (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) =
        (n : ℝ) * ((-u x) * OAI.LinearAlgebra.Moore.mooreDet n (A x)) -
          (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) := by
    have he : OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) +
        OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) = (n : ℝ) * OAI.LinearAlgebra.Moore.mooreDet n (A x) := by
      rw [← OAI.LinearAlgebra.Moore.mooreDifferential_add,
        ← hessian_sum e (hB.of_le (by norm_num)) (hu.of_le (by norm_num)) x]
      exact OAI.LinearAlgebra.Moore.mooreDifferential_self n (A x)
    linear_combination (-u x) * he
  have hg := OAI.Analysis.PDE.Green.moore_cofactor_energy_cell_nonneg e c a b hab (hB.add hu)
    (hu.of_le (by norm_num)) hr hrne huz hface hpos
  change 0 ≤ ∫ x in (OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
    (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) at hg
  simp_rw [hp] at hg
  rw [integral_sub (hXi.const_mul _) hYi, integral_const_mul] at hg
  exact sub_nonneg.mp hg
theorem determinant_energy_comparison_of_background_bound {n s : ℕ}
    (e : Fin s → Quaternion ℝ) {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s)}
    (hS : MeasurableSet S) (hb : Bornology.IsBounded S)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hu0 : ∀ x ∈ S, u x ≤ 0)
    (hpos : ∀ x ∈ S, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)).PosSemidef)
    (hrank : ∀ x ∈ S, ∃ w : Fin (n + 2) → Quaternion ℝ, OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x = OAI.Analysis.Calculus.Quaternion.outer w)
    (hbound : cofactorBackgroundMass e S B u ≤ ((n : ℝ) + 2) *
      determinantMass e S (fun y => B y + u y) u) :
    ((n : ℝ) + 1) / ((n : ℝ) + 3) * determinantMass e S (fun y => B y + u y) u ≤
      determinantMass e S (fun y => B y + u y) u + determinantSegmentEnergy e S B u ∧
    determinantMass e S (fun y => B y + u y) u + determinantSegmentEnergy e S B u ≤
      determinantMass e S (fun y => B y + u y) u := by
  let X := determinantMass e S (fun y => B y + u y) u
  let Y := cofactorBackgroundMass e S B u
  have hX : 0 ≤ X := by
    apply setIntegral_nonneg hS
    intro x hx
    exact mul_nonneg (neg_nonneg.mpr (hu0 x hx))
      (OAI.LinearAlgebra.Moore.mooreDet_nonneg_of_complexify_posSemidef _ (hpos x hx))
  have hY : 0 ≤ Y := by
    apply setIntegral_nonneg hS
    intro x hx
    obtain ⟨w, hw⟩ := hrank x hx
    rw [hw]
    exact mul_nonneg (neg_nonneg.mpr (hu0 x hx))
      (OAI.LinearAlgebra.Moore.mooreDifferential_outer_nonneg _ w (hpos x hx))
  have hdim : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  have hc := segment_energy_comparison (n + 1) hX hY (by rw [hdim]; exact hbound)
  dsimp only at hc
  rw [integral_segment] at hc
  have hn : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  rw [hn] at hc
  change _ ≤ X + determinantSegmentEnergy e S B u ∧ determinantMass e S (fun y => B y + u y) u +
    determinantSegmentEnergy e S B u ≤ X
  rw [determinant_segment_energy_formula e hS hb hB hu hrank]
  have hn3 : (n : ℝ) + 1 + 2 = (n : ℝ) + 3 := by ring
  have hn2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
  rw [hn3, hn2] at hc
  simpa only [X, Y] using hc
theorem normalized_determinant_energy_comparison_cell {n s m : ℕ}
    (e : Fin s → Quaternion ℝ)
    (c : (Fin (n + 2) × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {B r u μ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : OAI.Analysis.PDE.Green.CompatibleCellFaces c a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.LinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)) p q) u p x))
    (hu0 : ∀ x ∈ (OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}, u x ≤ 0)
    (hpos : ∀ x ∈ (OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)).PosSemidef)
    (hrank : ∀ x ∈ (OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      ∃ w : Fin (n + 2) → Quaternion ℝ, OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x = OAI.Analysis.Calculus.Quaternion.outer w)
    {lam : ℝ} (hlam : 0 < lam)
    (heq : ∀ x ∈ (OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0},
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) = lam * μ x) :
    let S := (OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}
    let X₀ := ∫ x in S, (-u x) * μ x
    let E := determinantSegmentEnergy e S B u / lam
    ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ X₀ + E ∧ X₀ + E ≤ X₀ := by
  have hb := (OAI.Analysis.PDE.Green.isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) ⊆ _)
  have hS : MeasurableSet ((OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc a b) ∩ {x | r x < 0}) :=
    (isClosed_Icc.preimage (OAI.Analysis.PDE.Green.euclideanCoordinates c).continuous).measurableSet.inter
      (isOpen_lt hr.continuous continuous_const).measurableSet
  have hbound := cofactor_background_bound_cell e c a b hab hB hu hr hrne huz hface hpos
  have h := determinant_energy_comparison_of_background_bound e hS hb hB hu hu0 hpos hrank
    (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hbound)
  rw [determinantMass_of_equation e hS _ _ _ lam heq] at h
  exact scaled_energy_comparison hlam h
end OAI.Analysis.PDE.Energy
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Comparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix _root_.MeasureTheory OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem moore_cofactor_energy_lattice_nonneg {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u p x))
    (hpos : ∀ x ∈ euclideanLatticeCell c L a b ∩ {x | r x < 0},
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)).PosSemidef) :
    0 ≤ ∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0}, (-u x) *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  rw [moore_cofactor_energy_lattice e c L a b hab hψ hu hr hrne huz hface]
  apply setIntegral_nonneg ((measurableSet_euclideanLatticeCell c L a b).inter
    (isOpen_lt hr.continuous continuous_const).measurableSet)
  intro x hx
  exact (OAI.LinearAlgebra.Moore.complexify_posSemidef_iff (OAI.LinearAlgebra.Moore.mooreCofactor_isHermitian n _)).mp
    (OAI.LinearAlgebra.Moore.mooreCofactor_posSemidef _ (hpos x hx)) _
theorem cofactor_background_bound_lattice {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {B r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)) p q) u p x))
    (hpos : ∀ x ∈ euclideanLatticeCell c L a b ∩ {x | r x < 0},
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)).PosSemidef) :
    OAI.Analysis.PDE.Energy.cofactorBackgroundMass e (euclideanLatticeCell c L a b ∩ {x | r x < 0}) B u ≤
      (n : ℝ) * OAI.Analysis.PDE.Energy.determinantMass e (euclideanLatticeCell c L a b ∩ {x | r x < 0})
        (fun y => B y + u y) u := by
  let A := OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y)
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : (euclideanLatticeCell c L a b ∩ {x | r x < 0}) ⊆ _)
  have hXi := OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (OAI.Analysis.PDE.Energy.continuous_mass_integrand e (hB.add hu) hu.continuous)
  have hYi := OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (OAI.Analysis.PDE.Energy.continuous_background_integrand e hB hu)
  have hp (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) =
        (n : ℝ) * ((-u x) * OAI.LinearAlgebra.Moore.mooreDet n (A x)) -
          (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) := by
    have he : OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) +
        OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) = (n : ℝ) * OAI.LinearAlgebra.Moore.mooreDet n (A x) := by
      rw [← OAI.LinearAlgebra.Moore.mooreDifferential_add,
        ← OAI.Analysis.PDE.Energy.hessian_sum e (hB.of_le (by norm_num)) (hu.of_le (by norm_num)) x]
      exact OAI.LinearAlgebra.Moore.mooreDifferential_self n (A x)
    linear_combination (-u x) * he
  have hg := moore_cofactor_energy_lattice_nonneg e c L a b hab (hB.add hu)
    (hu.of_le (by norm_num)) hr hrne huz hface hpos
  change 0 ≤ ∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
    (-u x) * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) at hg
  simp_rw [hp] at hg
  rw [integral_sub (hXi.const_mul _) hYi, integral_const_mul] at hg
  exact sub_nonneg.mp hg
theorem normalized_determinant_energy_comparison_lattice {n s m : ℕ}
    (e : Fin s → Quaternion ℝ)
    (c : (Fin (n + 2) × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {B r u μ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hr : ContDiff ℝ 2 r)
    (hrne : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 → fderiv ℝ r x ≠ 0)
    (huz : ∀ x, r x = 0 → u x = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p x => u x * OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.LinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)) p q) u p x))
    (hu0 : ∀ x ∈ euclideanLatticeCell c L a b ∩ {x | r x < 0}, u x ≤ 0)
    (hpos : ∀ x ∈ euclideanLatticeCell c L a b ∩ {x | r x < 0},
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)).PosSemidef)
    (hrank : ∀ x ∈ euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∃ w : Fin (n + 2) → Quaternion ℝ, OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x = OAI.Analysis.Calculus.Quaternion.outer w)
    {lam : ℝ} (hlam : 0 < lam)
    (heq : ∀ x ∈ euclideanLatticeCell c L a b ∩ {x | r x < 0},
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) = lam * μ x) :
    let S := euclideanLatticeCell c L a b ∩ {x | r x < 0}
    let X₀ := ∫ x in S, (-u x) * μ x
    let E := OAI.Analysis.PDE.Energy.determinantSegmentEnergy e S B u / lam
    ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ X₀ + E ∧ X₀ + E ≤ X₀ := by
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : (euclideanLatticeCell c L a b ∩ {x | r x < 0}) ⊆ _)
  have hS : MeasurableSet (euclideanLatticeCell c L a b ∩ {x | r x < 0}) :=
    (measurableSet_euclideanLatticeCell c L a b).inter
      (isOpen_lt hr.continuous continuous_const).measurableSet
  have hbound := cofactor_background_bound_lattice e c L a b hab hB hu hr hrne huz hface hpos
  have h := OAI.Analysis.PDE.Energy.determinant_energy_comparison_of_background_bound e hS hb hB hu hu0 hpos hrank
    (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hbound)
  rw [OAI.Analysis.PDE.Energy.determinantMass_of_equation e hS _ _ _ lam heq] at h
  exact OAI.Analysis.PDE.Energy.scaled_energy_comparison hlam h
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Green.FiberHessian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
theorem second_fderiv_comp_affine
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (c : F) {f : F → ℝ} (hf : ContDiff ℝ 2 f) (x a b : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (c + L y))) x a b =
      fderiv ℝ (fderiv ℝ f) (c + L x) (L a) (L b) := by
  have hg : ContDiff ℝ 2 (fun z => f (c + z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  rw [second_fderiv_comp_linear L hg]
  have hfirst : fderiv ℝ (fun z => f (c + z)) = fun z => fderiv ℝ f (c + z) :=
    funext (fun z => fderiv_comp_add_left c)
  rw [hfirst, fderiv_comp_add_left]
theorem spatialInjection_coordinate (n s : ℕ) (i : Fin n) (α : Fin s) :
    spatialInjection n s (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, α)) = OAI.Analysis.PDE.Dirichlet.coordinateVector (i.succ, α) := by
  ext ⟨j, β⟩
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [spatialInjection, spatialInjectionLinear, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply]
  · simp [spatialInjection, spatialInjectionLinear, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply]
theorem quaternionHessian_fiberEmbedding {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hf : ContDiff ℝ 2 f)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun x => f (fiberEmbedding n s z x)) y =
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f (fiberEmbedding n s z y)).submatrix Fin.succ Fin.succ := by
  apply Matrix.ext
  intro i j
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.PDE.Dirichlet.realHessian, fiberEmbedding,
    second_fderiv_comp_affine (spatialInjection n s) (timeInjection n s z) hf,
    spatialInjection_coordinate, Matrix.submatrix_apply]
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.FiberEnergy ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise
theorem contDiff_fiberSection {n s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    {k : ℕ∞ω} (hf : ContDiff ℝ k f) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) :
    ContDiff ℝ k (fun y => f (fiberEmbedding n s z y)) :=
  hf.comp ((contDiff_fiberEmbedding n s k).comp (contDiff_const.prodMk contDiff_id))
theorem determinantSegmentEnergy_fiber_eq {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (V : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) :
    OAI.Analysis.PDE.Energy.determinantSegmentEnergy e V
      (fun y => B (fiberEmbedding n s z y)) (fun y => u (fiberEmbedding n s z y)) =
    ∫ y in V, spatialPencilEnergyDensity e B u (fiberEmbedding n s z y) := by
  rw [OAI.Analysis.PDE.Energy.determinantSegmentEnergy_eq_potential_integral e V
    (contDiff_fiberSection hB z) (contDiff_fiberSection hu z)]
  apply integral_congr_ae
  filter_upwards [] with y
  unfold spatialPencilEnergyDensity
  apply congrArg (fun v : ℝ => u (fiberEmbedding n s z y) * v)
  apply intervalIntegral.integral_congr
  intro t ht
  have hseg : ContDiff ℝ 2 (fun x => B x + t * u x) :=
    hB.add (contDiff_const.mul hu)
  have h := quaternionHessian_fiberEmbedding e hseg z y
  simpa only [smul_eq_mul] using congrArg (OAI.LinearAlgebra.Moore.mooreDet n) h
theorem setFiberCombinedEnergy_eq_spatial {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)} {V : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)}
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (hV : Bornology.IsBounded V)
    (hfiber : (fiberEmbedding n s z) ⁻¹' S = V)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : Continuous A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u) :
    setFiberCombinedEnergy e lam S A B u z =
      (∫ y in V, (-u (fiberEmbedding n s z y)) * (A (fiberEmbedding n s z y) 0 0).re) +
      OAI.Analysis.PDE.Energy.determinantSegmentEnergy e V
        (fun y => B (fiberEmbedding n s z y)) (fun y => u (fiberEmbedding n s z y)) / lam := by
  have hf : Continuous (fiberEmbedding n s z) :=
    (continuous_fiberEmbedding n s).comp (continuous_const.prodMk continuous_id)
  have hm : IntegrableOn (fun y => (-u (fiberEmbedding n s z y)) *
      (A (fiberEmbedding n s z y) 0 0).re) V :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hV
      ((hu.continuous.comp hf).neg.mul ((continuous_current_mass hA).comp hf))
  have he : IntegrableOn (fun y =>
      spatialPencilEnergyDensity e B u (fiberEmbedding n s z y)) V :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hV
      ((continuous_spatialPencilEnergyDensity e hB hu).comp hf)
  unfold setFiberCombinedEnergy combinedEnergyDensity
  rw [hfiber, integral_add hm (he.const_mul _), integral_const_mul,
    determinantSegmentEnergy_fiber_eq e V (hB.of_le (by norm_num)) (hu.of_le (by norm_num)) z]
  ring
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.FiberComparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.PDE.Green Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem setFiberCombinedEnergy_comparison_lattice {n s m : ℕ}
    (e : Fin s → Quaternion ℝ) (lam : ℝ) (hlam : 0 < lam)
    (c : (Fin (n + 2) × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s)}
    {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hr : ContDiff ℝ 2 r)
    (hfiber : (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z) ⁻¹' S =
      (euclideanLatticeCell c L a b) ∩ {y | r y < 0})
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s → Matrix (Fin (n + 3)) (Fin (n + 3)) (Quaternion ℝ)}
    (hA : Continuous A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hrne : ∀ y ∈ euclideanLatticeCell c L a b, r y = 0 → fderiv ℝ r y ≠ 0)
    (huz : ∀ y, r y = 0 → u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) *
      OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.LinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
          (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y)) p q)
        (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) p y))
    (hu0 : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) ≤ 0)
    (hpos : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
        (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y)).PosSemidef)
    (hrank : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      ∃ w : Fin (n + 2) → Quaternion ℝ,
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y = OAI.Analysis.Calculus.Quaternion.outer w)
    (heq : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
        (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y) =
          lam * (A (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) 0 0).re) :
    let X₀ := ∫ y in (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z) ⁻¹' S,
      (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) * (A (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) 0 0).re
    ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam S A B u z ∧
      OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam S A B u z ≤ X₀ := by
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : ((euclideanLatticeCell c L a b) ∩ {y | r y < 0}) ⊆ _)
  have h := normalized_determinant_energy_comparison_lattice e c L a b hab
    (OAI.Analysis.PDE.Green.contDiff_fiberSection hB z) (OAI.Analysis.PDE.Green.contDiff_fiberSection hu z) hr hrne huz hface hu0 hpos hrank
    hlam heq
  dsimp only at h ⊢
  rw [hfiber, OAI.Analysis.PDE.Green.setFiberCombinedEnergy_eq_spatial e lam z hb hfiber hA hB hu]
  exact h
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Green.FiberComparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem setFiberCombinedEnergy_comparison_cell {n s m : ℕ}
    (e : Fin s → Quaternion ℝ) (lam : ℝ) (hlam : 0 < lam)
    (c : (Fin (n + 2) × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s)}
    {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hr : ContDiff ℝ 2 r)
    (hfiber : (fiberEmbedding (n + 2) s z) ⁻¹' S =
      (euclideanCoordinates c ⁻¹' Icc a b) ∩ {y | r y < 0})
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s → Matrix (Fin (n + 3)) (Fin (n + 3)) (Quaternion ℝ)}
    (hA : Continuous A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hrne : ∀ y ∈ euclideanCoordinates c ⁻¹' Icc a b, r y = 0 → fderiv ℝ r y ≠ 0)
    (huz : ∀ y, r y = 0 → u (fiberEmbedding (n + 2) s z y) = 0)
    (hface : CompatibleCellFaces c a b r (fun p y => u (fiberEmbedding (n + 2) s z y) *
      realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.LinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
          (fun y => B (fiberEmbedding (n + 2) s z y) + u (fiberEmbedding (n + 2) s z y)) y)) p q)
        (fun y => u (fiberEmbedding (n + 2) s z y)) p y))
    (hu0 : ∀ y ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {y | r y < 0},
      u (fiberEmbedding (n + 2) s z y) ≤ 0)
    (hpos : ∀ y ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {y | r y < 0},
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
        (fun y => B (fiberEmbedding (n + 2) s z y) + u (fiberEmbedding (n + 2) s z y)) y)).PosSemidef)
    (hrank : ∀ y ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {y | r y < 0},
      ∃ w : Fin (n + 2) → Quaternion ℝ,
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B (fiberEmbedding (n + 2) s z y)) y = OAI.Analysis.Calculus.Quaternion.outer w)
    (heq : ∀ y ∈ (euclideanCoordinates c ⁻¹' Icc a b) ∩ {y | r y < 0},
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
        (fun y => B (fiberEmbedding (n + 2) s z y) + u (fiberEmbedding (n + 2) s z y)) y) =
          lam * (A (fiberEmbedding (n + 2) s z y) 0 0).re) :
    let X₀ := ∫ y in (fiberEmbedding (n + 2) s z) ⁻¹' S,
      (-u (fiberEmbedding (n + 2) s z y)) * (A (fiberEmbedding (n + 2) s z y) 0 0).re
    ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ setFiberCombinedEnergy e lam S A B u z ∧
      setFiberCombinedEnergy e lam S A B u z ≤ X₀ := by
  have hb := (isBounded_euclidean_cell c a b).subset
    (inter_subset_left : ((euclideanCoordinates c ⁻¹' Icc a b) ∩ {y | r y < 0}) ⊆ _)
  have h := OAI.Analysis.PDE.Energy.normalized_determinant_energy_comparison_cell e c a b hab
    (contDiff_fiberSection hB z) (contDiff_fiberSection hu z) hr hrne huz hface hu0 hpos hrank
    hlam heq
  dsimp only at h ⊢
  rw [hfiber, setFiberCombinedEnergy_eq_spatial e lam z hb hfiber hA hB hu]
  exact h
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Green.Physical.Comparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Green
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem cofactor_firstFlux_periodic_add {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (ψ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hψ : ∀ x, ψ (x + w) = ψ x) (hu : ∀ x, u (x + w) = u x)
    (p : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    u (x + w) * realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
        (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ y)) p q)
        u p (x + w) =
      u x * realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
        (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ y)) p q)
        u p x := by
  simp only [realFlux, hu, quaternionHessian_periodic_add e ψ w hψ,
    fderiv_periodic_add u w hu]
theorem physical_combined_energy_comparison {n : ℕ}
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ) (hlam : 0 < lam)
    (a : ℝ) (ha : 0 < a) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖energyComplexTime z‖) (ht' : ‖energyComplexTime z‖ ≤ 4)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → Matrix (Fin (n + 3)) (Fin (n + 3)) (Quaternion ℝ)}
    (hA : Continuous A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hBperiod : ∀ j y, B (fiberEmbedding (n + 2) 3 z (y + OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0))) =
      B (fiberEmbedding (n + 2) 3 z y))
    (huperiod : ∀ j y, u (fiberEmbedding (n + 2) 3 z (y + OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0))) =
      u (fiberEmbedding (n + 2) 3 z y))
    (huz : ∀ y, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (energyComplexTime z)
        (physicalSpatialProjection (n + 1) y) = 0 → u (fiberEmbedding (n + 2) 3 z y) = 0)
    (hu0 : ∀ y ∈ physicalSpatialFiber (n + 1) a (energyComplexTime z),
      u (fiberEmbedding (n + 2) 3 z y) ≤ 0)
    (hpos : ∀ y ∈ physicalSpatialFiber (n + 1) a (energyComplexTime z),
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y =>
        B (fiberEmbedding (n + 2) 3 z y) + u (fiberEmbedding (n + 2) 3 z y)) y)).PosSemidef)
    (hrank : ∀ y ∈ physicalSpatialFiber (n + 1) a (energyComplexTime z),
      ∃ w : Fin (n + 2) → Quaternion ℝ,
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B (fiberEmbedding (n + 2) 3 z y)) y = OAI.Analysis.Calculus.Quaternion.outer w)
    (heq : ∀ y ∈ physicalSpatialFiber (n + 1) a (energyComplexTime z),
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y =>
        B (fiberEmbedding (n + 2) 3 z y) + u (fiberEmbedding (n + 2) 3 z y)) y) =
          lam * (A (fiberEmbedding (n + 2) 3 z y) 0 0).re) :
    let X₀ := ∫ y in physicalSpatialFiber (n + 1) a (energyComplexTime z),
      (-u (fiberEmbedding (n + 2) 3 z y)) * (A (fiberEmbedding (n + 2) 3 z y) 0 0).re
    let F := setFiberCombinedEnergy e lam (physicalEnergyCell (n + 1) a) A B u z
    0 ≤ F ∧ ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ F ∧ F ≤ X₀ := by
  let c : (Fin (n + 2) × Fin 3) ≃ Fin ((n * 3 + 5) + 1) :=
    finProdFinEquiv.trans (finCongr (by omega))
  obtain ⟨R, hR, hneg, hzero, hbound, hreg⟩ :=
    exists_physical_spatial_defining (n + 1) a (energyComplexTime z) ha ht ht'
  let r := fun y => R (physicalSpatialProjection (n + 1) y)
  let cp := physicalOptionCoordinates c
  let lo := physicalBoxLower cp
  let hi := physicalBoxUpper cp
  have hcell := physicalSpatialFiber_eq_cell c a (energyComplexTime z) ha ht ht' hneg
  have hfiber : (fiberEmbedding (n + 2) 3 z) ⁻¹' physicalEnergyCell (n + 1) a =
      (euclideanCoordinates c ⁻¹' Icc lo hi) ∩ {y | r y < 0} :=
    (physicalEnergyCell_fiber (n + 1) a z).trans hcell
  have hface : CompatibleCellFaces c lo hi r (fun p y => u (fiberEmbedding (n + 2) 3 z y) *
      realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.LinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
          (fun y => B (fiberEmbedding (n + 2) 3 z y) + u (fiberEmbedding (n + 2) 3 z y)) y)) p q)
        (fun y => u (fiberEmbedding (n + 2) 3 z y)) p y) := by
    apply physical_cell_compatible_faces c R hbound
    intro p j y
    exact cofactor_firstFlux_periodic_add e
      (fun y => B (fiberEmbedding (n + 2) 3 z y) + u (fiberEmbedding (n + 2) 3 z y))
      (fun y => u (fiberEmbedding (n + 2) 3 z y)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0))
      (fun x => by rw [hBperiod j x, huperiod j x]) (huperiod j) p y
  have h := setFiberCombinedEnergy_comparison_cell e lam hlam c lo hi
    (physicalBoxLower_le_upper cp) z
    ((hR.of_le (by norm_num)).comp (physicalSpatialProjection (n + 1)).contDiff) hfiber
    hA hB hu (fun y _ => hreg y)
    (fun y hy => huz y ((hzero _).mp hy)) hface
    (fun y hy => hu0 y (hcell.symm ▸ hy))
    (fun y hy => hpos y (hcell.symm ▸ hy))
    (fun y hy => hrank y (hcell.symm ▸ hy))
    (fun y hy => heq y (hcell.symm ▸ hy))
  dsimp only at h ⊢
  rw [physicalEnergyCell_fiber] at h
  refine ⟨?_, h⟩
  apply le_trans (mul_nonneg (by positivity) ?_) h.1
  have hS : MeasurableSet (physicalSpatialFiber (n + 1) a (energyComplexTime z)) :=
    (measurableSet_Icc.prod (isOpen_physical_fiber a (energyComplexTime z) ha ht).measurableSet).preimage
      (physicalSpatialEquiv (n + 1)).measurable
  apply setIntegral_nonneg hS
  intro y hy
  have hd := OAI.LinearAlgebra.Moore.mooreDet_nonneg_of_complexify_posSemidef _ (hpos y hy)
  rw [heq y hy] at hd
  exact mul_nonneg (neg_nonneg.mpr (hu0 y hy)) ((mul_nonneg_iff_of_pos_left hlam).mp hd)
end OAI.Analysis.PDE.Green
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.LatticeComparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem physical_lattice_combined_energy_comparison {n : ℕ}
    (R₀ : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ) (hlam : 0 < lam)
    (a : ℝ) (ha : 0 < a) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (ht' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → Matrix (Fin (n + 3)) (Fin (n + 3)) (Quaternion ℝ)}
    (hA : Continuous A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hBperiod : ∀ j y, B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z (y + spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
      B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
    (huperiod : ∀ j y, u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z (y + spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
    (huz : ∀ y, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z)
        (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) y) = 0 → u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) = 0)
    (hu0 : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) ≤ 0)
    (hpos : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y =>
        B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y)).PosSemidef)
    (hrank : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      ∃ w : Fin (n + 2) → Quaternion ℝ,
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y = OAI.Analysis.Calculus.Quaternion.outer w)
    (heq : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y =>
        B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y) =
          lam * (A (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) :
    let X₀ := ∫ y in (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) * (A (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re
    let F := OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R₀ a) A B u z
    0 ≤ F ∧ ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ F ∧ F ≤ X₀ := by
  let c : (Fin (n + 2) × Fin 3) ≃ Fin ((n * 3 + 5) + 1) :=
    finProdFinEquiv.trans (finCongr (by omega))
  obtain ⟨R, hR, hneg, hzero, hbound, hreg⟩ :=
    OAI.Analysis.PDE.Green.exists_physical_spatial_defining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht ht'
  let L := sideHundredLattice (spatialFramePi R₀)
  let M := spatialCellLatticeMap c L
  let r := fun y => R (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) y)
  let cp := OAI.Analysis.PDE.Green.physicalOptionCoordinates c
  let lo := OAI.Analysis.PDE.Green.physicalBoxLower cp
  let hi := OAI.Analysis.PDE.Green.physicalBoxUpper cp
  have hcell : (spatialFiberEquiv L '' OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)) =
      euclideanLatticeCell c M lo hi ∩ {y | r y < 0} := by
    rw [OAI.Analysis.PDE.Green.physicalSpatialFiber_eq_cell c a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht ht' hneg]
    exact (spatialLattice_sublevel_image c L lo hi R).symm
  have hfiber : (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z) ⁻¹' physicalLatticeEnergyCell R₀ a =
      euclideanLatticeCell c M lo hi ∩ {y | r y < 0} :=
    (physicalLatticeEnergyCell_fiber R₀ a z).trans hcell
  have hface : CompatibleLatticeFaces c M lo hi r (fun p y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) *
      OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.LinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
          (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y)) p q)
        (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) p y) := by
    apply physical_spatial_lattice_faces c L R hbound
    intro p j y
    exact OAI.Analysis.PDE.Green.cofactor_firstFlux_periodic_add e
      (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
      (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) (spatialFiberEquiv L (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))
      (fun x => by rw [hBperiod j x, huperiod j x]) (huperiod j) p y
  have h := setFiberCombinedEnergy_comparison_lattice e lam hlam c M lo hi
    (OAI.Analysis.PDE.Green.physicalBoxLower_le_upper cp) z
    ((hR.of_le (by norm_num)).comp (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1)).contDiff) hfiber
    hA hB hu (fun y _ => hreg y)
    (fun y hy => huz y ((hzero _).mp hy)) hface
    (fun y hy => hu0 y (hcell.symm ▸ hy))
    (fun y hy => hpos y (hcell.symm ▸ hy))
    (fun y hy => hrank y (hcell.symm ▸ hy))
    (fun y hy => heq y (hcell.symm ▸ hy))
  dsimp only at h ⊢
  rw [physicalLatticeEnergyCell_fiber] at h
  refine ⟨?_, h⟩
  apply le_trans (mul_nonneg (by positivity) ?_) h.1
  have hS : MeasurableSet (spatialFiberEquiv L ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)) := by
    rw [hcell]
    exact (measurableSet_euclideanLatticeCell c M lo hi).inter
      (isOpen_lt ((hR.of_le (by norm_num : (0 : ℕ∞ω) ≤ 3)).continuous.comp
        (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1)).continuous) continuous_const).measurableSet
  apply setIntegral_nonneg hS
  intro y hy
  have hd := OAI.LinearAlgebra.Moore.mooreDet_nonneg_of_complexify_posSemidef _ (hpos y hy)
  rw [heq y hy] at hd
  exact mul_nonneg (neg_nonneg.mpr (hu0 y hy)) ((mul_nonneg_iff_of_pos_left hlam).mp hd)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.IntegrableEnergy ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore OAI.Analysis.Calculus.Current
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem setFiberCombinedEnergy_eq_spatial_integrable {n s : ℕ}
    (e : Fin s → Quaternion ℝ) (lam : ℝ)
    {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)} {V : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)}
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (hV : Bornology.IsBounded V)
    (hfiber : (OAI.Analysis.PDE.Green.fiberEmbedding n s z) ⁻¹' S = V)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hm : IntegrableOn (fun y => (-u (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) *
      (A (OAI.Analysis.PDE.Green.fiberEmbedding n s z y) 0 0).re) V) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam S A B u z =
      (∫ y in V, (-u (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) * (A (OAI.Analysis.PDE.Green.fiberEmbedding n s z y) 0 0).re) +
      OAI.Analysis.PDE.Energy.determinantSegmentEnergy e V
        (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) / lam := by
  have hf : Continuous (OAI.Analysis.PDE.Green.fiberEmbedding n s z) :=
    (OAI.Analysis.PDE.Green.continuous_fiberEmbedding n s).comp (continuous_const.prodMk continuous_id)
  have he : IntegrableOn (fun y =>
      OAI.Analysis.PDE.Green.spatialPencilEnergyDensity e B u (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) V :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hV
      ((OAI.Analysis.PDE.Green.continuous_spatialPencilEnergyDensity e hB hu).comp hf)
  unfold OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.PDE.Green.combinedEnergyDensity
  rw [hfiber, integral_add hm (he.const_mul _), integral_const_mul,
    OAI.Analysis.PDE.Green.determinantSegmentEnergy_fiber_eq e V (hB.of_le (by norm_num)) (hu.of_le (by norm_num)) z]
  ring
theorem setFiberCombinedEnergy_comparison_lattice_integrable {n s m : ℕ}
    (e : Fin s → Quaternion ℝ) (lam : ℝ) (hlam : 0 < lam)
    (c : (Fin (n + 2) × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ)) (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) {S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s)}
    {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) s → ℝ} (hr : ContDiff ℝ 2 r)
    (hfiber : (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z) ⁻¹' S =
      (euclideanLatticeCell c L a b) ∩ {y | r y < 0})
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s → Matrix (Fin (n + 3)) (Fin (n + 3)) (Quaternion ℝ))
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) s → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hm : IntegrableOn (fun y => (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) *
      (A (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) 0 0).re) ((euclideanLatticeCell c L a b) ∩ {y | r y < 0}))
    (hrne : ∀ y ∈ euclideanLatticeCell c L a b, r y = 0 → fderiv ℝ r y ≠ 0)
    (huz : ∀ y, r y = 0 → u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) = 0)
    (hface : CompatibleLatticeFaces c L a b r (fun p y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) *
      OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.LinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
          (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y)) p q)
        (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) p y))
    (hu0 : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) ≤ 0)
    (hpos : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
        (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y)).PosSemidef)
    (hrank : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      ∃ w : Fin (n + 2) → Quaternion ℝ,
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y = OAI.Analysis.Calculus.Quaternion.outer w)
    (heq : ∀ y ∈ (euclideanLatticeCell c L a b) ∩ {y | r y < 0},
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
        (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) y) =
          lam * (A (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) 0 0).re) :
    let X₀ := ∫ y in (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z) ⁻¹' S,
      (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y)) * (A (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) s z y) 0 0).re
    ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam S A B u z ∧
      OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam S A B u z ≤ X₀ := by
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : ((euclideanLatticeCell c L a b) ∩ {y | r y < 0}) ⊆ _)
  have h := normalized_determinant_energy_comparison_lattice e c L a b hab
    (OAI.Analysis.PDE.Green.contDiff_fiberSection hB z) (OAI.Analysis.PDE.Green.contDiff_fiberSection hu z) hr hrne huz hface hu0 hpos hrank
    hlam heq
  dsimp only at h ⊢
  rw [hfiber, setFiberCombinedEnergy_eq_spatial_integrable e lam z hb hfiber A hB hu hm]
  exact h
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.IntegrableEnergy ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem packet_combined_energy_comparison {n : ℕ} {ι : Type*} [Fintype ι]
    (R₀ : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ) (hlam : 0 < lam)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (ht' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hBperiod : ∀ j y, B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z (y + spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
      B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
    (huperiod : ∀ j y, u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z (y + spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
    (huz : ∀ y, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z)
        (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) y) = 0 → u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) = 0)
    (hu0 : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) ≤ 0)
    (hpos : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y =>
        B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y)).PosSemidef)
    (hrank : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      ∃ w : Fin (n + 2) → Quaternion ℝ,
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y = OAI.Analysis.Calculus.Quaternion.outer w)
    (heq : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y =>
        B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y) =
          lam * (physicalLatticeCurrent R₀ h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) :
    let X₀ := ∫ y in (spatialFiberEquiv (sideHundredLattice (spatialFramePi R₀)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) *
        (physicalLatticeCurrent R₀ h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re
    let F := OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R₀ a)
      (physicalLatticeCurrent R₀ h a κ cR cI v) B u z
    0 ≤ F ∧ ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ F ∧ F ≤ X₀ := by
  let c : (Fin (n + 2) × Fin 3) ≃ Fin ((n * 3 + 5) + 1) :=
    finProdFinEquiv.trans (finCongr (by omega))
  obtain ⟨R, hR, hneg, hzero, hbound, hreg⟩ :=
    OAI.Analysis.PDE.Green.exists_physical_spatial_defining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht ht'
  let L := sideHundredLattice (spatialFramePi R₀)
  let M := spatialCellLatticeMap c L
  let r := fun y => R (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1) y)
  let cp := OAI.Analysis.PDE.Green.physicalOptionCoordinates c
  let lo := OAI.Analysis.PDE.Green.physicalBoxLower cp
  let hi := OAI.Analysis.PDE.Green.physicalBoxUpper cp
  have hcell : (spatialFiberEquiv L '' OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)) =
      euclideanLatticeCell c M lo hi ∩ {y | r y < 0} := by
    rw [OAI.Analysis.PDE.Green.physicalSpatialFiber_eq_cell c a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht ht' hneg]
    exact (spatialLattice_sublevel_image c L lo hi R).symm
  have hfiber : (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z) ⁻¹' physicalLatticeEnergyCell R₀ a =
      euclideanLatticeCell c M lo hi ∩ {y | r y < 0} :=
    (physicalLatticeEnergyCell_fiber R₀ a z).trans hcell
  have hface : CompatibleLatticeFaces c M lo hi r (fun p y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) *
      OAI.Analysis.PDE.Green.realFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e
        (OAI.LinearAlgebra.Moore.mooreCofactor (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e
          (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y)) p q)
        (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) p y) := by
    apply physical_spatial_lattice_faces c L R hbound
    intro p j y
    exact OAI.Analysis.PDE.Green.cofactor_firstFlux_periodic_add e
      (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
      (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) (spatialFiberEquiv L (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))
      (fun x => by rw [hBperiod j x, huperiod j x]) (huperiod j) p y
  have hm := integrable_packet_weighted_physicalCell R₀ h a hh ha κ cR cI v z ht
    (OAI.Analysis.PDE.Green.contDiff_fiberSection hu z).continuous.continuousOn
  rw [hcell] at hm
  have hc := setFiberCombinedEnergy_comparison_lattice_integrable e lam hlam c M lo hi
    (OAI.Analysis.PDE.Green.physicalBoxLower_le_upper cp) z
    ((hR.of_le (by norm_num)).comp (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1)).contDiff) hfiber
    (physicalLatticeCurrent R₀ h a κ cR cI v) hB hu hm (fun y _ => hreg y)
    (fun y hy => huz y ((hzero _).mp hy)) hface
    (fun y hy => hu0 y (hcell.symm ▸ hy))
    (fun y hy => hpos y (hcell.symm ▸ hy))
    (fun y hy => hrank y (hcell.symm ▸ hy))
    (fun y hy => heq y (hcell.symm ▸ hy))
  dsimp only at hc ⊢
  rw [physicalLatticeEnergyCell_fiber] at hc
  refine ⟨?_, hc⟩
  apply le_trans (mul_nonneg (by positivity) ?_) hc.1
  have hS : MeasurableSet (spatialFiberEquiv L ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)) := by
    rw [hcell]
    exact (measurableSet_euclideanLatticeCell c M lo hi).inter
      (isOpen_lt ((hR.of_le (by norm_num : (0 : ℕ∞ω) ≤ 3)).continuous.comp
        (OAI.Analysis.PDE.Green.physicalSpatialProjection (n + 1)).continuous) continuous_const).measurableSet
  apply setIntegral_nonneg hS
  intro y hy
  have hd := OAI.LinearAlgebra.Moore.mooreDet_nonneg_of_complexify_posSemidef _ (hpos y hy)
  rw [heq y hy] at hd
  exact mul_nonneg (neg_nonneg.mpr (hu0 y hy)) ((mul_nonneg_iff_of_pos_left hlam).mp hd)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Comparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder
theorem physicalBackground_fiber (d : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalBackground d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) =
      spatialBackgroundFunction d (OAI.Analysis.PDE.Green.energyComplexTime z) y := by
  simp only [physicalBackground, physicalToNullCurrentPoint_imaginary,
    OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialBackgroundFunction, Function.comp_apply]
theorem extendedPhysicalBackground_spatialPeriod {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (a : ℝ) (ha : 0 < a) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (j : Fin (d + 1)) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    extendedPhysicalBackground d a ha
        (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (y + spatialFiberEquiv L (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
      extendedPhysicalBackground d a ha (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) := by
  have hp : OAI.Analysis.PDE.Green.physicalSpatialProjection d (y + spatialFiberEquiv L (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0))) =
      OAI.Analysis.PDE.Green.physicalSpatialProjection d y := by
    ext i
    simp [OAI.Analysis.PDE.Green.physicalSpatialProjection_apply, spatialFiberEquiv_apply, spatialFiberChange,
      OAI.Analysis.PDE.Dirichlet.coordinateVector]
  simp only [extendedPhysicalBackground, awayZeroExtension, physicalNullHeight,
    physicalBackground, physicalToNullCurrentPoint_imaginary, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, hp]
theorem scaled_outer_exists {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Fin n → Quaternion ℝ) :
    ∃ w : Fin n → Quaternion ℝ, c • OAI.Analysis.Calculus.Quaternion.outer v = OAI.Analysis.Calculus.Quaternion.outer w := by
  refine ⟨Real.sqrt c • v, ?_⟩
  apply Matrix.ext
  intro i j
  simp only [OAI.Analysis.Calculus.Quaternion.outer, Matrix.smul_apply, Pi.smul_apply, Quaternion.star_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, Real.sq_sqrt hc]
theorem extendedPhysicalBackground_fiber_rank_one {d : ℕ}
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (hlam : 0 ≤ lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (hr : spatialDefiningFunction d a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
    ∃ w : Fin (d + 1) → Quaternion ℝ,
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => lam * extendedPhysicalBackground d a ha
        (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)) y = OAI.Analysis.Calculus.Quaternion.outer w := by
  have ht' : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)).1‖ := by
    simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using ht
  have hr' : OAI.Analysis.PDE.Green.physicalFullDefining d a (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ≤ 0 := by
    simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
      Function.comp_apply] using hr
  have hy : physicalNullHeight d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ≠ 0 := norm_pos_iff.mp
    (ha.trans_le (physicalNullHeight_on_closed_fiber d a ha _ ht' hr'))
  rw [OAI.Analysis.PDE.Green.quaternionHessian_fiberEmbedding OAI.Analysis.Calculus.Quaternion.threeSlots
    ((contDiff_const.mul (contDiff_extendedPhysicalBackground d a ha)).of_le (by norm_cast)),
    extendedPhysicalBackground_scaled_hessian a ha lam _ ht' hr',
    physicalBackground_hessian_rank_one d _ hy, smul_smul]
  exact scaled_outer_exists (mul_nonneg hlam (by norm_num)) _
theorem extendedPhysical_background_energy_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (lam : ℝ)
    (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v)
      (fun x => lam * extendedPhysicalBackground d a ha x) u z =
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v)
      (fun x => lam * physicalBackground d x) u z := by
  apply setIntegral_congr_fun (by
    rw [physicalLatticeEnergyCell_fiber, physicalPacketSplit_latticeCell]
    exact ((isCompact_closedPhysicalSpatialCell R).measurableSet.prod
      (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht).measurableSet).preimage
        (physicalPacketSplit d).measurable)
  intro y hy
  have hg := (extendedPhysical_fields_eq_near_fiber R h a ha κ cR cI v z ht hy).2
  apply combinedEnergyDensity_congr_germ OAI.Analysis.Calculus.Quaternion.threeSlots lam rfl _ Filter.EventuallyEq.rfl
  filter_upwards [hg] with x hx
  rw [hx]
theorem actual_packet_energy_comparison {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (lam : ℝ) (hlam : 0 < lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (ht' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 3) 3 → ℝ} (hu : ContDiff ℝ 3 u)
    (huperiod : ∀ j y, u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z
      (y + spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
        u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
    (huz : ∀ y, spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 →
      u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) = 0)
    (hu0 : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)), u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) ≤ 0)
    (hpos : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y)).PosSemidef)
    (heq : ∀ y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y) =
            lam * (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) :
    let X₀ := ∫ y in (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
      OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)),
      (-u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) *
        (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re
    let F := OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground (n + 1) x) u z
    0 ≤ F ∧ ((n : ℝ) + 1) / ((n : ℝ) + 3) * X₀ ≤ F ∧ F ≤ X₀ := by
  let B := fun x => lam * extendedPhysicalBackground (n + 1) a ha x
  have hB : ContDiff ℝ 3 B :=
    (contDiff_const.mul (contDiff_extendedPhysicalBackground (n + 1) a ha)).of_le (by norm_cast)
  have hmem (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z))) :
      y ∈ (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z) ⁻¹' physicalLatticeEnergyCell R a := by
    rwa [physicalLatticeEnergyCell_fiber]
  have hH (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : y ∈ (spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z))) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => B (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) + u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y =>
        lam * spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) y +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y)) y := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    have hg := (extendedPhysical_fields_eq_near_fiber R h a ha κ cR cI v z ht (hmem y hy)).2
    have hc : Continuous (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 => OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) := by
      unfold OAI.Analysis.PDE.Green.fiberEmbedding
      fun_prop
    filter_upwards [hg.comp_tendsto hc.continuousAt] with w hw
    change extendedPhysicalBackground (n + 1) a ha (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w) =
      physicalBackground (n + 1) (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z w) at hw
    dsimp only [B]
    rw [hw, physicalBackground_fiber]
  have hb := packet_combined_energy_comparison R h a hh ha κ cR cI v OAI.Analysis.Calculus.Quaternion.threeSlots lam hlam z ht ht'
    hB hu (fun j y => congrArg (fun q : ℝ => lam * q)
      (extendedPhysicalBackground_spatialPeriod _ a ha z j y)) huperiod huz hu0
    (fun y hy => by rw [hH y hy]; exact hpos y hy)
    (fun y hy => extendedPhysicalBackground_fiber_rank_one a ha lam hlam.le z ht y (by
      have hr := (physicalLatticeEnergyCell_fiber_defining_neg R a z (hmem y hy)).le
      simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, spatialDefiningFunction,
        Function.comp_apply] using hr))
    (fun y hy => by rw [hH y hy]; exact heq y hy)
  dsimp only at hb ⊢
  dsimp only [B] at hb
  rw [extendedPhysical_background_energy_eq R h a ha κ cR cI v lam u z ht] at hb
  exact hb
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Hessian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise
theorem quaternionHessian_fiberEmbedding_at {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hf : ContDiffAt ℝ 2 f (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun x => f (OAI.Analysis.PDE.Green.fiberEmbedding n s z x)) y =
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)).submatrix Fin.succ Fin.succ := by
  obtain ⟨g, hg, heq⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hf
  have hc : Continuous (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s => OAI.Analysis.PDE.Green.fiberEmbedding n s z x) := by
    unfold OAI.Analysis.PDE.Green.fiberEmbedding
    fun_prop
  have hgeq : (fun x => g (OAI.Analysis.PDE.Green.fiberEmbedding n s z x)) =ᶠ[𝓝 y]
      (fun x => f (OAI.Analysis.PDE.Green.fiberEmbedding n s z x)) := heq.comp_tendsto hc.continuousAt
  rw [← OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ e hgeq,
    OAI.Analysis.PDE.Green.quaternionHessian_fiberEmbedding e hg, OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ e heq]
theorem packetPotential_spatial_hessian_at {d : ℕ} (lam : ℝ)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (hu : ContDiffAt ℝ 2 u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y))
    (hy : physicalNullHeight d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
        lam * spatialBackgroundFunction d (OAI.Analysis.PDE.Green.energyComplexTime z) w +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z w)) y =
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun x => lam * physicalBackground d x + u x)
        (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)).submatrix Fin.succ Fin.succ := by
  have hf : ContDiffAt ℝ 2 (fun x => lam * physicalBackground d x + u x)
      (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) :=
    (contDiffAt_const.mul ((contDiffAt_physicalBackground d _ hy).of_le (by norm_cast))).add hu
  simpa only [physicalBackground_fiber] using quaternionHessian_fiberEmbedding_at OAI.Analysis.Calculus.Quaternion.threeSlots z y hf
theorem packetPotential_spatial_hessian {d : ℕ} (lam : ℝ)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : ContDiff ℝ 2 u)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
    (hy : physicalNullHeight d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w =>
        lam * spatialBackgroundFunction d (OAI.Analysis.PDE.Green.energyComplexTime z) w +
          u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z w)) y =
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun x => lam * physicalBackground d x + u x)
        (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)).submatrix Fin.succ Fin.succ :=
  packetPotential_spatial_hessian_at lam z y hu.contDiffAt hy
theorem spatial_coordinateVector_eq_packetEmbedding {d : ℕ} (j : Fin (d + 1)) :
    (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, (0 : Fin 3)) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) =
      spatialPacketEmbedding d (EuclideanSpace.single (finSuccEquiv d j) 1) 0 := by
  rw [spatialPacketEmbedding_eq_coordinates, spatialPiCoordinates_single]
  ext ⟨i, α⟩
  fin_cases α <;> simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, OAI.Analysis.PDE.Green.physicalSpatialEmbedding_eq,
    OAI.Analysis.PDE.Green.spatialRealComplexEmbedding_apply, Pi.single_apply, eq_comm]
theorem fiberEmbedding_add_packetEmbedding_real {d : ℕ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (v : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (y + spatialPacketEmbedding d v 0) =
      OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y - physicalSpatialTranslate v := by
  rw [spatialPacketEmbedding_eq_coordinates]
  ext ⟨i, α⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · fin_cases α <;> simp [OAI.Analysis.PDE.Green.fiberEmbedding_apply_zero, physicalSpatialTranslate_time,
      physicalSpatialTranslate_imaginary]
  · fin_cases α <;> simp [OAI.Analysis.PDE.Green.fiberEmbedding_apply_succ, OAI.Analysis.PDE.Green.physicalSpatialEmbedding_eq,
      OAI.Analysis.PDE.Green.spatialRealComplexEmbedding_apply, physicalSpatialTranslate_spatial,
      physicalSpatialTranslate_imaginary, spatialPiCoordinates_apply]
theorem physicalCellPeriod_to_fiberPeriod {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hp : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (j : Fin (d + 1)) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z
      (y + spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
        u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) := by
  rw [spatial_coordinateVector_eq_packetEmbedding, spatialPacketEmbedding_lattice,
    fiberEmbedding_add_packetEmbedding_real]
  simpa only [physicalCellPeriod_eq, sub_eq_add_neg] using hp j (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.PeriodBasis ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Module Function OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
theorem latticePeriodic_of_basis_periods {E P V W ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {f : E → W}
    (hp : ∀ i, Periodic f (e.symm (b i, 0))) : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f := by
  have hall : ∀ p ∈ Submodule.span ℤ (range b), Periodic f (e.symm (p, 0)) := by
    intro p hp'
    induction hp' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hp i
    | zero =>
      intro x
      change f (x + e.symm 0) = f x
      rw [map_zero, add_zero]
    | add x y hx hy hpx hpy =>
      have he : e.symm (x + y, 0) = e.symm (x, 0) + e.symm (y, 0) := by
        rw [← map_add]
        simp
      rw [he]
      exact hpx.add_period hpy
    | smul a x hx hpx =>
      have he : e.symm (a • x, 0) = a • e.symm (x, 0) := by
        rw [← map_zsmul]
        simp
      rw [he]
      exact hpx.zsmul a
  intro x l
  have he : e.symm ((e x).1 + (l : P), (e x).2) = x + e.symm ((l : P), 0) := by
    apply e.injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext <;> simp
  rw [he]
  exact hall l l.property x
public def packetSpatialBasis {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ) :=
  (Pi.basisFun ℝ (Fin (d + 1))).map (sideHundredLattice (spatialFramePi R)).toLinearEquiv
theorem packetSpatialBasis_period {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (j : Fin (d + 1)) :
    (physicalSpatialSplit d).symm (packetSpatialBasis R j, 0) =
      spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)) := by
  rw [spatial_coordinateVector_eq_packetEmbedding, spatialPacketEmbedding_eq_coordinates,
    spatialPiCoordinates_single, spatialFiberEquiv_physicalEmbedding,
    physicalSpatialSplit_symm]
  congr 1
  simp [packetSpatialBasis]
theorem latticePeriodic_fiber_of_cell_period {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hp : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit d) (packetSpatialBasis R)
      (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)) := by
  apply latticePeriodic_of_basis_periods
  intro j
  rw [packetSpatialBasis_period]
  exact physicalCellPeriod_to_fiberPeriod c R hp z j
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.FullSplit ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff
public def timeSpaceSplit (n s : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s ≃L[ℝ]
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s where
    toEquiv := (OAI.Analysis.PDE.Green.timeSpaceEquiv n s).toEquiv
    map_add' := by
      intro x y
      change OAI.Analysis.PDE.Green.timeSpaceEquiv n s (x + y) = OAI.Analysis.PDE.Green.timeSpaceEquiv n s x + OAI.Analysis.PDE.Green.timeSpaceEquiv n s y
      apply Prod.ext
      · simp only [Prod.fst_add, OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, map_add]
      · ext ⟨i, α⟩
        simp only [OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply, PiLp.add_apply, Prod.snd_add]
    map_smul' := by
      intro c x
      change OAI.Analysis.PDE.Green.timeSpaceEquiv n s (c • x) = c • OAI.Analysis.PDE.Green.timeSpaceEquiv n s x
      apply Prod.ext
      · simp only [Prod.smul_fst, OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, map_smul]
      · ext ⟨i, α⟩
        simp only [OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply, PiLp.smul_apply, Prod.smul_snd]
    continuous_toFun := by
      change Continuous (fun x => OAI.Analysis.PDE.Green.timeSpaceEquiv n s x)
      apply Continuous.prodMk
      · change Continuous (fun x => (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).1)
        simpa only [OAI.Analysis.PDE.Green.timeSpaceEquiv_fst] using (OAI.Analysis.PDE.Green.timeProjection n s).continuous
      · apply (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin s => ℝ)).comp
        apply continuous_pi
        intro ⟨i, α⟩
        change Continuous (fun x => (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).2 (i, α))
        simpa only [OAI.Analysis.PDE.Green.timeSpaceEquiv_snd_apply] using
          (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) × Fin s => ℝ) (i.succ, α))
    continuous_invFun := by
      change Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s =>
        (OAI.Analysis.PDE.Green.timeSpaceEquiv n s).symm (p.1, p.2))
      simpa only [OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply] using OAI.Analysis.PDE.Green.continuous_fiberEmbedding n s
theorem timeSpaceSplit_fst (n s : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    (timeSpaceSplit n s x).1 = OAI.Analysis.PDE.Green.timeProjection n s x := OAI.Analysis.PDE.Green.timeSpaceEquiv_fst n s x
theorem timeSpaceSplit_symm (n s : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    (timeSpaceSplit n s).symm (z, y) = OAI.Analysis.PDE.Green.fiberEmbedding n s z y := OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply n s z y
public def fullPhysicalSplit (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 ≃L[ℝ]
    (Fin (d + 1) → ℝ) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) :=
  (timeSpaceSplit (d + 1) 3).trans
    (((ContinuousLinearEquiv.refl ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)).prodCongr (physicalSpatialSplit d)).trans
    ((ContinuousLinearEquiv.prodAssoc ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (Fin (d + 1) → ℝ)
      (Option (Fin d) → ℂ)).symm.trans
    (((ContinuousLinearEquiv.prodComm ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (Fin (d + 1) → ℝ)).prodCongr
      (ContinuousLinearEquiv.refl ℝ (Option (Fin d) → ℂ))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ (Fin (d + 1) → ℝ) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
      (Option (Fin d) → ℂ)))))
theorem fullPhysicalSplit_snd_fst (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (fullPhysicalSplit d x).2.1 = OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x := OAI.Analysis.PDE.Green.timeSpaceEquiv_fst _ _ _
theorem fullPhysicalSplit_symm (d : ℕ) (p : Fin (d + 1) → ℝ)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (q : Option (Fin d) → ℂ) :
    (fullPhysicalSplit d).symm (p, z, q) =
      OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (OAI.Analysis.PDE.Green.physicalSpatialEmbedding d p q) := OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply _ _ _ _
theorem fullPhysicalSplit_fullProjection (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.PDE.Green.fullPhysicalProjection d x =
      (OAI.Analysis.PDE.Green.energyComplexTime (fullPhysicalSplit d x).2.1, (fullPhysicalSplit d x).2.2) := by
  obtain ⟨⟨p, z, q⟩, rfl⟩ := (fullPhysicalSplit d).symm.surjective x
  rw [ContinuousLinearEquiv.apply_symm_apply, fullPhysicalSplit_symm,
    OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, OAI.Analysis.PDE.Green.physicalSpatialProjection_embedding]
theorem fullPhysicalSplit_period {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin (d + 1)) :
    (fullPhysicalSplit d).symm (packetSpatialBasis R j, 0) = physicalCellPeriod c R j := by
  rw [show (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) = (0, 0) from rfl,
    fullPhysicalSplit_symm, ← physicalSpatialSplit_symm, packetSpatialBasis_period]
  rw [spatial_coordinateVector_eq_packetEmbedding, spatialPacketEmbedding_lattice]
  have he := fiberEmbedding_add_packetEmbedding_real (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1))
  have hz : OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 0 0 = 0 := by
    ext ⟨i, α⟩
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [OAI.Analysis.PDE.Green.fiberEmbedding_apply_zero, OAI.Analysis.PDE.Green.fiberEmbedding_apply_succ, PiLp.zero_apply]
  simpa only [zero_add, hz, zero_sub, physicalCellPeriod_eq] using he
theorem latticePeriodic_full_of_cell_period {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hp : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (fullPhysicalSplit d) (packetSpatialBasis R) u := by
  apply latticePeriodic_of_basis_periods
  intro j
  rw [fullPhysicalSplit_period c R j]
  exact hp j
theorem cell_period_of_latticePeriodic_full {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (fullPhysicalSplit d) (packetSpatialBasis R) u)
    (j : Fin (d + 1)) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    u (x + physicalCellPeriod c R j) = u x := by
  let z : Submodule.span ℤ (range (packetSpatialBasis R)) :=
    ⟨packetSpatialBasis R j, Submodule.subset_span (mem_range_self j)⟩
  have he : x + physicalCellPeriod c R j = (fullPhysicalSplit d).symm
      (((fullPhysicalSplit d) x).1 + (z : Fin (d + 1) → ℝ), ((fullPhysicalSplit d) x).2) := by
    rw [← fullPhysicalSplit_period c R j]
    apply (fullPhysicalSplit d).injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
    ext <;> simp [z]
  rw [he]
  exact hp x z
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.LocalRegularity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff
public def PacketLocalSmooth (d : ℕ) (a : ℝ) (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) : Prop :=
  ∃ U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3), IsOpen U ∧ ContDiffOn ℝ ∞ u U ∧
    ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0 → x ∈ U
theorem PacketLocalSmooth.contDiffAt {d : ℕ} {a : ℝ}
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : PacketLocalSmooth d a u)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3}
    (ht : a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4)
    (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) : ContDiffAt ℝ ∞ u x := by
  obtain ⟨U, hU, hu, hcontains⟩ := hu
  exact (hu x (hcontains x ht hr)).contDiffAt (hU.mem_nhds (hcontains x ht hr))
theorem packetLocalSmooth_of_contDiff {d : ℕ} {a : ℝ}
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : ContDiff ℝ ∞ u) : PacketLocalSmooth d a u :=
  ⟨univ, isOpen_univ, hu.contDiffOn, fun _ _ _ => mem_univ _⟩
public def packetCompactTransverse (d : ℕ) (a : ℝ) (T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) :
    Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) :=
  {p | p.1 ∈ T ∧ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0}
theorem isCompact_packetCompactTransverse (d : ℕ) (a : ℝ) (ha : 0 < a)
    {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hT : IsCompact T)
    (ht : ∀ z ∈ T, a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    IsCompact (packetCompactTransverse d a T) := by
  let f : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) →
      (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) :=
    fun p => (p.1, OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2)
  have hf : ContinuousOn f (T ×ˢ OAI.Analysis.Calculus.Current.fiberParameterBall d) := by
    intro p hp
    have hc : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ) =>
        (OAI.Analysis.PDE.Green.energyComplexTime p.1, p.2)) :=
      ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).continuous.comp continuous_fst).prodMk continuous_snd
    have hi : ContinuousAt (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ) =>
        OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2) p :=
      ((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2
        (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hp.2)).continuousAt).comp
          (f := fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ) =>
            (OAI.Analysis.PDE.Green.energyComplexTime p.1, p.2)) hc.continuousAt
    exact (continuousAt_fst.prodMk hi).continuousWithinAt
  have heq : f '' (T ×ˢ OAI.Analysis.Calculus.Current.fiberParameterBall d) = packetCompactTransverse d a T := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨hq.1, ?_⟩
      have hm : OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime q.1) q.2 ∈
          OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime q.1) '' OAI.Analysis.Calculus.Current.fiberParameterBall d := ⟨q.2, hq.2, rfl⟩
      rw [OAI.Analysis.PDE.Green.physicalFiberInverse_image_closed_ball a (OAI.Analysis.PDE.Green.energyComplexTime q.1) ha (ht q.1 hq.1)] at hm
      exact hm
    · rintro ⟨hp, hq⟩
      have hm : p.2 ∈ OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime p.1) '' OAI.Analysis.Calculus.Current.fiberParameterBall d := by
        rw [OAI.Analysis.PDE.Green.physicalFiberInverse_image_closed_ball a (OAI.Analysis.PDE.Green.energyComplexTime p.1) ha (ht p.1 hp)]
        exact hq
      obtain ⟨v, hv, he⟩ := hm
      exact ⟨(p.1, v), ⟨hp, hv⟩, Prod.ext rfl he⟩
  rw [← heq]
  exact (hT.prod (OAI.Analysis.Calculus.Current.isCompact_fiberParameterBall d)).image_of_continuousOn hf
theorem exists_packet_local_extension {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {a : ℝ} (ha : 0 < a)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : PacketLocalSmooth d a u)
    (hp : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x)
    {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hT : IsCompact T)
    (ht : ∀ z ∈ T, a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4) :
    ∃ g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ, ContDiff ℝ ∞ g ∧
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (fullPhysicalSplit d) (packetSpatialBasis R) g ∧
      ∀ x, OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ T → OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0 →
        g =ᶠ[𝓝 x] u := by
  obtain ⟨U, hU, hu, hcontains⟩ := hu
  have hCU (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hx : (fullPhysicalSplit d x).2 ∈ packetCompactTransverse d a T) : x ∈ U := by
    apply hcontains x
    · rw [fullPhysicalSplit_fullProjection]
      exact ht _ hx.1
    · change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1
        (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2 ≤ 0
      rw [fullPhysicalSplit_fullProjection]
      exact hx.2
  obtain ⟨g, hg, hgp, hgu⟩ := exists_smooth_lattice_extension_near
    (fullPhysicalSplit d) (packetSpatialBasis R)
    (isCompact_packetCompactTransverse d a ha hT (fun z hz => (ht z hz).1.le)) hU hCU u hu
    (latticePeriodic_full_of_cell_period c R hp)
  refine ⟨g, hg, hgp, ?_⟩
  intro x hx hr
  apply hgu
  refine ⟨?_, ?_⟩
  · simpa only [fullPhysicalSplit_snd_fst] using hx
  · change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1
      (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2 ≤ 0 at hr
    rwa [fullPhysicalSplit_fullProjection] at hr
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.LocalEnergy ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise
theorem physicalLatticeEnergy_congr_germs {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ))
    (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    {u g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    (heq : ∀ y, OAI.Analysis.PDE.Green.physicalFullDefining d a (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ≤ 0 →
      u =ᶠ[𝓝 (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)] g) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z =
      OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B g z := by
  apply setIntegral_congr_fun (by
    rw [physicalLatticeEnergyCell_fiber, physicalPacketSplit_latticeCell]
    exact ((isCompact_closedPhysicalSpatialCell R).measurableSet.prod
      (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht).measurableSet).preimage
        (physicalPacketSplit d).measurable)
  intro y hy
  exact combinedEnergyDensity_congr_germ e lam rfl Filter.EventuallyEq.rfl
    (heq y (physicalLatticeEnergyCell_fiber_defining_neg R a z hy).le)
theorem packetCombinedEnergy_congr_germs {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {u g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    (heq : ∀ y, OAI.Analysis.PDE.Green.physicalFullDefining d a (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ≤ 0 →
      u =ᶠ[𝓝 (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)] g) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) u z =
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) g z := by
  apply setIntegral_congr_fun (by
    rw [physicalLatticeEnergyCell_fiber, physicalPacketSplit_latticeCell]
    exact ((isCompact_closedPhysicalSpatialCell R).measurableSet.prod
      (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht).measurableSet).preimage
        (physicalPacketSplit d).measurable)
  intro y hy
  exact combinedEnergyDensity_congr_germ e lam rfl Filter.EventuallyEq.rfl
    (heq y (physicalLatticeEnergyCell_fiber_defining_neg R a z hy).le)
theorem contDiffOn_packetCombinedEnergy_local {d m : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : PacketLocalSmooth d a u)
    (hp : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x) :
    ContDiffOn ℝ ∞ (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) u)
      (physicalEnergyAnnulus a) := by
  intro z hz
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp ((isOpen_physicalEnergyAnnulus a).mem_nhds hz)
  have hrhalf : 0 < r / 2 := by positivity
  have hTsub : Metric.closedBall z (r / 2) ⊆ physicalEnergyAnnulus a := by
    intro w hw
    apply hrsub
    exact (Metric.mem_closedBall.mp hw).trans_lt (by linarith)
  obtain ⟨g, hg, hgp, hgu⟩ := exists_packet_local_extension c R ha hu hp
    (isCompact_closedBall z (r / 2)) (fun w hw => hTsub hw)
  have hgf : ContDiffOn ℝ ∞ (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) g)
      (physicalEnergyAnnulus a) :=
    (contDiffOn_packetCombinedEnergy R h a hh ha κ cR cI v e lam hg).mono (fun w hw => hw.1)
  apply ((hgf z hz).contDiffAt ((isOpen_physicalEnergyAnnulus a).mem_nhds hz)).congr_of_eventuallyEq
      ?_ |>.contDiffWithinAt
  filter_upwards [Metric.ball_mem_nhds z hrhalf] with w hw
  have hwT : w ∈ Metric.closedBall z (r / 2) := Metric.ball_subset_closedBall hw
  apply packetCombinedEnergy_congr_germs R h a ha κ cR cI v e lam w (hTsub hwT).1.le
  intro y hy
  exact (hgu _ (by rwa [OAI.Analysis.PDE.Green.timeProjection_fiberEmbedding]) hy).symm
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.LocalEnergyCylinder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian InnerProductSpace Set
open scoped ContDiff Matrix.Norms.Elementwise
theorem corrected_local_energy_superharmonic {a : ℝ} {F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ}
    (hF : ContDiffOn ℝ ∞ F (physicalEnergyAnnulus a)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hweak : ∀ η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ physicalEnergyAnnulus a → (∀ z, 0 ≤ η z) →
      (∫ z, Δ η z * F z) ≤ δ * ∫ z, η z)
    (hn : ∀ z ∈ physicalEnergyAnnulus a, 0 ≤ F z)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ physicalEnergyAnnulus a) :
    0 ≤ F z + (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2) ∧
    Δ ((fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 => F y + (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime y‖ ^ 2)) :
      OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ) z ≤ 0 := by
  have he (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
      16 - ‖OAI.Analysis.PDE.Green.energyComplexTime y‖ ^ 2 = coordinateCylinderCorrection (0, 1) (0, 2) y := by
    rw [energyComplexTime_norm_sq]
    unfold coordinateCylinderCorrection
    ring
  simp_rw [he]
  apply corrected_energy_of_weak_bound (0, 1) (0, 2) (isOpen_physicalEnergyAnnulus a)
    (hF.of_le (by norm_cast)) hδ hweak hz (hn z hz)
  rw [← energyComplexTime_norm_sq]
  have hnorm := norm_nonneg (OAI.Analysis.PDE.Green.energyComplexTime z)
  have hbound := hz.2
  nlinarith
theorem exists_local_energy_cylinder_constant : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ, 0 < a → 4 * a ≤ 1 →
    ∀ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiffOn ℝ ∞ F (physicalEnergyAnnulus a) →
    ∀ δ : ℝ, 0 ≤ δ →
    (∀ η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ physicalEnergyAnnulus a → (∀ z, 0 ≤ η z) →
      (∫ z, Δ η z * F z) ≤ δ * ∫ z, η z) →
    (∀ z ∈ physicalEnergyAnnulus a, 0 ≤ F z) → ∀ θ : ℝ,
    (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      F (cylinderEnergyEquiv (cylinderPoint t (2 * a) φ))) ≤
      C * (1 + |Real.log (2 * a)|) ^ 3 *
        (F (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) + 4 * δ) := by
  obtain ⟨C, hC, hcylinder⟩ := exists_source_cylinder_concentration_constant
  refine ⟨C, hC, ?_⟩
  intro a ha ha4 F hF δ hδ hweak hn θ
  let G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ := fun z => F z + (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2)
  have hQ : ContDiff ℝ ∞ (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 =>
      (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2)) := by
    simp_rw [energyComplexTime_norm_sq]
    fun_prop
  have hG : ContDiffOn ℝ ∞ G (physicalEnergyAnnulus a) := hF.add hQ.contDiffOn
  have hmem {x : CylinderSpace} (hx : x ∈ cylinderAnnulus a) :
      cylinderEnergyEquiv x ∈ physicalEnergyAnnulus a := by
    change x ∈ cylinderEnergyEquiv ⁻¹' physicalEnergyAnnulus a
    rwa [cylinderEnergyEquiv_preimage_annulus]
  have hGF {x : CylinderSpace} (hx : x ∈ cylinderAnnulus a) :
      F (cylinderEnergyEquiv x) ≤ G (cylinderEnergyEquiv x) := by
    have hz := hmem hx
    have hnorm := norm_nonneg (OAI.Analysis.PDE.Green.energyComplexTime (cylinderEnergyEquiv x))
    have hbound := hz.2
    have hnonneg : 0 ≤ (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime (cylinderEnergyEquiv x)‖ ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith)
    dsimp [G]
    linarith
  have hnonneg : ∀ x ∈ cylinderAnnulus a, 0 ≤ (G ∘ cylinderEnergyEquiv) x := by
    intro x hx
    exact (hn _ (hmem hx)).trans (hGF hx)
  have hsuper : ∀ x ∈ cylinderAnnulus a, Δ (G ∘ cylinderEnergyEquiv) x ≤ 0 := by
    intro x hx
    rw [laplacian_comp_cylinderEnergyEquiv]
    exact (corrected_local_energy_superharmonic hF hδ hweak hn _ (hmem hx)).2
  have hbound := hcylinder a ha ha4 (G ∘ cylinderEnergyEquiv)
    (contDiffOn_comp_cylinderEnergyEquiv hG) hnonneg hsuper θ
  have hKU : cylinderShell 1 2 (2 * a) (2 * a) ⊆ cylinderAnnulus a := by
    intro x hx
    exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hmono := cylinderTimeTrace_mono_on (isOpen_cylinderAnnulus a)
    (contDiffOn_comp_cylinderEnergyEquiv hF) (contDiffOn_comp_cylinderEnergyEquiv hG)
    (by positivity : 0 ≤ 2 * a) hKU (fun x hx => hGF (hKU hx))
  have hinitial : G (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) ≤
      F (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) + 4 * δ := by
    have hq := mul_nonneg (div_nonneg hδ (by norm_num : (0 : ℝ) ≤ 4))
      (sq_nonneg ‖OAI.Analysis.PDE.Green.energyComplexTime (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ))‖)
    dsimp [G]
    nlinarith
  have hlast := mul_le_mul_of_nonneg_left hinitial
    (show 0 ≤ C * (1 + |Real.log (2 * a)|) ^ 3 by positivity)
  simp only [cylinderAngularAverage, Function.comp_apply] at hmono hbound
  exact hmono.trans (hbound.trans hlast)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Cylinder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian
open scoped ContDiff Topology Matrix.Norms.Elementwise
theorem exists_packetEnergy_cylinder_constant : ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (ι : Type) [Fintype ι]
      (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ), 0 < h → 0 < a → 4 * a ≤ 1 →
    ∀ (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
      (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ), ContDiff ℝ ∞ u →
    let F := OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v) (fun x => lam * physicalBackground d x) u
    ∀ δ : ℝ, 0 ≤ δ →
    (∀ η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ physicalEnergyAnnulus a → (∀ z, 0 ≤ η z) →
      (∫ z, Δ η z * F z) ≤ δ * ∫ z, η z) →
    (∀ z ∈ physicalEnergyAnnulus a, 0 ≤ F z) → ∀ θ : ℝ,
    (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      F (cylinderEnergyEquiv (cylinderPoint t (2 * a) φ))) ≤
      C * (1 + |Real.log (2 * a)|) ^ 3 *
        (F (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) + 4 * δ) := by
  obtain ⟨C, hC, hc⟩ := exists_latticeEnergy_cylinder_constant
  refine ⟨C, hC, ?_⟩
  intro d ι inst R h a hh ha ha4 κ cR cI v e lam u hu F δ hδ hw hn θ
  let A' := extendedPhysicalLatticeCurrent R h a ha κ cR cI v
  let B' := fun x => lam * extendedPhysicalBackground d a ha x
  let F' := OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A' B' u
  have heq (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) : F' z = F z :=
    extendedPhysical_energy_eq R h a ha κ cR cI v e lam u z hz
  have hw' (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ) (hη : ContDiff ℝ ∞ η)
      (hs : HasCompactSupport η) (haη : tsupport η ⊆ physicalEnergyAnnulus a)
      (hp : ∀ z, 0 ≤ η z) : (∫ z, Δ η z * F' z) ≤ δ * ∫ z, η z := by
    have hi : (∫ z, Δ η z * F' z) = ∫ z, Δ η z * F z := by
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hz : Δ η z = 0
      · simp only [hz, zero_mul]
      · rw [heq z (haη (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)).1.le]
    rw [hi]
    exact hw η hη hs haη hp
  have hn' (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ physicalEnergyAnnulus a) : 0 ≤ F' z := by
    rw [heq z hz.1.le]
    exact hn z hz
  have hb := hc d R a ha ha4 e lam A'
    (contDiff_extendedPhysicalLatticeCurrent R h a hh ha κ cR cI v)
    B' u (contDiff_const.mul (contDiff_extendedPhysicalBackground d a ha)) hu δ hδ hw' hn' θ
  have hcyl (t r φ : ℝ) (hr : a ≤ r) :
      F' (cylinderEnergyEquiv (cylinderPoint t r φ)) =
        F (cylinderEnergyEquiv (cylinderPoint t r φ)) := by
    apply heq
    simpa only [energyComplexTime_cylinderEnergyEquiv, cylinderComplexEquiv_point,
      Complex.norm_polarCoord_symm, abs_of_nonneg (ha.le.trans hr)] using hr
  have h2 : a ≤ 2 * a := by linarith
  have h4 : a ≤ 4 * a := by linarith
  change (∫ t in (1 : ℝ)..2, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      F' (cylinderEnergyEquiv (cylinderPoint t (2 * a) φ))) ≤
    C * (1 + |Real.log (2 * a)|) ^ 3 *
      (F' (cylinderEnergyEquiv (cylinderPoint 0 (4 * a) θ)) + 4 * δ) at hb
  simp_rw [hcyl _ (2 * a) _ h2, hcyl _ (4 * a) _ h4] at hb
  exact hb
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.WeightedLattice ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.PDE.Green
theorem integral_linear_image {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ)) {S : Set (Fin m → ℝ)}
    (hS : MeasurableSet S) (f : (Fin m → ℝ) → ℝ) :
    (∫ x in L '' S, f x) = |L.toLinearEquiv.toLinearMap.det| * ∫ y in S, f (L y) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := fun x => L x) (f' := fun _ => L.toContinuousLinearMap) (s := S) hS
    (fun x hx => L.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
    L.injective.injOn f
  rw [h]
  simp only [smul_eq_mul, integral_const_mul]
  rfl
theorem weighted_parallelepiped_divergence_bound {m : ℕ}
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)) (hF : ContDiff ℝ 1 F)
    {r v : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 1 r) (hv : Continuous v)
    {ε W C : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in Icc a b, OAI.Analysis.PDE.Green.normalCutoffWeight (r (L x)) k * ‖v (L x)‖) ≤ W)
    (hbound : ∀ x ∈ L '' Icc a b, ‖fderiv ℝ r x (F x)‖ ≤ ε * ‖v x‖ + C * ‖r x‖)
    (hface : OAI.Analysis.PDE.Green.CompatibleBoxFaces a b (r ∘ L) (fun i x => linearPiola L F x i)) :
    ‖∫ x in L '' Icc a b ∩ {x | r x < 0}, coordinateDivergence F x‖ ≤
      |L.toLinearEquiv.toLinearMap.det| * (ε * W) := by
  let G := linearPiola L F
  have hG := contDiff_linearPiola L hF
  have hG' (i) : ContDiff ℝ 1 (fun x => G x i) :=
    (ContinuousLinearMap.proj i : (Fin (m + 1) → ℝ) →L[ℝ] ℝ).contDiff.comp hG
  have hbound' (x : Fin (m + 1) → ℝ) (hx : x ∈ Icc a b) :
      ‖∑ i, fderiv ℝ (r ∘ L) x (Pi.single i 1) * G x i‖ ≤
        ε * ‖v (L x)‖ + C * ‖r (L x)‖ := by
    rw [sum_fderiv_coordinate_mul]
    rw [fderiv_linearPiola_normal L F (hr.differentiable (by norm_num) _)]
    exact hbound _ (mem_image_of_mem L hx)
  have hz := OAI.Analysis.PDE.Green.weighted_small_divergence_of_normal_bound a b hab
    (fun i x => G x i) hG' (hr.comp L.contDiff) (hv.comp L.continuous) hε hW hbound' hface
  have hd (x : Fin (m + 1) → ℝ) :
      (∑ i, fderiv ℝ (fun y => G y i) x (Pi.single i 1)) = coordinateDivergence F (L x) := by
    rw [← coordinateDivergence_eq_components (hG.differentiable (by norm_num) x)]
    exact coordinateDivergence_linearPiola L (hF.differentiable (by norm_num) _)
  simp_rw [hd] at hz
  have hset : L '' (Icc a b ∩ {x | r (L x) < 0}) = L '' Icc a b ∩ {x | r x < 0} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hrx⟩, rfl⟩
      exact ⟨mem_image_of_mem L hx, hrx⟩
    · rintro ⟨⟨x, hx, rfl⟩, hrx⟩
      exact ⟨x, ⟨hx, hrx⟩, rfl⟩
  have hS : MeasurableSet (Icc a b ∩ {x | r (L x) < 0}) :=
    measurableSet_Icc.inter ((isOpen_lt (hr.continuous.comp L.continuous) continuous_const).measurableSet)
  have hJ := integral_linear_image L hS (coordinateDivergence F)
  rw [← hset, hJ]
  rw [norm_mul, Real.norm_eq_abs, abs_abs]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
theorem weighted_euclidean_lattice_divergence_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : ι → EuclideanSpace ℝ ι → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r v : EuclideanSpace ℝ ι → ℝ} (hr : ContDiff ℝ 1 r) (hv : Continuous v)
    {ε W C : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in Icc a b,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))) k *
        ‖v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))‖) ≤ W)
    (hbound : ∀ x ∈ euclideanLatticeCell c L a b,
      ‖∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x‖ ≤ ε * ‖v x‖ + C * ‖r x‖)
    (hface : CompatibleLatticeFaces c L a b r F) :
    ‖∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)‖ ≤
        |L.toLinearEquiv.toLinearMap.det| * (ε * W) := by
  let e := OAI.Analysis.PDE.Green.euclideanCoordinates c
  let G := latticeCoordinateField c F
  have hG : ContDiff ℝ 1 G := contDiff_pi.mpr (fun i => (hF (c.symm i)).comp e.symm.contDiff)
  have hdr (y w : Fin (m + 1) → ℝ) :
      fderiv ℝ (r ∘ e.symm) y w = fderiv ℝ r (e.symm y) (e.symm w) :=
    OAI.Analysis.PDE.Green.fderiv_comp_linear_apply e.symm.toContinuousLinearMap hr y w
  have hs (i) : e.symm (Pi.single i 1) = EuclideanSpace.single (c.symm i) 1 :=
    OAI.Analysis.PDE.Green.euclideanCoordinates_symm_single c i
  have hb (y : Fin (m + 1) → ℝ) (hy : y ∈ L '' Icc a b) :
      ‖fderiv ℝ (r ∘ e.symm) y (G y)‖ ≤ ε * ‖v (e.symm y)‖ + C * ‖r (e.symm y)‖ := by
    rw [← sum_fderiv_coordinate_mul]
    simp_rw [hdr, hs]
    change ‖∑ i, fderiv ℝ r (e.symm y) (EuclideanSpace.single (c.symm i) 1) *
      F (c.symm i) (e.symm y)‖ ≤ _
    rw [c.symm.sum_comp (fun i => fderiv ℝ r (e.symm y) (EuclideanSpace.single i 1) * F i (e.symm y))]
    exact hbound _ (by simpa [euclideanLatticeCell, e] using hy)
  have hz := weighted_parallelepiped_divergence_bound L a b hab G hG
    (hr.comp e.symm.contDiff) (hv.comp e.symm.continuous) hε hW hb hface
  have hd (y : Fin (m + 1) → ℝ) : coordinateDivergence G y =
      ∑ i, fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1) := by
    rw [coordinateDivergence_eq_components (hG.differentiable (by norm_num) y)]
    have hi (i : Fin (m + 1)) : fderiv ℝ (fun z => G z i) y (Pi.single i 1) =
        fderiv ℝ (F (c.symm i)) (e.symm y) (EuclideanSpace.single (c.symm i) 1) := by
      have heq : fderiv ℝ (fun z => F (c.symm i) (e.symm z)) y (Pi.single i 1) =
          fderiv ℝ (F (c.symm i)) (e.symm y) (e.symm (Pi.single i 1)) :=
        OAI.Analysis.PDE.Green.fderiv_comp_linear_apply e.symm.toContinuousLinearMap (hF (c.symm i)) y _
      exact heq.trans (congrArg (fderiv ℝ (F (c.symm i)) (e.symm y)) (hs i))
    simp_rw [hi]
    exact c.symm.sum_comp (fun i => fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1))
  simp_rw [hd] at hz
  have hme : MeasurePreserving e := OAI.Analysis.PDE.Green.measurePreserving_euclideanCoordinates c
  have hm := hme.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun y => ∑ i, fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1))
    (L '' Icc a b ∩ {y | r (e.symm y) < 0})
  have hEq : (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) =
      ∫ y in L '' Icc a b ∩ {y | r (e.symm y) < 0},
        ∑ i, fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1) := by
    simpa only [euclideanLatticeCell, Set.preimage_inter, Set.preimage_ofPred_eq, e.symm_apply_apply] using hm
  rw [hEq]
  exact hz
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Localized ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.PDE.Green
open scoped Topology
theorem integral_divergence_euclidean_lattice_localized
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : ι → EuclideanSpace ℝ ι → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : EuclideanSpace ℝ ι → ℝ} (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ ∀ᶠ y in 𝓝 x, ∀ i, F i y = 0)
    (hzero : ∀ x, r x = 0 →
      ∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x = 0)
    (hface : CompatibleLatticeFaces c L a b r F) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) = 0 := by
  let q := fun x => ∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x
  have hq : ContDiff ℝ 1 q := ContDiff.sum (fun i _ =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul (hF i))
  have hregq : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ q =ᶠ[𝓝 x] (fun _ => 0) := by
    intro x hx hz
    rcases hreg x hx hz with h | h
    · exact Or.inl h
    · apply Or.inr
      filter_upwards [h] with y hy
      simp only [q, hy, mul_zero, Finset.sum_const_zero]
  have hcompact : IsCompact (euclideanLatticeCell c L a b) :=
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.image L.continuous)
  obtain ⟨C, hC0, hC⟩ := OAI.Analysis.PDE.Green.regular_or_locally_zero_compact_bound hcompact
    (hr.of_le (by norm_num)) hq hregq hzero
  have hh := weighted_euclidean_lattice_divergence_bound c L a b hab F hF
    (hr.of_le (by norm_num)) (continuous_const : Continuous (fun _ : EuclideanSpace ℝ ι => (0 : ℝ)))
    (ε := 0) (W := 0) (C := C) le_rfl (by intro k; simp)
    (by intro x hx; simpa only [norm_zero, mul_zero, zero_add] using hC x hx) hface
  apply norm_le_zero_iff.mp
  simpa only [zero_mul, mul_zero] using hh
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.LocalGreen ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter _root_.MeasureTheory OAI.Analysis.PDE.Green
open scoped Topology
theorem real_operator_second_green_lattice_localized
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hKs : ∀ i j x, K i j x = K j i x)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hzero : ∀ x, r x = 0 → ∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) *
      OAI.Analysis.PDE.Green.secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v i x = 0)
    (hface : CompatibleLatticeFaces c L a b r
      (OAI.Analysis.PDE.Green.secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v)) :
    (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, v x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) ⊆ _)
  have hvF := OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hv
  have huF := OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hu
  have hvi : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K v i) x (d i))
      ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (hvF i) (d i))))
  have hui : IntegrableOn (fun x => v x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K u i) x (d i))
      ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hv.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (huF i) (d i))))
  have hreg' : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ ∀ᶠ y in 𝓝 x, ∀ i, OAI.Analysis.PDE.Green.secondGreenFlux d K u v i y = 0 := by
    intro x hx hrx
    rcases hreg x hx hrx with h | h
    · exact Or.inl h
    · exact Or.inr (OAI.Analysis.PDE.Green.secondGreenFlux_eventually_zero d K u v x h)
  have he := integral_divergence_euclidean_lattice_localized c L a b hab
    (OAI.Analysis.PDE.Green.secondGreenFlux d K u v) (OAI.Analysis.PDE.Green.contDiff_secondGreenFlux d K hK hu hv) hr hreg' hzero hface
  change (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.secondGreenFlux d K u v i) x (d i)) = 0 at he
  simp_rw [OAI.Analysis.PDE.Green.secondGreenFlux_divergence d K hK hu hv hKs] at he
  rw [integral_sub hvi hui] at he
  have heq := sub_eq_zero.mp he
  simpa only [OAI.Analysis.PDE.Green.realFlux_divergence d K hK hv hdiv,
    OAI.Analysis.PDE.Green.realFlux_divergence d K hK hu hdiv] using heq
end OAI.Analysis.PDE.Concentration
end
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m8 : Prop := 0 < OAI.Analysis.PDE.Concentration.cylinderTimeEnd
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.LS_SM.m8
def H2 : Prop := OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → OAI.LS_SM.m5 → OAI.LS_SM.m6 → OAI.LS_SM.m7 → OAI.LS_SM.m8 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 => h a0 a1 a2 a3 a4 a5 a6 hk
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
