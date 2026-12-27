import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
-- === MOD: OAI.Analysis.PDE.Concentration.GaussianFamily ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter
open scoped ContDiff Topology
theorem exists_global_smooth_extension_near_compact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨χ, hχ, _, hone, hzero⟩ :=
    OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact hK hU hKU (k := ⊤)
  refine ⟨fun x => χ x • f x, OAI.Analysis.PDE.Green.contDiff_cutoff_smul hU hχ hzero hf, ?_⟩
  intro x hx
  filter_upwards [hone x hx] with y hy
  simp only [hy, one_smul]
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
theorem uniform_local_gaussian_jets {ψ : P × E → F}
    {K : Set P} {S : Set E} {U : Set (P × E)}
    (hK : IsCompact K) (hS : IsCompact S) (hU : IsOpen U)
    (hKU : K ×ˢ S ⊆ U) (hψ : ContDiffOn ℝ ∞ ψ U) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ x ∈ S, ∀ scale : ℝ, 1 ≤ scale →
      ∀ n ≤ N, ‖iteratedFDeriv ℝ n
        (fun y => standardGaussian (scale • ψ (p, y))) x‖ ≤ C * scale ^ n := by
  obtain ⟨g, hg, heq⟩ := exists_global_smooth_extension_near_compact
    (hK.prod hS) hU hKU hψ
  obtain ⟨B, hB, hb⟩ := compact_family_spatial_jets hg hK hS N
  obtain ⟨A, hA, ha⟩ := gaussian_scaled_composition_bound (E := E) (F := F) N
  let c : ℕ → ℝ := fun n => (n.factorial : ℝ) * A * B ^ n
  have hc (n : ℕ) : 0 ≤ c n := by dsimp [c]; positivity
  refine ⟨∑ n ∈ Finset.range (N + 1), c n, Finset.sum_nonneg (fun n _ => hc n), ?_⟩
  intro p hp x hx scale hscale n hn
  have hgp : ContDiff ℝ ∞ (fun y => g (p, y)) := hg.comp (contDiff_const.prodMk contDiff_id)
  have hbound := ha _ hgp B hB scale hscale n hn x
    (fun j _ hj => hb p hp x hx j (hj.trans hn))
  have he : (fun y => g (p, y)) =ᶠ[𝓝 x] (fun y => ψ (p, y)) :=
    (heq (p, x) ⟨hp, hx⟩).comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have he' : (fun y => standardGaussian (scale • g (p, y))) =ᶠ[𝓝 x]
      (fun y => standardGaussian (scale • ψ (p, y))) := by
    filter_upwards [he] with y hy
    rw [hy]
  rw [← (he'.iteratedFDeriv ℝ n).self_of_nhds]
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hc i) (Finset.mem_range.mpr (by omega)))
    (pow_nonneg (by linarith) n))
omit [MeasurableSpace F] [BorelSpace F] in
theorem uniform_local_inverse_gaussian_jets {ψ : P × E → F}
    {K : Set P} {S : Set E} {U : Set (P × E)}
    (hK : IsCompact K) (hS : IsCompact S) (hU : IsOpen U)
    (hKU : K ×ˢ S ⊆ U) (hψ : ContDiffOn ℝ ∞ ψ U) (N : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ x ∈ S, ∀ scale : ℝ, 1 ≤ scale →
      ‖scale • ψ (p, x)‖ ≤ R → ∀ n ≤ N,
      ‖iteratedFDeriv ℝ n (fun y => inverseStandardGaussian (scale • ψ (p, y))) x‖ ≤
        C * scale ^ n := by
  obtain ⟨g, hg, heq⟩ := exists_global_smooth_extension_near_compact
    (hK.prod hS) hU hKU hψ
  obtain ⟨B, hB, hb⟩ := compact_family_spatial_jets hg hK hS N
  obtain ⟨A, hA, ha⟩ := inverse_gaussian_scaled_composition_bound (E := E) (F := F) N R
  let c : ℕ → ℝ := fun n => (n.factorial : ℝ) * A * B ^ n
  have hc (n : ℕ) : 0 ≤ c n := by dsimp [c]; positivity
  refine ⟨∑ n ∈ Finset.range (N + 1), c n, Finset.sum_nonneg (fun n _ => hc n), ?_⟩
  intro p hp x hx scale hscale hR n hn
  have hgp : ContDiff ℝ ∞ (fun y => g (p, y)) := hg.comp (contDiff_const.prodMk contDiff_id)
  have he : (fun y => g (p, y)) =ᶠ[𝓝 x] (fun y => ψ (p, y)) :=
    (heq (p, x) ⟨hp, hx⟩).comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have hpoint : g (p, x) = ψ (p, x) := he.self_of_nhds
  have hRg : ‖scale • g (p, x)‖ ≤ R := by rwa [hpoint]
  have hbound := ha _ hgp B hB scale hscale n hn x hRg
    (fun j _ hj => hb p hp x hx j (hj.trans hn))
  have he' : (fun y => inverseStandardGaussian (scale • g (p, y))) =ᶠ[𝓝 x]
      (fun y => inverseStandardGaussian (scale • ψ (p, y))) := by
    filter_upwards [he] with y hy
    rw [hy]
  rw [← (he'.iteratedFDeriv ℝ n).self_of_nhds]
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hc i) (Finset.mem_range.mpr (by omega)))
    (pow_nonneg (by linarith) n))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.GaussianPhase ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Metric
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current
public abbrev TransverseSpace (d : ℕ) := EuclideanSpace ℂ (Fin d)
public def gaussianFrequencyK {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  (η none + ‖η‖) / Real.sqrt 2
public def transverseFrequency {d : ℕ} : OAI.Analysis.Calculus.Current.SpatialSpace d →L[ℝ] TransverseSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (EuclideanSpace.proj (some i)))
public def gaussianVelocity {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : TransverseSpace d :=
  (gaussianFrequencyK η)⁻¹ • transverseFrequency η
public def gaussianPhaseMap {d : ℕ} (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : TransverseSpace d :=
  Real.sqrt (gaussianFrequencyK p.2 / (2 * Real.pi)) • (p.1 - gaussianVelocity p.2)
theorem continuous_gaussianFrequencyK {d : ℕ} :
    Continuous (gaussianFrequencyK : OAI.Analysis.Calculus.Current.SpatialSpace d → ℝ) := by
  exact ((EuclideanSpace.proj none).continuous.add continuous_norm).div_const _
theorem gaussianFrequencyK_ne_zero_frequency {d : ℕ} {η : OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hη : 0 < gaussianFrequencyK η) : η ≠ 0 := by
  intro h
  subst η
  simp [gaussianFrequencyK] at hη
theorem contDiffAt_gaussianFrequencyK {d : ℕ} {η : OAI.Analysis.Calculus.Current.SpatialSpace d} (hη : η ≠ 0) :
    ContDiffAt ℝ ∞ gaussianFrequencyK η :=
  ((EuclideanSpace.proj none).contDiff.contDiffAt.add (contDiffAt_norm ℝ hη)).div_const _
theorem contDiffOn_gaussianVelocity {d : ℕ} :
    ContDiffOn ℝ ∞ (gaussianVelocity (d := d)) {η | 0 < gaussianFrequencyK η} := by
  intro η hη
  exact (((contDiffAt_gaussianFrequencyK (gaussianFrequencyK_ne_zero_frequency hη)).inv hη.ne').smul
    transverseFrequency.contDiff.contDiffAt).contDiffWithinAt
theorem contDiffOn_gaussianPhaseMap {d : ℕ} :
    ContDiffOn ℝ ∞ (gaussianPhaseMap (d := d))
      {p | 0 < gaussianFrequencyK p.2} := by
  intro p hp
  have hk : ContDiffAt ℝ ∞ (fun q : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      gaussianFrequencyK q.2) p :=
    (contDiffAt_gaussianFrequencyK (gaussianFrequencyK_ne_zero_frequency hp)).comp p contDiffAt_snd
  have hv : ContDiffAt ℝ ∞ (fun q : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      gaussianVelocity q.2) p :=
    (hk.inv hp.ne').smul (transverseFrequency.contDiff.contDiffAt.comp p contDiffAt_snd)
  exact (((hk.div_const _).sqrt (ne_of_gt (div_pos hp (by positivity)))).smul
    (contDiffAt_fst.sub hv)).contDiffWithinAt
theorem gaussianPhaseMap_norm_sq {d : ℕ} (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d)
    {L : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ gaussianFrequencyK η) :
    Real.pi * ‖Real.sqrt L • gaussianPhaseMap (W, η)‖ ^ 2 =
      L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 := by
  have hs : 0 ≤ gaussianFrequencyK η / (2 * Real.pi) := div_nonneg hη (by positivity)
  simp only [gaussianPhaseMap, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hL, Real.sq_sqrt hs]
  field_simp
theorem gaussianPhaseMap_exponential {d : ℕ} (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d)
    {L : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ gaussianFrequencyK η) :
    standardGaussian (Real.sqrt L • gaussianPhaseMap (W, η)) =
      Complex.exp (-(L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)) := by
  unfold standardGaussian
  congr 1
  rw [neg_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, gaussianPhaseMap_norm_sq W η hL hη]
theorem gaussianPhaseMap_inverse_exponential {d : ℕ} (W : TransverseSpace d)
    (η : OAI.Analysis.Calculus.Current.SpatialSpace d) {L : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ gaussianFrequencyK η) :
    inverseStandardGaussian (Real.sqrt L • gaussianPhaseMap (W, η)) =
      Complex.exp ((L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)) := by
  unfold inverseStandardGaussian
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, gaussianPhaseMap_norm_sq W η hL hη]
theorem contDiffOn_sourceGaussian {d : ℕ} (W : TransverseSpace d) {L : ℝ} (hL : 0 ≤ L) :
    ContDiffOn ℝ ∞ (fun ξ : OAI.Analysis.Calculus.Current.SpatialSpace d => Complex.exp
      (-(L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ)))
      {ξ | 0 < gaussianFrequencyK ξ} := by
  have hp : ContDiffOn ℝ ∞ (fun ξ : OAI.Analysis.Calculus.Current.SpatialSpace d => gaussianPhaseMap (W, ξ))
      {ξ | 0 < gaussianFrequencyK ξ} :=
    contDiffOn_gaussianPhaseMap.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)
  apply (contDiff_standardGaussian.comp_contDiffOn (hp.const_smul (Real.sqrt L))).congr
  intro ξ hξ
  exact (gaussianPhaseMap_exponential W ξ hL hξ.le).symm
theorem contDiffOn_sourceInverseGaussian {d : ℕ} (W : TransverseSpace d) {L : ℝ} (hL : 0 ≤ L) :
    ContDiffOn ℝ ∞ (fun ξ : OAI.Analysis.Calculus.Current.SpatialSpace d => Complex.exp
      ((L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ)))
      {ξ | 0 < gaussianFrequencyK ξ} := by
  have hp : ContDiffOn ℝ ∞ (fun ξ : OAI.Analysis.Calculus.Current.SpatialSpace d => gaussianPhaseMap (W, ξ))
      {ξ | 0 < gaussianFrequencyK ξ} :=
    contDiffOn_gaussianPhaseMap.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)
  apply (contDiff_inverseStandardGaussian.comp_contDiffOn (hp.const_smul (Real.sqrt L))).congr
  intro ξ hξ
  exact (gaussianPhaseMap_inverse_exponential W ξ hL hξ.le).symm
theorem uniform_gaussian_phase_jets {d : ℕ} {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hS : IsCompact S) (hSpos : ∀ η ∈ S, 0 < gaussianFrequencyK η)
    (w₀ : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ w₀ →
      ∀ η ∈ S, ∀ L : ℝ, 1 ≤ L → ∀ n ≤ N,
      ‖iteratedFDeriv ℝ n (fun ξ => Complex.exp
        (-(L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ))) η‖ ≤
        C * L ^ ((n : ℝ) / 2) := by
  have hU : IsOpen {p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK p.2} :=
    isOpen_lt continuous_const (continuous_gaussianFrequencyK.comp continuous_snd)
  obtain ⟨C, hC, hc⟩ := uniform_local_gaussian_jets
    (isCompact_closedBall (0 : TransverseSpace d) w₀) hS hU
    (fun p hp => hSpos p.2 hp.2) contDiffOn_gaussianPhaseMap N
  refine ⟨C, hC, ?_⟩
  intro W hW η hη L hL n hn
  have hs : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have hb := hc W (by simpa using hW) η hη (Real.sqrt L) hs n hn
  rw [sqrt_pow_eq_half_rpow (by linarith)] at hb
  have hneigh : ∀ᶠ ξ in 𝓝 η, 0 < gaussianFrequencyK ξ :=
    (isOpen_lt continuous_const continuous_gaussianFrequencyK).mem_nhds (hSpos η hη)
  have he : (fun ξ => standardGaussian (Real.sqrt L • gaussianPhaseMap (W, ξ))) =ᶠ[𝓝 η]
      (fun ξ => Complex.exp (-(L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ))) := by
    filter_upwards [hneigh] with ξ hξ
    exact gaussianPhaseMap_exponential W ξ (by linarith) hξ.le
  rwa [(he.iteratedFDeriv ℝ n).self_of_nhds] at hb
theorem uniform_inverse_gaussian_phase_jets {d : ℕ} {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hS : IsCompact S) (hSpos : ∀ η ∈ S, 0 < gaussianFrequencyK η)
    (w₀ R : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ w₀ →
      ∀ η ∈ S, ∀ L : ℝ, 1 ≤ L → Real.sqrt L * ‖W - gaussianVelocity η‖ ≤ R →
      ∀ n ≤ N,
      ‖iteratedFDeriv ℝ n (fun ξ => Complex.exp
        ((L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ))) η‖ ≤
        C * L ^ ((n : ℝ) / 2) := by
  obtain ⟨A, hA⟩ := hS.exists_bound_of_continuousOn continuous_gaussianFrequencyK.continuousOn
  have hU : IsOpen {p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK p.2} :=
    isOpen_lt continuous_const (continuous_gaussianFrequencyK.comp continuous_snd)
  obtain ⟨C, hC, hc⟩ := uniform_local_inverse_gaussian_jets
    (isCompact_closedBall (0 : TransverseSpace d) w₀) hS hU
    (fun p hp => hSpos p.2 hp.2) contDiffOn_gaussianPhaseMap N
    (Real.sqrt (A / (2 * Real.pi)) * R)
  refine ⟨C, hC, ?_⟩
  intro W hW η hη L hL hR n hn
  have hs : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have hkA : gaussianFrequencyK η ≤ A := (le_abs_self _).trans (hA η hη)
  have hbR : ‖Real.sqrt L • gaussianPhaseMap (W, η)‖ ≤ Real.sqrt (A / (2 * Real.pi)) * R := by
    simp only [gaussianPhaseMap, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ = Real.sqrt (gaussianFrequencyK η / (2 * Real.pi)) *
          (Real.sqrt L * ‖W - gaussianVelocity η‖) := by ring
      _ ≤ Real.sqrt (A / (2 * Real.pi)) * (Real.sqrt L * ‖W - gaussianVelocity η‖) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
          (div_le_div_of_nonneg_right hkA (by positivity))) (by positivity)
      _ ≤ Real.sqrt (A / (2 * Real.pi)) * R :=
        mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _)
  have hb := hc W (by simpa using hW) η hη (Real.sqrt L) hs hbR n hn
  rw [sqrt_pow_eq_half_rpow (by linarith)] at hb
  have hneigh : ∀ᶠ ξ in 𝓝 η, 0 < gaussianFrequencyK ξ :=
    (isOpen_lt continuous_const continuous_gaussianFrequencyK).mem_nhds (hSpos η hη)
  have he : (fun ξ => inverseStandardGaussian (Real.sqrt L • gaussianPhaseMap (W, ξ))) =ᶠ[𝓝 η]
      (fun ξ => Complex.exp ((L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ))) := by
    filter_upwards [hneigh] with ξ hξ
    exact gaussianPhaseMap_inverse_exponential W ξ (by linarith) hξ.le
  rwa [(he.iteratedFDeriv ℝ n).self_of_nhds] at hb
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.ScaledSymbol ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter
open scoped ContDiff Topology
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem bounded_outer_scaled_composition {χ : F → G} (hχ : ContDiff ℝ ∞ χ)
    {C : ℝ} {N : ℕ} (hC : ∀ j ≤ N, ∀ y, ‖iteratedFDeriv ℝ j χ y‖ ≤ C)
    {ψ : E → F} (hψ : ContDiff ℝ ∞ ψ) {B scale : ℝ} (hB : 1 ≤ B) (hs : 1 ≤ scale)
    (x : E) {n : ℕ} (hn : n ≤ N)
    (hb : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j ψ x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y => χ (scale • ψ y)) x‖ ≤
      (n.factorial : ℝ) * C * B ^ n * scale ^ n := by
  have hh := norm_iteratedFDeriv_comp_le hχ (hψ.const_smul scale) (by exact_mod_cast (le_top : _ ≤ (⊤ : ℕ∞))) x
    (fun j hj => hC j (hj.trans hn) _) (D := B * scale) (fun j hj hjn => ?_)
  · simpa only [Function.comp_def, mul_pow, mul_assoc] using hh
  · change ‖iteratedFDeriv ℝ j (scale • ψ) x‖ ≤ (B * scale) ^ j
    rw [iteratedFDeriv_const_smul_apply (hψ.of_le (by exact_mod_cast (le_top : _ ≤ (⊤ : ℕ∞)))).contDiffAt,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ scale)]
    calc
      _ ≤ scale * B := mul_le_mul_of_nonneg_left (hb j hj hjn) (by linarith)
      _ ≤ scale ^ j * B ^ j := mul_le_mul (le_self_pow₀ hs (by omega))
        (le_self_pow₀ hB (by omega)) (by linarith) (by positivity)
      _ = (B * scale) ^ j := by rw [mul_pow]; ring
theorem local_scaled_compact_symbol_jets [FiniteDimensional ℝ E]
    {χ : F → G} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    {ψ : E → F} {S U : Set E} (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U)
    (hψ : ContDiffOn ℝ ∞ ψ U) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ scale : ℝ, 1 ≤ scale → ∀ n ≤ N,
      ‖iteratedFDeriv ℝ n (fun y => χ (scale • ψ y)) x‖ ≤ C * scale ^ n := by
  obtain ⟨g, hg, he⟩ := exists_global_smooth_extension_near_compact hS hU hSU hψ
  obtain ⟨B₀, hB₀, hb⟩ := compact_smooth_jets_bound hg hS N
  let B := B₀ + 1
  have hB : 1 ≤ B := by dsimp [B]; linarith
  obtain ⟨A, hA, haK⟩ := compact_smooth_jets_bound hχ hcχ N
  have ha : ∀ j ≤ N, ∀ y, ‖iteratedFDeriv ℝ j χ y‖ ≤ A := fun j hj y => by
    by_cases hy : y ∈ tsupport χ
    · exact haK j hj y hy
    · have hz : iteratedFDeriv ℝ j χ y = 0 := by
        simpa [iteratedFDeriv_const_of_ne] using
          ((notMem_tsupport_iff_eventuallyEq.mp hy).iteratedFDeriv ℝ j).self_of_nhds
      rw [hz, norm_zero]; exact hA
  let c : ℕ → ℝ := fun n => (n.factorial : ℝ) * A * B ^ n
  have hc (n : ℕ) : 0 ≤ c n := by dsimp [c]; positivity
  refine ⟨∑ n ∈ Finset.range (N + 1), c n, Finset.sum_nonneg (fun n _ => hc n), ?_⟩
  intro x hx scale hs n hn
  have hbound := bounded_outer_scaled_composition hχ ha hg hB hs x hn
    (fun j _ hj => (hb j (hj.trans hn) x hx).trans (by dsimp [B]; linarith))
  have he' : (fun y => χ (scale • g y)) =ᶠ[𝓝 x] (fun y => χ (scale • ψ y)) := by
    filter_upwards [he x hx] with y hy
    rw [hy]
  rw [← (he'.iteratedFDeriv ℝ n).self_of_nhds]
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hc i) (Finset.mem_range.mpr (by omega)))
    (pow_nonneg (by linarith) n))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SymbolProduct ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem scaled_product_jets {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {A B scale : ℝ} (hA : 0 ≤ A) (_ : 0 ≤ B) (hs : 0 ≤ scale)
    (x : E) (n : ℕ)
    (hb_f : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ A * scale ^ j)
    (hb_g : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g x‖ ≤ B * scale ^ j) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ 2 ^ n * A * B * scale ^ n := by
  have hb := norm_iteratedFDeriv_mul_le hf hg x (n := n) (by exact_mod_cast (le_top : _ ≤ (⊤ : ℕ∞)))
  have hc : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := hb
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * scale ^ i) *
        (B * scale ^ (n - i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hb_f i hin) (Nat.cast_nonneg _))
        (hb_g _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B * scale ^ n) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [show (n.choose i : ℝ) * (A * scale ^ i) * (B * scale ^ (n - i)) =
        (n.choose i : ℝ) * (A * B * (scale ^ i * scale ^ (n - i))) by ring,
        ← pow_add, Nat.add_sub_of_le hin]
    _ = 2 ^ n * A * B * scale ^ n := by rw [← Finset.sum_mul, hc]; ring
theorem local_scaled_product_jets {f g : E → ℂ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {A B scale : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ scale)
    {x : E} (hx : x ∈ U) (n : ℕ)
    (hb_f : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ A * scale ^ j)
    (hb_g : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g x‖ ≤ B * scale ^ j) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ 2 ^ n * A * B * scale ^ n := by
  obtain ⟨f', hf', hef⟩ := exists_global_smooth_extension_near_compact
    (isCompact_singleton (x := x)) hU (singleton_subset_iff.mpr hx) hf
  obtain ⟨g', hg', heg⟩ := exists_global_smooth_extension_near_compact
    (isCompact_singleton (x := x)) hU (singleton_subset_iff.mpr hx) hg
  have hef' := hef x (mem_singleton x)
  have heg' := heg x (mem_singleton x)
  have hb := scaled_product_jets hf' hg' hA hB hs x n
    (fun j hj => by rw [(hef'.iteratedFDeriv ℝ j).self_of_nhds]; exact hb_f j hj)
    (fun j hj => by rw [(heg'.iteratedFDeriv ℝ j).self_of_nhds]; exact hb_g j hj)
  change ‖iteratedFDeriv ℝ n (f' * g') x‖ ≤ _ at hb
  rw [((hef'.mul heg').iteratedFDeriv ℝ n).self_of_nhds] at hb
  exact hb
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.AngularCutoff ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Metric
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current
public def radialAngularCutoff {d : ℕ} (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (scale : ℝ) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  ρ η * χ (scale • gaussianVelocity η)
theorem radialAngularCutoff_zero_near {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    (χ : TransverseSpace d → ℂ) (scale : ℝ) {η : OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hη : η ∉ tsupport ρ) : radialAngularCutoff ρ χ scale =ᶠ[𝓝 η] 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hη] with ξ hξ
  simp [radialAngularCutoff, hξ]
theorem contDiff_radialAngularCutoff {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (scale : ℝ) :
    ContDiff ℝ ∞ (radialAngularCutoff ρ χ scale) := by
  apply contDiff_iff_contDiffAt.mpr
  intro η
  by_cases hη : η ∈ tsupport ρ
  · have hU : IsOpen {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ} :=
      isOpen_lt continuous_const continuous_gaussianFrequencyK
    have hv := (contDiffOn_gaussianVelocity η (hpos η hη)).contDiffAt (hU.mem_nhds (hpos η hη))
    exact hρ.contDiffAt.mul (hχ.contDiffAt.comp η (hv.const_smul scale))
  · exact contDiffAt_const.congr_of_eventuallyEq (radialAngularCutoff_zero_near χ scale hη)
theorem radialAngularCutoff_jets {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ scale : ℝ, 1 ≤ scale → ∀ n ≤ N, ∀ η,
      ‖iteratedFDeriv ℝ n (radialAngularCutoff ρ χ scale) η‖ ≤ C * scale ^ n := by
  have hU : IsOpen {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ} :=
    isOpen_lt continuous_const continuous_gaussianFrequencyK
  obtain ⟨A, hA, haK⟩ := compact_smooth_jets_bound hρ hcρ N
  have ha : ∀ j ≤ N, ∀ y, ‖iteratedFDeriv ℝ j ρ y‖ ≤ A := fun j hj y => by
    by_cases hy : y ∈ tsupport ρ
    · exact haK j hj y hy
    · have hz : iteratedFDeriv ℝ j ρ y = 0 := by
        simpa [iteratedFDeriv_const_of_ne] using
          ((notMem_tsupport_iff_eventuallyEq.mp hy).iteratedFDeriv ℝ j).self_of_nhds
      rw [hz, norm_zero]; exact hA
  obtain ⟨B, hB, hb⟩ := local_scaled_compact_symbol_jets hχ hcχ hcρ hU hpos
    contDiffOn_gaussianVelocity N
  refine ⟨2 ^ N * A * B, by positivity, ?_⟩
  intro scale hs n hn η
  by_cases hη : η ∈ tsupport ρ
  · have hv : ContDiffOn ℝ ∞ (fun ξ => χ (scale • gaussianVelocity ξ))
        {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ} := by
      exact hχ.comp_contDiffOn (contDiffOn_gaussianVelocity.const_smul scale)
    have hh := local_scaled_product_jets hU hρ.contDiffOn hv hA hB (by linarith)
      (hpos η hη) n
      (fun j hj => (ha j (hj.trans hn) η).trans
        (le_mul_of_one_le_right hA (one_le_pow₀ hs)))
      (fun j hj => hb η hη scale hs j (hj.trans hn))
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn) hA) hB)
      (pow_nonneg (by linarith) n))
  · have he := (radialAngularCutoff_zero_near χ scale hη).iteratedFDeriv ℝ n
    rw [he.self_of_nhds]
    simp only [Pi.zero_apply, iteratedFDeriv_zero, norm_zero]
    positivity
theorem radialAngularCutoff_zero_near_large_velocity {d : ℕ}
    (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) {χ : TransverseSpace d → ℂ} {R scale : ℝ}
    (hχ : tsupport χ ⊆ closedBall 0 R) {η : OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hη : 0 < gaussianFrequencyK η) (hlarge : R < ‖scale • gaussianVelocity η‖) :
    radialAngularCutoff ρ χ scale =ᶠ[𝓝 η] 0 := by
  have hU : IsOpen {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ} :=
    isOpen_lt continuous_const continuous_gaussianFrequencyK
  have hv := ((contDiffOn_gaussianVelocity η hη).contDiffAt (hU.mem_nhds hη)).continuousAt
  have hh : ∀ᶠ ξ in 𝓝 η, R < ‖scale • gaussianVelocity ξ‖ :=
    (hv.const_smul scale).norm.eventually (Ioi_mem_nhds hlarge)
  filter_upwards [hh] with ξ hξ
  have hz : χ (scale • gaussianVelocity ξ) = 0 := by
    by_contra hn
    have hm := hχ (subset_closure (show scale • gaussianVelocity ξ ∈ Function.support χ from hn))
    have hm' : ‖scale • gaussianVelocity ξ‖ ≤ R := by simpa using hm
    exact (not_le.mpr hξ) hm'
  simp [radialAngularCutoff, hz]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.GaussianPrefactor ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current
public def gaussianB0 {d : ℕ} (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  (1 + inner ℝ (gaussianVelocity p.2) p.1 / 2) / Real.sqrt 2
public def gaussianB1 {d : ℕ} (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  (inner ℝ (Complex.I • gaussianVelocity p.2) p.1 / 2) / Real.sqrt 2
public def gaussianB {d : ℕ} (j : Fin 2) (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  if j = 0 then gaussianB0 p else gaussianB1 p
public def gaussianForwardAmplitude {d : ℕ} (j : Fin 2)
    (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  (gaussianB j p * (gaussianFrequencyK p.2) ^ ((d : ℝ) / 2) : ℝ)
public def gaussianInverseAmplitude {d : ℕ} (p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  ((gaussianB0 p)⁻¹ * (gaussianFrequencyK p.2) ^ (-(d : ℝ) / 2) : ℝ)
theorem contDiffAt_gaussianB0 {d : ℕ} {p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hp : 0 < gaussianFrequencyK p.2) : ContDiffAt ℝ ∞ gaussianB0 p := by
  have hU : IsOpen {η : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK η} :=
    isOpen_lt continuous_const continuous_gaussianFrequencyK
  have hv := ((contDiffOn_gaussianVelocity p.2 hp).contDiffAt (hU.mem_nhds hp)).comp p contDiffAt_snd
  exact (contDiffAt_const.add ((hv.inner ℝ contDiffAt_fst).div_const _)).div_const _
theorem contDiffAt_gaussianB1 {d : ℕ} {p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hp : 0 < gaussianFrequencyK p.2) : ContDiffAt ℝ ∞ gaussianB1 p := by
  have hU : IsOpen {η : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK η} :=
    isOpen_lt continuous_const continuous_gaussianFrequencyK
  have hv := ((contDiffOn_gaussianVelocity p.2 hp).contDiffAt (hU.mem_nhds hp)).comp p contDiffAt_snd
  exact (((hv.const_smul Complex.I).inner ℝ contDiffAt_fst).div_const _).div_const _
theorem contDiffAt_gaussianB {d : ℕ} (j : Fin 2) {p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hp : 0 < gaussianFrequencyK p.2) : ContDiffAt ℝ ∞ (gaussianB j) p := by
  by_cases hj : j = 0
  · have he : gaussianB (d := d) j = gaussianB0 := by ext q; simp [gaussianB, hj]
    rw [he]
    exact contDiffAt_gaussianB0 hp
  · have he : gaussianB (d := d) j = gaussianB1 := by ext q; simp [gaussianB, hj]
    rw [he]
    exact contDiffAt_gaussianB1 hp
theorem gaussianB0_pos_of_small {d : ℕ} {W : TransverseSpace d} {η : OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hW : ‖W‖ ≤ 1) (hv : ‖gaussianVelocity η‖ ≤ 1) : 0 < gaussianB0 (W, η) := by
  have hi := neg_le_of_abs_le (abs_real_inner_le_norm (gaussianVelocity η) W)
  have hn : ‖gaussianVelocity η‖ * ‖W‖ ≤ 1 :=
    (mul_le_mul hv hW (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
  apply div_pos _ (Real.sqrt_pos.2 (by norm_num))
  dsimp at hi ⊢
  linarith
theorem contDiffOn_gaussianForwardAmplitude {d : ℕ} (j : Fin 2) :
    ContDiffOn ℝ ∞ (gaussianForwardAmplitude (d := d) j)
      {p | 0 < gaussianFrequencyK p.2} := by
  intro p hp
  have hk := (contDiffAt_gaussianFrequencyK (gaussianFrequencyK_ne_zero_frequency hp)).comp p contDiffAt_snd
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p
    ((contDiffAt_gaussianB j hp).mul (hk.rpow_const_of_ne hp.ne'))).contDiffWithinAt
theorem contDiffOn_gaussianInverseAmplitude {d : ℕ} :
    ContDiffOn ℝ ∞ (gaussianInverseAmplitude (d := d))
      {p | 0 < gaussianFrequencyK p.2 ∧ 0 < gaussianB0 p} := by
  intro p hp
  have hk := (contDiffAt_gaussianFrequencyK (gaussianFrequencyK_ne_zero_frequency hp.1)).comp p contDiffAt_snd
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p
    (((contDiffAt_gaussianB0 hp.1).inv hp.2.ne').mul (hk.rpow_const_of_ne hp.1.ne'))).contDiffWithinAt
theorem compact_local_family_spatial_jets
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P × E → F} {K : Set P} {S : Set E} {U : Set (P × E)}
    (hK : IsCompact K) (hS : IsCompact S) (hU : IsOpen U) (hKU : K ×ˢ S ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ x ∈ S, ∀ n ≤ N,
      ‖iteratedFDeriv ℝ n (fun y => f (p, y)) x‖ ≤ C := by
  obtain ⟨g, hg, he⟩ := exists_global_smooth_extension_near_compact (hK.prod hS) hU hKU hf
  obtain ⟨C, hC, hc⟩ := compact_family_spatial_jets hg hK hS N
  refine ⟨C, by linarith, ?_⟩
  intro p hp x hx n hn
  have he' : (fun y => g (p, y)) =ᶠ[𝓝 x] (fun y => f (p, y)) :=
    (he (p, x) ⟨hp, hx⟩).comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  rw [← (he'.iteratedFDeriv ℝ n).self_of_nhds]
  exact hc p hp x hx n hn
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.ForwardSymbol ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Metric
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current
public def gaussianForwardCore {d : ℕ} (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (L : ℝ) (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  radialAngularCutoff ρ χ (Real.sqrt L) η *
    (gaussianForwardAmplitude j (W, η) * Complex.exp
      (-(L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)))
theorem gaussianForwardCore_zero_near {d : ℕ} (j : Fin 2) {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    (χ : TransverseSpace d → ℂ) (L : ℝ) (W : TransverseSpace d) {η : OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hη : η ∉ tsupport ρ) : gaussianForwardCore j ρ χ L W =ᶠ[𝓝 η] 0 := by
  filter_upwards [radialAngularCutoff_zero_near χ (Real.sqrt L) hη] with ξ hξ
  simp [gaussianForwardCore, hξ]
theorem contDiff_gaussianForwardCore {d : ℕ} (j : Fin 2) {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) {L : ℝ} (hL : 0 ≤ L)
    (W : TransverseSpace d) : ContDiff ℝ ∞ (gaussianForwardCore j ρ χ L W) := by
  have hU : IsOpen {η : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK η} :=
    isOpen_lt continuous_const continuous_gaussianFrequencyK
  have ha : ContDiffOn ℝ ∞ (fun η => gaussianForwardAmplitude j (W, η))
      {η : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK η} :=
    (contDiffOn_gaussianForwardAmplitude j).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)
  apply contDiff_iff_contDiffAt.mpr
  intro η
  by_cases hη : η ∈ tsupport ρ
  · exact (contDiff_radialAngularCutoff hρ hχ hpos _).contDiffAt.mul
      ((ha.mul (contDiffOn_sourceGaussian W hL) η (hpos η hη)).contDiffAt (hU.mem_nhds (hpos η hη)))
  · exact contDiffAt_const.congr_of_eventuallyEq (gaussianForwardCore_zero_near j χ L W hη)
theorem gaussianForwardCore_jets {d : ℕ} (j : Fin 2) {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ w₀ →
      ∀ L : ℝ, 1 ≤ L → ∀ n ≤ N, ∀ η,
      ‖iteratedFDeriv ℝ n (gaussianForwardCore j ρ χ L W) η‖ ≤ C * L ^ ((n : ℝ) / 2) := by
  have hU : IsOpen {p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK p.2} :=
    isOpen_lt continuous_const (continuous_gaussianFrequencyK.comp continuous_snd)
  have hV : IsOpen {η : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK η} :=
    isOpen_lt continuous_const continuous_gaussianFrequencyK
  obtain ⟨A, hA, ha⟩ := compact_local_family_spatial_jets
    (isCompact_closedBall (0 : TransverseSpace d) w₀) hcρ hU
    (fun p hp => hpos p.2 hp.2) (contDiffOn_gaussianForwardAmplitude j) N
  obtain ⟨B, hB, hb⟩ := uniform_gaussian_phase_jets hcρ hpos w₀ N
  obtain ⟨D, hD, hd⟩ := radialAngularCutoff_jets hρ hcρ hχ hcχ hpos N
  let E := 2 ^ N * A * B
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨2 ^ N * D * E, by positivity, ?_⟩
  intro W hW L hL n hn η
  have hs : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have hL0 : 0 ≤ L := by linarith
  by_cases hη : η ∈ tsupport ρ
  · have ha' : ContDiffOn ℝ ∞ (fun ξ => gaussianForwardAmplitude j (W, ξ))
        {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ} :=
      (contDiffOn_gaussianForwardAmplitude j).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)
    let f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ := fun ξ => gaussianForwardAmplitude j (W, ξ) * Complex.exp
      (-(L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ))
    have hf : ContDiffOn ℝ ∞ f {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ} :=
      ha'.mul (contDiffOn_sourceGaussian W hL0)
    have hfb : ∀ q ≤ n, ‖iteratedFDeriv ℝ q f η‖ ≤ E * Real.sqrt L ^ q := by
      intro q hq
      have hbg : ∀ i ≤ q, ‖iteratedFDeriv ℝ i (fun ξ : OAI.Analysis.Calculus.Current.SpatialSpace d => Complex.exp
          (-(L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ))) η‖ ≤
          B * Real.sqrt L ^ i := by
        intro i hi
        rw [sqrt_pow_eq_half_rpow hL0]
        exact hb W hW η hη L hL i ((hi.trans hq).trans hn)
      have hh := local_scaled_product_jets hV ha' (contDiffOn_sourceGaussian W hL0)
        hA hB (Real.sqrt_nonneg L) (hpos η hη) q
        (fun i hi => (ha W (by simpa using hW) η hη i ((hi.trans hq).trans hn)).trans
          (le_mul_of_one_le_right hA (one_le_pow₀ hs)))
        hbg
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hq.trans hn)) hA) hB)
        (pow_nonneg (Real.sqrt_nonneg L) q))
    have hh := local_scaled_product_jets hV
      (contDiff_radialAngularCutoff hρ hχ hpos _).contDiffOn hf hD hE (Real.sqrt_nonneg L)
      (hpos η hη) n (fun i hi => hd _ hs i (hi.trans hn) η) hfb
    have hh' := hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn) hD) hE)
      (pow_nonneg (Real.sqrt_nonneg L) n))
    have he : (fun ξ => radialAngularCutoff ρ χ (Real.sqrt L) ξ * f ξ) =
        gaussianForwardCore j ρ χ L W := by
      funext ξ
      rfl
    rw [he, sqrt_pow_eq_half_rpow hL0] at hh'
    exact hh'
  · rw [((gaussianForwardCore_zero_near j χ L W hη).iteratedFDeriv ℝ n).self_of_nhds]
    simp only [Pi.zero_apply, iteratedFDeriv_zero, norm_zero]
    positivity
public def gaussianForwardSymbol {d : ℕ} (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (h L : ℝ) (W : TransverseSpace d) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  ((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) • gaussianForwardCore j ρ χ L W
theorem gaussianForwardSymbol_jets {d : ℕ} (j : Fin 2) {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ w₀ →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L → ∀ n ≤ N, ∀ η,
      ‖iteratedFDeriv ℝ n (gaussianForwardSymbol j ρ χ h L W) η‖ ≤
        C * (h ^ d)⁻¹ * L ^ (((n : ℝ) - d) / 2) := by
  obtain ⟨C, hC, hc⟩ := gaussianForwardCore_jets j hρ hcρ hχ hcχ hpos w₀ N
  refine ⟨C, hC, ?_⟩
  intro W hW h hh L hL n hn η
  have hL0 : 0 ≤ L := by linarith
  have hfac : 0 ≤ (h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2) := by positivity
  have he : L ^ (-(d : ℝ) / 2) * L ^ ((n : ℝ) / 2) =
      L ^ (((n : ℝ) - d) / 2) := by
    rw [← Real.rpow_add (by linarith : 0 < L)]
    congr 1
    ring
  unfold gaussianForwardSymbol
  rw [iteratedFDeriv_const_smul_apply
    ((contDiff_gaussianForwardCore j hρ hχ hpos hL0 W).of_le (by exact_mod_cast (le_top : _ ≤ (⊤ : ℕ∞)))).contDiffAt,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hfac]
  calc
    _ ≤ ((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) * (C * L ^ ((n : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (hc W hW L hL n hn η) hfac
    _ = C * (h ^ d)⁻¹ * L ^ (((n : ℝ) - d) / 2) := by
      rw [show ((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) * (C * L ^ ((n : ℝ) / 2)) =
        C * (h ^ d)⁻¹ * (L ^ (-(d : ℝ) / 2) * L ^ ((n : ℝ) / 2)) by ring, he]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.TorusL2 ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory
open scoped ComplexConjugate ContDiff
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public def torusFiniteWave {D : Type*} [Fintype D] (s : Finset (D → ℤ)) (a : (D → ℤ) → ℂ) :
    C(UnitAddTorus D, ℂ) := ∑ k ∈ s, a k • UnitAddTorus.mFourier k
theorem integral_sq_torusFiniteWave {D : Type*} [Fintype D]
    (s : Finset (D → ℤ)) (a : (D → ℤ) → ℂ) :
    (∫ x, ‖torusFiniteWave s a x‖ ^ 2) = ∑ k ∈ s, ‖a k‖ ^ 2 := by
  let f := torusFiniteWave s a
  have hf : Integrable (fun x => f x * conj (f x)) := by
    exact (f.continuous.mul f.continuous.star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : inner ℂ (ContinuousMap.toLp 2 volume ℂ f) (ContinuousMap.toLp 2 volume ℂ f) =
      ∑ k ∈ s, conj (a k) * a k := by
    simpa only [f, torusFiniteWave, map_sum, map_smul] using
      UnitAddTorus.orthonormal_mFourier.inner_sum a a s
  rw [ContinuousMap.inner_toLp] at he
  have hr := congrArg (RCLike.re : ℂ → ℝ) he
  rw [← integral_re hf] at hr
  have hre (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simpa only [Complex.mul_conj, Complex.ofReal_re, RCLike.re_to_complex, map_sum,
    Complex.normSq_eq_norm_sq, hre] using hr
theorem torusFiniteMultiplier_L2 {D : Type*} [Fintype D]
    (s : Finset (D → ℤ)) (a b : (D → ℤ) → ℂ) {B : ℝ} (_ : 0 ≤ B)
    (hb : ∀ k ∈ s, ‖b k‖ ≤ B) :
    (∫ x, ‖torusFiniteWave s (fun k => b k * a k) x‖ ^ 2) ≤
      B ^ 2 * ∫ x, ‖torusFiniteWave s a x‖ ^ 2 := by
  rw [integral_sq_torusFiniteWave, integral_sq_torusFiniteWave, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb k hk) 2) (sq_nonneg _)
theorem gaussianForwardSymbol_sup {d : ℕ} (j : Fin 2)
    {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {χ : TransverseSpace d → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ w₀ →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L → ∀ η,
        ‖gaussianForwardSymbol j ρ χ h L W η‖ ≤
          C * (h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2) := by
  obtain ⟨C, hC, hc⟩ := gaussianForwardSymbol_jets j hρ hcρ hχ hcχ hpos w₀ 0
  refine ⟨C, hC, ?_⟩
  intro W hW h hh L hL η
  simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, zero_sub] using
    hc W hW h hh L hL 0 (le_refl 0) η
theorem gaussianTorus_L2 {d : ℕ} (j : Fin 2)
    {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {χ : TransverseSpace d → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ w₀ →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L →
      ∀ (s : Finset (Option (Fin d) → ℤ)) (a : (Option (Fin d) → ℤ) → ℂ)
        (η : (Option (Fin d) → ℤ) → OAI.Analysis.Calculus.Current.SpatialSpace d),
      (∫ x, ‖torusFiniteWave s (fun k => gaussianForwardSymbol j ρ χ h L W (η k) * a k) x‖ ^ 2) ≤
        (C * (h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) ^ 2 *
          ∫ x, ‖torusFiniteWave s a x‖ ^ 2 := by
  obtain ⟨C, hC, hc⟩ := gaussianForwardSymbol_sup j hρ hcρ hχ hcχ hpos w₀
  refine ⟨C, hC, ?_⟩
  intro W hW h hh L hL s a η
  exact torusFiniteMultiplier_L2 s a _ (by positivity) (fun k _ => hc W hW h hh L hL (η k))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SpatialL2 ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current _root_.MeasureTheory Set
open scoped ComplexConjugate
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public def torusIndexedWave {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (a : ι → ℂ) : C(UnitAddTorus D, ℂ) :=
  ∑ i, a i • UnitAddTorus.mFourier (m i)
theorem integral_sq_torusIndexedWave {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (hm : Function.Injective m) (a : ι → ℂ) :
    (∫ x, ‖torusIndexedWave m a x‖ ^ 2) = ∑ i, ‖a i‖ ^ 2 := by
  let f := torusIndexedWave m a
  have hf : Integrable (fun x => f x * conj (f x)) :=
    (f.continuous.mul f.continuous.star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : inner ℂ (ContinuousMap.toLp 2 volume ℂ f) (ContinuousMap.toLp 2 volume ℂ f) =
      ∑ i, conj (a i) * a i := by
    have ho := UnitAddTorus.orthonormal_mFourier.comp m hm
    simpa only [f, torusIndexedWave, map_sum, map_smul, Function.comp_apply] using!
      ho.inner_sum a a Finset.univ
  rw [ContinuousMap.inner_toLp] at he
  have hr := congrArg (RCLike.re : ℂ → ℝ) he
  rw [← integral_re hf] at hr
  have hre (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simpa only [Complex.mul_conj, Complex.ofReal_re, RCLike.re_to_complex, map_sum,
    Complex.normSq_eq_norm_sq, hre] using hr
theorem mFourier_coe_eq_exp {D : Type*} [Fintype D] (m : D → ℤ) (x : D → ℝ) :
    UnitAddTorus.mFourier m (fun i => (x i : UnitAddCircle)) =
      Complex.exp (((2 * Real.pi * ∑ i, (m i : ℝ) * x i : ℝ) : ℂ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
    Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring
public def spatialFromCoordinates {d : ℕ} (x : Option (Fin d) → ℝ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm x
theorem spatialFromCoordinates_eq_sum {d : ℕ} (x : Option (Fin d) → ℝ) :
    spatialFromCoordinates x = ∑ i, x i • EuclideanSpace.single i 1 := by
  ext j
  cases j with
  | none => simp [spatialFromCoordinates]
  | some j => simp [spatialFromCoordinates, Pi.single_apply]
theorem planeWave_spatialCoordinates {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ξ : OAI.Analysis.Calculus.Current.SpatialSpace d) (m : Option (Fin d) → ℤ)
    (hm : ∀ i, inner ℝ ξ (R (EuclideanSpace.single i 1)) = (m i : ℝ) / 100)
    (x : Option (Fin d) → ℝ) :
    planeWave ξ ((100 : ℝ) • R (spatialFromCoordinates x)) =
      UnitAddTorus.mFourier m (fun i => (x i : UnitAddCircle)) := by
  have hi : inner ℝ ((100 : ℝ) • R (spatialFromCoordinates x)) ξ = ∑ i, (m i : ℝ) * x i := by
    rw [real_inner_comm, inner_smul_right, spatialFromCoordinates_eq_sum, map_sum, inner_sum]
    simp only [map_smul, inner_smul_right, hm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [planeWave, hi, mFourier_coe_eq_exp]
theorem finiteWave_spatialCoordinates {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d)
    (m : ι → Option (Fin d) → ℤ) (a : ι → ℂ)
    (hm : ∀ j i, inner ℝ (ξ j) (R (EuclideanSpace.single i 1)) = (m j i : ℝ) / 100)
    (x : Option (Fin d) → ℝ) :
    finiteWave ξ a ((100 : ℝ) • R (spatialFromCoordinates x)) =
      torusIndexedWave m a (fun i => (x i : UnitAddCircle)) := by
  simp only [finiteWave, torusIndexedWave, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [planeWave_spatialCoordinates R (ξ j) (m j) (hm j)]
theorem integral_sq_spatialCoordinates {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d)
    (m : ι → Option (Fin d) → ℤ) (hinj : Function.Injective m) (a : ι → ℂ)
    (hm : ∀ j i, inner ℝ (ξ j) (R (EuclideanSpace.single i 1)) = (m j i : ℝ) / 100) :
    (∫ x in {x : Option (Fin d) → ℝ | ∀ i, x i ∈ Ioc 0 1},
      ‖finiteWave ξ a ((100 : ℝ) • R (spatialFromCoordinates x))‖ ^ 2) = ∑ i, ‖a i‖ ^ 2 := by
  rw [← integral_sq_torusIndexedWave m hinj a,
    UnitAddTorus.integral_preimage (fun x => ‖torusIndexedWave m a x‖ ^ 2) (fun _ => 0)]
  simp only [zero_add]
  apply setIntegral_congr_fun (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
  intro x _
  dsimp only
  rw [finiteWave_spatialCoordinates R ξ m a hm]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.FiniteFourier ===
section
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory OAI.Analysis.PDE.Concentration
open scoped ComplexConjugate
local instance finiteFourierCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance finiteFourierCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance finiteFourierCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem mFourierCoeff_torusIndexedWave {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (a : ι → ℂ) (k : D → ℤ) :
    UnitAddTorus.mFourierCoeff (OAI.Analysis.PDE.Concentration.torusIndexedWave m a) k =
      ∑ i, if m i = k then a i else 0 := by
  classical
  have hi : UnitAddTorus.mFourierCoeff (OAI.Analysis.PDE.Concentration.torusIndexedWave m a) k =
      inner ℂ (UnitAddTorus.mFourierLp 2 k)
        (ContinuousMap.toLp 2 volume ℂ (OAI.Analysis.PDE.Concentration.torusIndexedWave m a)) := by
    rw [ContinuousMap.inner_toLp]
    simp only [UnitAddTorus.mFourierCoeff, ← UnitAddTorus.mFourier_neg, smul_eq_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  rw [hi]
  simp only [OAI.Analysis.PDE.Concentration.torusIndexedWave, map_sum, map_smul, inner_sum, inner_smul_right]
  apply Finset.sum_congr rfl
  intro i hi
  rw [orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier]
  by_cases he : m i = k
  · simp [he]
  · simp [he, Ne.symm he]
theorem mFourierCoeff_torusIndexedWave_at {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (hm : Function.Injective m) (a : ι → ℂ) (i : ι) :
    UnitAddTorus.mFourierCoeff (OAI.Analysis.PDE.Concentration.torusIndexedWave m a) (m i) = a i := by
  classical
  rw [mFourierCoeff_torusIndexedWave]
  simp [hm.eq_iff]
theorem mFourierCoeff_torusIndexedWave_off {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (a : ι → ℂ) (k : D → ℤ) (hk : k ∉ Set.range m) :
    UnitAddTorus.mFourierCoeff (OAI.Analysis.PDE.Concentration.torusIndexedWave m a) k = 0 := by
  rw [mFourierCoeff_torusIndexedWave]
  apply Finset.sum_eq_zero
  intro i hi
  exact if_neg (fun h => hk ⟨i, h⟩)
theorem periodicHalfWave_torusIndexedWave {n : ℕ} {ι : Type*} [Fintype ι]
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h t : ℝ)
    (m : ι → Fin n → ℤ) (hm : Function.Injective m) (a : ι → ℂ)
    (x : UnitAddTorus (Fin n)) :
    periodicHalfWave φ h t (OAI.Analysis.PDE.Concentration.torusIndexedWave m a) x =
      ∑ i, periodicSymbol φ h t (m i) * a i * UnitAddTorus.mFourier (m i) x := by
  classical
  unfold periodicHalfWave
  rw [tsum_eq_sum (s := Finset.univ.image m)]
  · rw [Finset.sum_image (fun i _ j _ hij => hm hij)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mFourierCoeff_torusIndexedWave_at m hm]
  · intro k hk
    have hoff : k ∉ Set.range m := by simpa using hk
    rw [mFourierCoeff_torusIndexedWave_off m a k hoff]
    simp
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Smoothing ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current Set
open scoped ContDiff
theorem kernelProfile_eq_inv_pow (d : ℕ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.kernelProfile d x = ((1 + ‖x‖ ^ 2) ^ (d + 3))⁻¹ := by
  unfold OAI.Analysis.Calculus.Current.kernelProfile
  have he : -(2 * ((d : ℝ) + 1) + 4) / 2 = -((d + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [he, Real.rpow_neg (by positivity), Real.rpow_natCast]
theorem finite_order_kernel_le_smoothing {d : ℕ} {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hS : IsCompact S) {b : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    (hb : ContDiff ℝ (2 * (d + 3) : ℕ) b) (hs : tsupport b ⊆ S)
    {B : ℝ} (hB : 0 ≤ B)
    (hderiv : ∀ j ≤ 2 * (d + 3), ∀ x, ‖iteratedFDeriv ℝ j b x‖ ≤ B)
    {h : ℝ} (hh : 0 < h) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖scaledInverseKernel b h x‖ ≤
      ((2 ^ (2 * (d + 3)) * (1 + 2 ^ (2 * (d + 3)) * (2 * (d + 3) + 1)) *
        volume.real S) / OAI.Analysis.Calculus.Current.kernelConstant d) * B * OAI.Analysis.Calculus.Current.smoothingKernel d h x := by
  have hbound := finite_order_scaled_kernel_bracket hS hb hs hB hderiv hh x
  have he : (1 + ‖h⁻¹ • x‖ ^ 2) ^ (-((d + 3 : ℕ) : ℝ)) =
      OAI.Analysis.Calculus.Current.kernelProfile d (h⁻¹ • x) := by
    rw [kernelProfile_eq_inv_pow, Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [he] at hbound
  simp only [OAI.Analysis.Calculus.Current.SpatialSpace, finrank_euclideanSpace, Fintype.card_option, Fintype.card_fin] at hbound
  convert hbound using 1
  unfold OAI.Analysis.Calculus.Current.smoothingKernel
  field_simp [ne_of_gt (OAI.Analysis.Calculus.Current.kernelConstant_pos d)]
  push_cast
  ring
theorem one_add_norm_sq_le_of_dist_le_one {E : Type*} [SeminormedAddCommGroup E]
    {x y : E} (hxy : ‖x - y‖ ≤ 1) :
    1 + ‖x‖ ^ 2 ≤ 3 * (1 + ‖y‖ ^ 2) := by
  have hn : ‖x‖ ≤ ‖y‖ + 1 := by
    have ht := norm_add_le (x - y) y
    simpa only [sub_add_cancel] using ht.trans (by linarith)
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  nlinarith [sq_nonneg (‖y‖ - 1)]
theorem kernelProfile_comparable {d : ℕ} {x y : OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hxy : ‖x - y‖ ≤ 1) :
    OAI.Analysis.Calculus.Current.kernelProfile d x ≤ 3 ^ (d + 3) * OAI.Analysis.Calculus.Current.kernelProfile d y := by
  rw [kernelProfile_eq_inv_pow, kernelProfile_eq_inv_pow]
  have h := one_add_norm_sq_le_of_dist_le_one
    (x := y) (y := x) (by simpa only [norm_sub_rev] using hxy)
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖y‖ ^ 2) h (d + 3)
  rw [mul_pow] at hp
  rw [← one_div, ← div_eq_mul_inv]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa using hp)
theorem smoothingKernel_comparable {d : ℕ} {h : ℝ} (hh : 0 < h)
    {x y : OAI.Analysis.Calculus.Current.SpatialSpace d} (hxy : ‖x - y‖ ≤ h) :
    OAI.Analysis.Calculus.Current.smoothingKernel d h x ≤ 3 ^ (d + 3) * OAI.Analysis.Calculus.Current.smoothingKernel d h y := by
  have hscaled : ‖h⁻¹ • x - h⁻¹ • y‖ ≤ 1 := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    exact (inv_mul_le_iff₀ hh).2 (by simpa using hxy)
  have hp := mul_le_mul_of_nonneg_left (kernelProfile_comparable hscaled)
    (mul_nonneg (OAI.Analysis.Calculus.Current.kernelConstant_pos d).le (inv_nonneg.mpr (pow_nonneg hh.le (d + 1))))
  simpa only [OAI.Analysis.Calculus.Current.smoothingKernel, mul_assoc, mul_left_comm, mul_comm] using hp
theorem weighted_integral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {J f : α → ℝ} (hJ : ∀ x, 0 ≤ J x) (hiJ : Integrable J μ)
    (hmass : ∫ x, J x ∂μ = 1)
    (hif : Integrable (fun x => J x * f x) μ)
    (hif2 : Integrable (fun x => J x * (f x) ^ 2) μ) :
    (∫ x, J x * f x ∂μ) ^ 2 ≤ ∫ x, J x * (f x) ^ 2 ∂μ := by
  let m := ∫ x, J x * f x ∂μ
  have he (x : α) : J x * (f x - m) ^ 2 =
      J x * (f x) ^ 2 - (2 * m) * (J x * f x) + m ^ 2 * J x := by ring
  have hn : 0 ≤ ∫ x, J x * (f x - m) ^ 2 ∂μ :=
    integral_nonneg fun x => mul_nonneg (hJ x) (sq_nonneg _)
  simp_rw [he] at hn
  have hadd := integral_add (hif2.sub (hif.const_mul (2 * m))) (hiJ.const_mul (m ^ 2))
  have hsub := integral_sub hif2 (hif.const_mul (2 * m))
  simp only [Pi.sub_apply] at hadd hsub
  rw [hadd, hsub, integral_const_mul, integral_const_mul, hmass] at hn
  change m ^ 2 ≤ _
  change 0 ≤ (∫ x, J x * f x ^ 2 ∂μ) - (2 * m) * m + m ^ 2 * 1 at hn
  nlinarith
theorem pointwise_recovery_of_probability_majorant {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {J : α → ℝ} {k f : α → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hJ : ∀ x, 0 ≤ J x) (hiJ : Integrable J μ)
    (hmass : ∫ x, J x ∂μ = 1)
    (hif : Integrable (fun x => J x * ‖f x‖) μ)
    (hif2 : Integrable (fun x => J x * ‖f x‖ ^ 2) μ)
    (hk : ∀ x, ‖k x‖ ≤ C * J x) :
    ‖∫ x, k x * f x ∂μ‖ ≤ C * Real.sqrt (∫ x, J x * ‖f x‖ ^ 2 ∂μ) := by
  have hnorm : (∫ x, ‖k x * f x‖ ∂μ) ≤ C * ∫ x, J x * ‖f x‖ ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
      (hif.const_mul C)
    exact Filter.Eventually.of_forall fun x => by
      change ‖k x * f x‖ ≤ C * (J x * ‖f x‖)
      rw [norm_mul]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hk x) (norm_nonneg (f x))
  have hs := weighted_integral_sq_le hJ hiJ hmass hif hif2
  have hfirst : 0 ≤ ∫ x, J x * ‖f x‖ ∂μ := integral_nonneg fun x => mul_nonneg (hJ x) (norm_nonneg _)
  have hsecond : 0 ≤ ∫ x, J x * ‖f x‖ ^ 2 ∂μ := integral_nonneg fun x => mul_nonneg (hJ x) (sq_nonneg _)
  exact (norm_integral_le_integral_norm _).trans (hnorm.trans
    (mul_le_mul_of_nonneg_left ((Real.le_sqrt hfirst hsecond).2 hs) hC))
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Recovery ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current
open scoped ContDiff
public noncomputable def smoothedSquare {d : ℕ} (h : ℝ) (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  ∫ y, OAI.Analysis.Calculus.Current.smoothingKernel d h (x - y) * ‖f y‖ ^ 2
theorem integrable_smoothed_norm {d : ℕ} {h : ℝ} (hh : 0 < h)
    {f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} (hf : Measurable f) {A : ℝ}
    (hb : ∀ y, ‖f y‖ ≤ A) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    Integrable (fun y => OAI.Analysis.Calculus.Current.smoothingKernel d h (x - y) * ‖f y‖) := by
  apply ((OAI.Analysis.Calculus.Current.integrable_smoothingKernel d h hh.ne').comp_sub_left x).mul_bdd
    hf.norm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by simpa using hb y
theorem integrable_smoothed_square {d : ℕ} {h : ℝ} (hh : 0 < h)
    {f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} (hf : Measurable f) {A : ℝ}
    (hb : ∀ y, ‖f y‖ ≤ A) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    Integrable (fun y => OAI.Analysis.Calculus.Current.smoothingKernel d h (x - y) * ‖f y‖ ^ 2) := by
  apply ((OAI.Analysis.Calculus.Current.integrable_smoothingKernel d h hh.ne').comp_sub_left x).mul_bdd
    (c := A ^ 2) (hf.norm.pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f y‖)] using
      pow_le_pow_left₀ (norm_nonneg _) (hb y) 2
theorem smoothedSquare_nonneg {d : ℕ} {h : ℝ} (hh : 0 < h)
    (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : 0 ≤ smoothedSquare h f x :=
  integral_nonneg fun _ => mul_nonneg (OAI.Analysis.Calculus.Current.smoothingKernel_pos d h hh _).le (sq_nonneg _)
theorem smoothedSquare_comparable {d : ℕ} {h : ℝ} (hh : 0 < h)
    {f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} (hf : Measurable f) {A : ℝ}
    (hb : ∀ y, ‖f y‖ ≤ A) {x x' : OAI.Analysis.Calculus.Current.SpatialSpace d} (hxx' : ‖x - x'‖ ≤ h) :
    smoothedSquare h f x ≤ 3 ^ (d + 3) * smoothedSquare h f x' := by
  unfold smoothedSquare
  rw [← integral_const_mul]
  apply integral_mono (integrable_smoothed_square hh hf hb x)
    ((integrable_smoothed_square hh hf hb x').const_mul _)
  intro y
  have h := smoothingKernel_comparable hh (x := x - y) (y := x' - y)
    (by simpa only [sub_sub_sub_cancel_right] using hxx')
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h (sq_nonneg ‖f y‖)
theorem convolution_sq_le_smoothedSquare {d : ℕ} {h : ℝ} (hh : 0 < h)
    {f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} (hf : Measurable f) {A : ℝ}
    (hb : ∀ y, ‖f y‖ ≤ A) {K : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ y, ‖K y‖ ≤ C * OAI.Analysis.Calculus.Current.smoothingKernel d h y) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖∫ y, K (x - y) * f y‖ ^ 2 ≤ C ^ 2 * smoothedSquare h f x := by
  have hmass : ∫ y, OAI.Analysis.Calculus.Current.smoothingKernel d h (x - y) = 1 := by
    rw [integral_sub_left_eq_self, OAI.Analysis.Calculus.Current.integral_smoothingKernel d h hh]
  have hp := pointwise_recovery_of_probability_majorant hC
    (fun y => (OAI.Analysis.Calculus.Current.smoothingKernel_pos d h hh (x - y)).le)
    ((OAI.Analysis.Calculus.Current.integrable_smoothingKernel d h hh.ne').comp_sub_left x) hmass
    (integrable_smoothed_norm hh hf hb x) (integrable_smoothed_square hh hf hb x)
    (fun y => hK (x - y))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hp 2
  rw [mul_pow] at hs
  change _ ≤ C ^ 2 * Real.sqrt (smoothedSquare h f x) ^ 2 at hs
  rw [Real.sq_sqrt (smoothedSquare_nonneg hh f x)] at hs
  exact hs
theorem convolution_sq_le_nearby_smoothedSquare {d : ℕ} {h : ℝ} (hh : 0 < h)
    {f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} (hf : Measurable f) {A : ℝ}
    (hb : ∀ y, ‖f y‖ ≤ A) {K : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ y, ‖K y‖ ≤ C * OAI.Analysis.Calculus.Current.smoothingKernel d h y)
    {x x' : OAI.Analysis.Calculus.Current.SpatialSpace d} (hxx' : ‖x - x'‖ ≤ h) :
    ‖∫ y, K (x - y) * f y‖ ^ 2 ≤
      C ^ 2 * 3 ^ (d + 3) * smoothedSquare h f x' := by
  have hm := mul_le_mul_of_nonneg_left
    (smoothedSquare_comparable hh hf hb hxx') (sq_nonneg C)
  exact (convolution_sq_le_smoothedSquare hh hf hb hC hK x).trans
    (by simpa only [mul_assoc] using hm)
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Lattice.Smoothing ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current
theorem latticeIntegerVector_neg {d : ℕ} (k : Option (Fin d) → ℤ) :
    latticeIntegerVector (-k) = -latticeIntegerVector k := by
  ext i
  simp [latticeIntegerVector]
theorem integral_sourceKernelMeasure {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (h : ℝ) (hh : 0 < h)
    (f : OAI.Analysis.Calculus.Current.SpatialSpace d → F) :
    (∫ x, f x ∂OAI.Analysis.Calculus.Current.sourceKernelMeasure d h) = ∫ x, OAI.Analysis.Calculus.Current.smoothingKernel d h x • f x := by
  have hc : Continuous (OAI.Analysis.Calculus.Current.smoothingKernel d h) := by
    unfold OAI.Analysis.Calculus.Current.smoothingKernel
    exact continuous_const.mul ((OAI.Analysis.Calculus.Current.continuous_kernelProfile d).comp
      (show Continuous (fun x : OAI.Analysis.Calculus.Current.SpatialSpace d => h⁻¹ • x) by fun_prop))
  rw [OAI.Analysis.Calculus.Current.sourceKernelMeasure, integral_withDensity_eq_integral_toReal_smul
    hc.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (OAI.Analysis.Calculus.Current.smoothingKernel_pos d h hh x).le]
theorem integral_latticeKernel_square {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {h : ℝ} (hh : 0 < h)
    (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (hf : Continuous f)
    (hp : ∀ x k, f (x + (100 : ℝ) • R (latticeIntegerVector k)) = f x)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    (∫ t, ‖f (x - R (spatialCubeVector t))‖ ^ 2 ∂latticeKernelMeasure R h) =
      smoothedSquare h f x := by
  have hg : Continuous (fun y => ‖f (x - y)‖ ^ 2) := by fun_prop
  have hpg : ∀ y k,
      ‖f (x - (y + (100 : ℝ) • R (latticeIntegerVector k)))‖ ^ 2 = ‖f (x - y)‖ ^ 2 := by
    intro y k
    have he : x - (y + (100 : ℝ) • R (latticeIntegerVector k)) =
        (x - y) + (100 : ℝ) • R (latticeIntegerVector (-k)) := by
      rw [latticeIntegerVector_neg, map_neg, smul_neg]
      abel
    rw [he, hp]
  rw [integral_latticeKernel_unwrap R h _ hg hpg, integral_sourceKernelMeasure h hh]
  change (∫ y, OAI.Analysis.Calculus.Current.smoothingKernel d h y * ‖f (x - y)‖ ^ 2) =
    ∫ y, OAI.Analysis.Calculus.Current.smoothingKernel d h (x - y) * ‖f y‖ ^ 2
  simpa only [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun y => OAI.Analysis.Calculus.Current.smoothingKernel d h y * ‖f (x - y)‖ ^ 2) volume x).symm
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Current ===
section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
public noncomputable def movingEmbedAddHom (e : ℂ) : ℂ →+ Quaternion ℝ where
  toFun := OAI.Analysis.Calculus.Current.movingEmbed e
  map_zero' := by ext <;> simp [OAI.Analysis.Calculus.Current.movingEmbed, OAI.Analysis.Calculus.Current.complexK, OAI.Analysis.Calculus.Current.qi]
  map_add' c d := by ext <;> simp [OAI.Analysis.Calculus.Current.movingEmbed, OAI.Analysis.Calculus.Current.complexK, OAI.Analysis.Calculus.Current.qi] <;> ring
theorem movingEmbed_sum {ι : Type*} (e : ℂ) (s : Finset ι) (c : ι → ℂ) :
    OAI.Analysis.Calculus.Current.movingEmbed e (∑ j ∈ s, c j) = ∑ j ∈ s, OAI.Analysis.Calculus.Current.movingEmbed e (c j) :=
  map_sum (movingEmbedAddHom e) c s
theorem complexK_mul_movingEmbed (e w c : ℂ) :
    OAI.Analysis.Calculus.Current.complexK w * OAI.Analysis.Calculus.Current.movingEmbed e c =
      OAI.Analysis.Calculus.Current.movingEmbed e ((w.re : ℂ) * c) +
        OAI.Analysis.Calculus.Current.complexK Complex.I * OAI.Analysis.Calculus.Current.movingEmbed e ((w.im : ℂ) * c) := by
  ext <;> simp [OAI.Analysis.Calculus.Current.movingEmbed, OAI.Analysis.Calculus.Current.complexK, OAI.Analysis.Calculus.Current.qi] <;> ring
theorem moving_planes_norm_sq (e c d : ℂ) (he : Complex.normSq e = 1) :
    ‖OAI.Analysis.Calculus.Current.movingEmbed e c + OAI.Analysis.Calculus.Current.complexK Complex.I * OAI.Analysis.Calculus.Current.movingEmbed e d‖ ^ 2 = ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
  have hs : Quaternion.normSq (OAI.Analysis.Calculus.Current.movingEmbed e c + OAI.Analysis.Calculus.Current.complexK Complex.I * OAI.Analysis.Calculus.Current.movingEmbed e d) =
      Complex.normSq c + Complex.normSq d := by
    simp only [Complex.normSq_apply] at he
    simp [Quaternion.normSq_def', OAI.Analysis.Calculus.Current.movingEmbed, OAI.Analysis.Calculus.Current.complexK, OAI.Analysis.Calculus.Current.qi, Complex.normSq_apply]
    nlinarith [congrArg (fun t : ℝ => t * c.im ^ 2) he,
      congrArg (fun t : ℝ => t * d.im ^ 2) he]
  simpa only [Quaternion.normSq_eq_norm_mul_self, Complex.normSq_eq_norm_sq, ← pow_two] using hs
theorem finite_current_complex_decomposition {ι : Type*} [Fintype ι]
    (e : ℂ) (w c : ι → ℂ) :
    (∑ j, OAI.Analysis.Calculus.Current.complexK (w j) * star (OAI.Analysis.Calculus.Current.movingEmbed e (c j))) =
      OAI.Analysis.Calculus.Current.movingEmbed e (star (∑ j, ((w j).re : ℂ) * c j)) +
        OAI.Analysis.Calculus.Current.complexK Complex.I * OAI.Analysis.Calculus.Current.movingEmbed e (star (∑ j, ((w j).im : ℂ) * c j)) := by
  simp only [map_sum, map_mul, Complex.star_def, Complex.conj_ofReal, OAI.Analysis.Calculus.Current.movingEmbed_star,
    movingEmbed_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact complexK_mul_movingEmbed e (w j) (star (c j))
theorem finite_current_norm_sq {ι : Type*} [Fintype ι]
    (e : ℂ) (w c : ι → ℂ) (he : Complex.normSq e = 1) :
    ‖∑ j, OAI.Analysis.Calculus.Current.complexK (w j) * star (OAI.Analysis.Calculus.Current.movingEmbed e (c j))‖ ^ 2 =
      ‖∑ j, ((w j).re : ℂ) * c j‖ ^ 2 + ‖∑ j, ((w j).im : ℂ) * c j‖ ^ 2 := by
  rw [finite_current_complex_decomposition, moving_planes_norm_sq _ _ _ he]
  simp only [norm_star]
public noncomputable def currentTimeFactor {d : ℕ} (W v : Fin d → ℂ) : ℂ :=
  (1 + (∑ i, W i * v i) / 2) / (Real.sqrt 2 : ℂ)
public noncomputable def currentTimeColumn {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (a : ι → Quaternion ℝ) : Quaternion ℝ :=
  (Real.sqrt 2)⁻¹ • (OAI.Analysis.Calculus.Current.currentColumn W v a none - OAI.Analysis.Calculus.Current.currentColumn W v a (some none))
theorem currentTimeColumn_eq_sum {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (a : ι → Quaternion ℝ) :
    currentTimeColumn W v a = ∑ j, OAI.Analysis.Calculus.Current.complexK (currentTimeFactor W (v j)) * star (a j) := by
  unfold currentTimeColumn OAI.Analysis.Calculus.Current.currentColumn
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← sub_mul, ← smul_mul_assoc]
  congr 1
  have hi : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  ext <;> simp [currentTimeFactor, OAI.Analysis.Calculus.Current.tangentVector, OAI.Analysis.Calculus.Current.complexK, div_eq_mul_inv,
    Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal, hi] <;> ring
public noncomputable def currentModeScalar {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : ℂ :=
  (((κ / ‖z none‖) ^ ((d : ℝ) / 2) *
    Real.exp (-κ * ‖z none‖ / 2 * OAI.Analysis.Calculus.Current.squaredDistance (OAI.Analysis.Calculus.Current.ratio z) v) : ℝ) : ℂ) *
    OAI.Analysis.Calculus.Current.phaseComplex cR cI (OAI.Analysis.Calculus.Current.modeCovector κ v) x
theorem waveCurrentTime_norm_sq {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ j, 0 < κ j)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0) :
    ‖currentTimeColumn (OAI.Analysis.Calculus.Current.ratio z) (fun j i => (v j i : ℂ))
        (fun j => OAI.Analysis.Calculus.Current.normalizedModeAmplitude (κ j) (cR j) (cI j) (v j) x z)‖ ^ 2 =
      ‖∑ j, ((currentTimeFactor (OAI.Analysis.Calculus.Current.ratio z) (fun i => (v j i : ℂ))).re : ℂ) *
        currentModeScalar (κ j) (cR j) (cI j) (v j) x z‖ ^ 2 +
      ‖∑ j, ((currentTimeFactor (OAI.Analysis.Calculus.Current.ratio z) (fun i => (v j i : ℂ))).im : ℂ) *
        currentModeScalar (κ j) (cR j) (cI j) (v j) x z‖ ^ 2 := by
  rw [currentTimeColumn_eq_sum]
  simp_rw [OAI.Analysis.Calculus.Current.normalizedModeAmplitude_formula _ _ _ (hκ _) _ _ _ hY]
  exact finite_current_norm_sq _ _ _ (OAI.Analysis.Calculus.Current.movingUnit_normSq z hY)
theorem timeComponent_outer {d : ℕ} (u : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Quaternion.outer u) =
      ‖(Real.sqrt 2)⁻¹ • (u none - u (some none))‖ ^ 2 := by
  calc
    _ = Quaternion.normSq (u none - u (some none)) / 2 := by
      simp [OAI.Analysis.Calculus.Current.timeComponent, OAI.Analysis.Calculus.Quaternion.outer, Quaternion.normSq_def']
      ring
    _ = ‖u none - u (some none)‖ ^ 2 / 2 := by
      rw [Quaternion.normSq_eq_norm_mul_self]
      ring
    _ = _ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
        inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      ring
theorem waveCurrent_timeComponent_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ j, 0 < κ j)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0) :
    OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Current.waveCurrent κ cR cI v x z) =
      ‖∑ j, ((currentTimeFactor (OAI.Analysis.Calculus.Current.ratio z) (fun i => (v j i : ℂ))).re : ℂ) *
        currentModeScalar (κ j) (cR j) (cI j) (v j) x z‖ ^ 2 +
      ‖∑ j, ((currentTimeFactor (OAI.Analysis.Calculus.Current.ratio z) (fun i => (v j i : ℂ))).im : ℂ) *
        currentModeScalar (κ j) (cR j) (cI j) (v j) x z‖ ^ 2 := by
  rw [OAI.Analysis.Calculus.Current.waveCurrent, OAI.Analysis.Calculus.Current.currentMatrix, timeComponent_outer]
  exact waveCurrentTime_norm_sq κ cR cI v hκ x z hY
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.Periodized ===
section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current Set
open scoped ContDiff
public noncomputable def spatialIntegerLattice (d : ℕ) : Submodule ℤ (OAI.Analysis.Calculus.Current.SpatialSpace d) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Option (Fin d)) ℝ).toBasis)
public instance (d : ℕ) : DiscreteTopology (spatialIntegerLattice d) := by
  unfold spatialIntegerLattice
  infer_instance
public instance (d : ℕ) : IsZLattice ℝ (spatialIntegerLattice d) := by
  unfold spatialIntegerLattice
  infer_instance
theorem summable_spatial_lattice_weight (d N : ℕ) (hN : d + 1 < N) :
    Summable (fun k : spatialIntegerLattice d => ((1 + ‖k‖) ^ N)⁻¹) := by
  classical
  have hs0 : Summable (Pi.single (0 : spatialIntegerLattice d) (1 : ℝ)) :=
    (hasSum_single 0 (by intro k hk; simp [hk])).summable
  have hdim : Module.finrank ℤ (spatialIntegerLattice d) = d + 1 := by
    rw [ZLattice.rank ℝ]
    simp [OAI.Analysis.Calculus.Current.SpatialSpace]
  have hs := hs0.add (ZLattice.summable_norm_pow_inv (spatialIntegerLattice d) N (hdim ▸ hN))
  apply hs.of_nonneg_of_le (fun _ => by positivity)
  intro k
  by_cases hk : k = 0
  · subst k
    simp only [norm_zero, add_zero, one_pow, inv_one, Pi.single_eq_same]
    exact le_add_of_nonneg_right (pow_nonneg (by simp) N)
  · simp only [Pi.single_eq_of_ne hk, zero_add]
    simpa only [inv_pow] using (inv_le_inv₀ (by positivity : 0 < (1 + ‖k‖) ^ N)
      (pow_pos (norm_pos_iff.mpr hk) N)).mpr
      (pow_le_pow_left₀ (norm_nonneg k) (by linarith [norm_nonneg k]) N)
theorem weighted_bracket_bound {s r D : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hD : 0 ≤ D) (h : 1 + s ≤ D * (1 + r)) (m : ℕ) :
    (1 + s) ^ (2 * m) * ((1 + r ^ 2) ^ m)⁻¹ ≤ D ^ (2 * m) * 2 ^ m := by
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + s) h (2 * m)
  have hq := pow_le_pow_left₀ (by positivity : 0 ≤ (1 + r) ^ 2)
    (show (1 + r) ^ 2 ≤ 2 * (1 + r ^ 2) by nlinarith [sq_nonneg (r - 1)]) m
  rw [← pow_mul, mul_pow] at hq
  rw [mul_pow] at hp
  have hb := hp.trans (mul_le_mul_of_nonneg_left hq (pow_nonneg hD _))
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  nlinarith
theorem spatial_lattice_scaled_norm_bound {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) (k : spatialIntegerLattice d) :
    1 + ‖k‖ ≤ ((1 + ‖x‖) * (1 + h)) *
      (1 + ‖h⁻¹ • (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d))‖) := by
  let z := x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d)
  let r := ‖h⁻¹ • z‖
  have hr : 0 ≤ r := norm_nonneg _
  have hnorm : ‖k‖ ≤ ‖z‖ + ‖x‖ := by
    have ht := norm_sub_le z x
    have he : z - x = (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d) := by dsimp [z]; abel
    rw [he, norm_smul, Real.norm_eq_abs] at ht
    norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)] at ht
    have hk := norm_nonneg k
    change 100 * ‖k‖ ≤ ‖z‖ + ‖x‖ at ht
    linarith
  have hscale : ‖z‖ = h * r := by
    dsimp [r]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    field_simp
  rw [hscale] at hnorm
  change 1 + ‖k‖ ≤ (1 + ‖x‖) * (1 + h) * (1 + r)
  calc
    _ ≤ 1 + ‖x‖ + h * r := by linarith
    _ ≤ (1 + ‖x‖ + h * r) +
        (h + r + ‖x‖ * h + ‖x‖ * r + ‖x‖ * h * r) := le_add_of_nonneg_right (by positivity)
    _ = _ := by ring
theorem smoothing_translates_weight_bound {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) (k : spatialIntegerLattice d) :
    OAI.Analysis.Calculus.Current.smoothingKernel d h (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d)) ≤
      (OAI.Analysis.Calculus.Current.kernelConstant d * (h ^ (d + 1))⁻¹ *
        ((1 + ‖x‖) * (1 + h)) ^ (2 * (d + 3)) * 2 ^ (d + 3)) *
      ((1 + ‖k‖) ^ (2 * (d + 3)))⁻¹ := by
  have hD : 0 ≤ (1 + ‖x‖) * (1 + h) := by positivity
  have hb := weighted_bracket_bound (norm_nonneg k) (norm_nonneg _) hD
    (spatial_lattice_scaled_norm_bound hh x k) (d + 3)
  have hmul := mul_le_mul_of_nonneg_left hb
    (mul_nonneg (OAI.Analysis.Calculus.Current.kernelConstant_pos d).le (inv_nonneg.mpr (pow_nonneg hh.le (d + 1))))
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simpa only [OAI.Analysis.Calculus.Current.smoothingKernel, kernelProfile_eq_inv_pow,
    mul_assoc, mul_left_comm, mul_comm] using hmul
theorem summable_smoothing_translates {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    Summable (fun k : spatialIntegerLattice d =>
      OAI.Analysis.Calculus.Current.smoothingKernel d h (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d))) := by
  let C := OAI.Analysis.Calculus.Current.kernelConstant d * (h ^ (d + 1))⁻¹ *
    ((1 + ‖x‖) * (1 + h)) ^ (2 * (d + 3)) * 2 ^ (d + 3)
  exact ((summable_spatial_lattice_weight d (2 * (d + 3)) (by omega)).mul_left C).of_nonneg_of_le
    (fun k => (OAI.Analysis.Calculus.Current.smoothingKernel_pos d h hh _).le) (smoothing_translates_weight_bound hh x)
public noncomputable def periodicSmoothingKernel (d : ℕ) (h : ℝ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  ∑' k : spatialIntegerLattice d, OAI.Analysis.Calculus.Current.smoothingKernel d h (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d))
theorem periodicSmoothingKernel_nonneg {d : ℕ} {h : ℝ} (hh : 0 < h)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : 0 ≤ periodicSmoothingKernel d h x :=
  tsum_nonneg fun _ => (OAI.Analysis.Calculus.Current.smoothingKernel_pos d h hh _).le
theorem periodicSmoothingKernel_comparable {d : ℕ} {h : ℝ} (hh : 0 < h)
    {x y : OAI.Analysis.Calculus.Current.SpatialSpace d} (hxy : ‖x - y‖ ≤ h) :
    periodicSmoothingKernel d h x ≤ 3 ^ (d + 3) * periodicSmoothingKernel d h y := by
  unfold periodicSmoothingKernel
  rw [← tsum_mul_left]
  apply (summable_smoothing_translates hh x).tsum_le_tsum
    (fun k => smoothingKernel_comparable hh (by simpa only [add_sub_add_right_eq_sub] using hxy))
    ((summable_smoothing_translates hh y).mul_left _)
theorem periodized_kernel_le_smoothing {d : ℕ} {h : ℝ} (hh : 0 < h)
    {K : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {C : ℝ} (_ : 0 ≤ C)
    (hK : ∀ x, ‖K x‖ ≤ C * OAI.Analysis.Calculus.Current.smoothingKernel d h x) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    Summable (fun k : spatialIntegerLattice d => ‖K (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d))‖) ∧
    ‖∑' k : spatialIntegerLattice d, K (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d))‖ ≤
      C * periodicSmoothingKernel d h x := by
  have hs := ((summable_smoothing_translates hh x).mul_left C).of_nonneg_of_le
    (fun k : spatialIntegerLattice d => norm_nonneg (K (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d))))
    (fun k => hK _)
  refine ⟨hs, (norm_tsum_le_tsum_norm hs).trans ?_⟩
  unfold periodicSmoothingKernel
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum (fun k => hK _) ((summable_smoothing_translates hh x).mul_left C)
theorem finite_order_periodized_kernel {d : ℕ} {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (B h : ℝ),
      ContDiff ℝ (2 * (d + 3) : ℕ) b → tsupport b ⊆ S → 0 ≤ B →
      (∀ j ≤ 2 * (d + 3), ∀ x, ‖iteratedFDeriv ℝ j b x‖ ≤ B) → 0 < h →
      ∀ x : OAI.Analysis.Calculus.Current.SpatialSpace d,
        Summable (fun k : spatialIntegerLattice d =>
          ‖scaledInverseKernel b h (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d))‖) ∧
        ‖∑' k : spatialIntegerLattice d,
          scaledInverseKernel b h (x + (100 : ℝ) • (k : OAI.Analysis.Calculus.Current.SpatialSpace d))‖ ≤
          C * B * periodicSmoothingKernel d h x := by
  let C := (2 ^ (2 * (d + 3)) * (1 + 2 ^ (2 * (d + 3)) *
    (2 * (d + 3) + 1)) * volume.real S) / OAI.Analysis.Calculus.Current.kernelConstant d
  have hC : 0 ≤ C := by dsimp [C]; exact div_nonneg (by positivity) (OAI.Analysis.Calculus.Current.kernelConstant_pos d).le
  refine ⟨C, hC, ?_⟩
  intro b B h hb hs hB hderiv hh x
  exact periodized_kernel_le_smoothing hh (mul_nonneg hC hB)
    (finite_order_kernel_le_smoothing hS hb hs hB hderiv hh) x
end OAI.Analysis.PDE.Concentration
end

-- === MOD: OAI.Analysis.PDE.Concentration.InverseSymbol ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Filter Metric
open scoped ContDiff Topology
open OAI.Analysis.Calculus.Current
theorem isOpen_gaussianPositiveRegion {d : ℕ} :
    IsOpen {p : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK p.2 ∧ 0 < gaussianB0 p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hk : {q : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK q.2} ∈ 𝓝 p :=
    (isOpen_lt continuous_const (continuous_gaussianFrequencyK.comp continuous_snd)).mem_nhds hp.1
  have hb : {q : TransverseSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianB0 q} ∈ 𝓝 p :=
    (contDiffAt_gaussianB0 hp.1).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp.2)
  exact inter_mem hk hb
public def gaussianInverseCore {d : ℕ} (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (L : ℝ) (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℂ :=
  radialAngularCutoff ρ χ (Real.sqrt L) η *
    (gaussianInverseAmplitude (W, η) * Complex.exp
      ((L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)))
theorem gaussianInverseCore_zero_near {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    (χ : TransverseSpace d → ℂ) (L : ℝ) (W : TransverseSpace d) {η : OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hη : η ∉ tsupport ρ) : gaussianInverseCore ρ χ L W =ᶠ[𝓝 η] 0 := by
  filter_upwards [radialAngularCutoff_zero_near χ (Real.sqrt L) hη] with ξ hξ
  simp [gaussianInverseCore, hξ]
theorem contDiff_gaussianInverseCore {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hχ : ContDiff ℝ ∞ χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ tsupport ρ, ‖gaussianVelocity η‖ ≤ 1) {L : ℝ} (hL : 0 ≤ L)
    (W : TransverseSpace d) (hW : ‖W‖ ≤ 1) : ContDiff ℝ ∞ (gaussianInverseCore ρ χ L W) := by
  have hV : IsOpen {η : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK η ∧ 0 < gaussianB0 (W, η)} :=
    isOpen_gaussianPositiveRegion.preimage (continuous_const.prodMk continuous_id)
  have ha : ContDiffOn ℝ ∞ (fun η => gaussianInverseAmplitude (W, η))
      {η : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK η ∧ 0 < gaussianB0 (W, η)} :=
    contDiffOn_gaussianInverseAmplitude.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)
  apply contDiff_iff_contDiffAt.mpr
  intro η
  by_cases hη : η ∈ tsupport ρ
  · have hh : 0 < gaussianFrequencyK η ∧ 0 < gaussianB0 (W, η) :=
      ⟨hpos η hη, gaussianB0_pos_of_small hW (hv η hη)⟩
    exact (contDiff_radialAngularCutoff hρ hχ hpos _).contDiffAt.mul
      ((ha.mul ((contDiffOn_sourceInverseGaussian W hL).mono (fun _ h => h.1)) η hh).contDiffAt
        (hV.mem_nhds hh))
  · exact contDiffAt_const.congr_of_eventuallyEq (gaussianInverseCore_zero_near χ L W hη)
theorem gaussianInverseCore_jets {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ tsupport ρ, ‖gaussianVelocity η‖ ≤ 1)
    (Rχ RW : ℝ) (hsupp : tsupport χ ⊆ closedBall 0 Rχ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ 1 →
      ∀ L : ℝ, 1 ≤ L → Real.sqrt L * ‖W‖ ≤ RW → ∀ n ≤ N, ∀ η,
      ‖iteratedFDeriv ℝ n (gaussianInverseCore ρ χ L W) η‖ ≤ C * L ^ ((n : ℝ) / 2) := by
  obtain ⟨A, hA, ha⟩ := compact_local_family_spatial_jets
    (isCompact_closedBall (0 : TransverseSpace d) 1) hcρ isOpen_gaussianPositiveRegion
    (fun p hp => ⟨hpos p.2 hp.2, gaussianB0_pos_of_small (by simpa using hp.1) (hv p.2 hp.2)⟩)
    contDiffOn_gaussianInverseAmplitude N
  obtain ⟨B, hB, hb⟩ := uniform_inverse_gaussian_phase_jets hcρ hpos 1 (RW + Rχ) N
  obtain ⟨D, hD, hd⟩ := radialAngularCutoff_jets hρ hcρ hχ hcχ hpos N
  let E := 2 ^ N * A * B
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨2 ^ N * D * E, by positivity, ?_⟩
  intro W hW L hL hRW n hn η
  have hs : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have hL0 : 0 ≤ L := by linarith
  by_cases hη : η ∈ tsupport ρ
  · by_cases hactive : ‖Real.sqrt L • gaussianVelocity η‖ ≤ Rχ
    · have hpatch : Real.sqrt L * ‖W - gaussianVelocity η‖ ≤ RW + Rχ := by
        have hactive' : Real.sqrt L * ‖gaussianVelocity η‖ ≤ Rχ := by
          simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L)] using hactive
        calc
          _ ≤ Real.sqrt L * (‖W‖ + ‖gaussianVelocity η‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg L)
          _ ≤ RW + Rχ := by nlinarith
      have hV : IsOpen {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ ∧ 0 < gaussianB0 (W, ξ)} :=
        isOpen_gaussianPositiveRegion.preimage (continuous_const.prodMk continuous_id)
      have ha' : ContDiffOn ℝ ∞ (fun ξ => gaussianInverseAmplitude (W, ξ))
          {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ ∧ 0 < gaussianB0 (W, ξ)} :=
        contDiffOn_gaussianInverseAmplitude.comp
          (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => h)
      have hg := (contDiffOn_sourceInverseGaussian W hL0).mono
        (show {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ ∧ 0 < gaussianB0 (W, ξ)} ⊆
          {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ} from fun _ h => h.1)
      have hηV : 0 < gaussianFrequencyK η ∧ 0 < gaussianB0 (W, η) :=
        ⟨hpos η hη, gaussianB0_pos_of_small hW (hv η hη)⟩
      let f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ := fun ξ => gaussianInverseAmplitude (W, ξ) * Complex.exp
        ((L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ))
      have hf : ContDiffOn ℝ ∞ f {ξ : OAI.Analysis.Calculus.Current.SpatialSpace d | 0 < gaussianFrequencyK ξ ∧ 0 < gaussianB0 (W, ξ)} :=
        ha'.mul hg
      have hfb : ∀ q ≤ n, ‖iteratedFDeriv ℝ q f η‖ ≤ E * Real.sqrt L ^ q := by
        intro q hq
        have hbg : ∀ i ≤ q, ‖iteratedFDeriv ℝ i (fun ξ : OAI.Analysis.Calculus.Current.SpatialSpace d => Complex.exp
            ((L / 2 * gaussianFrequencyK ξ * ‖W - gaussianVelocity ξ‖ ^ 2 : ℝ))) η‖ ≤
            B * Real.sqrt L ^ i := by
          intro i hi
          rw [sqrt_pow_eq_half_rpow hL0]
          exact hb W hW η hη L hL hpatch i ((hi.trans hq).trans hn)
        have hh := local_scaled_product_jets hV ha' hg hA hB (Real.sqrt_nonneg L) hηV q
          (fun i hi => (ha W (by simpa using hW) η hη i ((hi.trans hq).trans hn)).trans
            (le_mul_of_one_le_right hA (one_le_pow₀ hs)))
          hbg
        exact hh.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hq.trans hn)) hA) hB)
          (pow_nonneg (Real.sqrt_nonneg L) q))
      have hh := local_scaled_product_jets hV
        (contDiff_radialAngularCutoff hρ hχ hpos _).contDiffOn hf hD hE (Real.sqrt_nonneg L)
        hηV n (fun i hi => hd _ hs i (hi.trans hn) η) hfb
      have hh' := hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn) hD) hE)
        (pow_nonneg (Real.sqrt_nonneg L) n))
      have he : (fun ξ => radialAngularCutoff ρ χ (Real.sqrt L) ξ * f ξ) =
          gaussianInverseCore ρ χ L W := by
        funext ξ
        rfl
      rw [he, sqrt_pow_eq_half_rpow hL0] at hh'
      exact hh'
    · have hz : gaussianInverseCore ρ χ L W =ᶠ[𝓝 η] 0 := by
        filter_upwards [radialAngularCutoff_zero_near_large_velocity ρ hsupp
          (hpos η hη) (lt_of_not_ge hactive)] with ξ hξ
        simp [gaussianInverseCore, hξ]
      rw [(hz.iteratedFDeriv ℝ n).self_of_nhds]
      simp only [Pi.zero_apply, iteratedFDeriv_zero, norm_zero]
      positivity
  · rw [((gaussianInverseCore_zero_near χ L W hη).iteratedFDeriv ℝ n).self_of_nhds]
    simp only [Pi.zero_apply, iteratedFDeriv_zero, norm_zero]
    positivity
public def gaussianInverseSymbol {d : ℕ} (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (h L : ℝ) (W : TransverseSpace d) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  (h ^ d * L ^ ((d : ℝ) / 2)) • gaussianInverseCore ρ χ L W
theorem gaussianInverseSymbol_jets {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ tsupport ρ, ‖gaussianVelocity η‖ ≤ 1)
    (Rχ RW : ℝ) (hsupp : tsupport χ ⊆ closedBall 0 Rχ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ 1 →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L → Real.sqrt L * ‖W‖ ≤ RW →
      ∀ n ≤ N, ∀ η, ‖iteratedFDeriv ℝ n (gaussianInverseSymbol ρ χ h L W) η‖ ≤
        C * h ^ d * L ^ (((n : ℝ) + d) / 2) := by
  obtain ⟨C, hC, hc⟩ := gaussianInverseCore_jets hρ hcρ hχ hcχ hpos hv Rχ RW hsupp N
  refine ⟨C, hC, ?_⟩
  intro W hW h hh L hL hRW n hn η
  have hL0 : 0 ≤ L := by linarith
  have hfac : 0 ≤ h ^ d * L ^ ((d : ℝ) / 2) := by positivity
  have he : L ^ ((d : ℝ) / 2) * L ^ ((n : ℝ) / 2) =
      L ^ (((n : ℝ) + d) / 2) := by
    rw [← Real.rpow_add (by linarith : 0 < L)]
    congr 1
    ring
  unfold gaussianInverseSymbol
  rw [iteratedFDeriv_const_smul_apply
    ((contDiff_gaussianInverseCore hρ hχ hpos hv hL0 W hW).of_le (by exact_mod_cast (le_top : _ ≤ (⊤ : ℕ∞)))).contDiffAt,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hfac]
  calc
    _ ≤ (h ^ d * L ^ ((d : ℝ) / 2)) * (C * L ^ ((n : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (hc W hW L hL hRW n hn η) hfac
    _ = C * h ^ d * L ^ (((n : ℝ) + d) / 2) := by
      rw [show (h ^ d * L ^ ((d : ℝ) / 2)) * (C * L ^ ((n : ℝ) / 2)) =
        C * h ^ d * (L ^ ((d : ℝ) / 2) * L ^ ((n : ℝ) / 2)) by ring, he]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SymbolNormalization ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
theorem gaussian_prefactor_normalization (d : ℕ) {k h L : ℝ}
    (hk : 0 ≤ k) (hh : 0 < h) (hL : 0 < L) :
    (k / (h * (h * L))) ^ ((d : ℝ) / 2) =
      (h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2) * k ^ ((d : ℝ) / 2) := by
  have hhalf : h ^ ((d : ℝ) / 2) * h ^ ((d : ℝ) / 2) = h ^ d := by
    rw [← Real.rpow_add hh, show (d : ℝ) / 2 + d / 2 = d by ring, Real.rpow_natCast]
  rw [Real.div_rpow hk (by positivity), Real.mul_rpow hh.le (by positivity),
    Real.mul_rpow hh.le hL.le, ← mul_assoc, hhalf,
    show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hL.le]
  field_simp
theorem gaussian_forward_inverse_amplitude {d : ℕ} {W : TransverseSpace d}
    {η : OAI.Analysis.Calculus.Current.SpatialSpace d} (hk : 0 < gaussianFrequencyK η) (hb : gaussianB0 (W, η) ≠ 0) :
    gaussianForwardAmplitude 0 (W, η) * gaussianInverseAmplitude (W, η) = 1 := by
  have hp : gaussianFrequencyK η ^ ((d : ℝ) / 2) *
      gaussianFrequencyK η ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hk, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  simp only [gaussianForwardAmplitude, gaussianInverseAmplitude, gaussianB, ↓reduceIte,
    ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  calc
    _ = (gaussianB0 (W, η) * (gaussianB0 (W, η))⁻¹) *
        (gaussianFrequencyK η ^ ((d : ℝ) / 2) * gaussianFrequencyK η ^ (-(d : ℝ) / 2)) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ hb, hp, one_mul]
theorem gaussian_inverse_prefactor_normalization (d : ℕ) {k h L : ℝ}
    (hk : 0 ≤ k) (hh : 0 < h) (hL : 0 < L) :
    (k / (h * (h * L))) ^ (-(d : ℝ) / 2) =
      h ^ d * L ^ ((d : ℝ) / 2) * k ^ (-(d : ℝ) / 2) := by
  rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
    Real.rpow_neg (div_nonneg hk (by positivity)), gaussian_prefactor_normalization d hk hh hL]
  rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
    Real.rpow_neg hL.le, Real.rpow_neg hk]
  simp only [mul_inv_rev, inv_inv]
  ring
theorem gaussianForwardSymbol_eq_source {d : ℕ} (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) {h L : ℝ} (hh : 0 < h) (hL : 0 < L)
    (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) (hk : 0 ≤ gaussianFrequencyK η) :
    gaussianForwardSymbol j ρ χ h L W η =
      radialAngularCutoff ρ χ (Real.sqrt L) η * (gaussianB j (W, η) : ℂ) *
        ((gaussianFrequencyK η / (h * (h * L))) ^ ((d : ℝ) / 2) : ℝ) *
        Complex.exp (-(L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)) := by
  rw [gaussian_prefactor_normalization d hk hh hL]
  simp only [gaussianForwardSymbol, Pi.smul_apply, Complex.real_smul,
    gaussianForwardCore, gaussianForwardAmplitude]
  push_cast
  ring
theorem gaussianInverseSymbol_eq_source {d : ℕ} (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) {h L : ℝ} (hh : 0 < h) (hL : 0 < L)
    (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) (hk : 0 ≤ gaussianFrequencyK η) :
    gaussianInverseSymbol ρ χ h L W η =
      radialAngularCutoff ρ χ (Real.sqrt L) η * ((gaussianB0 (W, η))⁻¹ : ℝ) *
        ((gaussianFrequencyK η / (h * (h * L))) ^ (-(d : ℝ) / 2) : ℝ) *
        Complex.exp ((L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)) := by
  rw [gaussian_inverse_prefactor_normalization d hk hh hL]
  simp only [gaussianInverseSymbol, Pi.smul_apply, Complex.real_smul,
    gaussianInverseCore, gaussianInverseAmplitude]
  push_cast
  ring
theorem gaussian_normalization_cancel (d : ℕ) {h L : ℝ} (hh : 0 < h) (hL : 0 < L) :
    ((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) * (h ^ d * L ^ ((d : ℝ) / 2)) = 1 := by
  have hp : L ^ (-(d : ℝ) / 2) * L ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hL, show -(d : ℝ) / 2 + d / 2 = 0 by ring, Real.rpow_zero]
  calc
    _ = ((h ^ d)⁻¹ * h ^ d) * (L ^ (-(d : ℝ) / 2) * L ^ ((d : ℝ) / 2)) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ (pow_ne_zero _ hh.ne'), hp, one_mul]
theorem gaussian_symbols_recover {d : ℕ} (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) {h L : ℝ} (hh : 0 < h) (hL : 0 < L)
    (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (hk : 0 < gaussianFrequencyK η) (hb : gaussianB0 (W, η) ≠ 0) :
    gaussianForwardSymbol 0 ρ χ h L W η * gaussianInverseSymbol ρ χ h L W η =
      (radialAngularCutoff ρ χ (Real.sqrt L) η) ^ 2 := by
  have he : Complex.exp (-(L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)) *
      Complex.exp ((L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  simp only [gaussianForwardSymbol, gaussianInverseSymbol, Pi.smul_apply,
    Complex.real_smul, gaussianForwardCore, gaussianInverseCore]
  calc
    _ = (((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) * (h ^ d * L ^ ((d : ℝ) / 2)) : ℝ) *
        (radialAngularCutoff ρ χ (Real.sqrt L) η) ^ 2 *
        (gaussianForwardAmplitude 0 (W, η) * gaussianInverseAmplitude (W, η)) *
        (Complex.exp (-(L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ)) *
          Complex.exp ((L / 2 * gaussianFrequencyK η * ‖W - gaussianVelocity η‖ ^ 2 : ℝ))) := by
      push_cast
      ring
    _ = _ := by rw [gaussian_normalization_cancel d hh hL,
      gaussian_forward_inverse_amplitude hk hb, he]; simp
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.GaussianKernel ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory
open scoped ContDiff
open OAI.Analysis.Calculus.Current
public def gaussianDerivativeOrder (d : ℕ) : ℕ := 2 * (d + 3)
theorem tsupport_gaussianForwardSymbol {d : ℕ} (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (h L : ℝ) (W : TransverseSpace d) :
    tsupport (gaussianForwardSymbol j ρ χ h L W) ⊆ tsupport ρ := by
  apply closure_minimal _ (isClosed_tsupport ρ)
  intro η hη
  by_contra hn
  have hz : ρ η = 0 := (notMem_tsupport_iff_eventuallyEq.mp hn).self_of_nhds
  apply hη
  simp [gaussianForwardSymbol, gaussianForwardCore, radialAngularCutoff, hz]
theorem tsupport_gaussianInverseSymbol {d : ℕ} (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ)
    (χ : TransverseSpace d → ℂ) (h L : ℝ) (W : TransverseSpace d) :
    tsupport (gaussianInverseSymbol ρ χ h L W) ⊆ tsupport ρ := by
  apply closure_minimal _ (isClosed_tsupport ρ)
  intro η hη
  by_contra hn
  have hz : ρ η = 0 := (notMem_tsupport_iff_eventuallyEq.mp hn).self_of_nhds
  apply hη
  simp [gaussianInverseSymbol, gaussianInverseCore, radialAngularCutoff, hz]
theorem finite_order_smoothing_majorant {d : ℕ} {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)} (hS : IsCompact S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (B h : ℝ),
      ContDiff ℝ (2 * (d + 3) : ℕ) b → tsupport b ⊆ S → 0 ≤ B →
      (∀ j ≤ 2 * (d + 3), ∀ x, ‖iteratedFDeriv ℝ j b x‖ ≤ B) → 0 < h →
      ∀ x, ‖scaledInverseKernel b h x‖ ≤ K * B * OAI.Analysis.Calculus.Current.smoothingKernel d h x := by
  let K := (2 ^ (2 * (d + 3)) * (1 + 2 ^ (2 * (d + 3)) * (2 * (d + 3) + 1)) *
    volume.real S) / OAI.Analysis.Calculus.Current.kernelConstant d
  refine ⟨K, div_nonneg (by positivity) (OAI.Analysis.Calculus.Current.kernelConstant_pos d).le, ?_⟩
  intro b B h hb hs hB hd hh x
  exact finite_order_kernel_le_smoothing hS hb hs hB hd hh x
theorem gaussianForwardKernel_bound_at_scale {d : ℕ} (j : Fin 2) {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ w₀ →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L → ∀ r : ℝ, 0 < r → ∀ x,
      ‖scaledInverseKernel (gaussianForwardSymbol j ρ χ h L W) r x‖ ≤
        (C * (h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2)) *
          OAI.Analysis.Calculus.Current.smoothingKernel d r x := by
  obtain ⟨A, hA, ha⟩ := gaussianForwardSymbol_jets j hρ hcρ hχ hcχ hpos w₀ (gaussianDerivativeOrder d)
  obtain ⟨K, hK, hk⟩ := finite_order_smoothing_majorant hcρ
  refine ⟨K * A, mul_nonneg hK hA, ?_⟩
  intro W hW h hh L hL r hr x
  let B := A * (h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hderiv : ∀ n ≤ 2 * (d + 3), ∀ η,
      ‖iteratedFDeriv ℝ n (gaussianForwardSymbol j ρ χ h L W) η‖ ≤ B := by
    intro n hn η
    have hnM : n ≤ gaussianDerivativeOrder d := by dsimp [gaussianDerivativeOrder]; omega
    apply (ha W hW h hh L hL n hnM η).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hL
    have hc : (n : ℝ) ≤ gaussianDerivativeOrder d := by exact_mod_cast hnM
    linarith
  have hsmooth : ContDiff ℝ (2 * (d + 3) : ℕ) (gaussianForwardSymbol j ρ χ h L W) := by
    unfold gaussianForwardSymbol
    exact ((contDiff_gaussianForwardCore j hρ hχ hpos (L := L) (by linarith) W).const_smul
      ((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2))).of_le
      (WithTop.coe_le_coe.mpr (le_top : ((2 * (d + 3) : ℕ) : ℕ∞) ≤ ⊤))
  have hb := hk _ B r hsmooth (tsupport_gaussianForwardSymbol j ρ χ h L W) hB hderiv hr x
  simpa only [B, mul_assoc] using hb
theorem gaussianInverseKernel_bound_at_scale {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ tsupport ρ, ‖gaussianVelocity η‖ ≤ 1)
    (Rχ RW : ℝ) (hsupp : tsupport χ ⊆ Metric.closedBall 0 Rχ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ 1 →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L → Real.sqrt L * ‖W‖ ≤ RW → ∀ r : ℝ, 0 < r → ∀ x,
      ‖scaledInverseKernel (gaussianInverseSymbol ρ χ h L W) r x‖ ≤
        (C * h ^ d * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 + d / 2)) *
          OAI.Analysis.Calculus.Current.smoothingKernel d r x := by
  obtain ⟨A, hA, ha⟩ := gaussianInverseSymbol_jets hρ hcρ hχ hcχ hpos hv Rχ RW hsupp (gaussianDerivativeOrder d)
  obtain ⟨K, hK, hk⟩ := finite_order_smoothing_majorant hcρ
  refine ⟨K * A, mul_nonneg hK hA, ?_⟩
  intro W hW h hh L hL hRW r hr x
  let B := A * h ^ d * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 + d / 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hderiv : ∀ n ≤ 2 * (d + 3), ∀ η,
      ‖iteratedFDeriv ℝ n (gaussianInverseSymbol ρ χ h L W) η‖ ≤ B := by
    intro n hn η
    have hnM : n ≤ gaussianDerivativeOrder d := by dsimp [gaussianDerivativeOrder]; omega
    apply (ha W hW h hh L hL hRW n hnM η).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hL
    have hc : (n : ℝ) ≤ gaussianDerivativeOrder d := by exact_mod_cast hnM
    linarith
  have hsmooth : ContDiff ℝ (2 * (d + 3) : ℕ) (gaussianInverseSymbol ρ χ h L W) := by
    unfold gaussianInverseSymbol
    exact ((contDiff_gaussianInverseCore hρ hχ hpos hv (L := L) (by linarith) W hW).const_smul
      (h ^ d * L ^ ((d : ℝ) / 2))).of_le
      (WithTop.coe_le_coe.mpr (le_top : ((2 * (d + 3) : ℕ) : ℕ∞) ≤ ⊤))
  have hb := hk _ B r hsmooth (tsupport_gaussianInverseSymbol ρ χ h L W) hB hderiv hr x
  simpa only [B, mul_assoc] using hb
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.KernelScale ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
theorem kernelProfile_enlarged_scale {d : ℕ} {c : ℝ} (hc : 1 ≤ c) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.kernelProfile d (c⁻¹ • x) ≤ c ^ (2 * (d + 3)) * OAI.Analysis.Calculus.Current.kernelProfile d x := by
  have hcpos : 0 < c := by linarith
  have hn : ‖x‖ = c * ‖c⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos)]
    field_simp
  have hs : 1 + ‖x‖ ^ 2 ≤ c ^ 2 * (1 + ‖c⁻¹ • x‖ ^ 2) := by
    rw [hn]
    nlinarith [sq_nonneg (c - 1)]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖x‖ ^ 2) hs (d + 3)
  rw [mul_pow, ← pow_mul] at hp
  rw [kernelProfile_eq_inv_pow, kernelProfile_eq_inv_pow,
    ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [one_mul] using hp
theorem smoothingKernel_enlarged_scale {d : ℕ} {c h : ℝ} (hc : 1 ≤ c) (hh : 0 < h)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.smoothingKernel d (c * h) x ≤ c ^ (2 * (d + 3)) * OAI.Analysis.Calculus.Current.smoothingKernel d h x := by
  have hcpos : 0 < c := by linarith
  have hcInv : (c ^ (d + 1))⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hc)
  have hp := kernelProfile_enlarged_scale hc (h⁻¹ • x)
  have hnorm : (c * h)⁻¹ • x = c⁻¹ • (h⁻¹ • x) := by
    rw [smul_smul, mul_inv_rev, mul_comm]
  unfold OAI.Analysis.Calculus.Current.smoothingKernel
  rw [mul_pow, mul_inv_rev, hnorm]
  have hK : 0 ≤ OAI.Analysis.Calculus.Current.kernelConstant d := (OAI.Analysis.Calculus.Current.kernelConstant_pos d).le
  calc
    _ ≤ OAI.Analysis.Calculus.Current.kernelConstant d * (h ^ (d + 1))⁻¹ * OAI.Analysis.Calculus.Current.kernelProfile d (c⁻¹ • (h⁻¹ • x)) := by
      have hz : 0 ≤ OAI.Analysis.Calculus.Current.kernelProfile d (c⁻¹ • (h⁻¹ • x)) := (OAI.Analysis.Calculus.Current.kernelProfile_pos d _).le
      nlinarith [mul_le_mul_of_nonneg_left hcInv
        (show 0 ≤ OAI.Analysis.Calculus.Current.kernelConstant d * (h ^ (d + 1))⁻¹ * OAI.Analysis.Calculus.Current.kernelProfile d (c⁻¹ • (h⁻¹ • x)) by positivity)]
    _ ≤ OAI.Analysis.Calculus.Current.kernelConstant d * (h ^ (d + 1))⁻¹ * (c ^ (2 * (d + 3)) * OAI.Analysis.Calculus.Current.kernelProfile d (h⁻¹ • x)) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring
theorem smoothingKernel_two_pi {d : ℕ} {h : ℝ} (hh : 0 < h) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.smoothingKernel d (2 * Real.pi * h) x ≤
      (2 * Real.pi) ^ (2 * (d + 3)) * OAI.Analysis.Calculus.Current.smoothingKernel d h x :=
  smoothingKernel_enlarged_scale (by linarith [Real.pi_gt_three]) hh x
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.RotatedKernel ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
theorem smoothingKernel_rotation {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h : ℝ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.smoothingKernel d h (R x) = OAI.Analysis.Calculus.Current.smoothingKernel d h x := by
  simp only [OAI.Analysis.Calculus.Current.smoothingKernel, OAI.Analysis.Calculus.Current.kernelProfile, norm_smul, R.norm_map]
public def rotatedPeriodicSmoothingKernel {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h : ℝ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : ℝ :=
  periodicSmoothingKernel d h (R.symm x)
theorem rotated_periodized_kernel_le_smoothing {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {h : ℝ} (hh : 0 < h)
    {K : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ x, ‖K x‖ ≤ C * OAI.Analysis.Calculus.Current.smoothingKernel d h x) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    Summable (fun k : spatialIntegerLattice d => ‖K (x + (100 : ℝ) • R (k : OAI.Analysis.Calculus.Current.SpatialSpace d))‖) ∧
    ‖∑' k : spatialIntegerLattice d, K (x + (100 : ℝ) • R (k : OAI.Analysis.Calculus.Current.SpatialSpace d))‖ ≤
      C * rotatedPeriodicSmoothingKernel R h x := by
  have hb : ∀ y, ‖K (R y)‖ ≤ C * OAI.Analysis.Calculus.Current.smoothingKernel d h y := by
    intro y
    simpa only [smoothingKernel_rotation R] using hK (R y)
  have hh := periodized_kernel_le_smoothing hh hC hb (R.symm x)
  simpa only [map_add, map_smul, LinearIsometryEquiv.apply_symm_apply,
    rotatedPeriodicSmoothingKernel] using hh
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.AngularKernel ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set
open scoped ContDiff
open OAI.Analysis.Calculus.Current
theorem gaussianForwardAngularKernel_bound {d : ℕ} (j : Fin 2) {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ w₀ →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L → ∀ x,
      ‖scaledInverseKernel (gaussianForwardSymbol j ρ χ h L W) (2 * Real.pi * h) x‖ ≤
        (C * (h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2)) *
          OAI.Analysis.Calculus.Current.smoothingKernel d h x := by
  obtain ⟨A, hA, ha⟩ := gaussianForwardKernel_bound_at_scale j hρ hcρ hχ hcχ hpos w₀
  refine ⟨A * (2 * Real.pi) ^ (2 * (d + 3)), by positivity, ?_⟩
  intro W hW h hh L hL x
  have hb := ha W hW h hh L hL (2 * Real.pi * h) (by positivity) x
  apply hb.trans
  have hc := mul_le_mul_of_nonneg_left (smoothingKernel_two_pi hh x)
    (show 0 ≤ A * (h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2) by positivity)
  convert hc using 1 ; ring
theorem gaussianInverseAngularKernel_bound {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ tsupport ρ, ‖gaussianVelocity η‖ ≤ 1)
    (Rχ RW : ℝ) (hsupp : tsupport χ ⊆ Metric.closedBall 0 Rχ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ 1 →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L → Real.sqrt L * ‖W‖ ≤ RW → ∀ x,
      ‖scaledInverseKernel (gaussianInverseSymbol ρ χ h L W) (2 * Real.pi * h) x‖ ≤
        (C * h ^ d * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 + d / 2)) *
          OAI.Analysis.Calculus.Current.smoothingKernel d h x := by
  obtain ⟨A, hA, ha⟩ := gaussianInverseKernel_bound_at_scale hρ hcρ hχ hcχ hpos hv Rχ RW hsupp
  refine ⟨A * (2 * Real.pi) ^ (2 * (d + 3)), by positivity, ?_⟩
  intro W hW h hh L hL hRW x
  have hb := ha W hW h hh L hL hRW (2 * Real.pi * h) (by positivity) x
  apply hb.trans
  have hc := mul_le_mul_of_nonneg_left (smoothingKernel_two_pi hh x)
    (show 0 ≤ A * h ^ d * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 + d / 2) by positivity)
  convert hc using 1 ; ring
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.WaveBounds ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set
open scoped ContDiff
open OAI.Analysis.Calculus.Current
theorem finiteMultiplier_sq_bound {d : ℕ} {ι : Type*} [Fintype ι]
    {b : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    {r h C : ℝ} (hr : 0 < r) (hh : 0 < h) (hC : 0 ≤ C)
    (hK : ∀ y, ‖scaledInverseKernel b r y‖ ≤ C * OAI.Analysis.Calculus.Current.smoothingKernel d h y)
    (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖finiteWave ξ (fun i => b (r • ξ i) * a i) x‖ ^ 2 ≤ C ^ 2 * smoothedSquare h (finiteWave ξ a) x := by
  have hh := convolution_sq_le_smoothedSquare hh (continuous_finiteWave ξ a).measurable
    (norm_finiteWave_le ξ a) hC hK x
  rwa [scaledKernel_finiteWave hb hc hr ξ a x] at hh
public def gaussianWaveOutput {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin 2)
    (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ) (h L : ℝ)
    (W : TransverseSpace d) (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  finiteWave ξ (fun i => gaussianForwardSymbol j ρ χ h L W ((2 * Real.pi * h) • ξ i) * a i)
theorem gaussianWaveOutput_sq_bound {d : ℕ} (j : Fin 2) {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ w₀ →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L → ∀ {ι : Type} [Fintype ι],
      ∀ (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d),
      ‖gaussianWaveOutput j ρ χ h L W ξ a x‖ ^ 2 ≤
        (C * (h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2)) ^ 2 *
          smoothedSquare h (finiteWave ξ a) x := by
  obtain ⟨C, hC, hkernel⟩ := gaussianForwardAngularKernel_bound j hρ hcρ hχ hcχ hpos w₀
  refine ⟨C, hC, ?_⟩
  intro W hW h hh L hL ι _ ξ a x
  have hb : ContDiff ℝ ∞ (gaussianForwardSymbol j ρ χ h L W) := by
    unfold gaussianForwardSymbol
    exact (contDiff_gaussianForwardCore j hρ hχ hpos (L := L) (by linarith) W).const_smul
      ((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2))
  have hc : HasCompactSupport (gaussianForwardSymbol j ρ χ h L W) :=
    hcρ.of_isClosed_subset (isClosed_tsupport _) (tsupport_gaussianForwardSymbol j ρ χ h L W)
  exact finiteMultiplier_sq_bound hb hc (by positivity) hh (by positivity)
    (hkernel W hW h hh L hL) ξ a x
theorem cutoff_one_mem_tsupport {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} {s : ℝ} {η : OAI.Analysis.Calculus.Current.SpatialSpace d}
    (h : radialAngularCutoff ρ χ s η = 1) : η ∈ tsupport ρ := by
  apply subset_tsupport
  intro hz
  simp [radialAngularCutoff, hz] at h
theorem gaussianWaveOutput_recovery {d : ℕ} {ι : Type*} [Fintype ι]
    {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {χ : TransverseSpace d → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ) (hχ : ContDiff ℝ ∞ χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ tsupport ρ, ‖gaussianVelocity η‖ ≤ 1)
    {h L : ℝ} (hh : 0 < h) (hL : 1 ≤ L) (W : TransverseSpace d) (hW : ‖W‖ ≤ 1)
    (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ)
    (hcut : ∀ i, radialAngularCutoff ρ χ (Real.sqrt L) ((2 * Real.pi * h) • ξ i) = 1)
    (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    (∫ y, scaledInverseKernel (gaussianInverseSymbol ρ χ h L W) (2 * Real.pi * h) (x - y) *
      gaussianWaveOutput 0 ρ χ h L W ξ a y) = finiteWave ξ a x := by
  have hb : ContDiff ℝ ∞ (gaussianInverseSymbol ρ χ h L W) := by
    unfold gaussianInverseSymbol
    exact (contDiff_gaussianInverseCore hρ hχ hpos hv (L := L) (by linarith) W hW).const_smul
      (h ^ d * L ^ ((d : ℝ) / 2))
  have hc : HasCompactSupport (gaussianInverseSymbol ρ χ h L W) :=
    hcρ.of_isClosed_subset (isClosed_tsupport _) (tsupport_gaussianInverseSymbol ρ χ h L W)
  unfold gaussianWaveOutput
  rw [scaledKernel_finiteWave hb hc (by positivity)]
  unfold finiteWave
  apply Finset.sum_congr rfl
  intro i _
  have hη := cutoff_one_mem_tsupport (hcut i)
  have he := gaussian_symbols_recover ρ χ (h := h) (L := L) hh (by linarith) W ((2 * Real.pi * h) • ξ i)
    (hpos _ hη) (gaussianB0_pos_of_small hW (hv _ hη)).ne'
  rw [hcut i, one_pow] at he
  have hc' : gaussianInverseSymbol ρ χ h L W ((2 * Real.pi * h) • ξ i) *
      (gaussianForwardSymbol 0 ρ χ h L W ((2 * Real.pi * h) • ξ i) * a i) = a i := by
    calc
      _ = (gaussianForwardSymbol 0 ρ χ h L W ((2 * Real.pi * h) • ξ i) *
        gaussianInverseSymbol ρ χ h L W ((2 * Real.pi * h) • ξ i)) * a i := by ring
      _ = a i := by rw [he, one_mul]
  exact congrArg (fun z : ℂ => z * planeWave (ξ i) x) hc'
theorem gaussianWaveOutput_inverse_sq_bound {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ tsupport ρ, ‖gaussianVelocity η‖ ≤ 1)
    (Rχ RW : ℝ) (hsupp : tsupport χ ⊆ Metric.closedBall 0 Rχ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : TransverseSpace d, ‖W‖ ≤ 1 →
      ∀ h : ℝ, 0 < h → ∀ L : ℝ, 1 ≤ L → Real.sqrt L * ‖W‖ ≤ RW →
      ∀ {ι : Type} [Fintype ι] (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ),
      (∀ i, radialAngularCutoff ρ χ (Real.sqrt L) ((2 * Real.pi * h) • ξ i) = 1) →
      ∀ x x' : OAI.Analysis.Calculus.Current.SpatialSpace d, ‖x - x'‖ ≤ h →
      ‖finiteWave ξ a x‖ ^ 2 ≤
        (C * h ^ d * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 + d / 2)) ^ 2 *
          3 ^ (d + 3) * smoothedSquare h (gaussianWaveOutput 0 ρ χ h L W ξ a) x' := by
  obtain ⟨C, hC, hkernel⟩ := gaussianInverseAngularKernel_bound hρ hcρ hχ hcχ hpos hv Rχ RW hsupp
  refine ⟨C, hC, ?_⟩
  intro W hW h hh L hL hRW ι _ ξ a hcut x x' hdist
  have hm : Measurable (gaussianWaveOutput 0 ρ χ h L W ξ a) :=
    (continuous_finiteWave ξ _).measurable
  have hb := convolution_sq_le_nearby_smoothedSquare hh hm (norm_finiteWave_le ξ _)
    (by positivity : 0 ≤ C * h ^ d * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 + d / 2))
    (hkernel W hW h hh L hL hRW) hdist
  rwa [gaussianWaveOutput_recovery hρ hcρ hχ hpos hv hh hL W hW ξ a hcut x] at hb
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.GaussianCurrent ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
theorem gaussianVelocity_apply {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) (i : Fin d) :
    gaussianVelocity η i = ((gaussianFrequencyK η)⁻¹ * η (some i) : ℝ) := by
  simp [gaussianVelocity, transverseFrequency, Complex.real_smul]
theorem gaussianVelocity_im {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) (i : Fin d) :
    (gaussianVelocity η i).im = 0 := by
  rw [gaussianVelocity_apply]
  simp
theorem gaussianB0_eq_timeFactor {d : ℕ} (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    gaussianB0 (W, η) = (currentTimeFactor W (gaussianVelocity η)).re := by
  have hi : inner ℝ (gaussianVelocity η) W =
      ∑ i, (W i * gaussianVelocity η i).re := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [gaussianVelocity_apply, real_inner_eq_re_inner (𝕜 := ℂ)]
    simp [RCLike.inner_apply]
  simp [gaussianB0, currentTimeFactor, hi, Complex.div_ofReal_re]
theorem gaussianB1_eq_timeFactor {d : ℕ} (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    gaussianB1 (W, η) = (currentTimeFactor W (gaussianVelocity η)).im := by
  have hi : inner ℝ (Complex.I • gaussianVelocity η) W =
      ∑ i, (W i * gaussianVelocity η i).im := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_eq_re_inner (𝕜 := ℂ)]
    simp [RCLike.inner_apply, gaussianVelocity_apply, Complex.mul_re, Complex.mul_im]
  simp [gaussianB1, currentTimeFactor, hi, Complex.div_ofReal_im]
theorem gaussian_squaredDistance {d : ℕ} (W : TransverseSpace d) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖W - gaussianVelocity η‖ ^ 2 =
      OAI.Analysis.Calculus.Current.squaredDistance W (fun i => (gaussianFrequencyK η)⁻¹ * η (some i)) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [OAI.Analysis.Calculus.Current.squaredDistance]
  apply Finset.sum_congr rfl
  intro i _
  simp [gaussianVelocity_apply]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Gaussian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
theorem norm_packetSpatialFrequency {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (v : Fin d → ℝ) :
    ‖packetSpatialFrequency κ v‖ = κ * (1 + (∑ j, v j * v j) / 2) / Real.sqrt 2 := by
  have hs : 0 ≤ ∑ j, v j * v j := Finset.sum_nonneg (fun j _ => mul_self_nonneg _)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum : (∑ j, (κ * v j) ^ 2) = κ ^ 2 * (∑ j, v j * v j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
  change ‖κ * (1 - (∑ j, v j * v j) / 2) / Real.sqrt 2‖ ^ 2 +
    (∑ j, ‖κ * v j‖ ^ 2) = _
  simp only [Real.norm_eq_abs, sq_abs]
  rw [hsum, div_pow, div_pow, hsq]
  ring
theorem gaussianFrequencyK_packet {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (v : Fin d → ℝ) :
    gaussianFrequencyK (packetSpatialFrequency κ v) = κ := by
  rw [gaussianFrequencyK, norm_packetSpatialFrequency hκ]
  change (κ * (1 - (∑ j, v j * v j) / 2) / Real.sqrt 2 +
    κ * (1 + (∑ j, v j * v j) / 2) / Real.sqrt 2) / Real.sqrt 2 = κ
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  nlinarith
theorem gaussianFrequencyK_smul {d : ℕ} {h : ℝ} (hh : 0 ≤ h) (η : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    gaussianFrequencyK (h • η) = h * gaussianFrequencyK η := by
  simp only [gaussianFrequencyK, PiLp.smul_apply, smul_eq_mul,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
  ring
theorem gaussianVelocity_smul {d : ℕ} {h : ℝ} (hh : h ≠ 0) (hh' : 0 ≤ h)
    (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : gaussianVelocity (h • η) = gaussianVelocity η := by
  rw [gaussianVelocity, gaussianFrequencyK_smul hh', map_smul, mul_inv_rev,
    mul_smul, inv_smul_smul₀ hh]
  rfl
theorem gaussianVelocity_packet {d : ℕ} {κ : ℝ} (hκ : 0 < κ) (v : Fin d → ℝ) :
    gaussianVelocity (packetSpatialFrequency κ v) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)).symm (fun i => (v i : ℂ)) := by
  unfold gaussianVelocity
  rw [gaussianFrequencyK_packet hκ.le]
  ext i
  simp [transverseFrequency, packetSpatialFrequency, Complex.real_smul, hκ.ne']
theorem gaussianVelocity_packet_apply {d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (v : Fin d → ℝ) (i : Fin d) : gaussianVelocity (packetSpatialFrequency κ v) i = (v i : ℂ) := by
  rw [gaussianVelocity_packet hκ]
  rfl
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Multiplier ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
public def transverseRatio {d : ℕ} (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : TransverseSpace d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)).symm (OAI.Analysis.Calculus.Current.ratio z)
public def currentScalarPart {d : ℕ} (j : Fin 2) (W v : Fin d → ℂ) : ℝ :=
  if j = 0 then (currentTimeFactor W v).re else (currentTimeFactor W v).im
theorem gaussianB_eq_currentScalarPart {d : ℕ} (j : Fin 2) (W : TransverseSpace d)
    (η : OAI.Analysis.Calculus.Current.SpatialSpace d) : gaussianB j (W, η) = currentScalarPart j W (gaussianVelocity η) := by
  unfold gaussianB currentScalarPart
  split
  · exact gaussianB0_eq_timeFactor W η
  · exact gaussianB1_eq_timeFactor W η
theorem packet_gaussian_distance {d : ℕ} {κ : ℝ} (hκ : 0 < κ) (v : Fin d → ℝ)
    (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    ‖transverseRatio z - gaussianVelocity (packetSpatialFrequency κ v)‖ ^ 2 =
      OAI.Analysis.Calculus.Current.squaredDistance (OAI.Analysis.Calculus.Current.ratio z) v := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  simp [gaussianVelocity_packet_apply hκ, transverseRatio]
theorem gaussianForwardSymbol_packet {d : ℕ} (j : Fin 2)
    (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    {h L κ : ℝ} (hh : 0 < h) (hL : 0 < L) (hκ : 0 < κ)
    (v : Fin d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hz : ‖z none‖ = h * L)
    (hcut : radialAngularCutoff ρ χ (Real.sqrt L) (h • packetSpatialFrequency κ v) = 1) :
    gaussianForwardSymbol j ρ χ h L (transverseRatio z) (h • packetSpatialFrequency κ v) =
      (currentScalarPart j (OAI.Analysis.Calculus.Current.ratio z) (fun i => (v i : ℂ)) : ℂ) *
        ((κ / ‖z none‖) ^ ((d : ℝ) / 2) : ℝ) *
        (Real.exp (-κ * ‖z none‖ / 2 * OAI.Analysis.Calculus.Current.squaredDistance (OAI.Analysis.Calculus.Current.ratio z) v) : ℝ) := by
  have hk : gaussianFrequencyK (h • packetSpatialFrequency κ v) = h * κ := by
    rw [gaussianFrequencyK_smul hh.le, gaussianFrequencyK_packet hκ.le]
  have hv : gaussianVelocity (h • packetSpatialFrequency κ v) =
      gaussianVelocity (packetSpatialFrequency κ v) := gaussianVelocity_smul hh.ne' hh.le _
  have hb : gaussianB j (transverseRatio z, h • packetSpatialFrequency κ v) =
      currentScalarPart j (OAI.Analysis.Calculus.Current.ratio z) (fun i => (v i : ℂ)) := by
    rw [gaussianB_eq_currentScalarPart, hv]
    congr 1
    funext i
    exact gaussianVelocity_packet_apply hκ v i
  rw [gaussianForwardSymbol_eq_source j ρ χ hh hL _ _ (by rw [hk]; positivity),
    hcut, one_mul, hb, hk, hv, packet_gaussian_distance hκ, hz]
  have hdiv : h * κ / (h * (h * L)) = κ / (h * L) := by field_simp
  rw [hdiv, Complex.ofReal_exp]
  congr 2
  push_cast
  ring
public def packetScalarCurrent {d : ℕ} {ι : Type*} [Fintype ι] (j : Fin 2)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : ℂ :=
  ∑ i, (currentScalarPart j (OAI.Analysis.Calculus.Current.ratio z) (fun k => (v i k : ℂ)) : ℂ) *
    currentModeScalar (κ i) (cR i) (cI i) (v i) x z
theorem gaussianWaveOutput_eq_packetScalarCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    {h L : ℝ} (hh : 0 < h) (hL : 0 < L)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ i, 0 < κ i)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hz : ‖z none‖ = h * L)
    (hcut : ∀ i, radialAngularCutoff ρ χ (Real.sqrt L) (h • packetSpatialFrequency (κ i) (v i)) = 1)
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    gaussianWaveOutput j ρ χ h L (transverseRatio z)
      (fun i => packetCycleFrequency (κ i) (v i))
      (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x) y =
    packetScalarCurrent j κ cR cI v (x - nullSpatialShift y) z := by
  unfold gaussianWaveOutput finiteWave packetScalarCurrent
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [scaled_packetCycleFrequency,
    gaussianForwardSymbol_packet j ρ χ hh hL (hκ i) (v i) z hz (hcut i)]
  unfold currentModeScalar
  rw [phaseComplex_translate_packet]
  push_cast
  ring
theorem waveCurrent_timeComponent_gaussian {d : ℕ} {ι : Type*} [Fintype ι]
    (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    {h L : ℝ} (hh : 0 < h) (hL : 0 < L)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ i, 0 < κ i)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hz : ‖z none‖ = h * L)
    (hcut : ∀ i, radialAngularCutoff ρ χ (Real.sqrt L) (h • packetSpatialFrequency (κ i) (v i)) = 1)
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Current.waveCurrent κ cR cI v (x - nullSpatialShift y) z) =
      ‖gaussianWaveOutput 0 ρ χ h L (transverseRatio z)
        (fun i => packetCycleFrequency (κ i) (v i))
        (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x) y‖ ^ 2 +
      ‖gaussianWaveOutput 1 ρ χ h L (transverseRatio z)
        (fun i => packetCycleFrequency (κ i) (v i))
        (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x) y‖ ^ 2 := by
  have hY : z none ≠ 0 := by
    intro he
    rw [he, norm_zero] at hz
    exact (mul_pos hh hL).ne' hz.symm
  rw [gaussianWaveOutput_eq_packetScalarCurrent 0 ρ χ hh hL κ cR cI v hκ x z hz hcut,
    gaussianWaveOutput_eq_packetScalarCurrent 1 ρ χ hh hL κ cR cI v hκ x z hz hcut]
  simpa [packetScalarCurrent, currentScalarPart] using
    waveCurrent_timeComponent_eq κ cR cI v hκ (x - nullSpatialShift y) z hY
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.RegularizedDensity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise
local instance {ι : Type*} [Fintype ι] : NormedAddCommGroup (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedAddCommGroup (ι → ι → Quaternion ℝ))
local instance {ι : Type*} [Fintype ι] : NormedSpace ℝ (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (NormedSpace ℝ (ι → ι → Quaternion ℝ))
local instance {ι : Type*} [Fintype ι] : ContinuousENorm (Matrix ι ι (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousENorm (ι → ι → Quaternion ℝ))
public def timeComponentCLM (d : ℕ) : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • OAI.Analysis.Calculus.Quaternion.currentQuadraticCLM (OAI.Analysis.Calculus.Current.timeVector d)
theorem timeComponentCLM_apply {d : ℕ} (A : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :
    timeComponentCLM d A = OAI.Analysis.Calculus.Current.timeComponent A := by
  rw [OAI.Analysis.Calculus.Current.timeComponent_eq_quadratic]
  change (1 / 2 : ℝ) * (star (OAI.Analysis.Calculus.Current.timeVector d) ⬝ᵥ (A *ᵥ OAI.Analysis.Calculus.Current.timeVector d)).re = _
  ring
theorem timeComponent_integral {d : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A : α → Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)}
    (hA : Integrable A μ) : OAI.Analysis.Calculus.Current.timeComponent (∫ x, A x ∂μ) = ∫ x, OAI.Analysis.Calculus.Current.timeComponent (A x) ∂μ := by
  calc
    _ = timeComponentCLM d (∫ x, A x ∂μ) := (timeComponentCLM_apply _).symm
    _ = ∫ x, timeComponentCLM d (A x) ∂μ := ((timeComponentCLM d).integral_comp_comm hA).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x => timeComponentCLM_apply (A x))
theorem nullSpatialShift_sub {d : ℕ} (x y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    nullSpatialShift (x - y) = nullSpatialShift x - nullSpatialShift y := by
  funext i
  cases i with
  | none => simp [nullSpatialShift, sub_div] ; ring
  | some i => cases i <;> simp [nullSpatialShift, sub_div] <;> ring
public def packetGaussianField {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    (h L : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  gaussianWaveOutput j ρ χ h L (transverseRatio z)
    (fun i => packetCycleFrequency (κ i) (v i))
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x)
theorem continuous_packetGaussianField {d : ℕ} {ι : Type*} [Fintype ι]
    (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    (h L : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    Continuous (packetGaussianField j ρ χ h L κ cR cI v x z) := continuous_finiteWave _ _
theorem packetGaussianField_periodic_of_dual {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (j : Fin 2) (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    (h L : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hfreq : ∀ i l, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single l 1)) = (m : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (k : Option (Fin d) → ℤ) :
    packetGaussianField j ρ χ h L κ cR cI v x z (y + (100 : ℝ) • R (latticeIntegerVector k)) =
      packetGaussianField j ρ χ h L κ cR cI v x z y := by
  apply finiteWave_periodic_integer
  intro i
  choose m hm using hfreq i
  exact ⟨∑ l, k l * m l, packetCycleFrequency_lattice_integer R (κ i) (v i) m hm k⟩
theorem latticeRegularizedCurrent_time_gaussian {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    {h L : ℝ} (hh : 0 < h) (hL : 0 < L) (a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ i, 0 < κ i)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hz : ‖z none‖ = h * L)
    (hcut : ∀ i, radialAngularCutoff ρ χ (Real.sqrt L) (h • packetSpatialFrequency (κ i) (v i)) = 1)
    (hfreq : ∀ i l, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single l 1)) = (m : ℝ) * (2 * Real.pi) / 100)
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v (x - nullSpatialShift y) z) =
      OAI.Analysis.Calculus.Current.phaseCutoff (OAI.Analysis.Calculus.Current.phi z / (a : ℂ)) *
        (smoothedSquare h (packetGaussianField 0 ρ χ h L κ cR cI v x z) y +
         smoothedSquare h (packetGaussianField 1 ρ χ h L κ cR cI v x z) y) +
      h ^ (50 * (d + 1)) * OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z) := by
  let := latticeKernelMeasure_isProbability R h hh
  have hp := fun j => packetGaussianField_periodic_of_dual R j ρ χ h L κ cR cI v hfreq x z
  have hY : z none ≠ 0 := by
    intro he
    rw [he, norm_zero] at hz
    exact (mul_pos hh hL).ne' hz.symm
  have hA := integrable_latticeWave_translates R h hh κ cR cI v (x - nullSpatialShift y) z hY
  have hi (j : Fin 2) : Integrable (fun t =>
      ‖packetGaussianField j ρ χ h L κ cR cI v x z (y - R (spatialCubeVector t))‖ ^ 2)
      (latticeKernelMeasure R h) := by
    have hc : Continuous (fun t => packetGaussianField j ρ χ h L κ cR cI v x z
        (y - R (spatialCubeVector t))) :=
      (continuous_packetGaussianField j ρ χ h L κ cR cI v x z).comp
        (continuous_const.sub (R.continuous.comp (continuous_spatialCubeVector d)))
    exact (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [latticeRegularizedCurrent, OAI.Analysis.Calculus.Current.regularizedCurrent, OAI.Analysis.Calculus.Current.timeComponent_add, OAI.Analysis.Calculus.Current.timeComponent_smul,
    OAI.Analysis.Calculus.Current.cutoffCurrent, OAI.Analysis.Calculus.Current.timeComponent_smul, OAI.Analysis.Calculus.Current.averagedWaveCurrent, timeComponent_integral hA]
  congr 2
  calc
    _ = ∫ t, (‖packetGaussianField 0 ρ χ h L κ cR cI v x z (y - R (spatialCubeVector t))‖ ^ 2 +
        ‖packetGaussianField 1 ρ χ h L κ cR cI v x z (y - R (spatialCubeVector t))‖ ^ 2)
        ∂latticeKernelMeasure R h := by
      apply integral_congr_ae
      filter_upwards [] with t
      have he : x - nullSpatialShift y + latticeCubeShift R t =
          x - nullSpatialShift (y - R (spatialCubeVector t)) := by
        rw [nullSpatialShift_sub]
        unfold latticeCubeShift
        abel
      rw [he]
      exact waveCurrent_timeComponent_gaussian ρ χ hh hL κ cR cI v hκ x z hz hcut _
    _ = _ := by
      rw [integral_add (hi 0) (hi 1),
        integral_latticeKernel_square R hh _ (continuous_packetGaussianField 0 ρ χ h L κ cR cI v x z) (hp 0),
        integral_latticeKernel_square R hh _ (continuous_packetGaussianField 1 ρ χ h L κ cR cI v x z) (hp 1)]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.DensityBounds ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current Set
open scoped ContDiff
public def packetBaseWave {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ :=
  finiteWave (fun i => packetCycleFrequency (κ i) (v i))
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x)
theorem smoothedSquare_le_of_sq_le {d : ℕ} {h : ℝ} (hh : 0 < h)
    {f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {B : ℝ} (hf : ∀ y, ‖f y‖ ^ 2 ≤ B) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    smoothedSquare h f x ≤ B := by
  have hB : 0 ≤ B := (sq_nonneg ‖f 0‖).trans (hf 0)
  have hJ := (OAI.Analysis.Calculus.Current.integrable_smoothingKernel d h hh.ne').comp_sub_left x
  have hb := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun y => mul_nonneg (OAI.Analysis.Calculus.Current.smoothingKernel_pos d h hh _).le (sq_nonneg ‖f y‖))
    (hJ.mul_const B) (Filter.Eventually.of_forall fun y =>
      mul_le_mul_of_nonneg_left (hf y) (OAI.Analysis.Calculus.Current.smoothingKernel_pos d h hh _).le)
  simpa only [smoothedSquare, integral_mul_const, integral_sub_left_eq_self,
    OAI.Analysis.Calculus.Current.integral_smoothingKernel d h hh, one_mul] using hb
theorem smoothed_gaussian_zero_le_density {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    {h L : ℝ} (hh : 0 < h) (hL : 0 < L) (a : ℝ) (ha : a ≠ 0)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ i, 0 < κ i)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hz : ‖z none‖ = h * L)
    (hcut : ∀ i, radialAngularCutoff ρ χ (Real.sqrt L) (h • packetSpatialFrequency (κ i) (v i)) = 1)
    (hfreq : ∀ i l, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single l 1)) = (m : ℝ) * (2 * Real.pi) / 100)
    (hr : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z ≤ 0) (hpatch : ‖OAI.Analysis.Calculus.Current.phi z / (a : ℂ)‖ ≤ 1 / 100)
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    smoothedSquare h (packetGaussianField 0 ρ χ h L κ cR cI v x z) y ≤
      OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v (x - nullSpatialShift y) z) := by
  have hY : z none ≠ 0 := by
    intro he
    rw [he, norm_zero] at hz
    exact (mul_pos hh hL).ne' hz.symm
  rw [latticeRegularizedCurrent_time_gaussian R ρ χ hh hL a κ cR cI v hκ x z hz hcut hfreq,
    OAI.Analysis.Calculus.Current.phaseCutoff_eq_one _ hpatch, one_mul]
  have h0 := smoothedSquare_nonneg hh (packetGaussianField 1 ρ χ h L κ cR cI v x z) y
  have h1 := mul_nonneg (pow_nonneg hh.le (50 * (d + 1)))
    (OAI.Analysis.Calculus.Current.fiberTimeComponent_pos_on_fiber a z ha hY hr).le
  change 0 ≤ h ^ (50 * (d + 1)) * OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z) at h1
  linarith
theorem packet_density_recovery {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ tsupport ρ, ‖gaussianVelocity η‖ ≤ 1)
    (Rχ RW : ℝ) (hsupp : tsupport χ ⊆ Metric.closedBall 0 Rχ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
      (h L a : ℝ), 0 < h → 1 ≤ L → a ≠ 0 → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ), (∀ i, 0 < κ i) →
      ∀ (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ), ‖z none‖ = h * L →
      ‖transverseRatio z‖ ≤ 1 → Real.sqrt L * ‖transverseRatio z‖ ≤ RW →
      (∀ i, radialAngularCutoff ρ χ (Real.sqrt L) (h • packetSpatialFrequency (κ i) (v i)) = 1) →
      (∀ i l, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
        (R (EuclideanSpace.single l 1)) = (m : ℝ) * (2 * Real.pi) / 100) →
      OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z ≤ 0 → ‖OAI.Analysis.Calculus.Current.phi z / (a : ℂ)‖ ≤ 1 / 100 →
      ∀ y y' : OAI.Analysis.Calculus.Current.SpatialSpace d, ‖y - y'‖ ≤ h →
      ‖packetBaseWave κ cR cI v x y‖ ^ 2 ≤
        (C * h ^ d * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 + d / 2)) ^ 2 *
          3 ^ (d + 3) * OAI.Analysis.Calculus.Current.timeComponent
            (latticeRegularizedCurrent R h a κ cR cI v (x - nullSpatialShift y') z) := by
  obtain ⟨C, hC, hc⟩ := gaussianWaveOutput_inverse_sq_bound hρ hcρ hχ hcχ hpos hv Rχ RW hsupp
  refine ⟨C, hC, ?_⟩
  intro R h L a hh hL ha ι _ κ cR cI v hκ x z hz hW hRW hcut hfreq hr hpatch y y' hdist
  have hcut' : ∀ i, radialAngularCutoff ρ χ (Real.sqrt L)
      ((2 * Real.pi * h) • packetCycleFrequency (κ i) (v i)) = 1 := by
    intro i
    rw [scaled_packetCycleFrequency]
    exact hcut i
  have hb := hc (transverseRatio z) hW h hh L hL hRW
    (fun i => packetCycleFrequency (κ i) (v i))
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x) hcut' y y' hdist
  exact hb.trans (mul_le_mul_of_nonneg_left
    (smoothed_gaussian_zero_le_density R ρ χ hh (by linarith) a ha κ cR cI v hκ x z hz hcut hfreq hr hpatch y')
    (by positivity))
theorem packetGaussianField_smoothed_upper {d : ℕ} (j : Fin 2)
    {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {χ : TransverseSpace d → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h L : ℝ), 0 < h → 1 ≤ L →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
        (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ), ‖transverseRatio z‖ ≤ w₀ →
      ∀ B : ℝ, (∀ y, ‖packetBaseWave κ cR cI v x y‖ ≤ B) → ∀ y,
      smoothedSquare h (packetGaussianField j ρ χ h L κ cR cI v x z) y ≤
        (C * (h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2)) ^ 2 * B ^ 2 := by
  obtain ⟨C, hC, hc⟩ := gaussianWaveOutput_sq_bound j hρ hcρ hχ hcχ hpos w₀
  refine ⟨C, hC, ?_⟩
  intro h L hh hL ι _ κ cR cI v x z hW B hB y
  apply smoothedSquare_le_of_sq_le hh
  intro y'
  have hb := hc (transverseRatio z) hW h hh L hL
    (fun i => packetCycleFrequency (κ i) (v i))
    (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x) y'
  exact hb.trans (mul_le_mul_of_nonneg_left
    (smoothedSquare_le_of_sq_le hh (fun y => pow_le_pow_left₀ (norm_nonneg _) (hB y) 2) y')
    (sq_nonneg _))
theorem packet_density_upper {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
      (h L a : ℝ), 0 < h → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ), (∀ i, 0 < κ i) →
      ∀ (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ), ‖z none‖ = h * L →
      ‖transverseRatio z‖ ≤ w₀ →
      (∀ i, radialAngularCutoff ρ χ (Real.sqrt L) (h • packetSpatialFrequency (κ i) (v i)) = 1) →
      (∀ i l, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
        (R (EuclideanSpace.single l 1)) = (m : ℝ) * (2 * Real.pi) / 100) →
      ∀ B : ℝ, (∀ y, ‖packetBaseWave κ cR cI v x y‖ ≤ B) → ∀ y,
      OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v (x - nullSpatialShift y) z) ≤
        C * ((h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2)) ^ 2 * B ^ 2 +
        h ^ (50 * (d + 1)) * OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z) := by
  obtain ⟨C₀, hC₀, hc₀⟩ := packetGaussianField_smoothed_upper 0 hρ hcρ hχ hcχ hpos w₀
  obtain ⟨C₁, hC₁, hc₁⟩ := packetGaussianField_smoothed_upper 1 hρ hcρ hχ hcχ hpos w₀
  refine ⟨C₀ ^ 2 + C₁ ^ 2, by positivity, ?_⟩
  intro R h L a hh hL ι _ κ cR cI v hκ x z hz hW hcut hfreq B hB y
  rw [latticeRegularizedCurrent_time_gaussian R ρ χ hh (by linarith) a κ cR cI v hκ x z hz hcut hfreq]
  apply add_le_add _ le_rfl
  have hn := add_nonneg
    (smoothedSquare_nonneg hh (packetGaussianField 0 ρ χ h L κ cR cI v x z) y)
    (smoothedSquare_nonneg hh (packetGaussianField 1 ρ χ h L κ cR cI v x z) y)
  have hp := mul_le_of_le_one_left hn (OAI.Analysis.Calculus.Current.phaseCutoff_le_one (OAI.Analysis.Calculus.Current.phi z / (a : ℂ)))
  apply hp.trans
  have hb := add_le_add (hc₀ h L hh hL κ cR cI v x z hW B hB y)
    (hc₁ h L hh hL κ cR cI v x z hW B hB y)
  convert hb using 1 ; ring
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SpatialCellL2 ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current _root_.MeasureTheory Set
public def spatialUnitCell (d : ℕ) : Set (OAI.Analysis.Calculus.Current.SpatialSpace d) := {x | ∀ i, x i ∈ Ioc 0 1}
public def spatialCellMap {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.SpatialSpace d →L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d := (100 : ℝ) • R.toContinuousLinearMap
public def physicalSpatialCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) : Set (OAI.Analysis.Calculus.Current.SpatialSpace d) :=
  spatialCellMap R '' spatialUnitCell d
theorem integral_spatialUnitCell {d : ℕ} (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℝ) :
    (∫ x in spatialUnitCell d, f x) =
      ∫ q in {q : Option (Fin d) → ℝ | ∀ i, q i ∈ Ioc 0 1}, f (spatialFromCoordinates q) := by
  have hp := (PiLp.volume_preserving_ofLp (Option (Fin d))).setIntegral_preimage_emb
    (PiLp.homeomorph 2 (fun _ : Option (Fin d) => ℝ)).measurableEmbedding
    (fun q => f (spatialFromCoordinates q)) {q : Option (Fin d) → ℝ | ∀ i, q i ∈ Ioc 0 1}
  have hx (x : OAI.Analysis.Calculus.Current.SpatialSpace d) : spatialFromCoordinates x.ofLp = x := rfl
  simpa only [spatialUnitCell, hx] using! hp
theorem integral_physicalSpatialCell {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℝ) :
    (∫ x in physicalSpatialCell R, f x) =
      |LinearMap.det (spatialCellMap R).toLinearMap| *
        ∫ q in {q : Option (Fin d) → ℝ | ∀ i, q i ∈ Ioc 0 1},
          f ((100 : ℝ) • R (spatialFromCoordinates q)) := by
  have hi : Function.Injective (spatialCellMap R) := by
    intro x y he
    apply R.injective
    have hh := congrArg (fun z : OAI.Analysis.Calculus.Current.SpatialSpace d => (100 : ℝ)⁻¹ • z) he
    simpa [spatialCellMap, smul_smul] using hh
  have hs : MeasurableSet (spatialUnitCell d) := by
    unfold spatialUnitCell
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i : Option (Fin d) =>
      (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1)).preimage
        (EuclideanSpace.proj i : OAI.Analysis.Calculus.Current.SpatialSpace d →L[ℝ] ℝ).continuous.measurable
  have hJ := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := spatialCellMap R) (f' := fun _ => spatialCellMap R) (s := spatialUnitCell d)
    hs (fun x _ => (spatialCellMap R).hasFDerivAt.hasFDerivWithinAt) hi.injOn f
  rw [physicalSpatialCell, hJ]
  simp only [smul_eq_mul]
  rw [integral_const_mul, integral_spatialUnitCell]
  rfl
theorem integral_sq_physicalSpatialCell {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d)
    (m : ι → Option (Fin d) → ℤ) (hinj : Function.Injective m) (a : ι → ℂ)
    (hm : ∀ j i, inner ℝ (ξ j) (R (EuclideanSpace.single i 1)) = (m j i : ℝ) / 100) :
    (∫ x in physicalSpatialCell R, ‖finiteWave ξ a x‖ ^ 2) =
      |LinearMap.det (spatialCellMap R).toLinearMap| * ∑ i, ‖a i‖ ^ 2 := by
  rw [integral_physicalSpatialCell, integral_sq_spatialCoordinates R ξ m hinj a hm]
theorem physicalSpatialCell_multiplier_L2 {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d)
    (m : ι → Option (Fin d) → ℤ) (hinj : Function.Injective m) (a b : ι → ℂ)
    (hm : ∀ j i, inner ℝ (ξ j) (R (EuclideanSpace.single i 1)) = (m j i : ℝ) / 100)
    {B : ℝ} (hb : ∀ i, ‖b i‖ ≤ B) :
    (∫ x in physicalSpatialCell R, ‖finiteWave ξ (fun i => b i * a i) x‖ ^ 2) ≤
      B ^ 2 * ∫ x in physicalSpatialCell R, ‖finiteWave ξ a x‖ ^ 2 := by
  rw [integral_sq_physicalSpatialCell R ξ m hinj _ hm,
    integral_sq_physicalSpatialCell R ξ m hinj a hm]
  have hs : (∑ i, ‖b i * a i‖ ^ 2) ≤ B ^ 2 * ∑ i, ‖a i‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb i) 2) (sq_nonneg _)
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hs
    (abs_nonneg (LinearMap.det (spatialCellMap R).toLinearMap))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.L2 ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current _root_.MeasureTheory
open scoped ContDiff
theorem packetCycleFrequency_basis {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (κ : ℝ) (v : Fin d → ℝ)
    (m : Option (Fin d) → ℤ)
    (hm : ∀ i, inner ℝ (packetSpatialFrequency κ v) (R (EuclideanSpace.single i 1)) =
      (m i : ℝ) * (2 * Real.pi) / 100) (i : Option (Fin d)) :
    inner ℝ (packetCycleFrequency κ v) (R (EuclideanSpace.single i 1)) = (m i : ℝ) / 100 := by
  rw [packetCycleFrequency, inner_smul_left, hm]
  simp only [starRingEnd_apply, star_trivial]
  field_simp
theorem integral_sq_packetBaseWave {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hinj : Function.Injective m)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) :
    (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v x y‖ ^ 2) =
      |LinearMap.det (spatialCellMap R).toLinearMap| * ∑ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ^ 2 := by
  unfold packetBaseWave
  rw [integral_sq_physicalSpatialCell R _ m hinj _
    (fun j => packetCycleFrequency_basis R (κ j) (v j) (m j) (hm j))]
  simp only [OAI.Analysis.Calculus.Current.phaseComplex_norm]
theorem packetGaussianField_L2 {d : ℕ} (j : Fin 2)
    {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ} {χ : TransverseSpace d → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
      (h L : ℝ), 0 < h → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ),
      Function.Injective m →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m k i : ℝ) * (2 * Real.pi) / 100) →
      ∀ (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ), ‖transverseRatio z‖ ≤ w₀ →
      (∫ y in physicalSpatialCell R, ‖packetGaussianField j ρ χ h L κ cR cI v x z y‖ ^ 2) ≤
        (C * (h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) ^ 2 *
          ∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v x y‖ ^ 2 := by
  obtain ⟨C, hC, hc⟩ := gaussianForwardSymbol_sup j hρ hcρ hχ hcχ hpos w₀
  refine ⟨C, hC, ?_⟩
  intro R h L hh hL ι _ κ cR cI v m hinj hm x z hW
  apply physicalSpatialCell_multiplier_L2 R _ m hinj _ _
    (fun k => packetCycleFrequency_basis R (κ k) (v k) (m k) (hm k))
  intro k
  exact hc (transverseRatio z) hW h hh L hL _
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Physical.Background ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
open OAI.Analysis.Calculus.Quaternion
open scoped Matrix
public def physicalPhaseRow {d : ℕ} (z : Index d → ℂ) : Option (Fin d) → ℂ
  | none => (Real.sqrt 2)⁻¹ • (1 - fiberQuadratic (ratio z) / 2)
  | some i => ratio z i
theorem physicalPhaseRow_eq_jacobian {d : ℕ} (z : Index d → ℂ) :
    physicalPhaseRow z = physicalFiberJacobian 1 10 z none := by
  funext b
  cases b with
  | none =>
    simp [physicalPhaseRow, physicalFiberJacobian, fiberJacobian, phaseRow, fiberQuadratic]
    ring
  | some i => simp [physicalPhaseRow, physicalFiberJacobian, fiberJacobian, phaseRow]
theorem fderiv_physicalPhi_single {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ)
    (hY : physicalEmbedding τ q none ≠ 0) (b : Option (Fin d)) :
    fderiv ℂ (fun p => phi (physicalEmbedding τ p)) q (Pi.single b 1) =
      physicalPhaseRow (physicalEmbedding τ q) b := by
  have he : (fun p : Option (Fin d) → ℂ => fiberMap 1 10 (physicalEmbedding τ p) none) =
      (fun p => phi (physicalEmbedding τ p)) := by funext p; simp [fiberMap]
  rw [physicalPhaseRow_eq_jacobian, ← he]
  exact fderiv_physicalFiberMap_single 1 10 τ q hY none b
public def physicalBackgroundHessian {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) OAI.Analysis.Calculus.Quaternion.Q :=
  OAI.Analysis.Calculus.Quaternion.imaginaryHessian (fun p => ‖phi (physicalEmbedding τ p)‖ ^ 2) q
theorem physicalBackgroundHessian_diag {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ)
    (hY : physicalEmbedding τ q none ≠ 0) (b : Option (Fin d)) :
    (physicalBackgroundHessian τ q b b).re = 4 * ‖physicalPhaseRow (physicalEmbedding τ q) b‖ ^ 2 := by
  have he : (fun p : Option (Fin d) → ℂ => fiberMap 1 10 (physicalEmbedding τ p) none) =
      (fun p => phi (physicalEmbedding τ p)) := by funext p; simp [fiberMap]
  have hf : ContDiffAt ℂ 2 (fun p => phi (physicalEmbedding τ p)) q := by
    rw [← he]
    exact (contDiffAt_fiberMap_complex 1 10 (physicalEmbedding τ q) hY none).comp q
      (contDiff_physicalEmbedding_complex τ).contDiffAt
  rw [physicalBackgroundHessian, OAI.Analysis.Calculus.Quaternion.imaginaryHessian_norm_sq hf,
    fderiv_physicalPhi_single τ q hY b]
  simp [complexK, Complex.mul_re, pow_two]
  simpa only [Complex.normSq_apply, pow_two] using
    Complex.normSq_eq_norm_sq (physicalPhaseRow (physicalEmbedding τ q) b)
theorem physicalBackgroundHessian_trace_formula {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ)
    (hY : physicalEmbedding τ q none ≠ 0) :
    (∑ b, (physicalBackgroundHessian τ q b b).re) =
      2 * ‖1 - fiberQuadratic (ratio (physicalEmbedding τ q)) / 2‖ ^ 2 +
        4 * ∑ i, ‖ratio (physicalEmbedding τ q) i‖ ^ 2 := by
  simp only [physicalBackgroundHessian_diag τ q hY, Fintype.sum_option, physicalPhaseRow,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Finset.mul_sum]
  ring
theorem physicalBackgroundHessian_trace_bounds {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0)
    (hr : physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    1 ≤ (∑ b, (physicalBackgroundHessian τ q b b).re) ∧
      (∑ b, (physicalBackgroundHessian τ q b b).re) ≤ 3 := by
  let z := physicalEmbedding τ q
  have hW := fiber_ratio_bound (1 / 10) a z (by norm_num) hr
  have hW0 : 0 ≤ ∑ i, ‖ratio z i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hQ := (norm_fiberQuadratic_le (ratio z)).trans hW
  have hq : ‖fiberQuadratic (ratio z) / 2‖ ≤ (1 / 200 : ℝ) := by
    rw [norm_div]
    norm_num
    linarith
  have hu := norm_sub_le (1 : ℂ) (fiberQuadratic (ratio z) / 2)
  have hl := norm_sub_norm_le (1 : ℂ) (fiberQuadratic (ratio z) / 2)
  simp only [norm_one] at hu hl
  have hNl : (199 / 200 : ℝ) ≤ ‖1 - fiberQuadratic (ratio z) / 2‖ := by linarith
  have hNu : ‖1 - fiberQuadratic (ratio z) / 2‖ ≤ (201 / 200 : ℝ) := by linarith
  rw [physicalBackgroundHessian_trace_formula τ q hY]
  change 1 ≤ 2 * ‖1 - fiberQuadratic (ratio z) / 2‖ ^ 2 + 4 * ∑ i, ‖ratio z i‖ ^ 2 ∧
    2 * ‖1 - fiberQuadratic (ratio z) / 2‖ ^ 2 + 4 * ∑ i, ‖ratio z i‖ ^ 2 ≤ 3
  constructor <;> nlinarith [norm_nonneg (1 - fiberQuadratic (ratio z) / 2)]
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.BarrierDeterminant ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Matrix OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Dirichlet
open scoped MatrixOrder ComplexOrder
theorem mooreDifferential_identity_matrix {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : D.IsHermitian) :
    OAI.LinearAlgebra.Moore.mooreDifferential n 1 D = ∑ i, (D i i).re := by
  simpa only [OAI.LinearAlgebra.Moore.mooreDet_identity, Matrix.one_mul, one_mul] using
    OAI.LinearAlgebra.Moore.mooreDifferential_inverse n 1 D 1 (by simp) hD (by simp) (by simp)
theorem mooreDet_scalar_identity_add_outer (n : ℕ)
    (v : Fin (n + 2) → Quaternion ℝ) (t lam : ℝ) :
    OAI.LinearAlgebra.Moore.mooreDet (n + 2) (t • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ)) + lam • OAI.Analysis.Calculus.Quaternion.outer v) =
      t ^ (n + 2) + lam * t ^ (n + 1) * ∑ i, (OAI.Analysis.Calculus.Quaternion.outer v i i).re := by
  rw [OAI.LinearAlgebra.Moore.mooreDet_outer_pencil, OAI.LinearAlgebra.Moore.mooreDet_identity, mul_one,
    mooreDifferential_identity_matrix _ (OAI.Analysis.Calculus.Quaternion.outer_isHermitian v)]
theorem rank_one_barrier_determinant_lower (n : ℕ)
    (A R : Matrix (Fin (n + 2)) (Fin (n + 2)) (Quaternion ℝ))
    (hA : ∃ v, A = OAI.Analysis.Calculus.Quaternion.outer v) {α b lam t : ℝ}
    (hα : 0 < α) (hb : 0 < b) (hlam : 0 ≤ lam)
    (hR : (OAI.LinearAlgebra.Moore.complexify (R - α • 1)).PosSemidef)
    (htrace : t ≤ ∑ i, (A i i).re) :
    lam * (b * α) ^ (n + 1) * t ≤ OAI.LinearAlgebra.Moore.mooreDet (n + 2) (lam • A + b • R) := by
  obtain ⟨v, rfl⟩ := hA
  have hbase : (OAI.LinearAlgebra.Moore.complexify (lam • OAI.Analysis.Calculus.Quaternion.outer v + (b * α) • 1)).PosDef := by
    apply OAI.LinearAlgebra.Moore.complexify_add_pos_identity _ _ (mul_pos hb hα)
    rw [OAI.LinearAlgebra.Moore.complexify_real_smul]
    exact (OAI.LinearAlgebra.Moore.complexify_outer_posSemidef v).smul hlam
  have hd : (OAI.LinearAlgebra.Moore.complexify ((lam • OAI.Analysis.Calculus.Quaternion.outer v + b • R) -
      (lam • OAI.Analysis.Calculus.Quaternion.outer v + (b * α) • 1))).PosSemidef := by
    have he : (lam • OAI.Analysis.Calculus.Quaternion.outer v + b • R) - (lam • OAI.Analysis.Calculus.Quaternion.outer v + (b * α) • 1) = b • (R - α • 1) := by
      simp only [smul_sub, mul_smul]; abel
    rw [he, OAI.LinearAlgebra.Moore.complexify_real_smul]
    exact hR.smul hb.le
  have hm := OAI.LinearAlgebra.Moore.mooreDet_le_of_posSemidef_difference _ _ hbase hd
  rw [add_comm (lam • OAI.Analysis.Calculus.Quaternion.outer v), mooreDet_scalar_identity_add_outer] at hm
  have hp : 0 ≤ lam * (b * α) ^ (n + 1) := by positivity
  have ht := mul_le_mul_of_nonneg_left htrace hp
  have hz : 0 ≤ (b * α) ^ (n + 2) := by positivity
  exact ht.trans ((le_add_of_nonneg_left hz).trans hm)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Barrier ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder Matrix.Norms.Elementwise
theorem quaternion_norm_sum_le {ι : Type*} [Fintype ι] (v : ι → Quaternion ℝ) :
    (star v ⬝ᵥ v).re ≤ (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
  have he : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
    simp only [dotProduct, OAI.LinearAlgebra.Moore.quaternion_re_sum, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Quaternion.star_mul_self, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self]
    ring
  rw [he]
  calc
    _ ≤ ∑ _i : ι, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = _ := by simp
theorem complexify_shift_of_sup_norm_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι (Quaternion ℝ)) (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ v : ι → Quaternion ℝ, c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) :
    (OAI.LinearAlgebra.Moore.complexify (A - (c / Fintype.card ι) • 1)).PosSemidef := by
  have hH : (A - (c / Fintype.card ι) • 1).IsHermitian := by
    change (A - (c / Fintype.card ι) • 1)ᴴ = _
    simp [Matrix.conjTranspose_sub, hA.eq, OAI.LinearAlgebra.Moore.quaternionMatrix_conjTranspose_real_smul]
  apply (OAI.Analysis.Calculus.Quaternion.indexed_complexify_posSemidef_iff _ hH).mpr
  intro v
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hq := mul_le_mul_of_nonneg_left (quaternion_norm_sum_le v)
    (show 0 ≤ c / Fintype.card ι by positivity)
  have he : c / (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * ‖v‖ ^ 2) = c * ‖v‖ ^ 2 := by
    field_simp
  rw [he] at hq
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    Quaternion.re_sub, Quaternion.re_smul]
  change 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re - c / Fintype.card ι * (star v ⬝ᵥ v).re
  linarith [hb v]
theorem physical_defining_matrix_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a → OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Calculus.Current.physicalFiberHessian (1 / 10) a τ q - (c / a ^ 2) • 1)).PosSemidef := by
  obtain ⟨c, hc, hb⟩ := OAI.Analysis.Calculus.Current.physicalFiberHessian_small_time_lower d
  refine ⟨c / (d + 1), by positivity, ?_⟩
  intro a τ q ha ht ht' hr
  have hy := (OAI.Analysis.Calculus.Current.fiber_collar_height_bounds a (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) ha
    (by simpa only [OAI.Analysis.Calculus.Current.imaginaryTime_physicalEmbedding] using ht) (hr.trans (by norm_num))).1
  have hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hy).ne'
  have hH : (OAI.Analysis.Calculus.Current.physicalFiberHessian (1 / 10) a τ q).IsHermitian := by
    rw [OAI.Analysis.Calculus.Current.physicalFiberHessian_factorization _ _ _ _ hY]
    change ((4 : ℝ) • _)ᴴ = _
    simp [Matrix.conjTranspose_mul]
  have h := complexify_shift_of_sup_norm_lower _ hH
    (show 0 ≤ c / a ^ 2 by positivity) (hb a τ q ha ht ht' hr)
  convert h using 1 ; simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one] ;
    congr 3 ; ring
theorem physical_background_outer {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ)
    (hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0) :
    OAI.Analysis.Calculus.Current.physicalBackgroundHessian τ q = OAI.Analysis.Calculus.Quaternion.outer (fun b =>
      (2 : ℝ) • OAI.Analysis.Calculus.Current.complexK (star (OAI.Analysis.Calculus.Current.physicalPhaseRow (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) b))) := by
  have he : (fun p : (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.fiberMap 1 10 (OAI.Analysis.Calculus.Current.physicalEmbedding τ p) none) =
      (fun p => OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ p)) := by funext p; simp [OAI.Analysis.Calculus.Current.fiberMap]
  have hf : ContDiffAt ℂ 2 (fun p => OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ p)) q := by
    rw [← he]
    exact (OAI.Analysis.Calculus.Current.contDiffAt_fiberMap_complex 1 10 (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) hY none).comp q
      (OAI.Analysis.Calculus.Current.contDiff_physicalEmbedding_complex τ).contDiffAt
  apply Matrix.ext
  intro i j
  simp only [OAI.Analysis.Calculus.Current.physicalBackgroundHessian, OAI.Analysis.Calculus.Quaternion.imaginaryHessian_norm_sq hf,
    OAI.Analysis.Calculus.Current.fderiv_physicalPhi_single τ q hY, OAI.Analysis.Calculus.Quaternion.outer, ← OAI.Analysis.Calculus.Current.complexK_star,
    map_mul, smul_mul_assoc]
  ext <;> simp <;> ring
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Physical.Determinant ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder
public def spatialDefiningMatrix (d : ℕ) (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (Quaternion ℝ) :=
  (OAI.Analysis.Calculus.Current.physicalFiberHessian (1 / 10) a τ q).submatrix (finSuccEquiv d) (finSuccEquiv d)
public def spatialBackgroundMatrix (d : ℕ) (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (Quaternion ℝ) :=
  (OAI.Analysis.Calculus.Current.physicalBackgroundHessian τ q).submatrix (finSuccEquiv d) (finSuccEquiv d)
theorem spatial_defining_shift (d : ℕ) (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) (c : ℝ)
    (hc : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Calculus.Current.physicalFiberHessian (1 / 10) a τ q - c • 1)).PosSemidef) :
    (OAI.LinearAlgebra.Moore.complexify (spatialDefiningMatrix d a τ q - c • 1)).PosSemidef := by
  have hh := hc.submatrix (fun i : Fin (d + 1) × Fin 2 => (finSuccEquiv d i.1, i.2))
  convert hh using 1
  ext i j
  simp only [spatialDefiningMatrix, OAI.LinearAlgebra.Moore.complexify, Matrix.submatrix_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]
theorem spatial_background_outer (d : ℕ) (τ : ℂ) (q : Option (Fin d) → ℂ)
    (hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0) :
    ∃ v : Fin (d + 1) → Quaternion ℝ, spatialBackgroundMatrix d τ q = OAI.Analysis.Calculus.Quaternion.outer v := by
  refine ⟨fun i => (2 : ℝ) • OAI.Analysis.Calculus.Current.complexK (star (OAI.Analysis.Calculus.Current.physicalPhaseRow (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) (finSuccEquiv d i))), ?_⟩
  rw [spatialBackgroundMatrix, physical_background_outer τ q hY]
  rfl
theorem spatial_background_trace_lower (d : ℕ) (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ)
    (hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0)
    (hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    1 ≤ ∑ i, (spatialBackgroundMatrix d τ q i i).re := by
  have he := (finSuccEquiv d).sum_comp (fun i => (OAI.Analysis.Calculus.Current.physicalBackgroundHessian τ q i i).re)
  simpa only [spatialBackgroundMatrix, Matrix.submatrix_apply, he] using
    (OAI.Analysis.Calculus.Current.physicalBackgroundHessian_trace_bounds a τ q hY hr).1
theorem physical_input_barrier_determinant (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ) (q : Option (Fin (n + 1)) → ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a → OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      ∀ (b lam : ℝ), 0 < b → 0 ≤ lam →
      lam * (b * (c / a ^ 2)) ^ (n + 1) ≤
        OAI.LinearAlgebra.Moore.mooreDet (n + 2) (lam • spatialBackgroundMatrix (n + 1) τ q +
          b • spatialDefiningMatrix (n + 1) a τ q) := by
  obtain ⟨c, hc, hbound⟩ := physical_defining_matrix_lower (n + 1)
  refine ⟨c, hc, ?_⟩
  intro a τ q ha ht ht' hr b lam hb hlam
  have hy := (OAI.Analysis.Calculus.Current.fiber_collar_height_bounds a (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) ha
    (by simpa only [OAI.Analysis.Calculus.Current.imaginaryTime_physicalEmbedding] using ht) (hr.trans (by norm_num))).1
  have hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hy).ne'
  simpa only [mul_one] using rank_one_barrier_determinant_lower n
    (spatialBackgroundMatrix (n + 1) τ q) (spatialDefiningMatrix (n + 1) a τ q)
    (spatial_background_outer _ τ q hY) (by positivity : 0 < c / a ^ 2) hb hlam
    (spatial_defining_shift _ a τ q _ (hbound a τ q ha ht ht' hr))
    (spatial_background_trace_lower _ a τ q hY hr)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SpatialHessian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Matrix ComplexOrder
theorem physicalSpatialProjection_coordinateVector (d : ℕ) (i : Fin (d + 1)) (α : Fin 3) :
    OAI.Analysis.PDE.Green.physicalSpatialProjection d (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, α)) = OAI.Analysis.Calculus.Quaternion.imaginaryDirection (finSuccEquiv d i) α := by
  ext j
  have hj : (finSuccEquiv d).symm j = i ↔ j = finSuccEquiv d i := by
    rw [Equiv.symm_apply_eq]
  have hi : i = (finSuccEquiv d).symm j ↔ j = finSuccEquiv d i := by
    rw [eq_comm, Equiv.symm_apply_eq]
  fin_cases α <;>
    simp [OAI.Analysis.PDE.Green.physicalSpatialProjection_apply, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply,
      OAI.Analysis.Calculus.Quaternion.imaginaryDirection, OAI.Analysis.Calculus.Quaternion.imaginarySlot, Pi.single_apply, hj]
  all_goals split_ifs <;> simp
theorem quaternionHessian_spatialProjection {d : ℕ} {f : (Option (Fin d) → ℂ) → ℝ}
    {U : Set (Option (Fin d) → ℂ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : OAI.Analysis.PDE.Green.physicalSpatialProjection d x ∈ U) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (f ∘ OAI.Analysis.PDE.Green.physicalSpatialProjection d) x =
      (OAI.Analysis.Calculus.Quaternion.imaginaryHessian f (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)).submatrix (finSuccEquiv d) (finSuccEquiv d) := by
  apply Matrix.ext
  intro a b
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.Calculus.Quaternion.imaginaryHessian, Matrix.submatrix_apply]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [second_fderiv_comp_linear_on (OAI.Analysis.PDE.Green.physicalSpatialProjection d) hU hf hx,
    physicalSpatialProjection_coordinateVector, physicalSpatialProjection_coordinateVector]
public def spatialDefiningFunction (d : ℕ) (a : ℝ) (τ : ℂ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ :=
  OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ ∘ OAI.Analysis.PDE.Green.physicalSpatialProjection d
public def spatialBackgroundFunction (d : ℕ) (τ : ℂ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 → ℝ :=
  (fun q => ‖OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)‖ ^ 2) ∘ OAI.Analysis.PDE.Green.physicalSpatialProjection d
theorem quaternionHessian_spatialDefiningFunction (d : ℕ) (a : ℝ) (τ : ℂ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : OAI.Analysis.PDE.Green.physicalSpatialProjection d x ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (spatialDefiningFunction d a τ) x =
      spatialDefiningMatrix d a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) :=
  quaternionHessian_spatialProjection (OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain τ)
    ((OAI.Analysis.Calculus.Current.contDiffOn_physicalFiberDefining (1 / 10) a τ).of_le (by norm_num)) x hx
theorem quaternionHessian_spatialBackgroundFunction (d : ℕ) (τ : ℂ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (hx : OAI.Analysis.Calculus.Current.physicalEmbedding τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (spatialBackgroundFunction d τ) x =
      spatialBackgroundMatrix d τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) := by
  let U := {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage
    ((continuous_apply none).comp (OAI.Analysis.Calculus.Current.contDiff_physicalEmbedding τ).continuous)
  have hf : ContDiffOn ℝ 2 (fun q : Option (Fin d) → ℂ => ‖OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)‖ ^ 2) U := by
    intro q hq
    exact ((((OAI.Analysis.Calculus.Current.contDiffAt_phi_real _ hq).comp q (OAI.Analysis.Calculus.Current.contDiff_physicalEmbedding τ).contDiffAt).norm_sq ℂ).of_le
      (by norm_num)).contDiffWithinAt
  exact quaternionHessian_spatialProjection hU hf x hx
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Maximum ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedSpace ℝ E] in
theorem localMax_of_compact_representatives {r f : E → ℝ} {K : Set E} (p : E → E)
    (hr : Continuous r) (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    {y : E} (hy : r y < 0) (hmax : IsMaxOn f K y) : IsLocalMax f y := by
  have hnear : ∀ᶠ z in 𝓝 y, r z < 0 := (isOpen_lt hr continuous_const).mem_nhds hy
  filter_upwards [hnear] with z hz
  rw [← hfp z hz.le]
  exact hmax (hrep z hz.le)
theorem strict_maximum_principle_representatives
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {r f : E → ℝ} {K : Set E} {M : ℝ} (p : E → E)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0}) (hr : Continuous r)
    (hf : ContDiff ℝ 2 f) (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (ha : ∀ x, r x < 0 → ∀ i, 0 ≤ a x i)
    (hL : ∀ x, r x < 0 → 0 < ellipticValue a v f x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ hf.continuous.continuousOn
  by_cases hyz : r y = 0
  · rw [← hfp x hx]
    exact (hmax (hrep x hx)).trans (hbd y hyz)
  · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
    have hlocal := localMax_of_compact_representatives p hr hrep hfp hyneg hmax
    have hnonpos := ellipticValue_nonpos_of_localMax (v := v) (ha y hyneg) hf hlocal
    exact False.elim (not_lt_of_ge hnonpos (hL y hyneg))
theorem maximum_principle_representatives
    {ι : Type*} [Fintype ι] {a : E → ι → ℝ} {v : E → ι → E}
    {r f : E → ℝ} {K : Set E} {M : ℝ} (p : E → E)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0})
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hrp : ∀ x, r x ≤ 0 → r (p x) = r x)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (ha : ∀ x, r x < 0 → ∀ i, 0 ≤ a x i)
    (hL : ∀ x, r x < 0 → 0 ≤ ellipticValue a v f x)
    (hrL : ∀ x, r x < 0 → 0 < ellipticValue a v r x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x + ε * r x ≤ M := by
    apply strict_maximum_principle_representatives (a := a) (v := v) p hK hKD hr.continuous
      (hf.add (hr.const_smul ε)) hrep _ ha _ _ x hx
    · intro z hz
      simp only [hfp z hz, hrp z hz]
    · intro z hz
      rw [ellipticValue_add_smul a v hf hr]
      exact add_pos_of_nonneg_of_pos (hL z hz) (mul_pos hε (hrL z hz))
    · intro z hz
      simpa only [hz, smul_zero, add_zero] using hbd z hz
  have ht : Tendsto (fun ε : ℝ ↦ f x + ε * r x) (𝓝[>] 0) (𝓝 (f x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Representatives ===
section
open Set Module
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
public def latticeRepresentative (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (x : E) : E :=
  e.symm (ZSpan.fract b (e x).1, (e x).2)
public def LatticePeriodic {W : Type*} (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (f : E → W) : Prop :=
  ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    f (e.symm ((e x).1 + (l : P), (e x).2)) = f x
theorem LatticePeriodic.representative {W : Type*} {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {f : E → W} (hf : LatticePeriodic e b f) (x : E) :
    f (latticeRepresentative e b x) = f x := by
  simpa only [latticeRepresentative, ZSpan.fract_apply, Submodule.coe_neg, sub_eq_add_neg]
    using hf x (-ZSpan.floor b (e x).1)
public def latticeSublevelCell (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) (C : Set V)
    (r : E → ℝ) : Set E :=
  e.symm '' ((parallelepiped b) ×ˢ C) ∩ {x | r x ≤ 0}
theorem isCompact_latticeSublevelCell (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r) :
    IsCompact (latticeSublevelCell e b C r) := by
  apply IsCompact.inter_right _ (isClosed_le hr continuous_const)
  exact (b.parallelepiped.isCompact.prod hC).image e.symm.continuous
theorem latticeRepresentative_mem_sublevelCell (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} {r : E → ℝ} (hr : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C) {x : E} (hx : r x ≤ 0) :
    latticeRepresentative e b x ∈ latticeSublevelCell e b C r := by
  constructor
  · refine ⟨(ZSpan.fract b (e x).1, (e x).2), ⟨?_, hbounded x hx⟩, rfl⟩
    exact ZSpan.fundamentalDomain_subset_parallelepiped b
      (ZSpan.fract_mem_fundamentalDomain b (e x).1)
  · change r (latticeRepresentative e b x) ≤ 0
    rw [hr.representative]
    exact hx
theorem maximum_principle_lattice
    {κ : Type*} [Fintype κ] {a : E → κ → ℝ} {v : E → κ → E}
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r f : E → ℝ} {M : ℝ}
    (hr : ContDiff ℝ 2 r) (hf : ContDiff ℝ 2 f)
    (hrper : LatticePeriodic e b r) (hfper : LatticePeriodic e b f)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (ha : ∀ x, r x < 0 → ∀ i, 0 ≤ a x i)
    (hL : ∀ x, r x < 0 → 0 ≤ ellipticValue a v f x)
    (hrL : ∀ x, r x < 0 → 0 < ellipticValue a v r x)
    (hbd : ∀ x, r x = 0 → f x ≤ M) : ∀ x, r x ≤ 0 → f x ≤ M := by
  apply maximum_principle_representatives (a := a) (v := v) (latticeRepresentative e b)
    (isCompact_latticeSublevelCell e b hC hr.continuous) inter_subset_right hr hf
  · exact fun x hx ↦ latticeRepresentative_mem_sublevelCell e b hrper hbounded hx
  · exact fun x _ ↦ hrper.representative x
  · exact fun x _ ↦ hfper.representative x
  · exact ha
  · exact hL
  · exact hrL
  · exact hbd
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SpatialSplit ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def physicalSpatialSplit (d : ℕ) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 ≃L[ℝ]
    ((Fin (d + 1) → ℝ) × (Option (Fin d) → ℂ)) :=
  LinearEquiv.toContinuousLinearEquiv {
    toEquiv := (OAI.Analysis.PDE.Green.physicalSpatialEquiv d).toEquiv
    map_add' := by
      intro x y
      change OAI.Analysis.PDE.Green.physicalSpatialEquiv d (x + y) = OAI.Analysis.PDE.Green.physicalSpatialEquiv d x + OAI.Analysis.PDE.Green.physicalSpatialEquiv d y
      apply Prod.ext
      · ext i
        simp only [Prod.fst_add, Pi.add_apply, OAI.Analysis.PDE.Green.physicalSpatialEquiv_fst, PiLp.add_apply]
      · simp only [Prod.snd_add, ← OAI.Analysis.PDE.Green.physicalSpatialProjection_eq, map_add]
    map_smul' := by
      intro c x
      change OAI.Analysis.PDE.Green.physicalSpatialEquiv d (c • x) = c • OAI.Analysis.PDE.Green.physicalSpatialEquiv d x
      apply Prod.ext
      · ext i
        change (OAI.Analysis.PDE.Green.physicalSpatialEquiv d (c • x)).1 i = c * (OAI.Analysis.PDE.Green.physicalSpatialEquiv d x).1 i
        simp only [OAI.Analysis.PDE.Green.physicalSpatialEquiv_fst, PiLp.smul_apply, smul_eq_mul]
      · change (OAI.Analysis.PDE.Green.physicalSpatialEquiv d (c • x)).2 = c • (OAI.Analysis.PDE.Green.physicalSpatialEquiv d x).2
        simp only [← OAI.Analysis.PDE.Green.physicalSpatialProjection_eq, map_smul]
  }
theorem physicalSpatialSplit_apply (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalSpatialSplit d x = OAI.Analysis.PDE.Green.physicalSpatialEquiv d x := rfl
theorem physicalSpatialSplit_snd (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    (physicalSpatialSplit d x).2 = OAI.Analysis.PDE.Green.physicalSpatialProjection d x :=
  (OAI.Analysis.PDE.Green.physicalSpatialProjection_eq d x).symm
theorem physicalSpatialSplit_symm (d : ℕ) (x : Fin (d + 1) → ℝ)
    (q : Option (Fin d) → ℂ) :
    (physicalSpatialSplit d).symm (x, q) = OAI.Analysis.PDE.Green.physicalSpatialEmbedding d x q := rfl
theorem transverse_latticePeriodic {d : ℕ} {W : Type*}
    (b : Basis (Fin (d + 1)) ℝ (Fin (d + 1) → ℝ))
    (f : (Option (Fin d) → ℂ) → W) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit d) b (fun x => f (OAI.Analysis.PDE.Green.physicalSpatialProjection d x)) := by
  intro x l
  simp only [physicalSpatialSplit_symm, OAI.Analysis.PDE.Green.physicalSpatialProjection_embedding,
    physicalSpatialSplit_snd]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Fiber ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
private theorem fin_cases_one_Fiber {d : ℕ} {α : Sort*} (a : α) (f : Fin (d + 1) → α) :
    Fin.cases a f (1 : Fin (d + 2)) = f 0 := by
  change Fin.cases a f (0 : Fin (d + 1)).succ = f 0
  rfl
public def physicalSpatialRealVector (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  WithLp.toLp 2 (fun i => y ((finSuccEquiv d).symm i, 0))
theorem physicalToNullCurrentPoint_input_real (d : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : z (0, 0) = 0) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    (physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)).1 =
      (0 : OAI.Analysis.Calculus.Current.Index d → ℝ) - nullSpatialShift (physicalSpatialRealVector d y) := by
  funext i
  change (nullCoordinateProjection d
    (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y))).1 i = _
  rw [nullCoordinateProjection_real]
  cases i with
  | none =>
    simp [nullIndexEquiv_symm_none, nullRotation_action_time, physicalSpatialRealVector,
      nullSpatialShift, OAI.Analysis.PDE.Green.fiberEmbedding, OAI.Analysis.PDE.Green.timeInjection, OAI.Analysis.PDE.Green.spatialInjection, OAI.Analysis.PDE.Green.spatialInjectionLinear, hz,
      fin_cases_one_Fiber, neg_div]
  | some i =>
    cases i with
    | none =>
      simp [nullIndexEquiv_symm_some_none, nullRotation_action_longitudinal, physicalSpatialRealVector,
        nullSpatialShift, OAI.Analysis.PDE.Green.fiberEmbedding, OAI.Analysis.PDE.Green.timeInjection, OAI.Analysis.PDE.Green.spatialInjection, OAI.Analysis.PDE.Green.spatialInjectionLinear, hz,
        fin_cases_one_Fiber, neg_div]
    | some i =>
      simp [nullIndexEquiv_symm_some_some, nullRotation_action_transverse, physicalSpatialRealVector,
        nullSpatialShift, OAI.Analysis.PDE.Green.fiberEmbedding, OAI.Analysis.PDE.Green.timeInjection, OAI.Analysis.PDE.Green.spatialInjection, OAI.Analysis.PDE.Green.spatialInjectionLinear]
theorem physicalToNullCurrentPoint_fiber_imaginary (d : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    (physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)).2 =
      OAI.Analysis.Calculus.Current.physicalEmbedding (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.physicalSpatialProjection d y) := by
  rw [physicalToNullCurrentPoint_imaginary, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber]
theorem physicalLatticeCurrent_input_density {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : z (0, 0) = 0) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) 0 0).re =
      OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v
        (0 - nullSpatialShift (physicalSpatialRealVector d y))
        (OAI.Analysis.Calculus.Current.physicalEmbedding (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.physicalSpatialProjection d y))) := by
  rw [physicalLatticeCurrent_time_entry, physicalToNullCurrentPoint_input_real d z hz,
    physicalToNullCurrentPoint_fiber_imaginary]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Coordinates ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def spatialPacketEmbedding (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 :=
  OAI.Analysis.PDE.Green.physicalSpatialEmbedding d (fun i => y (finSuccEquiv d i)) q
theorem spatialPacketEmbedding_projection (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    OAI.Analysis.PDE.Green.physicalSpatialProjection d (spatialPacketEmbedding d y q) = q :=
  OAI.Analysis.PDE.Green.physicalSpatialProjection_embedding d _ q
theorem spatialPacketEmbedding_real (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    physicalSpatialRealVector d (spatialPacketEmbedding d y q) = y := by
  ext i
  simp [physicalSpatialRealVector, spatialPacketEmbedding, OAI.Analysis.PDE.Green.physicalSpatialEmbedding_eq,
    OAI.Analysis.PDE.Green.spatialRealComplexEmbedding_apply]
theorem spatialPacketEmbedding_defining (d : ℕ) (a : ℝ) (τ : ℂ)
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    spatialDefiningFunction d a τ (spatialPacketEmbedding d y q) =
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q := by
  change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (OAI.Analysis.PDE.Green.physicalSpatialProjection d _) = _
  rw [spatialPacketEmbedding_projection]
theorem physicalLatticeCurrent_input_density_embedding {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : z (0, 0) = 0) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    (physicalLatticeCurrent R h a κ cR cI v
      (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (spatialPacketEmbedding d y q)) 0 0).re =
      OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v
        (0 - nullSpatialShift y) (OAI.Analysis.Calculus.Current.physicalEmbedding (OAI.Analysis.PDE.Green.energyComplexTime z) q)) := by
  rw [physicalLatticeCurrent_input_density R h a κ cR cI v z hz,
    spatialPacketEmbedding_real, spatialPacketEmbedding_projection]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Output.Coordinates ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
public def physicalNullTime (d : ℕ) (t : ℝ) : OAI.Analysis.Calculus.Current.Index d → ℝ
  | none => t / Real.sqrt 2
  | some none => -t / Real.sqrt 2
  | some (some _) => 0
private theorem fin_cases_one_output {d : ℕ} {α : Sort*} (a : α) (f : Fin (d + 1) → α) :
    Fin.cases a f (1 : Fin (d + 2)) = f 0 := rfl
theorem physicalToNullCurrentPoint_output_real (d : ℕ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    (physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)).1 =
      physicalNullTime d (z (0, 0)) - nullSpatialShift (physicalSpatialRealVector d y) := by
  funext i
  change (nullCoordinateProjection d
    (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y))).1 i = _
  rw [nullCoordinateProjection_real]
  cases i with
  | none =>
    simp [nullIndexEquiv_symm_none, nullRotation_action_time, physicalSpatialRealVector,
      nullSpatialShift, physicalNullTime, OAI.Analysis.PDE.Green.fiberEmbedding, OAI.Analysis.PDE.Green.timeInjection, OAI.Analysis.PDE.Green.spatialInjection,
      OAI.Analysis.PDE.Green.spatialInjectionLinear, fin_cases_one_output]
    ring
  | some i =>
    cases i with
    | none =>
      simp [nullIndexEquiv_symm_some_none, nullRotation_action_longitudinal, physicalSpatialRealVector,
        nullSpatialShift, physicalNullTime, OAI.Analysis.PDE.Green.fiberEmbedding, OAI.Analysis.PDE.Green.timeInjection, OAI.Analysis.PDE.Green.spatialInjection,
        OAI.Analysis.PDE.Green.spatialInjectionLinear, fin_cases_one_output]
      ring
    | some i =>
      simp [nullIndexEquiv_symm_some_some, nullRotation_action_transverse, physicalSpatialRealVector,
        nullSpatialShift, physicalNullTime, OAI.Analysis.PDE.Green.fiberEmbedding, OAI.Analysis.PDE.Green.timeInjection, OAI.Analysis.PDE.Green.spatialInjection,
        OAI.Analysis.PDE.Green.spatialInjectionLinear]
theorem physicalLatticeCurrent_output_density {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) 0 0).re =
      OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v
        (physicalNullTime d (z (0, 0)) - nullSpatialShift (physicalSpatialRealVector d y))
        (OAI.Analysis.Calculus.Current.physicalEmbedding (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.physicalSpatialProjection d y))) := by
  rw [physicalLatticeCurrent_time_entry, physicalToNullCurrentPoint_output_real,
    physicalToNullCurrentPoint_fiber_imaginary]
theorem physicalSpatialRealVector_sub (d : ℕ) (x y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalSpatialRealVector d (x - y) =
      physicalSpatialRealVector d x - physicalSpatialRealVector d y := by
  ext i
  rfl
theorem physicalSpatialRealVector_norm_le (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    ‖physicalSpatialRealVector d x‖ ≤ ‖x‖ := by
  have hs : ‖physicalSpatialRealVector d x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change (∑ i, ‖x ((finSuccEquiv d).symm i, 0)‖ ^ 2) ≤ ∑ i, ‖x i‖ ^ 2
    rw [(finSuccEquiv d).symm.sum_comp (fun i => ‖x (i, 0)‖ ^ 2), Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i hi
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖x (i, j)‖) (Finset.mem_univ (0 : Fin 3))
  nlinarith [norm_nonneg (physicalSpatialRealVector d x), norm_nonneg x]
theorem physicalSpatialRealVector_distance (d : ℕ) (x y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    ‖physicalSpatialRealVector d x - physicalSpatialRealVector d y‖ ≤ ‖x - y‖ := by
  rw [← physicalSpatialRealVector_sub]
  exact physicalSpatialRealVector_norm_le d (x - y)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.HalfWave ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current
open scoped ContDiff
theorem phaseArgument_physicalNullTime {d : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (v : Fin d → ℝ) (t : ℝ) :
    OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector κ v) (physicalNullTime d t) =
      -t * ‖packetSpatialFrequency κ v‖ := by
  rw [norm_packetSpatialFrequency hκ]
  simp only [OAI.Analysis.Calculus.Current.phaseArgument, OAI.Analysis.Calculus.Current.modeCovector, Fintype.sum_option, OAI.Analysis.Calculus.Current.realPhaseRow, physicalNullTime,
    mul_zero, Finset.sum_const_zero, add_zero]
  ring
theorem planeWave_packetCycleFrequency {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    planeWave (packetCycleFrequency κ v) y =
      Complex.exp ((inner ℝ y (packetSpatialFrequency κ v) : ℝ) * Complex.I) := by
  unfold planeWave packetCycleFrequency
  rw [inner_smul_right]
  congr 2
  field_simp
theorem packetBaseWave_eq_halfWave_sum {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ i, 0 ≤ κ i) (t : ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    packetBaseWave κ cR cI v (physicalNullTime d t) y =
      ∑ i, (cR i + cI i * Complex.I) *
        Complex.exp (-Complex.I * ((t * ‖packetSpatialFrequency (κ i) (v i)‖ : ℝ) : ℂ)) *
        Complex.exp ((inner ℝ y (packetSpatialFrequency (κ i) (v i)) : ℝ) * Complex.I) := by
  unfold packetBaseWave finiteWave
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [phaseComplex_eq_exp, phaseArgument_physicalNullTime (hκ i), planeWave_packetCycleFrequency]
  congr 2
  congr 1
  push_cast
  ring
theorem contDiff_packetBaseWave_time_space {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (hκ : ∀ i, 0 ≤ κ i) :
    ContDiff ℝ ∞ (fun p : ℝ × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      packetBaseWave κ cR cI v (physicalNullTime d p.1) p.2) := by
  simp_rw [packetBaseWave_eq_halfWave_sum κ cR cI v hκ]
  apply ContDiff.sum
  intro i hi
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      ((p.1 * ‖packetSpatialFrequency (κ i) (v i)‖ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × OAI.Analysis.Calculus.Current.SpatialSpace d =>
      ((inner ℝ p.2 (packetSpatialFrequency (κ i) (v i)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.inner ℝ contDiff_const)
  exact (contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul h1))).mul
    (Complex.contDiff_exp.comp (h2.mul contDiff_const))
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Packet.Scaling ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
theorem packetBaseWave_scale {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (s : ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    packetBaseWave κ (fun i => s * cR i) (fun i => s * cI i) v x y =
      (s : ℂ) * packetBaseWave κ cR cI v x y := by
  simp only [packetBaseWave, finiteWave, phaseComplex_eq_exp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring
theorem norm_packetBaseWave_scale {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖packetBaseWave κ (fun i => s * cR i) (fun i => s * cI i) v x y‖ =
      s * ‖packetBaseWave κ cR cI v x y‖ := by
  rw [packetBaseWave_scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
public def packetSupNorm {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) : ℝ :=
  sSup (Set.range (fun y => ‖packetBaseWave κ cR cI v 0 y‖))
theorem bddAbove_packet_norm {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    BddAbove (Set.range (fun y => ‖packetBaseWave κ cR cI v 0 y‖)) := by
  refine ⟨∑ i, ‖OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) 0‖, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact norm_finiteWave_le _ _ y
theorem norm_packet_le_sup {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖packetBaseWave κ cR cI v 0 y‖ ≤ packetSupNorm κ cR cI v :=
  le_csSup (bddAbove_packet_norm κ cR cI v) (Set.mem_range_self y)
theorem packetSupNorm_nonneg {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    0 ≤ packetSupNorm κ cR cI v :=
  (norm_nonneg _).trans (norm_packet_le_sup κ cR cI v 0)
theorem normalized_packet_norm_le {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hP : 0 < packetSupNorm κ cR cI v) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖packetBaseWave κ (fun i => (packetSupNorm κ cR cI v)⁻¹ * cR i)
      (fun i => (packetSupNorm κ cR cI v)⁻¹ * cI i) v 0 y‖ ≤ 1 := by
  rw [norm_packetBaseWave_scale κ cR cI v (inv_nonneg.mpr hP.le)]
  calc
    _ ≤ (packetSupNorm κ cR cI v)⁻¹ * packetSupNorm κ cR cI v :=
      mul_le_mul_of_nonneg_left (norm_packet_le_sup κ cR cI v y) (inv_nonneg.mpr hP.le)
    _ = 1 := inv_mul_cancel₀ hP.ne'
theorem normalized_packet_near_sup {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hP : 0 < packetSupNorm κ cR cI v) {b : ℝ} (hb : b < 1) :
    ∃ y, b < ‖packetBaseWave κ (fun i => (packetSupNorm κ cR cI v)⁻¹ * cR i)
      (fun i => (packetSupNorm κ cR cI v)⁻¹ * cI i) v 0 y‖ ^ 2 := by
  by_cases hb0 : b < 0
  · exact ⟨0, hb0.trans_le (sq_nonneg _)⟩
  have hb0' : 0 ≤ b := le_of_not_gt hb0
  have hs : Real.sqrt b < 1 := by
    simpa using Real.sqrt_lt_sqrt hb0' hb
  have hlt : Real.sqrt b * packetSupNorm κ cR cI v < packetSupNorm κ cR cI v := by
    nlinarith
  obtain ⟨z, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty
    (fun y => ‖packetBaseWave κ cR cI v 0 y‖)) hlt
  refine ⟨y, ?_⟩
  rw [norm_packetBaseWave_scale κ cR cI v (inv_nonneg.mpr hP.le)]
  have hdiv : Real.sqrt b < (packetSupNorm κ cR cI v)⁻¹ * ‖packetBaseWave κ cR cI v 0 y‖ := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact (lt_div_iff₀ hP).mpr hy
  nlinarith [Real.sq_sqrt hb0', Real.sqrt_nonneg b]
theorem integral_rpow_packetBaseWave_scale {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (q : ℝ) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (μ : Measure (OAI.Analysis.Calculus.Current.SpatialSpace d)) :
    (∫ y, ‖packetBaseWave κ (fun i => s * cR i) (fun i => s * cI i) v x y‖ ^ q ∂μ) =
      s ^ q * ∫ y, ‖packetBaseWave κ cR cI v x y‖ ^ q ∂μ := by
  simp_rw [norm_packetBaseWave_scale κ cR cI v hs,
    Real.mul_rpow hs (norm_nonneg _)]
  exact integral_const_mul _ _
theorem integral_sq_packetBaseWave_scale {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (μ : Measure (OAI.Analysis.Calculus.Current.SpatialSpace d)) :
    (∫ y, ‖packetBaseWave κ (fun i => s * cR i) (fun i => s * cI i) v x y‖ ^ 2 ∂μ) =
      s ^ 2 * ∫ y, ‖packetBaseWave κ cR cI v x y‖ ^ 2 ∂μ := by
  simp_rw [norm_packetBaseWave_scale κ cR cI v hs, mul_pow]
  exact integral_const_mul _ _
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.TorusPacket ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current
local instance torusPacketCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance torusPacketCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance torusPacketCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public def torusPacket {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) : C(UnitAddTorus (Option (Fin d)), ℂ) :=
  torusIndexedWave m (fun i => OAI.Analysis.Calculus.Current.phaseComplex (cR i) (cI i) (OAI.Analysis.Calculus.Current.modeCovector (κ i) (v i)) x)
theorem packetBaseWave_spatialCoordinates {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (y : Option (Fin d) → ℝ) :
    packetBaseWave κ cR cI v x ((100 : ℝ) • R (spatialFromCoordinates y)) =
      torusPacket κ cR cI v m x (fun i => (y i : UnitAddCircle)) :=
  finiteWave_spatialCoordinates R _ m _
    (fun j => packetCycleFrequency_basis R (κ j) (v j) (m j) (hm j)) y
theorem integral_packetBaseWave_eq_torus {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (F : ℂ → ℝ) :
    (∫ y in physicalSpatialCell R, F (packetBaseWave κ cR cI v x y)) =
      |LinearMap.det (spatialCellMap R).toLinearMap| *
        ∫ z, F (torusPacket κ cR cI v m x z) := by
  rw [integral_physicalSpatialCell,
    UnitAddTorus.integral_preimage (fun z => F (torusPacket κ cR cI v m x z)) (fun _ => 0)]
  simp only [zero_add]
  congr 1
  apply setIntegral_congr_fun (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
  intro y hy
  dsimp only
  rw [packetBaseWave_spatialCoordinates R κ cR cI v m hm]
theorem packet_spatial_range_eq_torus_range {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) :
    Set.range (packetBaseWave κ cR cI v x) = Set.range (torusPacket κ cR cI v m x) := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    let u : Option (Fin d) → ℝ := ((100 : ℝ)⁻¹ • R.symm y).ofLp
    refine ⟨fun i => (u i : UnitAddCircle), ?_⟩
    rw [← packetBaseWave_spatialCoordinates R κ cR cI v m hm]
    have hu : spatialFromCoordinates u = (100 : ℝ)⁻¹ • R.symm y := rfl
    rw [hu, map_smul, R.apply_symm_apply, smul_smul]
    norm_num
  · rintro ⟨z, rfl⟩
    choose y hy using fun i => Quotient.exists_rep (z i)
    refine ⟨(100 : ℝ) • R (spatialFromCoordinates y), ?_⟩
    rw [packetBaseWave_spatialCoordinates R κ cR cI v m hm]
    congr 1
    funext i
    exact hy i
theorem packetSupNorm_eq_torus_norm {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100) :
    packetSupNorm κ cR cI v = ‖torusPacket κ cR cI v m 0‖ := by
  have hr := packet_spatial_range_eq_torus_range R κ cR cI v m hm 0
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro b ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hr.subset (Set.mem_range_self y)
    dsimp only
    rw [← hz]
    exact ContinuousMap.norm_coe_le_norm _ _
  · apply (ContinuousMap.norm_le _ (packetSupNorm_nonneg κ cR cI v)).mpr
    intro z
    obtain ⟨y, hy⟩ := hr.symm.subset (Set.mem_range_self z)
    rw [← hy]
    exact norm_packet_le_sup κ cR cI v y
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.PeriodicPacket ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Fourier.WavePackets
local instance periodicPacketCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance periodicPacketCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance periodicPacketCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem mFourier_reindex {D E : Type*} [Fintype D] [Fintype E]
    (e : D ≃ E) (m : E → ℤ) (x : UnitAddTorus D) :
    UnitAddTorus.mFourier (fun i => m (e i)) x =
      UnitAddTorus.mFourier m (fun i => x (e.symm i)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  simpa only [Equiv.symm_apply_apply] using
    e.prod_comp (fun i => fourier (m i) (x (e.symm i)))
theorem norm_frequency_of_isometric_quantization {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ω : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (m : Option (Fin d) → ℤ)
    (hm : ∀ i, inner ℝ ω (R (EuclideanSpace.single i 1)) =
      (m i : ℝ) * (2 * Real.pi) / 100) :
    ‖ω‖ = ‖OAI.Analysis.Fourier.WavePackets.periodicFrequency (fun i => m (finSuccEquiv d i))‖ := by
  have hc (i : Option (Fin d)) : R.symm ω i = (m i : ℝ) * (2 * Real.pi) / 100 := by
    have hi := R.inner_map_map (R.symm ω) (EuclideanSpace.single i 1)
    rw [R.apply_symm_apply, hm] at hi
    simpa only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] using hi.symm
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← R.symm.norm_map ω, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [← (finSuccEquiv d).sum_comp (fun i => ‖R.symm ω i‖ ^ 2)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hc]
  congr 2
  change (m (finSuccEquiv d i) : ℝ) * (2 * Real.pi) / 100 =
    (2 * Real.pi / 100) * (m (finSuccEquiv d i) : ℝ)
  ring
theorem periodicHalfWave_eq_packet {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hinj : Function.Injective m) (hκ : ∀ i, 0 ≤ κ i)
    (hm : ∀ j i, inner ℝ (packetSpatialFrequency (κ j) (v j)) (R (EuclideanSpace.single i 1)) =
      (m j i : ℝ) * (2 * Real.pi) / 100)
    (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (h t : ℝ)
    (hφ : ∀ j, φ (h • OAI.Analysis.Fourier.WavePackets.periodicFrequency (fun i => m j (finSuccEquiv d i))) = 1)
    (x : UnitAddTorus (Fin (d + 1))) :
    OAI.Analysis.Fourier.WavePackets.periodicHalfWave φ h t
      (torusIndexedWave (fun j i => m j (finSuccEquiv d i)) (fun j => cR j + cI j * Complex.I)) x =
      torusPacket κ cR cI v m (physicalNullTime d t)
        (fun i => x ((finSuccEquiv d).symm i)) := by
  have hm' : Function.Injective (fun j i => m j (finSuccEquiv d i)) := by
    intro i j hij
    apply hinj
    funext k
    have hh := congrFun hij ((finSuccEquiv d).symm k)
    simpa only [Equiv.apply_symm_apply] using hh
  rw [OAI.Analysis.Fourier.WavePackets.periodicHalfWave_torusIndexedWave φ h t _ hm']
  simp only [torusPacket, torusIndexedWave, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [OAI.Analysis.Fourier.WavePackets.periodicSymbol, hφ, mul_one, mFourier_reindex,
    phaseComplex_eq_exp, phaseArgument_physicalNullTime (hκ j),
    norm_frequency_of_isometric_quantization R _ (m j) (hm j)]
  push_cast
  congr 1
  rw [mul_comm]
  congr 1
  congr 1
  ring
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.FrequencyParameters ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current OAI.Analysis.Fourier.WavePackets
public def realGaussianVelocity {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) (i : Fin d) : ℝ :=
  η (some i) / gaussianFrequencyK η
theorem packet_frequency_parameters {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (hk : 0 < gaussianFrequencyK η) :
    packetSpatialFrequency (gaussianFrequencyK η) (realGaussianVelocity η) = η := by
  let k := gaussianFrequencyK η
  have hk0 : k ≠ 0 := hk.ne'
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hks : k * Real.sqrt 2 = η none + ‖η‖ := by
    dsimp [k, gaussianFrequencyK]
    exact div_mul_cancel₀ _ hs0
  have hnorm : ‖η‖ ^ 2 = η none ^ 2 + ∑ i : Fin d, η (some i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
    simp only [Real.norm_eq_abs, sq_abs]
  have hk2 : 2 * k ^ 2 = (η none + ‖η‖) ^ 2 := by
    calc
      _ = (k * Real.sqrt 2) ^ 2 := by rw [mul_pow, hs2]; ring
      _ = _ := by rw [hks]
  have hrel : (∑ i : Fin d, η (some i) ^ 2) =
      2 * k ^ 2 - 2 * Real.sqrt 2 * k * η none := by
    have he := congrArg (fun z : ℝ => 2 * z * η none) hks
    nlinarith [he]
  have hv : (∑ i, realGaussianVelocity η i * realGaussianVelocity η i) =
      (∑ i : Fin d, η (some i) ^ 2) / k ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [realGaussianVelocity, k]
    ring
  ext i
  cases i with
  | none =>
    change k * (1 - (∑ i, realGaussianVelocity η i * realGaussianVelocity η i) / 2) /
      Real.sqrt 2 = η none
    rw [hv, hrel]
    field_simp
    ring
  | some i =>
    change k * (η (some i) / k) = η (some i)
    field_simp
public def spatialFinIsometry (d : ℕ) : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv d).symm
theorem spatialFinIsometry_apply {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) (i : Fin (d + 1)) :
    spatialFinIsometry d η i = η (finSuccEquiv d i) := by
  simp [spatialFinIsometry, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
theorem spatialFinIsometry_symm_apply {d : ℕ} (η : EuclideanSpace ℝ (Fin (d + 1)))
    (i : Option (Fin d)) :
    (spatialFinIsometry d).symm η i = η ((finSuccEquiv d).symm i) := by
  simp [spatialFinIsometry, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
public def orientedPeriodicFrequency {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (m : Fin (d + 1) → ℤ) : OAI.Analysis.Calculus.Current.SpatialSpace d :=
  R ((spatialFinIsometry d).symm (OAI.Analysis.Fourier.WavePackets.periodicFrequency m))
theorem orientedPeriodicFrequency_quantized {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (m : Fin (d + 1) → ℤ)
    (i : Option (Fin d)) :
    inner ℝ (orientedPeriodicFrequency R m) (R (EuclideanSpace.single i 1)) =
      (m ((finSuccEquiv d).symm i) : ℝ) * (2 * Real.pi) / 100 := by
  rw [orientedPeriodicFrequency, R.inner_map_map, EuclideanSpace.inner_single_right]
  simp only [starRingEnd_apply, star_trivial, one_mul, spatialFinIsometry_symm_apply]
  change (2 * Real.pi / 100) * (m ((finSuccEquiv d).symm i) : ℝ) = _
  ring
theorem norm_orientedPeriodicFrequency {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (m : Fin (d + 1) → ℤ) :
    ‖orientedPeriodicFrequency R m‖ = ‖OAI.Analysis.Fourier.WavePackets.periodicFrequency m‖ := by
  rw [orientedPeriodicFrequency, R.norm_map, (spatialFinIsometry d).symm.norm_map]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.AngularGeometry ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped RealInnerProductSpace
public def angularChartAxis {d : ℕ} (c : Fin d → ℝ) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.cases 1 c)
@[simp] theorem angularChartAxis_zero {d : ℕ} (c : Fin d → ℝ) :
    angularChartAxis c 0 = 1 := rfl
@[simp] theorem angularChartAxis_succ {d : ℕ} (c : Fin d → ℝ) (i : Fin d) :
    angularChartAxis c i.succ = c i := by simp [angularChartAxis]
theorem angularChartAxis_norm_ge_one {d : ℕ} (c : Fin d → ℝ) :
    1 ≤ ‖angularChartAxis c‖ := by
  simpa using PiLp.norm_apply_le (angularChartAxis c) 0
public def angularChartRotation {d : ℕ} (c : Fin d → ℝ) :
    Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) :=
  Submodule.reflection (ℝ ∙ (angularChartAxis c -
    ‖angularChartAxis c‖ • EuclideanSpace.single 0 1))ᗮ
theorem angularChartRotation_axis {d : ℕ} (c : Fin d → ℝ) :
    angularChartRotation c (angularChartAxis c) =
      ‖angularChartAxis c‖ • EuclideanSpace.single 0 1 := by
  apply Submodule.reflection_sub
  simp [norm_smul]
theorem euclidean_norm_le_sum_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : ‖x‖ ≤ ∑ i, |x i| := by
  have he : (∑ i, EuclideanSpace.single i (x i)) = x := by
    ext j
    simp
  calc
    ‖x‖ = ‖∑ i, EuclideanSpace.single i (x i)‖ := congrArg norm he.symm
    _ ≤ ∑ i, ‖EuclideanSpace.single i (x i)‖ := norm_sum_le _ _
    _ = ∑ i, |x i| := by simp
theorem angular_chart_residual_bound {d : ℕ} {γ : ℝ} (_ : 0 ≤ γ)
    (c : Fin d → ℝ) {ξ : Space (d + 1)} (_ : 0 ≤ ξ 0)
    (hw : ∀ i : Fin d, |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0) :
    ‖ξ - ξ 0 • angularChartAxis c‖ ≤ (d : ℝ) * γ * ξ 0 := by
  calc
    ‖ξ - ξ 0 • angularChartAxis c‖ ≤
        ∑ i : Fin (d + 1), |(ξ - ξ 0 • angularChartAxis c) i| :=
      euclidean_norm_le_sum_abs _
    _ = ∑ i : Fin d, |ξ i.succ - c i * ξ 0| := by
      rw [Fin.sum_univ_succ]
      simp [mul_comm]
    _ ≤ ∑ _ : Fin d, γ * ξ 0 := Finset.sum_le_sum (fun i _ => hw i)
    _ = (d : ℝ) * γ * ξ 0 := by simp; ring
theorem angular_chart_rotated_residual_bound {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (c : Fin d → ℝ) {ξ : Space (d + 1)} (hξ : 0 ≤ ξ 0)
    (hw : ∀ i : Fin d, |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0) :
    ‖angularChartRotation c ξ -
      (ξ 0 * ‖angularChartAxis c‖) • EuclideanSpace.single 0 1‖ ≤
        (d : ℝ) * γ * ξ 0 := by
  have he : angularChartRotation c (ξ - ξ 0 • angularChartAxis c) =
      angularChartRotation c ξ -
        (ξ 0 * ‖angularChartAxis c‖) • EuclideanSpace.single 0 1 := by
    rw [map_sub, map_smul, angularChartRotation_axis, smul_smul]
  rw [← he, (angularChartRotation c).norm_map]
  exact angular_chart_residual_bound hγ c hξ hw
theorem angular_chart_positive_rotated_axis {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hsmall : (d : ℝ) * γ ≤ 1 / 2)
    (c : Fin d → ℝ) {ξ : Space (d + 1)} (hξ : 0 ≤ ξ 0)
    (hw : ∀ i : Fin d, |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0) :
    ξ 0 / 2 ≤ angularChartRotation c ξ 0 := by
  have hr := angular_chart_rotated_residual_bound hγ c hξ hw
  have hc := PiLp.norm_apply_le (angularChartRotation c ξ -
      (ξ 0 * ‖angularChartAxis c‖) • EuclideanSpace.single 0 1) 0
  have hc' : |angularChartRotation c ξ 0 - ξ 0 * ‖angularChartAxis c‖| ≤
      (d : ℝ) * γ * ξ 0 := by
    simpa using hc.trans hr
  have haxis := mul_le_mul_of_nonneg_left (angularChartAxis_norm_ge_one c) hξ
  have hsize := mul_le_mul_of_nonneg_right hsmall hξ
  have hlo := (abs_le.mp hc').1
  nlinarith
theorem norm_transverseFrequency_le {d : ℕ} (η : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    ‖OAI.Analysis.PDE.Concentration.transverseFrequency η‖ ≤ ‖η‖ := by
  have ht : ‖OAI.Analysis.PDE.Concentration.transverseFrequency η‖ ^ 2 = ∑ i : Fin d, η (some i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i hi
    simp [OAI.Analysis.PDE.Concentration.transverseFrequency, Complex.norm_real]
  have hη : ‖η‖ ^ 2 = η none ^ 2 + ∑ i : Fin d, η (some i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
    simp
  nlinarith [sq_nonneg (η none), norm_nonneg η, norm_nonneg (OAI.Analysis.PDE.Concentration.transverseFrequency η)]
theorem norm_transverse_rotated_chart_le {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (c : Fin d → ℝ) {ξ : Space (d + 1)} (hξ : 0 ≤ ξ 0)
    (hw : ∀ i : Fin d, |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0) :
    ‖OAI.Analysis.PDE.Concentration.transverseFrequency ((OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm (angularChartRotation c ξ))‖ ≤
      (d : ℝ) * γ * ξ 0 := by
  let v := angularChartRotation c ξ -
      (ξ 0 * ‖angularChartAxis c‖) • EuclideanSpace.single 0 1
  have he : OAI.Analysis.PDE.Concentration.transverseFrequency ((OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm v) =
      OAI.Analysis.PDE.Concentration.transverseFrequency ((OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm (angularChartRotation c ξ)) := by
    ext i
    simp [OAI.Analysis.PDE.Concentration.transverseFrequency, OAI.Analysis.PDE.Concentration.spatialFinIsometry_symm_apply, v]
  rw [← he]
  exact (norm_transverseFrequency_le _).trans
    (by rw [(OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm.norm_map];
        exact angular_chart_rotated_residual_bound hγ c hξ hw)
theorem angular_chart_gaussian_velocity_bound {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hsmall : (d : ℝ) * γ ≤ 1 / 2)
    (c : Fin d → ℝ) {ξ : Space (d + 1)} (hξ : 0 < ξ 0)
    (hw : ∀ i : Fin d, |ξ i.succ - c i * ξ 0| ≤ γ * ξ 0) :
    let η := (OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm (angularChartRotation c ξ)
    0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK η ∧ ‖OAI.Analysis.PDE.Concentration.gaussianVelocity η‖ ≤ 4 * d * γ := by
  dsimp only
  let η := (OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm (angularChartRotation c ξ)
  have hη0 : ξ 0 / 2 ≤ η none := by
    simpa [η, OAI.Analysis.PDE.Concentration.spatialFinIsometry_symm_apply] using
      angular_chart_positive_rotated_axis hγ hsmall c hξ.le hw
  have hsqrt0 : 0 < Real.sqrt 2 := by positivity
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hk : ξ 0 / 4 ≤ OAI.Analysis.PDE.Concentration.gaussianFrequencyK η := by
    rw [OAI.Analysis.PDE.Concentration.gaussianFrequencyK, le_div_iff₀ hsqrt0]
    have hh := mul_le_mul_of_nonneg_left hsqrt2 (show 0 ≤ ξ 0 / 4 by positivity)
    nlinarith [norm_nonneg η]
  have hk0 : 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK η := lt_of_lt_of_le (by positivity) hk
  refine ⟨hk0, ?_⟩
  change ‖(OAI.Analysis.PDE.Concentration.gaussianFrequencyK η)⁻¹ • OAI.Analysis.PDE.Concentration.transverseFrequency η‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk0), ← div_eq_inv_mul]
  apply (div_le_iff₀ hk0).mpr
  have ht := norm_transverse_rotated_chart_le hγ c hξ.le hw
  change ‖OAI.Analysis.PDE.Concentration.transverseFrequency η‖ ≤ (d : ℝ) * γ * ξ 0 at ht
  have hh := mul_le_mul_of_nonneg_left hk (show 0 ≤ 4 * (d : ℝ) * γ by positivity)
  nlinarith
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.AngularCompact ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped ContDiff ENNReal FourierTransform
theorem eLpNorm_fourierInv_comp_smooth {n : ℕ} {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (R : Space n ≃L[ℝ] Space n) :
    eLpNorm (𝓕⁻ (φ ∘ R)) 1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  apply eLpNorm_fourierInv_comp_linearEquiv R φ
  have he : ((𝓕⁻ (hc.toSchwartzMap hφ) : SchwartzMap (Space n) ℂ) : Space n → ℂ) =
      𝓕⁻ φ := by rw [SchwartzMap.fourierInv_coe]; rfl
  rw [← he]
  exact (𝓕⁻ (hc.toSchwartzMap hφ)).continuous.measurable
theorem finite_positive_lower_bound {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i, 0 < a i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ a i := by
  classical
  have h (s : Finset ι) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ a i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨ε, hε, hεs⟩ := ih
      refine ⟨min ε (a i), lt_min hε (ha i), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hεs j hjs)
  obtain ⟨ε, hε, hεall⟩ := h Finset.univ
  exact ⟨ε, hε, fun i => hεall i (Finset.mem_univ i)⟩
public def angularPacketCompact (d : ℕ) (ε B : ℝ) : Set (OAI.Analysis.Calculus.Current.SpatialSpace d) :=
  {η | ‖η‖ ≤ B ∧ ε ≤ η none ∧
    ‖OAI.Analysis.PDE.Concentration.transverseFrequency η‖ ≤ OAI.Analysis.PDE.Concentration.gaussianFrequencyK η / 40}
theorem isCompact_angularPacketCompact (d : ℕ) (ε B : ℝ) :
    IsCompact (angularPacketCompact d ε B) := by
  apply (isCompact_closedBall (0 : OAI.Analysis.Calculus.Current.SpatialSpace d) B).of_isClosed_subset
  · exact (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const (EuclideanSpace.proj none).continuous).inter
        (isClosed_le (OAI.Analysis.PDE.Concentration.transverseFrequency.continuous.norm)
          (OAI.Analysis.PDE.Concentration.continuous_gaussianFrequencyK.div_const 40)))
  · intro η hη
    simpa only [Metric.mem_closedBall, dist_zero_right] using hη.1
theorem angularPacketCompact_positive {d : ℕ} {ε B : ℝ} (hε : 0 < ε)
    {η : OAI.Analysis.Calculus.Current.SpatialSpace d} (hη : η ∈ angularPacketCompact d ε B) :
    0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK η := by
  change 0 < (η none + ‖η‖) / Real.sqrt 2
  exact div_pos (add_pos_of_pos_of_nonneg (hε.trans_le hη.2.1) (norm_nonneg _)) (by positivity)
theorem angularPacketCompact_velocity {d : ℕ} {ε B : ℝ} (hε : 0 < ε)
    {η : OAI.Analysis.Calculus.Current.SpatialSpace d} (hη : η ∈ angularPacketCompact d ε B) :
    ‖OAI.Analysis.PDE.Concentration.gaussianVelocity η‖ ≤ 1 / 40 := by
  have hk := angularPacketCompact_positive hε hη
  rw [OAI.Analysis.PDE.Concentration.gaussianVelocity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk),
    ← div_eq_inv_mul]
  apply (div_le_iff₀ hk).mpr
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using hη.2.2
theorem mem_angularPacketCompact {d : ℕ} {ε B : ℝ} {η : OAI.Analysis.Calculus.Current.SpatialSpace d}
    (hB : ‖η‖ ≤ B) (hε : ε ≤ η none) (hk : 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK η)
    (hv : ‖OAI.Analysis.PDE.Concentration.gaussianVelocity η‖ ≤ 1 / 40) :
    η ∈ angularPacketCompact d ε B := by
  refine ⟨hB, hε, ?_⟩
  rw [OAI.Analysis.PDE.Concentration.gaussianVelocity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk),
    ← div_eq_inv_mul] at hv
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using (div_le_iff₀ hk).mp hv
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.CapPhase ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter
open scoped ContDiff Topology RealInnerProductSpace
public def capAxis {d : ℕ} (c : Fin d → ℝ) : Space (d+1) :=
  WithLp.toLp 2 (Fin.cases 1 c)
public def capTransverse {d : ℕ} (ξ : Space (d+1)) : Space (d+1) :=
  WithLp.toLp 2 (Fin.cases 0 (fun i => ξ i.succ))
@[simp] theorem capAxis_zero {d : ℕ} (c : Fin d → ℝ) : capAxis c 0 = 1 := rfl
@[simp] theorem capAxis_succ {d : ℕ} (c : Fin d → ℝ) (i : Fin d) : capAxis c i.succ = c i := by
  simp [capAxis]
@[simp] theorem capTransverse_zero {d : ℕ} (ξ : Space (d+1)) : capTransverse ξ 0 = 0 := rfl
@[simp] theorem capTransverse_succ {d : ℕ} (ξ : Space (d+1)) (i : Fin d) :
    capTransverse ξ i.succ = ξ i.succ := by simp [capTransverse]
theorem capAxis_ne_zero {d : ℕ} (c : Fin d → ℝ) : capAxis c ≠ 0 := by
  intro h
  have := congrArg (fun z : Space (d+1) => z 0) h
  simp at this
theorem angularChartRescale_eq_axis {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d+1)) :
    angularChartRescale γ c ξ = (ξ 0) • capAxis c + γ • capTransverse ξ := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp only [angularChartRescale_succ,PiLp.add_apply,PiLp.smul_apply,
      capAxis_succ,capTransverse_succ,smul_eq_mul]
    ring
public def capLinearPhase {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d+1)) : ℝ :=
  (ξ 0)*‖capAxis c‖ + γ*(inner ℝ (capAxis c) (capTransverse ξ)/‖capAxis c‖)
public def capPhaseRemainder {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) (ξ : Space (d+1)) : ℝ :=
  let r := (ξ 0)*‖capAxis c‖
  let q := inner ℝ (capAxis c) (capTransverse ξ)/‖capAxis c‖
  let D := ‖angularChartRescale γ c ξ‖+r
  ‖capTransverse ξ‖^2/D-q*(2*r*q+γ*‖capTransverse ξ‖^2)/D^2
private theorem quadratic_remainder_identity (N r q b γ : ℝ)
    (hD : N+r ≠ 0) (hsq : N^2 = r^2+2*γ*r*q+γ^2*b) :
    N-r-γ*q = γ^2*(b/(N+r)-q*(2*r*q+γ*b)/(N+r)^2) := by
  field_simp
  linear_combination (N+r-γ*q)*hsq
theorem norm_angularChartRescale_expansion {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d+1)) :
    ‖angularChartRescale γ c ξ‖^2 = ((ξ 0)*‖capAxis c‖)^2 +
      2*γ*((ξ 0)*‖capAxis c‖)*(inner ℝ (capAxis c) (capTransverse ξ)/‖capAxis c‖) +
      γ^2*‖capTransverse ξ‖^2 := by
  rw [angularChartRescale_eq_axis, norm_add_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,real_inner_smul_left,real_inner_smul_right,
    mul_pow,sq_abs]
  have hc : ‖capAxis c‖ ≠ 0 := norm_ne_zero_iff.mpr (capAxis_ne_zero c)
  field_simp
theorem capPhaseRemainder_identity {d : ℕ} (γ : ℝ) (c : Fin d → ℝ)
    (ξ : Space (d+1)) (hξ : 0 < ξ 0) :
    ‖angularChartRescale γ c ξ‖-capLinearPhase γ c ξ = γ^2*capPhaseRemainder γ c ξ := by
  have hr : 0 < (ξ 0)*‖capAxis c‖ := mul_pos hξ (norm_pos_iff.mpr (capAxis_ne_zero c))
  have hD : ‖angularChartRescale γ c ξ‖+(ξ 0)*‖capAxis c‖ ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hr)
  simpa only [capLinearPhase,capPhaseRemainder,sub_add_eq_sub_sub] using
    quadratic_remainder_identity _ _ _ _ γ hD (norm_angularChartRescale_expansion γ c ξ)
theorem contDiff_capAxis (d : ℕ) : ContDiff ℝ ∞ (@capAxis d) := by
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin d → ℝ => (1 : ℝ)))
  · simpa using (contDiff_apply ℝ ℝ j : ContDiff ℝ ∞ (fun c : Fin d → ℝ => c j))
theorem contDiff_capTransverse (d : ℕ) : ContDiff ℝ ∞ (@capTransverse d) := by
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Space (d+1) => (0 : ℝ)))
  · simpa using (show ContDiff ℝ ∞ (fun ξ : Space (d+1) => ξ j.succ) by fun_prop)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.CapSmooth ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter
open scoped ContDiff Topology
theorem contDiffAt_capPhaseRemainder {d : ℕ}
    (p : (ℝ × (Fin d → ℝ)) × Space (d+1)) (hp : 0 < p.2 0) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d+1) =>
      capPhaseRemainder q.1.1 q.1.2 q.2) p := by
  have haxis : ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d+1) => capAxis q.1.2) :=
    (contDiff_capAxis d).comp contDiff_fst.snd
  have haxisnorm := haxis.contDiffAt.norm ℝ (capAxis_ne_zero p.1.2)
  have hzero : ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d+1) => q.2 0) := by
    fun_prop
  have htrans := (contDiff_capTransverse d).comp
    (contDiff_snd : ContDiff ℝ ∞ (fun q : (ℝ × (Fin d → ℝ)) × Space (d+1) => q.2))
  have htranssq := htrans.norm_sq ℝ
  have hq := (haxis.contDiffAt.inner ℝ htrans.contDiffAt).div haxisnorm
    (norm_ne_zero_iff.mpr (capAxis_ne_zero p.1.2))
  have hneq : angularChartRescale p.1.1 p.1.2 p.2 ≠ 0 := by
    intro he
    have := congrArg (fun z : Space (d+1) => z 0) he
    simpa only [angularChartRescale_zero,PiLp.zero_apply] using hp.ne' this
  have hN := (contDiff_angularChartRescale d).contDiffAt.norm ℝ hneq
  have hr := hzero.contDiffAt.mul haxisnorm
  have hD := hN.add hr
  have hD0 : ‖angularChartRescale p.1.1 p.1.2 p.2‖+p.2 0*‖capAxis p.1.2‖ ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _)
      (mul_pos hp (norm_pos_iff.mpr (capAxis_ne_zero p.1.2))))
  unfold capPhaseRemainder
  exact (htranssq.contDiffAt.div hD hD0).sub
    ((hq.mul (((contDiffAt_const.mul hr).mul hq).add
      (contDiffAt_fst.fst.mul htranssq.contDiffAt))).div (hD.pow 2) (pow_ne_zero 2 hD0))
public def capWaveFamily {d : ℕ} (b : Space (d+1) → ℂ)
    (p : (ℝ × (ℝ × (Fin d → ℝ))) × Space (d+1)) : ℂ :=
  angularChartFamily b (p.1.2,p.2) *
    Complex.exp (-Complex.I * (p.1.1*capPhaseRemainder p.1.2.1 p.1.2.2 p.2 : ℝ))
theorem contDiff_capWaveFamily {d : ℕ} {b : Space (d+1) → ℂ}
    (hb : ContDiff ℝ ∞ b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) : ContDiff ℝ ∞ (capWaveFamily b) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have harg : ContDiff ℝ ∞ (fun q : (ℝ × (ℝ × (Fin d → ℝ))) × Space (d+1) =>
      (q.1.2,q.2)) := contDiff_fst.snd.prodMk contDiff_snd
  by_cases hp : 0 < p.2 0
  · have hphase := (contDiffAt_capPhaseRemainder (p.1.2,p.2) hp).comp p harg.contDiffAt
    apply ((contDiff_angularChartFamily hb ha hs).comp harg).contDiffAt.mul
    exact (contDiffAt_const.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_fst.fst.mul hphase))).cexp
  · have hnot : angularChartRescale p.1.2.1 p.1.2.2 p.2 ∉ tsupport b := by
      intro hx
      have := hs _ hx
      rw [angularChartRescale_zero] at this
      exact hp (ha.trans_le this)
    have he := (notMem_tsupport_iff_eventuallyEq.mp hnot).comp_tendsto
      ((contDiff_angularChartRescale d).comp harg).continuous.continuousAt
    apply (contDiffAt_const : ContDiffAt ℝ ∞
      (fun _ : (ℝ × (ℝ × (Fin d → ℝ))) × Space (d+1) => (0 : ℂ)) p).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    change b (angularChartRescale q.1.2.1 q.1.2.2 q.2) = 0 at hq
    simp only [capWaveFamily,angularChartFamily,hq,zero_mul]
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.Modulation ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped Topology ContDiff FourierTransform RealInnerProductSpace
theorem angularInverse_modulate {n : ℕ} (φ : Space n → ℂ) (v x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ) x =
      OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ (x-v) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularInverse
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [← mul_assoc,← Complex.exp_add]
  congr 2
  simp only [inner_sub_left,Complex.ofReal_sub]
  ring
theorem eLpNorm_angularInverse_modulate {n : ℕ} {φ : Space n → ℂ}
    (hφ : Integrable φ) (v : Space n) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ))
      1 volume = eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume := by
  have he : OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ) =
      fun x => OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ (x-v) := funext (angularInverse_modulate φ v)
  rw [he]
  exact eLpNorm_comp_measurePreserving
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hφ).aestronglyMeasurable
    (measurePreserving_sub_right volume v)
theorem eLpNorm_fourierInv_modulate {n : ℕ} {φ : Space n → ℂ}
    (hφ : Integrable φ) (v : Space n) :
    eLpNorm (𝓕⁻ (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ))
      1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  have hm : Integrable (fun ξ => Complex.exp (-Complex.I*(inner ℝ v ξ : ℝ))*φ ξ) := by
    apply hφ.norm.mono'
      (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul hφ.aestronglyMeasurable)
    filter_upwards [] with ξ
    simp [Complex.norm_exp]
  rw [eLpNorm_fourierInv_eq_angularInverse hm,eLpNorm_fourierInv_eq_angularInverse hφ]
  exact eLpNorm_angularInverse_modulate hφ v
theorem capTransverse_add {d : ℕ} (x y : Space (d+1)) :
    capTransverse (x+y) = capTransverse x+capTransverse y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp
theorem capTransverse_smul {d : ℕ} (c : ℝ) (x : Space (d+1)) :
    capTransverse (c • x) = c • capTransverse x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp
public def capLinearPhaseLinear {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) : Space (d+1) →ₗ[ℝ] ℝ where
  toFun := capLinearPhase γ c
  map_add' x y := by
    simp only [capLinearPhase,PiLp.add_apply,capTransverse_add,inner_add_right,add_div]
    ring
  map_smul' a x := by
    simp only [capLinearPhase,PiLp.smul_apply,capTransverse_smul,real_inner_smul_right,
      smul_eq_mul,RingHom.id_apply]
    ring
public def capLinearPhaseCLM {d : ℕ} (γ : ℝ) (c : Fin d → ℝ) : Space (d+1) →L[ℝ] ℝ :=
  (capLinearPhaseLinear γ c).toContinuousLinearMap
theorem eLpNorm_fourierInv_cap_modulate {d : ℕ} {φ : Space (d+1) → ℂ}
    (hφ : Integrable φ) (t γ : ℝ) (c : Fin d → ℝ) :
    eLpNorm (𝓕⁻ (fun ξ => Complex.exp (-Complex.I*(t*capLinearPhase γ c ξ : ℝ))*φ ξ))
      1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  let v := (toDual ℝ (Space (d+1))).symm (t • capLinearPhaseCLM γ c)
  have hv (ξ : Space (d+1)) : inner ℝ v ξ = t*capLinearPhase γ c ξ := toDual_symm_apply
  simpa only [hv] using eLpNorm_fourierInv_modulate hφ v
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.CapKernel ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
theorem capWaveFamily_common_support {d : ℕ} {b : Space (d+1) → ℂ}
    {B : ℝ} (hs : ∀ ξ ∈ tsupport b, ξ 0 ≠ 0 ∧ |ξ 0| ≤ B) :
    tsupport (capWaveFamily b) ⊆ Set.univ ×ˢ
      (WithLp.toLp 2 '' Set.Icc (fun _ : Fin (d+1) => -B) (fun _ => B)) := by
  intro p hp
  have hx : p ∈ tsupport (fun q : (ℝ × (ℝ × (Fin d → ℝ))) × Space (d+1) =>
      angularChartFamily b (q.1.2,q.2)) := tsupport_mul_subset_left hp
  have hpre := tsupport_comp_subset_preimage (angularChartFamily b)
    (continuous_fst.snd.prodMk continuous_snd) hx
  exact ⟨trivial,(angularChartFamily_common_support hs hpre).2⟩
theorem waveAmplitude_chart_rescale {d : ℕ} {b : Space (d+1) → ℂ}
    {a : ℝ} (ha : 0 < a) (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0)
    {γ : ℝ} (hγ : γ ≠ 0) (c : Fin d → ℝ) (T : ℝ) :
    (waveAmplitude (angularChartSymbol b γ c) (γ^2) T ∘ angularChartLinearEquiv γ hγ c) =
      fun ξ => Complex.exp (-Complex.I*((T/γ^2)*capLinearPhase γ c ξ : ℝ))*
        capWaveFamily b ((T,γ,c),ξ) := by
  have hb0 : ∀ ξ, ξ 0 = 0 → b ξ = 0 := by
    intro ξ hξ
    by_contra hh
    have := hs ξ (subset_tsupport b hh)
    rw [hξ] at this
    linarith
  funext ξ
  have hsym : angularChartSymbol b γ c (angularChartLinearEquiv γ hγ c ξ) =
      angularChartFamily b ((γ,c),ξ) := by
    rw [angularChartSymbol_eq_rescaled hb0 hγ]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  simp only [Function.comp_apply,waveAmplitude,hsym,capWaveFamily]
  by_cases hbξ : b (angularChartRescale γ c ξ) = 0
  · simp [angularChartFamily,hbξ]
  · have hξ : 0 < ξ 0 := by
      have hx := hs (angularChartRescale γ c ξ) (subset_tsupport b hbξ)
      simpa only [angularChartRescale_zero] using ha.trans_le hx
    have hphase : (T/γ^2)*‖angularChartRescale γ c ξ‖ =
        (T/γ^2)*capLinearPhase γ c ξ + T*capPhaseRemainder γ c ξ := by
      have he := capPhaseRemainder_identity γ c ξ hξ
      field_simp
      linear_combination T*he
    change Complex.exp (-Complex.I*((T/γ^2)*‖angularChartRescale γ c ξ‖ : ℝ))*_ = _
    rw [hphase,Complex.ofReal_add,mul_add,Complex.exp_add]
    ring
theorem uniform_wave_angularChart_kernel {d : ℕ} {b : Space (d+1) → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      ∀ c : Fin d → ℝ, (∀ i, |c i| ≤ R) → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (𝓕⁻ (waveAmplitude (angularChartSymbol b γ c) (γ^2) T)) 1 volume ≤
        ENNReal.ofReal C := by
  obtain ⟨B,hB,hbound⟩ := hc.isBounded.exists_pos_norm_le
  have hslab : ∀ ξ ∈ tsupport b, ξ 0 ≠ 0 ∧ |ξ 0| ≤ B := by
    intro ξ hξ
    exact ⟨ne_of_gt (ha.trans_le (hs ξ hξ)),
      (show |ξ 0| ≤ ‖ξ‖ from PiLp.norm_apply_le ξ 0).trans (hbound ξ hξ)⟩
  let K : Set (ℝ × (ℝ × (Fin d → ℝ))) := Icc 1 2 ×ˢ (Icc 0 1 ×ˢ Icc (fun _ => -R) (fun _ => R))
  let S : Set (Space (d+1)) := WithLp.toLp 2 '' Icc (fun _ : Fin (d+1) => -B) (fun _ => B)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hS : IsCompact S := isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  have hsupp := capWaveFamily_common_support hslab
  have hfamily := contDiff_capWaveFamily hb ha hs
  obtain ⟨C,hC,hkernel⟩ := uniform_linearly_rescaled_inverse_kernel_bound hK hS hfamily hsupp
  refine ⟨C,hC,?_⟩
  intro γ hγ hγ1 c hcR T hT
  let A := angularChartLinearEquiv γ hγ.ne' c
  let f : Space (d+1) → ℂ := fun ξ => capWaveFamily b ((T,γ,c),ξ)
  have hf : ContDiff ℝ ∞ f := hfamily.comp (contDiff_const.prodMk contDiff_id)
  have hfc : HasCompactSupport f := by
    apply hS.of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact (hsupp (tsupport_comp_subset_preimage (capWaveFamily b)
      (continuous_const.prodMk continuous_id) hξ)).2
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  have hbγ := contDiff_angularChartSymbol hb ha hs hγ.ne' c
  have hcγ := hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_angularChartSymbol_subset b γ c)
  have hzγ : (0 : Space (d+1)) ∉ tsupport (angularChartSymbol b γ c) := by
    intro h
    have := hs 0 (tsupport_angularChartSymbol_subset b γ c h)
    simp only [PiLp.zero_apply] at this
    linarith
  rw [← eLpNorm_fourierInv_comp_smooth (contDiff_waveAmplitude hbγ hzγ (γ^2) T)
    (hasCompactSupport_waveAmplitude hcγ (γ^2) T) A,
    waveAmplitude_chart_rescale ha hs hγ.ne' c T,
    eLpNorm_fourierInv_cap_modulate hfi]
  simpa only [ContinuousLinearEquiv.refl_apply] using hkernel (T,γ,c)
    ⟨hT,⟨hγ.le,hγ1⟩,⟨fun i => (abs_le.mp (hcR i)).1,fun i => (abs_le.mp (hcR i)).2⟩⟩
    (ContinuousLinearEquiv.refl ℝ (Space (d+1)))
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.ChartSum ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
theorem fourierInv_sum_eLpNorm_le {n : ℕ} {I : Type*} [Fintype I]
    (f : I → Space n → ℂ) (hf : ∀ i, Integrable (f i)) :
    eLpNorm (𝓕⁻ (fun ξ => ∑ i, f i ξ)) 1 volume ≤
      ∑ i, eLpNorm (𝓕⁻ (f i)) 1 volume := by
  classical
  have he := OAI.Analysis.Fourier.BochnerRiesz.fourierInv_finset_sum Finset.univ f (fun i _ => hf i)
  rw [he]
  simpa only [Finset.sum_apply, Finset.sum_fn] using
    (eLpNorm_sum_le (p := (1 : ℝ≥0∞)) (μ := volume) (f := fun i => 𝓕⁻ (f i))
      (s := Finset.univ) (fun i _ => (OAI.Analysis.Fourier.BochnerRiesz.continuous_fourierInv_of_integrable (hf i)).aestronglyMeasurable) le_rfl)
theorem waveAmplitude_integrable {n : ℕ} {b : Space n → ℂ}
    (hb : Continuous b) (hc : HasCompactSupport b) (h T : ℝ) :
    Integrable (waveAmplitude b h T) := by
  apply Continuous.integrable_of_hasCompactSupport _ (hasCompactSupport_waveAmplitude hc h T)
  unfold waveAmplitude
  fun_prop
theorem uniform_wave_positive_chart_kernel {d : ℕ} {b : Space (d+1) → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {a : ℝ} (ha : 0 < a)
    (hs : ∀ ξ ∈ tsupport b, a ≤ ξ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (𝓕⁻ (waveAmplitude b (γ^2) T)) 1 volume ≤ ENNReal.ofReal (C*(γ⁻¹)^d) := by
  classical
  obtain ⟨R,C₀,hR,hC₀,hpart⟩ := angular_chart_partition hb hc ha hs
  obtain ⟨C,hC,hkernel⟩ := uniform_wave_angularChart_kernel hb hc ha hs (R+1)
  refine ⟨(2*R+3)^d*C,mul_nonneg (pow_nonneg (by linarith) d) hC,?_⟩
  intro γ hγ hγ1 T hT
  let I := Fin d → Fin (2*angularGridSize R γ+1)
  let f : I → Space (d+1) → ℂ := fun k =>
    waveAmplitude (angularChartSymbol b γ (angularGridCenter R γ k)) (γ^2) T
  have hd := hpart γ hγ hγ1
  have hfi : ∀ k, Integrable (f k) := fun k =>
    waveAmplitude_integrable (hd.2.2 k).1.continuous (hd.2.2 k).2.1 (γ^2) T
  have he : waveAmplitude b (γ^2) T = fun ξ => ∑ k, f k ξ := by
    funext ξ
    simp only [f,waveAmplitude,← Finset.mul_sum]
    rw [congrFun hd.2.1 ξ]
  rw [he]
  calc
    _ ≤ ∑ k : I, eLpNorm (𝓕⁻ (f k)) 1 volume := fourierInv_sum_eLpNorm_le f hfi
    _ ≤ ∑ _k : I, ENNReal.ofReal C := Finset.sum_le_sum (fun k _ =>
      hkernel γ hγ hγ1 _ (angularGridCenter_bound hR hγ hγ1 k) T hT)
    _ = ENNReal.ofReal ((Fintype.card I : ℝ)*C) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp
    _ ≤ ENNReal.ofReal (((2*R+3)/γ)^d*C) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hd.1 hC)
    _ = ENNReal.ofReal (((2*R+3)^d*C)*(γ⁻¹)^d) := by
      congr 1
      rw [div_eq_mul_inv,mul_pow]
      ring
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.AnnularKernel ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
theorem uniform_wave_annular_kernel_sqrt {d : ℕ} {φ : Space (d+1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (𝓕⁻ (waveAmplitude φ (γ^2) T)) 1 volume ≤ ENNReal.ofReal (C*(γ⁻¹)^d) := by
  classical
  obtain ⟨s,b,a,hb,hsum⟩ := finite_angular_atlas hφ hc hz
  choose C hC hkernel using fun i : s =>
    uniform_wave_positive_chart_kernel (hb i).1 (hb i).2.1 (hb i).2.2.1 (hb i).2.2.2.1
  have hCsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => hC i)
  refine ⟨1+∑ i,C i,by linarith,?_⟩
  intro γ hγ hγ1 T hT
  let f : s → Space (d+1) → ℂ := fun i ξ => waveAmplitude (b i) (γ^2) T (i.val ξ)
  have hfi (i : s) : Integrable (f i) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (contDiff_waveAmplitude (hb i).1 (by
        intro h
        have := (hb i).2.2.2.1 0 h
        simp only [PiLp.zero_apply] at this
        linarith [(hb i).2.2.1]) (γ^2) T).continuous.comp i.val.continuous
    · exact (hasCompactSupport_waveAmplitude (hb i).2.1 (γ^2) T).comp_homeomorph i.val.toHomeomorph
  have he : waveAmplitude φ (γ^2) T = fun ξ => ∑ i, f i ξ := by
    funext ξ
    simp only [f,waveAmplitude,LinearIsometryEquiv.norm_map,← Finset.mul_sum]
    rw [congrFun hsum ξ]
  have hbound (i : s) : eLpNorm (𝓕⁻ (f i)) 1 volume ≤ ENNReal.ofReal (C i*(γ⁻¹)^d) := by
    have hzi : (0 : Space (d+1)) ∉ tsupport (b i) := by
      intro h
      have := (hb i).2.2.2.1 0 h
      simp only [PiLp.zero_apply] at this
      linarith [(hb i).2.2.1]
    change eLpNorm (𝓕⁻ (waveAmplitude (b i) (γ^2) T ∘ i.val)) 1 volume ≤ _
    have hcomp := eLpNorm_fourierInv_comp_smooth
      (contDiff_waveAmplitude (hb i).1 hzi (γ^2) T)
      (hasCompactSupport_waveAmplitude (hb i).2.1 (γ^2) T) i.val.toContinuousLinearEquiv
    simpa only using! hcomp.trans_le (hkernel i γ hγ hγ1 T hT)
  rw [he]
  calc
    _ ≤ ∑ i, eLpNorm (𝓕⁻ (f i)) 1 volume := fourierInv_sum_eLpNorm_le f hfi
    _ ≤ ∑ i, ENNReal.ofReal (C i*(γ⁻¹)^d) := Finset.sum_le_sum (fun i _ => hbound i)
    _ = ENNReal.ofReal ((∑ i,C i)*(γ⁻¹)^d) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hC i) (by positivity)),
        Finset.sum_mul]
    _ ≤ ENNReal.ofReal ((1+∑ i,C i)*(γ⁻¹)^d) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
theorem inv_sqrt_pow_eq_rpow {h : ℝ} (hh : 0 < h) (d : ℕ) :
    ((Real.sqrt h)⁻¹)^d = h^(-(d : ℝ)/2) := by
  rw [← Real.rpow_natCast,Real.inv_rpow (Real.sqrt_nonneg h),Real.sqrt_eq_rpow,
    ← Real.rpow_mul hh.le,← Real.rpow_neg hh.le]
  congr 1
  ring
theorem uniform_wave_annular_kernel {d : ℕ} {φ : Space (d+1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (𝓕⁻ (waveAmplitude φ h T)) 1 volume ≤ ENNReal.ofReal (C*h^(-(d : ℝ)/2)) := by
  obtain ⟨C,hC,hkernel⟩ := uniform_wave_annular_kernel_sqrt hφ hc hz
  refine ⟨C,hC,?_⟩
  intro h hh hh1 T hT
  have hsq1 : Real.sqrt h ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hh1
  have H := hkernel (Real.sqrt h) (Real.sqrt_pos.2 hh) hsq1 T hT
  simpa only [Real.sq_sqrt hh.le,inv_sqrt_pow_eq_rpow hh d] using H
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.NormalizedKernel ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal RealInnerProductSpace
theorem normalized_semiclassicalWaveKernel_eq_angularInverse {n : ℕ}
    (φ : Space n → ℂ) {h : ℝ} (hh : 0 < h) (T : ℝ) (x : Space n) :
    (((2*Real.pi : ℝ) : ℂ)^n)⁻¹*semiclassicalWaveKernel volume φ h T x =
      OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => waveAmplitude φ h T (h • ξ)) x := by
  rw [← scaled_wave_integral φ hh T x]
  simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  have hphase : (T/h)*(h*‖ξ‖) = T*‖ξ‖ := by field_simp
  simp only [waveAmplitude,norm_smul,Real.norm_eq_abs,abs_of_pos hh,hphase]
  rw [← mul_assoc,← Complex.exp_add]
  unfold oscillation euclideanWavePhase
  congr 2
  push_cast
  ring
theorem eLpNorm_normalized_semiclassicalWaveKernel {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (T : ℝ) :
    eLpNorm (fun x => (((2*Real.pi : ℝ) : ℂ)^n)⁻¹*semiclassicalWaveKernel volume φ h T x)
      1 volume = eLpNorm (𝓕⁻ (waveAmplitude φ h T)) 1 volume := by
  have he := funext (normalized_semiclassicalWaveKernel_eq_angularInverse φ hh T)
  rw [he,OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_angularInverse_dilate_one (waveAmplitude_integrable hφ hc h T) hh,
    eLpNorm_fourierInv_eq_angularInverse (waveAmplitude_integrable hφ hc h T)]
theorem uniform_semiclassicalWaveKernel_L1 {d : ℕ} {φ : Space (d+1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (fun x => (((2*Real.pi : ℝ) : ℂ)^(d+1))⁻¹*
        semiclassicalWaveKernel volume φ h T x) 1 volume ≤ ENNReal.ofReal (C*h^(-(d : ℝ)/2)) := by
  obtain ⟨C,hC,hbound⟩ := uniform_wave_annular_kernel hφ hc hz
  exact ⟨C,hC,fun h hh hh1 T hT =>
    (eLpNorm_normalized_semiclassicalWaveKernel hφ.continuous hc hh T).trans_le
      (hbound h hh hh1 T hT)⟩
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.Young ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
theorem norm_convolveKernel_le {n : ℕ} {K f : Space n → ℂ}
    (hK : Continuous K) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hKN : eLpNorm K 1 volume ≤ .ofReal B) (hf : ∀ x, ‖f x‖ ≤ M) (x : Space n) :
    ‖OAI.Analysis.Fourier.SquareFunction.convolveKernel K f x‖ ≤ B * M := by
  have H : ‖OAI.Analysis.Fourier.SquareFunction.convolveKernel K f x‖ₑ ≤ .ofReal (B * M) := by
    rw [OAI.Analysis.Fourier.SquareFunction.convolveKernel_commuted]
    calc
      _ ≤ ∫⁻ y, ‖f (x-y) • K y‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y, .ofReal M * ‖K y‖ₑ := by
        apply lintegral_mono
        intro y
        dsimp only
        rw [enorm_smul]
        exact mul_le_mul' (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hf (x-y))) le_rfl
      _ = .ofReal M * eLpNorm K 1 volume := by
        rw [lintegral_const_mul _ hK.enorm.measurable,
          eLpNorm_one_eq_lintegral_enorm]
      _ ≤ .ofReal M * .ofReal B := mul_le_mul' le_rfl hKN
      _ = _ := by rw [← ENNReal.ofReal_mul hM, mul_comm]
  rw [← ofReal_norm] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB hM)).mp H
theorem frequencyWave_spacetime_young {n : ℕ} {φ f : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hf : Measurable f) (hi : Integrable f) {p : ℝ} (hp : 1 ≤ p) {A : ℝ≥0∞}
    (hK : ∀ t ∈ Icc (1 : ℝ) 2, eLpNorm (waveKernel φ h t) 1 volume ≤ A) :
    eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
      (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A * eLpNorm f (.ofReal p) volume := by
  apply observation_norm_le_of_slices (measurable_frequencyWave hφ hs hh hf hi) (by linarith)
  intro t ht
  exact (frequencyWave_slice_young hφ hs hh hf hi t (by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
    ENNReal.ofReal_ne_top).trans (mul_le_mul' (hK t ht) le_rfl)
theorem frequencyWave_ae_bounded {n : ℕ} {φ f : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hi : Integrable f) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hK : ∀ t ∈ Icc (1 : ℝ) 2, eLpNorm (waveKernel φ h t) 1 volume ≤ .ofReal B)
    (hf : ∀ x, ‖f x‖ ≤ M) :
    ∀ᵐ z : Space n × ℝ ∂OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n, ‖OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1‖ ≤ B * M := by
  filter_upwards [observation_ae_time (n := n)] with z hz
  rw [frequencyHalfWave_eq_convolveKernel hφ hs hh z.2 hi]
  exact norm_convolveKernel_le (continuous_waveKernel hφ hs h z.2) hM hB (hK z.2 hz) hf z.1
theorem uniform_waveKernel_L1 {n : ℕ} (hn : 0 < n) {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ t ∈ Icc (1 : ℝ) 2,
      eLpNorm (waveKernel φ h t) 1 volume ≤ .ofReal (C * h ^ (-((n:ℝ)-1)/2)) := by
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨C,hC,hb⟩ := OAI.Analysis.Fourier.WavePackets.uniform_semiclassicalWaveKernel_L1 hφ hs hz
    refine ⟨C,hC,?_⟩
    intro h hh h1 t ht
    simpa only [waveKernel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using! hb h hh h1 t ht
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.Endpoints ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
theorem frequencyWave_schwartz_bound_extends {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {p : ℝ} (hp : 1 ≤ p) {A K : ℝ≥0∞} (hA : A ≠ ⊤) (hK : K ≠ ⊤)
    (hkernel : ∀ t ∈ Icc (1 : ℝ) 2, eLpNorm (waveKernel φ h t) 1 volume ≤ K)
    (hsharp : ∀ g : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 g z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A * eLpNorm g (.ofReal p) volume)
    {f : Space n → ℂ} (hf : Measurable f) (hi : Integrable f) (hfp : MemLp f (.ofReal p) volume) :
    eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
      (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ A * eLpNorm f (.ofReal p) volume := by
  apply bound_of_schwartz_dense (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n)
    (fun g z => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 g z.1)
    (fun g k hg hk z => frequencyHalfWave_add hφ hs hh z.2 hg hk z.1)
    (by simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
    ENNReal.ofReal_ne_top hA hK
    (fun g hg => by
      let g' := hg.aestronglyMeasurable.mk g
      have hgg' : g =ᵐ[volume] g' := hg.aestronglyMeasurable.ae_eq_mk
      have heq : (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 g z.1) =
          fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 g' z.1 := by
        funext z
        unfold OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave OAI.Analysis.Fourier.LocalSmoothing.angularFourier
        congr 1; funext ξ; congr 1
        exact integral_congr_ae (hgg'.mono fun x hx => by dsimp only; rw [hx])
      rw [heq]
      exact ((OAI.Analysis.Fourier.WavePackets.measurable_frequencyHalfWave_spacetime hφ hs hh hg.aestronglyMeasurable.measurable_mk
        (hg.congr hgg')).comp measurable_swap).aestronglyMeasurable)
    hsharp
    (fun g hg hi _ => frequencyWave_spacetime_young hφ hs hh hg hi hp hkernel) hf hi hfp
public structure FrequencyEndpoints (n : ℕ) (φ : Space n → ℂ) where
  twoConstant : ℝ
  criticalConstant : ℝ
  infinityConstant : ℝ
  two_pos : 0 < twoConstant
  critical_pos : 0 < criticalConstant
  infinity_pos : 0 < infinityConstant
  two : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : Space n → ℂ,
    Measurable f → Integrable f → MemLp f 2 volume →
    eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1) 2 (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal twoConstant * eLpNorm f 2 volume
  critical : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : Space n → ℂ,
    Measurable f → Integrable f → MemLp f (.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume →
    eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
      (.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (criticalConstant * (1 + Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume
  infinity : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : Space n → ℂ,
    Measurable f → Integrable f → ∀ M : ℝ, 0 < M → (∀ x, ‖f x‖ ≤ M) →
    ∀ᵐ z : Space n × ℝ ∂OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n, ‖OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1‖ ≤
      (infinityConstant * h ^ (-((n:ℝ)-1)/2)) * M
theorem frequency_endpoints_of_logarithmicRefinement (hlog : OAI.Analysis.Fourier.LocalSmoothing.LogarithmicRefinement)
    {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    Nonempty (FrequencyEndpoints n φ) := by
  obtain ⟨A,hA,h2⟩ := frequencyWave_two hφ hs
  obtain ⟨B,hB,hc⟩ := hlog n hn φ hφ hs hz
  obtain ⟨K,hK,hk⟩ := uniform_waveKernel_L1 (by omega : 0 < n) hφ hs hz
  refine ⟨⟨A,B,K,hA,hB,hK,?_,?_,?_⟩⟩
  · intro h hh h1 f hf hi hp
    have H := frequencyWave_schwartz_bound_extends hφ.continuous hs hh
      (p := 2) (by norm_num) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (hk h hh h1) (fun g => by simpa using (h2 h hh g).2) hf hi (by simpa using hp)
    simpa using H
  · intro h hh h1 f hf hi hp
    exact frequencyWave_schwartz_bound_extends hφ.continuous hs hh
      (by linarith [criticalExponent_gt_two hn]) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (hk h hh h1) (fun g => (hc h hh h1 g).2) hf hi hp
  · intro h hh h1 f hf hi M hM hb
    exact frequencyWave_ae_bounded hφ.continuous hs hh hi hM.le
      (mul_nonneg hK.le (Real.rpow_nonneg hh.le _)) (hk h hh h1) hb
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.High ===
section
open _root_.MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
public def infinityInterpolationConstant (q p : ℝ) : ℝ≥0∞ :=
  2 * (.ofReal (p / (p - q))) ^ (1 / p)
theorem infinityInterpolationConstant_ne_top {q p : ℝ} (hp : 0 < p) :
    infinityInterpolationConstant q p ≠ ⊤ := by
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg
    (by positivity) ENNReal.ofReal_ne_top)
theorem operator_finite_infinity_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (ν : Measure Y)
    (T : (X → ℂ) → Y → ℂ)
    (hTm : ∀ g, Measurable g → Integrable g μ → Measurable (T g))
    (hadd : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      T (fun x => g x + h x) y = T g y + T h y)
    {q p A B : ℝ} (hq : 0 < q) (hqp : q < p) (hA : 0 < A) (hB : 0 < B)
    (hbound : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q) μ →
      eLpNorm (T g) (.ofReal q) ν ≤ .ofReal A * eLpNorm g (.ofReal q) μ)
    (hinf : ∀ g, Measurable g → Integrable g μ → ∀ t : ℝ, 0 < t →
      (∀ x, ‖g x‖ ≤ t) → ∀ᵐ y ∂ν, ‖T g y‖ ≤ B * t)
    {f : X → ℂ} (hf : Measurable f) (hfi : Integrable f μ) (hfq : MemLp f (.ofReal q) μ) :
    eLpNorm (T f) (.ofReal p) ν ≤ infinityInterpolationConstant q p *
      .ofReal (A ^ (q / p) * B ^ (1 - q / p)) * eLpNorm f (.ofReal p) μ := by
  let S : (X → ℂ) → Y → ℂ := fun g => B⁻¹ • T g
  have hSm : ∀ g, Measurable g → Integrable g μ → Measurable (S g) :=
    fun g hg hi => (hTm g hg hi).const_smul _
  have hSa : ∀ g h, Integrable g μ → Integrable h μ → ∀ y,
      S (fun x => g x + h x) y = S g y + S h y := by
    intro g h hg hh y
    change B⁻¹ • T (fun x => g x + h x) y = B⁻¹ • T g y + B⁻¹ • T h y
    rw [hadd g h hg hh, smul_add]
  have hSb : ∀ g, Measurable g → Integrable g μ → MemLp g (.ofReal q) μ →
      (∫⁻ y, ‖S g y‖ₑ ^ q ∂ν) ≤ (.ofReal (B⁻¹ * A)) ^ q * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := by
    intro g hg hi hqg
    apply moment_le_of_norm_le μ ν hg (hSm g hg hi) hq
    have H := norm_real_normalized_le ν (T g) (.ofReal q) hB (hbound g hg hi hqg)
    simpa only [S, ENNReal.ofReal_mul (inv_nonneg.mpr hB.le),
      ENNReal.ofReal_inv_of_pos hB] using H
  have hSi : ∀ g, Measurable g → Integrable g μ → ∀ t : ℝ, 0 < t →
      (∀ x, ‖g x‖ ≤ t) → ∀ᵐ y ∂ν, ‖S g y‖ ≤ t := by
    intro g hg hi t ht hb
    filter_upwards [hinf g hg hi t ht hb] with y hy
    change ‖B⁻¹ • T g y‖ ≤ t
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB)]
    calc
      _ ≤ B⁻¹ * (B * t) := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hB.le)
      _ = t := by field_simp
  have H := operator_infinity_moment_bound μ ν S hSm hSa hq hqp hSb hSi hf hfi hfq
  rw [norm_restore_real_scale ν (T f) (.ofReal p) hB]
  refine (mul_le_mul' (le_refl (.ofReal B)) H).trans_eq ?_
  have hp : 0 < p := hq.trans hqp
  have hc : B * (B⁻¹ * A) ^ (q / p) = A ^ (q / p) * B ^ (1 - q / p) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hB.le) hA.le, Real.inv_rpow hB.le,
      Real.rpow_sub hB]
    simp only [Real.rpow_one]
    ring
  rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p by positivity),
    ← ENNReal.rpow_mul]
  rw [show q * (1 / p) = q / p by ring]
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (inv_nonneg.mpr hB.le) hA.le)
    (div_nonneg hq.le hp.le)]
  unfold infinityInterpolationConstant
  rw [show .ofReal B * (2 * (.ofReal ((B⁻¹ * A) ^ (q / p)) *
      (.ofReal (p / (p - q))) ^ (1 / p)) * eLpNorm f (.ofReal p) μ) =
      (2 * (.ofReal (p / (p - q))) ^ (1 / p)) *
        (.ofReal B * .ofReal ((B⁻¹ * A) ^ (q / p))) * eLpNorm f (.ofReal p) μ by ring]
  rw [← ENNReal.ofReal_mul hB.le, hc]
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.Bounds ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
theorem finite_constant_majorant {A : ℝ≥0∞} (hA : A ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ A ≤ .ofReal C := by
  refine ⟨A.toReal+1,by positivity,?_⟩
  calc
    A = .ofReal A.toReal := (ENNReal.ofReal_toReal hA).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
theorem frequency_bound_below_critical {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) (E : FrequencyEndpoints n φ)
    {p : ℝ} (hp : 2 < p) (hpq : p < OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (C * h ^ (-OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) * (1+Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal p) volume := by
  obtain ⟨D,hD,hKD⟩ := finite_constant_majorant
    (finiteInterpolationConstant_ne_top (q₀ := 2) (q₁ := OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) (by linarith : 0 < p))
  refine ⟨D*(E.twoConstant+E.criticalConstant),mul_pos hD (add_pos E.two_pos E.critical_pos),?_⟩
  intro h hh h1 f
  let L := 1+Real.log (1/h)
  have hL : 1 ≤ L := logarithm_weight_one_le hh h1
  have hpow : 1 ≤ L ^ (2*n+5) := one_le_pow₀ hL
  have hpw : 0 < L ^ (2*n+5) := lt_of_lt_of_le zero_lt_one hpow
  let M := (E.twoConstant+E.criticalConstant)*L^(2*n+5)
  have hM : 0 < M := mul_pos (add_pos E.two_pos E.critical_pos) hpw
  have h2M : E.twoConstant ≤ M := by
    calc
      _ ≤ E.twoConstant+E.criticalConstant := le_add_of_nonneg_right E.critical_pos.le
      _ ≤ M := le_mul_of_one_le_right (add_pos E.two_pos E.critical_pos).le hpow
  have hcM : E.criticalConstant*L^(2*n+5) ≤ M :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left E.two_pos.le) hpw.le
  have H := operator_common_endpoint_bound volume (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n)
    (fun g z => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 g z.1)
    (fun g hg hi => measurable_frequencyWave hφ hs hh hg hi)
    (fun g k hg hk z => frequencyHalfWave_add hφ hs hh z.2 hg hk z.1)
    (by norm_num : (0:ℝ)<2) hp hpq hM
    (fun g hg hi h2 _ => by
      have H2 := E.two h hh h1 g hg hi (by simpa using h2)
      exact (by simpa using H2 : eLpNorm (fun z : Space n × ℝ => frequencyHalfWave φ h z.2 g z.1)
        (.ofReal 2) (observationMeasure n) ≤ .ofReal E.twoConstant * eLpNorm g (.ofReal 2) volume).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal h2M) le_rfl))
    (fun g hg hi _ hq => (E.critical h hh h1 g hg hi hq).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hcM) le_rfl))
    f.continuous.measurable f.integrable (f.memLp _ volume) (f.memLp _ volume)
  have hcoef : finiteInterpolationConstant 2 p (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) * .ofReal M ≤
      .ofReal (D*(E.twoConstant+E.criticalConstant)*L^(2*n+5)) := by
    calc
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal M := mul_le_mul' hKD le_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul hD.le]; congr 1; dsimp [M]; ring
  have H' := H.trans (mul_le_mul' hcoef le_rfl)
  simpa only [smoothingOrder_of_le_critical hn (by linarith) hpq.le,
    neg_zero, Real.rpow_zero, mul_one, L] using H'
theorem frequency_bound_above_critical {n : ℕ} (hn : 2 ≤ n) {φ : Space n → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) (E : FrequencyEndpoints n φ)
    {p : ℝ} (hqp : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (C * h ^ (-OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) * (1+Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal p) volume := by
  have hq : 0 < OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n := lt_trans (by norm_num) (criticalExponent_gt_two hn)
  have hp : 0 < p := hq.trans hqp
  let θ := OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n/p
  have ht : 0 ≤ θ := div_nonneg hq.le hp.le
  have ht1 : θ ≤ 1 := (div_le_one hp).mpr hqp.le
  obtain ⟨D,hD,hKD⟩ := finite_constant_majorant (infinityInterpolationConstant_ne_top (q := OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) hp)
  let C := D * (E.criticalConstant^θ * E.infinityConstant^(1-θ))
  have hC : 0 < C := mul_pos hD (mul_pos (Real.rpow_pos_of_pos E.critical_pos _)
    (Real.rpow_pos_of_pos E.infinity_pos _))
  refine ⟨C,hC,?_⟩
  intro h hh h1 f
  let L := 1+Real.log (1/h)
  have hL : 1 ≤ L := logarithm_weight_one_le hh h1
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have H := operator_finite_infinity_bound volume (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n)
    (fun g z => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 g z.1)
    (fun g hg hi => measurable_frequencyWave hφ hs hh hg hi)
    (fun g k hg hk z => frequencyHalfWave_add hφ hs hh z.2 hg hk z.1)
    hq hqp (mul_pos E.critical_pos (pow_pos hLp _))
    (mul_pos E.infinity_pos (Real.rpow_pos_of_pos hh _))
    (fun g hg hi hqg => E.critical h hh h1 g hg hi hqg)
    (fun g hg hi M hM hb => E.infinity h hh h1 g hg hi M hM hb)
    f.continuous.measurable f.integrable (f.memLp _ volume)
  have hb := interpolation_factor_le (a := -((n:ℝ)-1)/2) (k := 2*n+5)
    E.critical_pos E.infinity_pos hL hh ht ht1
  rw [high_frequency_exponent hn hqp.le] at hb
  have hc : infinityInterpolationConstant (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) p *
      .ofReal ((E.criticalConstant*L^(2*n+5))^θ *
        (E.infinityConstant*h^(-((n:ℝ)-1)/2))^(1-θ)) ≤
      .ofReal (C*h^(-OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p)*L^(2*n+5)) := by
    calc
      _ ≤ .ofReal D * .ofReal ((E.criticalConstant^θ*E.infinityConstant^(1-θ))*
          h^(-OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p)*L^(2*n+5)) := mul_le_mul' hKD (ENNReal.ofReal_le_ofReal hb)
      _ = _ := by rw [← ENNReal.ofReal_mul hD.le]; congr 1; dsimp [C]; ring
  exact H.trans (mul_le_mul' hc le_rfl)
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.Basic ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
theorem frequency_bound_of_logarithmicRefinement (hlog : OAI.Analysis.Fourier.LocalSmoothing.LogarithmicRefinement)
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p) {φ : Space n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      MemLp (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ∧
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (C * h ^ (-OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) * (1+Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal p) volume := by
  obtain ⟨E⟩ := frequency_endpoints_of_logarithmicRefinement hlog hn hφ hs hz
  have Hb : ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal (C * h ^ (-OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p) * (1+Real.log (1/h)) ^ (2*n+5)) *
        eLpNorm f (.ofReal p) volume := by
    rcases eq_or_lt_of_le hp with rfl | hp
    · refine ⟨E.twoConstant,E.two_pos,?_⟩
      intro h hh h1 f
      have H := E.two h hh h1 f f.continuous.measurable f.integrable (f.memLp _ volume)
      have hweight : 1 ≤ (1+Real.log (1/h))^(2*n+5) := one_le_pow₀ (logarithm_weight_one_le hh h1)
      have hc : E.twoConstant ≤ E.twoConstant*(1+Real.log (1/h))^(2*n+5) :=
        le_mul_of_one_le_right E.two_pos.le hweight
      simpa only [ENNReal.ofReal_ofNat,OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder_two,neg_zero,Real.rpow_zero,mul_one] using
        H.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) le_rfl)
    · rcases lt_trichotomy p (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n) with hpq | rfl | hqp
      · exact frequency_bound_below_critical hn hφ.continuous hs E hp hpq
      · refine ⟨E.criticalConstant,E.critical_pos,?_⟩
        intro h hh h1 f
        simpa only [smoothingOrder_of_le_critical hn (by linarith [criticalExponent_gt_two hn]) le_rfl,
          neg_zero,Real.rpow_zero,mul_one] using
          E.critical h hh h1 f f.continuous.measurable f.integrable (f.memLp _ volume)
      · exact frequency_bound_above_critical hn hφ.continuous hs E hqp
  obtain ⟨C,hC,hb⟩ := Hb
  refine ⟨C,hC,?_⟩
  intro h hh h1 f
  have H := hb h hh h1 f
  refine ⟨⟨((OAI.Analysis.Fourier.WavePackets.measurable_frequencyHalfWave_spacetime hφ.continuous hs hh
    f.continuous.measurable f.integrable).comp measurable_swap).aestronglyMeasurable, H.trans_lt ?_⟩,H⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.LocalSmoothingLowFrequencyCore ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
public def unweightedCutoff {n : ℕ} (χ : Space n → ℂ) (m : Space n → ℝ) (ξ : Space n) : ℂ :=
  (m ξ)⁻¹ • χ ξ
theorem contDiff_unweightedCutoff {n : ℕ} {χ : Space n → ℂ} {m : Space n → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hm : m.HasTemperateGrowth) (hne : ∀ ξ, m ξ ≠ 0) :
    ContDiff ℝ ∞ (unweightedCutoff χ m) := by
  exact (hm.1.inv hne).smul hχ
theorem hasCompactSupport_unweightedCutoff {n : ℕ} {χ : Space n → ℂ} (m : Space n → ℝ)
    (hχ : HasCompactSupport χ) : HasCompactSupport (unweightedCutoff χ m) := by
  simpa only [unweightedCutoff, Pi.smul_apply] using!
    (hχ.smul_left (f := fun ξ : Space n => (m ξ)⁻¹))
theorem frequencyHalfWave_unweight {n : ℕ} (χ : Space n → ℂ) {m : Space n → ℝ}
    (hm : m.HasTemperateGrowth) (hne : ∀ ξ, m ξ ≠ 0)
    (f : SchwartzMap (Space n) ℂ) (t : ℝ) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (unweightedCutoff χ m) 1 t (OAI.Analysis.Fourier.BesselPotential.angularSchwartzMultiplier m f) =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ 1 t f := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave
  congr 1
  funext ξ
  rw [OAI.Analysis.Fourier.BesselPotential.angularFourier_angularSchwartzMultiplier hm]
  simp only [one_smul, unweightedCutoff, Complex.real_smul, Complex.ofReal_inv]
  have hc : (m ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne ξ)
  field_simp
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.LocalSmoothingLowFrequencyWeights ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
theorem fixedFrequency_weighted_bound_of_kernel {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {m : Space n → ℝ} (hm : m.HasTemperateGrowth) (hne : ∀ ξ, m ξ ≠ 0)
    (hkernel : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (1 : ℝ) 2,
      eLpNorm (waveKernel (unweightedCutoff χ m) 1 t) 1 volume ≤ .ofReal C) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ 1 z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ .ofReal C *
          eLpNorm (OAI.Analysis.Fourier.BesselPotential.angularSchwartzMultiplier m f) (.ofReal p) volume := by
  have hd := contDiff_unweightedCutoff hχ hm hne
  have hs := hasCompactSupport_unweightedCutoff m hc
  obtain ⟨C,hC,hkernel⟩ := hkernel
  refine ⟨C,hC,?_⟩
  intro f
  have H := frequencyWave_spacetime_young hd.continuous hs (by norm_num : (0:ℝ)<1)
    (OAI.Analysis.Fourier.BesselPotential.angularSchwartzMultiplier m f).continuous.measurable
    (OAI.Analysis.Fourier.BesselPotential.angularSchwartzMultiplier m f).integrable hp hkernel
  simpa only [frequencyHalfWave_unweight χ hm hne f] using H
theorem lowFrequency_bessel_bound_of_kernel {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (σ : ℝ)
    (hkernel : ∀ χ : Space n → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (1 : ℝ) 2,
        eLpNorm (waveKernel χ 1 t) 1 volume ≤ .ofReal C) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff 1 z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal C * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) (.ofReal p) volume := by
  have hm := Function.hasTemperateGrowth_one_add_norm_sq_rpow (Space n) (σ/2)
  have hne (ξ : Space n) : (1+‖ξ‖^2)^(σ/2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hχ := OAI.Analysis.Fourier.LocalSmoothing.contDiff_smoothingLowCutoff n
  have hc := OAI.Analysis.Fourier.LocalSmoothing.hasCompactSupport_smoothingLowCutoff n
  obtain ⟨C,hC,hb⟩ := fixedFrequency_weighted_bound_of_kernel hp hχ hc hm hne
    (hkernel _ (contDiff_unweightedCutoff hχ hm hne) (hasCompactSupport_unweightedCutoff _ hc))
  refine ⟨C,hC,?_⟩
  intro f
  have H := hb f
  change _ ≤ .ofReal C * eLpNorm (OAI.Analysis.Fourier.BesselPotential.besselPotentialSchwartz σ f) (.ofReal p) volume at H
  simpa only [OAI.Analysis.Fourier.BesselPotential.besselPotentialSchwartz_eq] using H
theorem lowFrequency_logBessel_bound_of_kernel {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (s B : ℝ)
    (hkernel : ∀ χ : Space n → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (1 : ℝ) 2,
        eLpNorm (waveKernel χ 1 t) 1 volume ≤ .ofReal C) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff 1 z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal C * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) (.ofReal p) volume := by
  have hm := OAI.Analysis.Fourier.BesselPotential.temperate_log_bessel_weight (H := Space n) s B
  have hne (ξ : Space n) : (1+‖ξ‖^2)^(s/2) *
      Real.log (2+Real.sqrt (1+‖ξ‖^2))^B ≠ 0 := by
    apply mul_ne_zero
    · exact (Real.rpow_pos_of_pos (by positivity) _).ne'
    · apply (Real.rpow_pos_of_pos _ B).ne'
      exact Real.log_pos (by linarith [Real.sqrt_nonneg (1+‖ξ‖^2)])
  have hχ := OAI.Analysis.Fourier.LocalSmoothing.contDiff_smoothingLowCutoff n
  have hc := OAI.Analysis.Fourier.LocalSmoothing.hasCompactSupport_smoothingLowCutoff n
  obtain ⟨C,hC,hb⟩ := fixedFrequency_weighted_bound_of_kernel hp hχ hc hm hne
    (hkernel _ (contDiff_unweightedCutoff hχ hm hne) (hasCompactSupport_unweightedCutoff _ hc))
  refine ⟨C,hC,?_⟩
  intro f
  have H := hb f
  change _ ≤ .ofReal C * eLpNorm (OAI.Analysis.Fourier.BesselPotential.logBesselPotentialSchwartz s B f) (.ofReal p) volume at H
  simpa only [OAI.Analysis.Fourier.BesselPotential.logBesselPotentialSchwartz_eq] using H
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.LowFamily ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
theorem contDiff_exp_dslope : ContDiff ℝ ∞ (dslope Complex.exp 0) := by
  have H : ContDiff ℂ ∞ (dslope Complex.exp 0) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst z
      obtain ⟨p,hp⟩ := (analyticAt_cexp : AnalyticAt ℂ Complex.exp 0)
      exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
    · apply ContDiffAt.congr_of_eventuallyEq _ (dslope_eventuallyEq_slope_of_ne Complex.exp hz)
      change ContDiffAt ℂ ∞ (fun x : ℂ => (x-0)⁻¹ • (Complex.exp x-Complex.exp 0)) z
      simpa only [sub_zero, smul_eq_mul] using!
        (contDiffAt_id.inv hz).smul
          (Complex.contDiff_exp.contDiffAt.sub (contDiffAt_const (c := Complex.exp 0)))
  exact H.restrict_scalars ℝ
public def lowWaveFamily {n : ℕ} (b χ : Space n → ℂ)
    (p : (ℝ × ℝ) × Space n) : ℂ :=
  b p.2 * χ (p.1.2 • p.2) * (-Complex.I * (p.1.1 * ‖p.2‖ : ℝ)) *
    dslope Complex.exp 0 (-Complex.I * (p.1.1 * p.1.2 * ‖p.2‖ : ℝ))
theorem lowWaveFamily_identity {n : ℕ} (b χ : Space n → ℂ)
    (T r : ℝ) (ξ : Space n) :
    (r : ℂ) * lowWaveFamily b χ ((T,r),ξ) =
      b ξ * χ (r • ξ) * (Complex.exp (-Complex.I * (T*r*‖ξ‖ : ℝ)) - 1) := by
  have h := sub_smul_dslope Complex.exp (0 : ℂ) (-Complex.I * (T*r*‖ξ‖ : ℝ))
  simp only [sub_zero, smul_eq_mul, Complex.exp_zero] at h
  unfold lowWaveFamily
  rw [← h]
  push_cast
  ring
theorem contDiff_lowWaveFamily {n : ℕ} {b χ : Space n → ℂ}
    (hb : ContDiff ℝ ∞ b) (hχ : ContDiff ℝ ∞ χ) (hz : 0 ∉ tsupport b) :
    ContDiff ℝ ∞ (lowWaveFamily b χ) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.2 = 0
  · have he := (notMem_tsupport_iff_eventuallyEq.mp (hp ▸ hz)).comp_tendsto
      (continuous_snd.continuousAt : ContinuousAt (fun q : (ℝ × ℝ) × Space n => q.2) p)
    apply (contDiffAt_const : ContDiffAt ℝ ∞
      (fun _ : (ℝ × ℝ) × Space n => (0 : ℂ)) p).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    change b q.2 = 0 at hq
    simp only [lowWaveFamily,hq,zero_mul]
  · have hnorm := (contDiffAt_snd : ContDiffAt ℝ ∞
        (fun q : (ℝ × ℝ) × Space n => q.2) p).norm ℝ hp
    have hsmall : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × Space n =>
        -Complex.I * (q.1.1*q.1.2*‖q.2‖ : ℝ)) p :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p
        ((contDiffAt_fst.fst.mul contDiffAt_fst.snd).mul hnorm))
    have hlarge : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × Space n =>
        -Complex.I * (q.1.1*‖q.2‖ : ℝ)) p :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p
        (contDiffAt_fst.fst.mul hnorm))
    exact (((hb.comp contDiff_snd).contDiffAt.mul
      (hχ.comp (contDiff_fst.snd.smul contDiff_snd)).contDiffAt).mul hlarge).mul
      (contDiff_exp_dslope.contDiffAt.comp p hsmall)
theorem lowWaveFamily_support {n : ℕ} (b χ : Space n → ℂ) :
    tsupport (lowWaveFamily b χ) ⊆ univ ×ˢ tsupport b := by
  intro p hp
  have hsub : tsupport (lowWaveFamily b χ) ⊆ tsupport (fun q : (ℝ × ℝ) × Space n => b q.2) := by
    unfold lowWaveFamily
    exact tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans tsupport_mul_subset_left)
  exact ⟨mem_univ _,tsupport_comp_subset_preimage b continuous_snd (hsub hp)⟩
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.LowAnnulus ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
public def lowWaveAnnulus {n : ℕ} (b χ : Space n → ℂ) (r T : ℝ) (ξ : Space n) : ℂ :=
  b (r⁻¹ • ξ) * χ ξ * (Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ)) - 1)
theorem lowWaveAnnulus_eq_dilate {n : ℕ} (b χ : Space n → ℂ)
    {r : ℝ} (hr : 0 < r) (T : ℝ) :
    lowWaveAnnulus b χ r T = fun ξ => r • lowWaveFamily b χ ((T,r),r⁻¹ • ξ) := by
  funext ξ
  rw [Complex.real_smul,lowWaveFamily_identity]
  simp only [smul_inv_smul₀ hr.ne',norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr),lowWaveAnnulus]
  congr 3
  field_simp
theorem uniform_lowWaveAnnulus_kernel {n : ℕ} {b χ : Space n → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (hz : 0 ∉ tsupport b)
    (hχ : ContDiff ℝ ∞ χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ T ∈ Icc (1 : ℝ) 2,
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (lowWaveAnnulus b χ r T)) 1 volume ≤ ENNReal.ofReal (r*C) := by
  obtain ⟨C,hC,hbound⟩ := OAI.Analysis.Fourier.BochnerRiesz.uniform_angularInverse_L1
    (isCompact_Icc.prod isCompact_Icc) hc (contDiff_lowWaveFamily hb hχ hz)
    (lowWaveFamily_support b χ)
  refine ⟨C,hC,?_⟩
  intro r hr hr1 T hT
  have hi : Integrable (fun ξ => lowWaveFamily b χ ((T,r),ξ)) := by
    apply ((contDiff_lowWaveFamily hb hχ hz).continuous.comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact ((lowWaveFamily_support b χ) (tsupport_comp_subset_preimage _
      (continuous_const.prodMk continuous_id) hξ)).2
  have he : OAI.Analysis.Fourier.LocalSmoothing.angularInverse (lowWaveAnnulus b χ r T) = fun x =>
      r • OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => lowWaveFamily b χ ((T,r),r⁻¹ • ξ)) x := by
    rw [lowWaveAnnulus_eq_dilate b χ hr T]
    exact funext (OAI.Analysis.Fourier.BochnerRiesz.angularInverse_smul_real r _)
  rw [he]
  change eLpNorm (r • (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => lowWaveFamily b χ ((T,r),r⁻¹ • ξ))))
    1 volume ≤ _
  rw [eLpNorm_const_smul,Real.enorm_eq_ofReal hr.le,
    OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_angularInverse_dilate_one hi (inv_pos.mpr hr),
    ENNReal.ofReal_mul hr.le]
  exact mul_le_mul' le_rfl (hbound (T,r) ⟨hT,hr.le,hr1⟩).2
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.LowPartition ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
public def inwardAnnulus {n : ℕ} (ξ : Space n) : ℂ := OAI.Analysis.Fourier.LocalSmoothing.smoothingAnnularCutoff ((2:ℝ) • ξ)
theorem inwardAnnulus_eq {n : ℕ} (ξ : Space n) :
    inwardAnnulus ξ = OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ-OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ((2:ℝ) • ξ) := by
  simp [inwardAnnulus,OAI.Analysis.Fourier.LocalSmoothing.smoothingAnnularCutoff,smul_smul]
theorem contDiff_inwardAnnulus (n : ℕ) : ContDiff ℝ ∞ (@inwardAnnulus n) :=
  (OAI.Analysis.Fourier.LocalSmoothing.contDiff_smoothingAnnularCutoff n).comp (contDiff_id.const_smul _)
theorem hasCompactSupport_inwardAnnulus (n : ℕ) : HasCompactSupport (@inwardAnnulus n) :=
  (OAI.Analysis.Fourier.LocalSmoothing.hasCompactSupport_smoothingAnnularCutoff n).comp_smul (by norm_num)
theorem zero_notMem_tsupport_inwardAnnulus (n : ℕ) :
    (0 : Space n) ∉ tsupport inwardAnnulus := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [Metric.ball_mem_nhds (0 : Space n) (by norm_num : (0:ℝ)<1/2)] with ξ hξ
  have hn : ‖ξ‖ < 1/2 := by simpa only [Metric.mem_ball,dist_zero_right] using hξ
  change OAI.Analysis.Fourier.LocalSmoothing.smoothingAnnularCutoff ((2:ℝ) • ξ) = 0
  apply OAI.Analysis.Fourier.LocalSmoothing.smoothingAnnularCutoff_eq_zero
  rw [norm_smul]
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith
public def lowRemainder {n : ℕ} (χ : Space n → ℂ) (T : ℝ) (ξ : Space n) : ℂ :=
  χ ξ * (Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ))-1) * OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ
theorem lowWaveAnnulus_sum {n : ℕ} (χ : Space n → ℂ) (T : ℝ) (N : ℕ) (ξ : Space n) :
    ∑ k ∈ Finset.range N, lowWaveAnnulus inwardAnnulus χ (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T ξ =
      χ ξ * (Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ))-1) *
        (OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ-OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ((2:ℝ)^N • ξ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ,ih]
      simp only [lowWaveAnnulus,inwardAnnulus_eq,OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale,inv_pow,inv_inv,
        smul_smul,pow_succ]
      ring_nf
theorem eventually_smoothingLowCutoff_inward_zero {n : ℕ} {ξ : Space n} (hξ : ξ ≠ 0) :
    ∀ᶠ N : ℕ in atTop, OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ((2:ℝ)^N • ξ) = 0 := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hg : Tendsto (fun N : ℕ => (2:ℝ)^N*‖ξ‖) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const hn
  filter_upwards [hg.eventually (eventually_ge_atTop (16:ℝ))] with N hN
  unfold OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff
  rw [(OAI.Analysis.Fourier.LocalSmoothing.smoothingLowBump n).zero_of_le_dist]
  · simp
  · simpa only [OAI.Analysis.Fourier.LocalSmoothing.smoothingLowBump,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) N)] using hN
theorem tendsto_lowWaveAnnulus_sum {n : ℕ} (χ : Space n → ℂ) (T : ℝ) (ξ : Space n) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      lowWaveAnnulus inwardAnnulus χ (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T ξ)
      atTop (𝓝 (lowRemainder χ T ξ)) := by
  simp only [lowWaveAnnulus_sum]
  by_cases hξ : ξ = 0
  · subst ξ
    simp [lowRemainder]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_smoothingLowCutoff_inward_zero hξ] with N hN
    simp only [lowRemainder,hN,sub_zero]
theorem norm_lowWaveAnnulus_sum_le {n : ℕ} (χ : Space n → ℂ) (T : ℝ) (N : ℕ) (ξ : Space n) :
    ‖∑ k ∈ Finset.range N,lowWaveAnnulus inwardAnnulus χ (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T ξ‖ ≤
      4*‖χ ξ‖ := by
  rw [lowWaveAnnulus_sum,norm_mul,norm_mul]
  have he : ‖Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ))-1‖ ≤ 2 := by
    have H := norm_sub_le (Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ))) (1:ℂ)
    norm_num [Complex.norm_exp] at H
    simpa only [Complex.ofReal_mul,neg_mul] using H
  have hl : ‖OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ-OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ((2:ℝ)^N • ξ)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [OAI.Analysis.Fourier.LocalSmoothing.norm_smoothingLowCutoff_le_one ξ,
      OAI.Analysis.Fourier.LocalSmoothing.norm_smoothingLowCutoff_le_one ((2:ℝ)^N • ξ)])
  calc
    _ ≤ (‖χ ξ‖*2)*2 := mul_le_mul
      (mul_le_mul_of_nonneg_left he (norm_nonneg _)) hl (norm_nonneg _) (by positivity)
    _ = _ := by ring
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.LowSummation ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
theorem continuous_lowWaveAnnulus {n : ℕ} {b χ : Space n → ℂ}
    (hb : Continuous b) (hχ : Continuous χ) (r T : ℝ) :
    Continuous (lowWaveAnnulus b χ r T) := by
  unfold lowWaveAnnulus
  fun_prop
theorem integrable_lowWaveAnnulus {n : ℕ} {b χ : Space n → ℂ}
    (hb : Continuous b) (hχ : Continuous χ) (hc : HasCompactSupport χ) (r T : ℝ) :
    Integrable (lowWaveAnnulus b χ r T) := by
  apply (continuous_lowWaveAnnulus hb hχ r T).integrable_of_hasCompactSupport
  exact (hc.mul_left).mul_right
theorem angularInverse_finset_sum {n : ℕ} {I : Type*} (s : Finset I)
    (f : I → Space n → ℂ) (hf : ∀ i ∈ s, Integrable (f i)) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => ∑ i ∈ s,f i ξ) = fun x => ∑ i ∈ s, OAI.Analysis.Fourier.LocalSmoothing.angularInverse (f i) x := by
  funext x
  simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse,Finset.mul_sum,integral_finsetSum s
    (fun i hi => OAI.Analysis.Fourier.LocalSmoothing.integrable_angularKernel_mul (hf i hi) x),Finset.smul_sum]
theorem integrable_lowRemainder {n : ℕ} {χ : Space n → ℂ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (T : ℝ) :
    Integrable (lowRemainder χ T) := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold lowRemainder
    have := (OAI.Analysis.Fourier.LocalSmoothing.contDiff_smoothingLowCutoff n).continuous
    fun_prop
  · exact hc.mul_right.mul_right
theorem tendsto_angularInverse_low_sum {n : ℕ} {χ : Space n → ℂ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (T : ℝ) (x : Space n) :
    Tendsto (fun N : ℕ => OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => ∑ k ∈ Finset.range N,
      lowWaveAnnulus inwardAnnulus χ (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T ξ) x)
      atTop (𝓝 (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (lowRemainder χ T) x)) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularInverse
  apply Tendsto.const_smul
  apply tendsto_integral_of_dominated_convergence (fun ξ => 4*‖χ ξ‖)
  · intro N
    apply (OAI.Analysis.Fourier.LocalSmoothing.integrable_angularKernel_mul _ x).aestronglyMeasurable
    exact integrable_finsetSum _ (fun k _ => integrable_lowWaveAnnulus
      (contDiff_inwardAnnulus n).continuous hχ hc _ T)
  · exact (hχ.integrable_of_hasCompactSupport hc).norm.const_mul 4
  · intro N
    filter_upwards [] with ξ
    simpa [norm_mul,Complex.norm_exp] using norm_lowWaveAnnulus_sum_le χ T N ξ
  · filter_upwards [] with ξ
    exact tendsto_const_nhds.mul (tendsto_lowWaveAnnulus_sum χ T ξ)
theorem uniform_lowRemainder_kernel {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ Icc (1:ℝ) 2,
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (lowRemainder χ T)) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,hbound⟩ := uniform_lowWaveAnnulus_kernel
    (contDiff_inwardAnnulus n) (hasCompactSupport_inwardAnnulus n)
    (zero_notMem_tsupport_inwardAnnulus n) hχ
  refine ⟨2*C,mul_nonneg (by norm_num) hC,?_⟩
  intro T hT
  let f : ℕ → Space n → ℂ := fun k => lowWaveAnnulus inwardAnnulus χ (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T
  have hi (k : ℕ) : Integrable (f k) := integrable_lowWaveAnnulus
    (contDiff_inwardAnnulus n).continuous hχ.continuous hc _ T
  have hsum (N : ℕ) : (∑ k ∈ Finset.range N,OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) ≤ 2 := by
    have ht : (∑ k ∈ Finset.range N,OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) = 2*(1-OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale N) := by
      induction N with
      | zero => simp [OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale]
      | succ N ih => rw [Finset.sum_range_succ,ih,OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_succ]; ring
    rw [ht]
    linarith [OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_pos N]
  have hpartial (N : ℕ) :
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => ∑ k ∈ Finset.range N,f k ξ)) 1 volume ≤
        ENNReal.ofReal (2*C) := by
    rw [angularInverse_finset_sum _ f (fun k _ => hi k)]
    calc
      _ ≤ ∑ k ∈ Finset.range N,eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (f k)) 1 volume := by
        simpa only [Finset.sum_fn] using
          (eLpNorm_sum_le (s := Finset.range N) (f := fun k => OAI.Analysis.Fourier.LocalSmoothing.angularInverse (f k))
            (fun k _ => (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse (hi k)).aestronglyMeasurable) le_rfl)
      _ ≤ ∑ k ∈ Finset.range N,ENNReal.ofReal (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k*C) :=
        Finset.sum_le_sum (fun k _ => hbound _ (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_pos k)
          (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_le_one k) T hT)
      _ = ENNReal.ofReal ((∑ k ∈ Finset.range N,OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k)*C) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ =>
          mul_nonneg (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_pos k).le hC),Finset.sum_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hsum N) hC)
  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (Eventually.of_forall hpartial)
  · intro N
    exact (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse
      (integrable_finsetSum _ (fun k _ => hi k))).aestronglyMeasurable
  · exact Eventually.of_forall (tendsto_angularInverse_low_sum hχ.continuous hc T)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Half.Wave.LowKernel ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal
theorem angularInverse_add_integrable {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (f+g) = OAI.Analysis.Fourier.LocalSmoothing.angularInverse f+OAI.Analysis.Fourier.LocalSmoothing.angularInverse g := by
  funext x
  simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse,mul_add,integral_add (OAI.Analysis.Fourier.LocalSmoothing.integrable_angularKernel_mul hf x)
    (OAI.Analysis.Fourier.LocalSmoothing.integrable_angularKernel_mul hg x),smul_add,Pi.add_apply]
public def lowCore {n : ℕ} (χ : Space n → ℂ) (ξ : Space n) := χ ξ*OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ
public def highCore {n : ℕ} (χ : Space n → ℂ) (ξ : Space n) := χ ξ*(1-OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ)
theorem lowCore_smooth {n : ℕ} {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (lowCore χ) := hχ.mul (OAI.Analysis.Fourier.LocalSmoothing.contDiff_smoothingLowCutoff _)
theorem highCore_smooth {n : ℕ} {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (highCore χ) := hχ.mul (contDiff_const.sub (OAI.Analysis.Fourier.LocalSmoothing.contDiff_smoothingLowCutoff _))
theorem lowCore_compact {n : ℕ} {χ : Space n → ℂ} (hc : HasCompactSupport χ) :
    HasCompactSupport (lowCore χ) := hc.mul_right
theorem highCore_compact {n : ℕ} {χ : Space n → ℂ} (hc : HasCompactSupport χ) :
    HasCompactSupport (highCore χ) := hc.mul_right
theorem highCore_away {n : ℕ} (χ : Space n → ℂ) : (0 : Space n) ∉ tsupport (highCore χ) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [Metric.ball_mem_nhds (0 : Space n) (by norm_num : (0:ℝ)<1)] with ξ hξ
  have hnorm : ‖ξ‖ ≤ 1 := (by simpa only [Metric.mem_ball,dist_zero_right] using hξ : ‖ξ‖<1).le
  simp only [highCore,OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff_eq_one hnorm,sub_self,mul_zero,Pi.zero_apply]
theorem waveAmplitude_low_decomposition {n : ℕ} (χ : Space n → ℂ) (T : ℝ) :
    waveAmplitude χ 1 T = (lowCore χ+lowRemainder χ T)+waveAmplitude (highCore χ) 1 T := by
  funext ξ
  simp only [lowCore,highCore,lowRemainder,waveAmplitude,div_one,Pi.add_apply]
  ring
theorem inverse_kernel_triple_bound {n : ℕ} {f g h : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) {A B D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hfa : eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse f) 1 volume ≤ .ofReal A)
    (hgb : eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse g) 1 volume ≤ .ofReal B)
    (hhd : eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse h) 1 volume ≤ .ofReal D) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse ((f+g)+h)) 1 volume ≤ .ofReal (A+B+D) := by
  rw [angularInverse_add_integrable (hf.add hg) hh,angularInverse_add_integrable hf hg]
  have hm1 := (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hf).aestronglyMeasurable (μ := volume)
  have hm2 := (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hg).aestronglyMeasurable (μ := volume)
  have hm3 := (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hh).aestronglyMeasurable (μ := volume)
  exact ((eLpNorm_add_le (hm1.add hm2) hm3 le_rfl).trans (add_le_add (eLpNorm_add_le hm1 hm2 le_rfl) le_rfl)).trans
    ((add_le_add (add_le_add hfa hgb) hhd).trans_eq (by
      rw [ENNReal.ofReal_add (add_nonneg hA hB) hD,ENNReal.ofReal_add hA hB]))
theorem fixed_smooth_kernel_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ A : ℝ, 0 ≤ A ∧ eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ) 1 volume ≤ .ofReal A := by
  have ht := (memLp_one_iff_integrable.mpr
    (OAI.Analysis.Fourier.BochnerRiesz.integrable_angularInverse_cutoff hχ hc)).eLpNorm_ne_top
  exact ⟨_,ENNReal.toReal_nonneg,le_of_eq (ENNReal.ofReal_toReal ht).symm⟩
theorem uniform_fixed_frequency_kernel {d : ℕ} {χ : Space (d+1) → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ∈ Icc (1:ℝ) 2,
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (waveAmplitude χ 1 T)) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨A,hA,ha⟩ := fixed_smooth_kernel_bound (lowCore_smooth hχ) (lowCore_compact hc)
  obtain ⟨B,hB,hb⟩ := uniform_lowRemainder_kernel hχ hc
  obtain ⟨D,hD,hd⟩ := uniform_wave_annular_kernel
    (highCore_smooth hχ) (highCore_compact hc) (highCore_away χ)
  refine ⟨A+B+D,by positivity,?_⟩
  intro T hT
  have hai : Integrable (lowCore χ) volume :=
    (lowCore_smooth hχ).continuous.integrable_of_hasCompactSupport (lowCore_compact hc)
  have hdi := waveAmplitude_integrable (highCore_smooth hχ).continuous (highCore_compact hc) 1 T
  rw [waveAmplitude_low_decomposition]
  apply inverse_kernel_triple_bound hai (integrable_lowRemainder hχ.continuous hc T) hdi hA hB hD.le ha (hb T hT)
  rw [← eLpNorm_fourierInv_eq_angularInverse hdi]
  simpa only [Real.one_rpow,mul_one] using hd 1 (by norm_num) le_rfl T hT
theorem uniform_fixed_semiclassicalWaveKernel_L1 {d : ℕ} {χ : Space (d+1) → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ∈ Icc (1:ℝ) 2,
      eLpNorm (fun x => (((2*Real.pi:ℝ):ℂ)^(d+1))⁻¹*
        semiclassicalWaveKernel volume χ 1 T x) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,hbound⟩ := uniform_fixed_frequency_kernel hχ hc
  refine ⟨C,hC,?_⟩
  intro T hT
  have he := funext (normalized_semiclassicalWaveKernel_eq_angularInverse χ
    (by norm_num : (0:ℝ)<1) T)
  rw [he]
  simpa only [one_smul] using hbound T hT
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.Interpolation.LocalSmoothingLowFrequency ===
section
open OAI.Analysis.Fourier.Wave
open _root_.MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation
theorem uniform_fixed_waveKernel_L1 {n : ℕ} (hn : 0 < n) {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (1 : ℝ) 2,
      eLpNorm (waveKernel χ 1 t) 1 volume ≤ .ofReal C := by
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨C,hC,hb⟩ := OAI.Analysis.Fourier.WavePackets.uniform_fixed_semiclassicalWaveKernel_L1 hχ hc
    refine ⟨C,hC,?_⟩
    intro t ht
    simpa only [waveKernel] using! hb t ht
theorem fixedFrequency_weighted_bound {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p)
    {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {m : Space n → ℝ} (hm : m.HasTemperateGrowth) (hne : ∀ ξ, m ξ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ 1 z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ .ofReal C *
          eLpNorm (OAI.Analysis.Fourier.BesselPotential.angularSchwartzMultiplier m f) (.ofReal p) volume := by
  exact fixedFrequency_weighted_bound_of_kernel hp hχ hc hm hne
    (uniform_fixed_waveKernel_L1 hn (contDiff_unweightedCutoff hχ hm hne)
      (hasCompactSupport_unweightedCutoff m hc))
theorem lowFrequency_bessel_bound {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff 1 z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal C * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) (.ofReal p) volume := by
  exact lowFrequency_bessel_bound_of_kernel hp σ
    (fun _ hχ hc => uniform_fixed_waveKernel_L1 hn hχ hc)
theorem lowFrequency_logBessel_bound {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p) (s B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff 1 z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal C * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) (.ofReal p) volume := by
  exact lowFrequency_logBessel_bound_of_kernel hp s B
    (fun _ hχ hc => uniform_fixed_waveKernel_L1 hn hχ hc)
end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end

-- === MOD: OAI.Analysis.Fourier.LocalSmoothing.FromLogarithmic ===
section
open _root_.MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing
theorem euclideanLocalSmoothing_of_logarithmicRefinement
    (hlog : LogarithmicRefinement) : EuclideanLocalSmoothing := by
  intro n hn p ε hp hε
  rcases hε with hε | ⟨rfl, rfl⟩
  · obtain ⟨C,hC,hfreq⟩ := OAI.Analysis.Fourier.LocalSmoothing.Interpolation.frequency_bound_of_logarithmicRefinement
      hlog hn hp (contDiff_smoothingAnnularCutoff n)
      (hasCompactSupport_smoothingAnnularCutoff n) (zero_notMem_tsupport_smoothingAnnularCutoff n)
    obtain ⟨C₀,hC₀,hlow⟩ := OAI.Analysis.Fourier.LocalSmoothing.Interpolation.lowFrequency_bessel_bound
      (show 0 < n by omega) (show 1 ≤ p by linarith) (smoothingOrder n p + ε)
    have hpp : 1 ≤ ENNReal.ofReal p := by
      simpa only [← ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
    exact localSmoothing_sobolev_of_frequency_bounds hpp ENNReal.ofReal_ne_top
      (smoothingOrder n p) (2*n+5) hC.le
      (fun h hh h1 f ↦ (hfreq h hh h1 f).2) hε hC₀.le hlow
  · refine ⟨1, by norm_num, ?_⟩
    intro f
    simpa only [add_zero, ENNReal.ofReal_ofNat, ENNReal.ofReal_one, one_mul] using
      localSmoothing_two f
theorem logarithmicSobolev_of_logarithmicRefinement
    (hlog : LogarithmicRefinement) : LogarithmicSobolev := by
  intro n hn p B hp hB
  obtain ⟨C,hC,hfreq⟩ := OAI.Analysis.Fourier.LocalSmoothing.Interpolation.frequency_bound_of_logarithmicRefinement
    hlog hn hp.le (contDiff_smoothingAnnularCutoff n)
    (hasCompactSupport_smoothingAnnularCutoff n) (zero_notMem_tsupport_smoothingAnnularCutoff n)
  obtain ⟨C₀,hC₀,hlow⟩ := OAI.Analysis.Fourier.LocalSmoothing.Interpolation.lowFrequency_logBessel_bound
    (show 0 < n by omega) (show 1 ≤ p by linarith) (smoothingOrder n p) B
  have hpp : 1 ≤ ENNReal.ofReal p := by
    simpa only [← ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  have hB' : ((2*n+5 : ℕ) : ℝ) + 1 < B := by
    push_cast
    linarith
  exact localSmoothing_log_of_frequency_bounds hpp ENNReal.ofReal_ne_top
    (smoothingOrder n p) (2*n+5) hC.le
    (fun h hh h1 f ↦ (hfreq h hh h1 f).2) hB' hC₀.le hlow
end OAI.Analysis.Fourier.LocalSmoothing
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Homogeneity ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal
local instance homogeneityCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance homogeneityCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance homogeneityCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem periodicHalfWave_congr_ae {n : ℕ} (φ : Space n → ℂ) (h t : ℝ)
    {f g : UnitAddTorus (Fin n) → ℂ} (hfg : f =ᵐ[volume] g) :
    periodicHalfWave φ h t f = periodicHalfWave φ h t g := by
  funext x
  apply tsum_congr
  intro k
  have he : UnitAddTorus.mFourierCoeff f k = UnitAddTorus.mFourierCoeff g k := by
    apply integral_congr_ae
    filter_upwards [hfg] with y hy
    rw [hy]
  rw [he]
@[simp] theorem periodicHalfWave_zero {n : ℕ} (φ : Space n → ℂ) (h t : ℝ) :
    periodicHalfWave φ h t (0 : UnitAddTorus (Fin n) → ℂ) = 0 := by
  funext x
  simp [periodicHalfWave, UnitAddTorus.mFourierCoeff]
theorem periodicHalfWave_real_smul {n : ℕ} (φ : Space n → ℂ) (h t c : ℝ)
    (f : UnitAddTorus (Fin n) → ℂ) :
    periodicHalfWave φ h t (c • f) = c • periodicHalfWave φ h t f := by
  funext x
  have he (k : Fin n → ℤ) : UnitAddTorus.mFourierCoeff (c • f) k =
      c • UnitAddTorus.mFourierCoeff f k := by
    unfold UnitAddTorus.mFourierCoeff
    simp only [Pi.smul_apply, smul_comm (UnitAddTorus.mFourier (-k) _) c]
    exact integral_smul c _
  simp only [periodicHalfWave, he, Pi.smul_apply]
  simp only [mul_smul_comm, smul_mul_assoc, tsum_const_smul'']
theorem periodic_bound_of_normalized {n : ℕ} (φ : Space n → ℂ) (h : ℝ)
    (μ : Measure (ℝ × UnitAddTorus (Fin n))) {p C : ℝ≥0∞} (hp : p ≠ 0)
    (hbound : ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → Integrable g →
      eLpNorm g p volume ≤ 1 →
      eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2) p μ ≤ C)
    (f : UnitAddTorus (Fin n) → ℂ) (hf : Measurable f) (hfi : Integrable f)
    (hfp : MemLp f p volume) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 f q.2) p μ ≤
      C * eLpNorm f p volume := by
  by_cases hz : eLpNorm f p volume = 0
  · have he := (eLpNorm_eq_zero_iff hf.aestronglyMeasurable hp).mp hz
    have ht (t : ℝ) := periodicHalfWave_congr_ae φ h t he
    simp only [periodicHalfWave_zero] at ht
    simp [ht, hz]
  let c : ℝ := (eLpNorm f p volume).toReal
  have hc : 0 < c := ENNReal.toReal_pos hz hfp.eLpNorm_ne_top
  have hcE : ENNReal.ofReal c = eLpNorm f p volume :=
    ENNReal.ofReal_toReal hfp.eLpNorm_ne_top
  let g : UnitAddTorus (Fin n) → ℂ := c⁻¹ • f
  have hg : Measurable g := hf.const_smul _
  have hgi : Integrable g := hfi.smul _
  have hgn : eLpNorm g p volume ≤ 1 := by
    rw [show g = c⁻¹ • f from rfl, eLpNorm_const_smul]
    rw [Real.enorm_eq_ofReal (inv_nonneg.mpr hc.le),
      ENNReal.ofReal_inv_of_pos hc, hcE]
    exact (ENNReal.inv_mul_cancel hz hfp.eLpNorm_ne_top).le
  have hfg : f = c • g := by simp [g, smul_smul, hc.ne']
  have houtput : (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 f q.2) =
      c • (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2) := by
    funext q
    rw [hfg, periodicHalfWave_real_smul]
    rfl
  rw [houtput, eLpNorm_const_smul, Real.enorm_eq_ofReal hc.le, hcE]
  exact (mul_le_mul' le_rfl (hbound g hg hgi hgn)).trans_eq (mul_comm _ _)
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Far ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal ContDiff
public noncomputable def spatialTailWeight {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + ‖X‖) ^ (-(n + 1 : ℝ))
theorem spatialTailWeight_nonneg {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) :
    0 ≤ spatialTailWeight X := by unfold spatialTailWeight; positivity
theorem integrable_spatialTailWeight (n : ℕ) :
    Integrable (@spatialTailWeight n) := by
  apply integrable_one_add_norm
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  linarith
theorem far_input_separation {n : ℕ} {k : Fin n → ℤ}
    {X Y : EuclideanSpace ℝ (Fin n)} (hX : X ∈ translatedCube n (1 / 2) k)
    (hY : Y ∉ translatedCube n 5 k) : 3 ≤ ‖X - Y‖ := by
  have hn : ¬ ∀ i, |Y i - (k i : ℝ)| ≤ 5 := hY
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  have hx := hX i
  change |X i - (k i : ℝ)| ≤ 1 / 2 at hx
  have hd : |Y i - (k i : ℝ)| ≤ |X i - Y i| + |X i - (k i : ℝ)| := by
    have he : Y i - (k i : ℝ) = -(X i - Y i) + (X i - (k i : ℝ)) := by ring
    rw [he]
    simpa only [abs_neg] using abs_add_le (-(X i - Y i)) (X i - (k i : ℝ))
  have hcoord : |X i - Y i| ≤ ‖X - Y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (X - Y) i
  linarith
public noncomputable def farWave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℂ :=
  OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2 - nearWave φ h f q
theorem measurable_nearWave {n : ℕ} {φ f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hm : Measurable f) (hf : Integrable f) : Measurable (nearWave φ h f) := by
  apply measurable_cubeAssembly
  intro k
  exact measurable_frequencyHalfWave_spacetime hφ hs hh (measurable_localizedData hm k)
    (hf.indicator (measurableSet_translatedCube _ _ _))
theorem measurable_farWave {n : ℕ} {φ f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hm : Measurable f) (hf : Integrable f) : Measurable (farWave φ h f) :=
  (measurable_frequencyHalfWave_spacetime hφ hs hh hm hf).sub
    (measurable_nearWave hφ hs hh hm hf)
theorem farWave_pointwise_majorant {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Integrable f →
      ∀ h T : ℝ, 0 < h → h ≤ 1 → 0 ≤ T → T ≤ 2 → ∀ X,
      ‖farWave φ h f (T, X)‖ₑ ≤ ENNReal.ofReal (C * h ^ N) *
        ∫⁻ Z, ENNReal.ofReal (spatialTailWeight Z) * ‖f (X - Z)‖ₑ := by
  obtain ⟨C, hC, hb⟩ := waveTail_uniform_majorant (μ := volume) hφ hzero hs N
  let P : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹
  refine ⟨‖P‖ * C, mul_nonneg (norm_nonneg P) hC, ?_⟩
  intro f hf h T hh hh₁ hT₀ hT₁ X
  let k := nearestCube X
  have hfk : Integrable (localizedData f k) := hf.indicator (measurableSet_translatedCube _ _ _)
  have hK := (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hf X).1
  have hKk := (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hfk X).1
  have he : farWave φ h f (T, X) = P * ∫ Y,
      semiclassicalWaveKernel volume φ h T (X - Y) * (f Y - localizedData f k Y) := by
    change OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f X - OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T (localizedData f k) X = _
    rw [(frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hf X).2,
      (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hfk X).2]
    simp_rw [mul_sub]
    rw [integral_sub hK hKk]
    ring
  have hpoint (Y : EuclideanSpace ℝ (Fin n)) :
      ‖semiclassicalWaveKernel volume φ h T (X - Y) * (f Y - localizedData f k Y)‖ₑ ≤
        ENNReal.ofReal (C * h ^ N) * (ENNReal.ofReal (spatialTailWeight (X - Y)) * ‖f Y‖ₑ) := by
    by_cases hY : Y ∈ translatedCube n 5 k
    · simp [localizedData, Set.indicator_of_mem hY]
    · have hsep := far_input_separation (mem_nearestCube X) hY
      have hnorm := hb T h hT₀ hT₁ hh hh₁ (X - Y)
      rw [waveTail, Set.indicator_of_mem
        (show X - Y ∈ {Z : EuclideanSpace ℝ (Fin n) | 3 ≤ ‖Z‖} from hsep)] at hnorm
      simp only [finrank_euclideanSpace, Fintype.card_fin] at hnorm
      have hn := ENNReal.ofReal_le_ofReal hnorm
      rw [ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hh.le N)), ofReal_norm] at hn
      simp only [localizedData, Set.indicator_of_notMem hY, sub_zero, enorm_mul]
      exact (mul_le_mul' hn (le_refl ‖f Y‖ₑ)).trans_eq (mul_assoc _ _ _)
  rw [he, enorm_mul]
  calc
    _ ≤ ‖P‖ₑ * ∫⁻ Y,
        ‖semiclassicalWaveKernel volume φ h T (X - Y) * (f Y - localizedData f k Y)‖ₑ := by
      gcongr
      exact enorm_integral_le_lintegral_enorm _
    _ ≤ ‖P‖ₑ * (ENNReal.ofReal (C * h ^ N) *
        ∫⁻ Y, ENNReal.ofReal (spatialTailWeight (X - Y)) * ‖f Y‖ₑ) := by
      gcongr
      calc
        _ ≤ ∫⁻ Y, ENNReal.ofReal (C * h ^ N) *
            (ENNReal.ofReal (spatialTailWeight (X - Y)) * ‖f Y‖ₑ) := lintegral_mono hpoint
        _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
      have hi := lintegral_sub_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (fun Z => ENNReal.ofReal (spatialTailWeight Z) * ‖f (X - Z)‖ₑ) X
      simp only [sub_sub_cancel] at hi
      rw [hi, ← mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg P)]
      congr 2
      ring
theorem eLpNorm_le_of_enorm_convolution_bound {n : ℕ}
    {g f : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Measurable g) (hf : Measurable f)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : Measurable w)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) (A : ℝ≥0∞)
    (hb : ∀ X, ‖g X‖ₑ ≤ A * ∫⁻ Z, w Z * ‖f (X - Z)‖ₑ) :
    eLpNorm g p volume ≤ A * (∫⁻ Z, w Z) * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hpr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr hp
  have hpos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr
  have hi : (∫⁻ X, ‖g X‖ₑ ^ p.toReal) ≤
      A ^ p.toReal * ((∫⁻ Z, w Z) ^ p.toReal * ∫⁻ X, ‖f X‖ₑ ^ p.toReal) := by
    calc
      _ ≤ ∫⁻ X, (A * ∫⁻ Z, w Z * ‖f (X - Z)‖ₑ) ^ p.toReal :=
        lintegral_mono fun X => ENNReal.rpow_le_rpow (hb X) hpos.le
      _ = A ^ p.toReal * ∫⁻ X, (∫⁻ Z, w Z * ‖f (X - Z)‖ₑ) ^ p.toReal := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpos.le]
        apply lintegral_const_mul''
        fun_prop
      _ ≤ _ := mul_le_mul_right (lintegral_convolution_rpow_le hw hf.enorm hpr) _
  have hr := ENNReal.rpow_le_rpow hi (show 0 ≤ 1 / p.toReal by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_one_div_cancel hpos.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hr
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop]
  simpa only [mul_assoc] using hr
theorem farWave_spacetime_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → Integrable f →
      ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ → ∀ h : ℝ, 0 < h → h ≤ 1 →
      eLpNorm (farWave φ h f) p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
        ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := farWave_pointwise_majorant hφ hs hzero N
  let D : ℝ := ∫ Z : EuclideanSpace ℝ (Fin n), spatialTailWeight Z
  have hD : 0 ≤ D := integral_nonneg spatialTailWeight_nonneg
  have hweight : Measurable (fun Z : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (spatialTailWeight Z)) := by
    unfold spatialTailWeight
    fun_prop
  have hmass : (∫⁻ Z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (spatialTailWeight Z)) =
      ENNReal.ofReal D := (ofReal_integral_eq_lintegral_ofReal (integrable_spatialTailWeight n)
        (Filter.Eventually.of_forall spatialTailWeight_nonneg)).symm
  refine ⟨C * D, mul_nonneg hC hD, ?_⟩
  intro f hm hf p hp hptop h hh hh₁
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hg := measurable_farWave hφ.continuous hs hh hm hf
  apply eLpNorm_prod_le_of_slice_bound (by norm_num [Real.volume_Icc]) hg.aestronglyMeasurable hp0 hptop
  filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
  have he := eLpNorm_le_of_enorm_convolution_bound
    (hg.comp (measurable_const.prodMk measurable_id)) hm hweight hp hptop
    (ENNReal.ofReal (C * h ^ N)) (hb f hf h T hh hh₁ (by linarith [hT.1]) hT.2)
  rw [hmass, ← ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hh.le N))] at he
  have heq : C * h ^ N * D = C * D * h ^ N := by ring
  simpa only [heq, Function.comp_def, id_eq] using he
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Euclidean ===
section
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem euclidean_bound_of_periodic_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ B : ℝ≥0∞,
      (∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → MemLp g p volume →
        eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
          p (periodicSpacetimeMeasure n) ≤ B * eLpNorm g p volume) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → Integrable f → MemLp f p volume →
      eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2)
        p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
        (B * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) + ENNReal.ofReal (C * h ^ N)) * eLpNorm f p volume := by
  obtain ⟨C₁, hC₁, hnear⟩ := nearWave_bound_of_periodic_bound hφ hs hzero N
  obtain ⟨C₂, hC₂, hfar⟩ := farWave_spacetime_bound hφ hs hzero N
  refine ⟨C₁ * 11 ^ n + C₂, add_nonneg (mul_nonneg hC₁ (by positivity)) hC₂, ?_⟩
  intro p hp hptop h hh hh₁ B hper f hm hfi hf
  have ha : ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) ≤ (11 : ℝ≥0∞) ^ n := by
    calc
      _ ≤ ((11 : ℝ≥0∞) ^ n) ^ (1 : ℝ) := by
        apply ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
        linarith [one_sub_inv_toReal_nonneg hp]
      _ = _ := ENNReal.rpow_one _
  have herr : ENNReal.ofReal (C₁ * h ^ N) * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) +
      ENNReal.ofReal (C₂ * h ^ N) ≤ ENNReal.ofReal ((C₁ * 11 ^ n + C₂) * h ^ N) := by
    calc
      _ ≤ ENNReal.ofReal (C₁ * h ^ N) * (11 : ℝ≥0∞) ^ n + ENNReal.ofReal (C₂ * h ^ N) := by gcongr
      _ = _ := by
        rw [show (11 : ℝ≥0∞) ^ n = ENNReal.ofReal ((11 : ℝ) ^ n) by
          rw [ENNReal.ofReal_pow (by norm_num)]; norm_num]
        rw [← ENNReal.ofReal_mul (mul_nonneg hC₁ (pow_nonneg hh.le N)),
          ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hC₁ (pow_nonneg hh.le N)) (by positivity))
            (mul_nonneg hC₂ (pow_nonneg hh.le N))]
        congr 1
        ring
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin n) => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) =
      nearWave φ h f + farWave φ h f := by
    funext q
    simp [farWave]
  rw [heq]
  apply (eLpNorm_add_le (measurable_nearWave hφ.continuous hs hh hm hfi).aestronglyMeasurable
    (measurable_farWave hφ.continuous hs hh hm hfi).aestronglyMeasurable hp).trans
  apply (add_le_add (hnear p hp hptop h hh hh₁ B hper f hm hf)
    (hfar f hm hfi p hp hptop h hh hh₁)).trans
  calc
    _ = (B * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) +
        (ENNReal.ofReal (C₁ * h ^ N) * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) +
          ENNReal.ofReal (C₂ * h ^ N))) * eLpNorm f p volume := by ring
    _ ≤ _ := mul_le_mul' (add_le_add le_rfl herr) le_rfl
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.Logarithmic ===
section
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.WavePackets
open _root_.MeasureTheory
open scoped ENNReal ContDiff
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
public def PeriodicLogarithmicRefinement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ φ : EuclideanSpace ℝ (Fin n) → ℂ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ∉ tsupport φ →
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g →
      MemLp g (ENNReal.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume →
      eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
        (ENNReal.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) (periodicSpacetimeMeasure n) ≤
      ENNReal.ofReal (C * (1 + Real.log (1 / h)) ^ (2 * n + 5)) *
        eLpNorm g (ENNReal.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume
theorem one_le_criticalExponent {n : ℕ} (hn : 2 ≤ n) : 1 ≤ OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold OAI.Analysis.Fourier.LocalSmoothing.criticalExponent
  apply (le_div_iff₀ (by linarith)).mpr
  linarith
theorem logarithmicRefinement_of_periodic (hperiodic : PeriodicLogarithmicRefinement) :
    OAI.Analysis.Fourier.LocalSmoothing.LogarithmicRefinement := by
  intro n hn φ hφ hs hzero
  obtain ⟨C₀, hC₀, hb₀⟩ := hperiodic n hn φ hφ hs hzero
  obtain ⟨C₁, hC₁, hb₁⟩ := euclidean_bound_of_periodic_bound hφ hs hzero 0
  let C := C₀ * 11 ^ n + C₁ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro h hh hh₁ f
  let p := ENNReal.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)
  have hp : 1 ≤ p := by
    exact_mod_cast ENNReal.ofReal_le_ofReal (one_le_criticalExponent hn)
  have hptop : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have he := hb₁ p hp hptop h hh hh₁
    (ENNReal.ofReal (C₀ * (1 + Real.log (1 / h)) ^ (2 * n + 5)))
    (hb₀ h hh hh₁) f f.continuous.measurable f.integrable (f.memLp p volume)
  simp only [pow_zero, mul_one] at he
  have ha : ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) ≤ (11 : ℝ≥0∞) ^ n := by
    calc
      _ ≤ ((11 : ℝ≥0∞) ^ n) ^ (1 : ℝ) := by
        apply ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
        linarith [one_sub_inv_toReal_nonneg hp]
      _ = _ := ENNReal.rpow_one _
  have hlog : 0 ≤ Real.log (1 / h) := Real.log_nonneg ((le_div_iff₀ hh).mpr (by simpa using hh₁))
  have hpow : 1 ≤ (1 + Real.log (1 / h)) ^ (2 * n + 5) := one_le_pow₀ (by linarith)
  have hcoef : ENNReal.ofReal (C₀ * (1 + Real.log (1 / h)) ^ (2 * n + 5)) *
      ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) + ENNReal.ofReal C₁ ≤
      ENNReal.ofReal (C * (1 + Real.log (1 / h)) ^ (2 * n + 5)) := by
    calc
      _ ≤ ENNReal.ofReal (C₀ * (1 + Real.log (1 / h)) ^ (2 * n + 5)) *
          (11 : ℝ≥0∞) ^ n + ENNReal.ofReal C₁ := by gcongr
      _ = ENNReal.ofReal (C₀ * (1 + Real.log (1 / h)) ^ (2 * n + 5) * 11 ^ n + C₁) := by
        rw [show (11 : ℝ≥0∞) ^ n = ENNReal.ofReal ((11 : ℝ) ^ n) by
          rw [ENNReal.ofReal_pow (by norm_num)]; norm_num]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hC₁]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [C]
        nlinarith [mul_nonneg hC₁ (sub_nonneg.mpr hpow)]
  have hm := measurable_frequencyHalfWave_spacetime hφ.continuous hs hh f.continuous.measurable f.integrable
  have hnorm : eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
      p (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      ENNReal.ofReal (C * (1 + Real.log (1 / h)) ^ (2 * n + 5)) * eLpNorm f p volume := by
    have hswap := eLpNorm_comp_measurePreserving (p := p) hm.aestronglyMeasurable
      (Measure.measurePreserving_swap (μ := (volume : Measure (Space n)))
        (ν := volume.restrict (Set.Icc (1 : ℝ) 2)))
    change eLpNorm ((fun q : ℝ × Space n => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) ∘ Prod.swap)
      p (volume.prod (volume.restrict (Set.Icc (1 : ℝ) 2))) ≤ _
    rw [hswap]
    exact he.trans (mul_le_mul' hcoef le_rfl)
  refine ⟨⟨(hm.comp measurable_swap).aestronglyMeasurable, ?_⟩, hnorm⟩
  exact hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp p volume).eLpNorm_lt_top)
end OAI.Analysis.Fourier.WavePackets
end

-- === MOD: OAI.Analysis.Fourier.WavePackets.AngularPartition ===
section
open OAI.Analysis.Fourier.Wave
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets
open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration
open scoped ContDiff ENNReal FourierTransform
theorem uniform_angular_partition {d : ℕ} {φ : Space (d + 1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ Ccount Ckernel γ₀ : ℝ, ∃ K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d),
      0 < Ccount ∧ 0 ≤ Ckernel ∧ 0 < γ₀ ∧ IsCompact K ∧
      (∀ η ∈ K, 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK η) ∧
      (∀ η ∈ K, ‖OAI.Analysis.PDE.Concentration.gaussianVelocity η‖ ≤ 1 / 40) ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∃ (I : Type) (_ : Fintype I) (ψ : I → Space (d + 1) → ℂ)
          (R : I → Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1)),
          (Fintype.card I : ℝ) ≤ Ccount * (γ⁻¹) ^ d ∧
          (fun ξ => ∑ i : I, ψ i ξ) = φ ∧
          ∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧
            tsupport (ψ i) ⊆ tsupport φ ∧
            eLpNorm (𝓕⁻ (ψ i)) 1 volume ≤ ENNReal.ofReal Ckernel ∧
            ∀ ξ ∈ tsupport (ψ i),
              (OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm (R i ξ) ∈ K ∧
              ‖OAI.Analysis.PDE.Concentration.gaussianVelocity ((OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm (R i ξ))‖ ≤ 4 * d * γ := by
  classical
  obtain ⟨s, b, a, hb, hsum⟩ := finite_angular_atlas hφ hc hz
  obtain ⟨a₀, ha₀, ha₀le⟩ := finite_positive_lower_bound a (fun i => (hb i).2.2.1)
  obtain ⟨B, hB, hbound⟩ := hc.isBounded.exists_pos_norm_le
  choose r C hr hC hpart using fun i : s =>
    angular_chart_partition (hb i).1 (hb i).2.1 (hb i).2.2.1 (hb i).2.2.2.1
  let Ccount : ℝ := 1 + ∑ i : s, (2 * r i + 3) ^ d
  let Ckernel : ℝ := ∑ i : s, C i
  let γ₀ : ℝ := (160 * ((d : ℝ) + 1))⁻¹
  let K := angularPacketCompact d (a₀ / 2) B
  have hcount : 0 < Ccount := by
    have hh : 0 ≤ ∑ i : s, (2 * r i + 3) ^ d :=
      Finset.sum_nonneg (fun i _ => pow_nonneg (by linarith [hr i]) d)
    exact add_pos_of_pos_of_nonneg zero_lt_one hh
  refine ⟨Ccount, Ckernel, γ₀, K, hcount, Finset.sum_nonneg (fun i _ => hC i),
    by dsimp [γ₀]; positivity, isCompact_angularPacketCompact _ _ _,
    fun η hη => angularPacketCompact_positive (by positivity) hη,
    fun η hη => angularPacketCompact_velocity (by positivity) hη, ?_⟩
  intro γ hγ hγ₀
  have hd0 : 0 ≤ (d : ℝ) := by positivity
  have hden : 0 < 160 * ((d : ℝ) + 1) := by positivity
  have hscale : γ * (160 * ((d : ℝ) + 1)) ≤ 1 := by
    apply (le_div_iff₀ hden).mp
    simpa only [one_div] using hγ₀
  have hγ1 : γ ≤ 1 := by nlinarith
  have hsmall : (d : ℝ) * γ ≤ 1 / 2 := by nlinarith
  have hvelsmall : 4 * (d : ℝ) * γ ≤ 1 / 40 := by nlinarith
  let J := fun i : s => Fin d → Fin (2 * angularGridSize (r i) γ + 1)
  let I := (i : s) × J i
  let χ := fun (i : s) (k : J i) => angularChartSymbol (b i) γ (angularGridCenter (r i) γ k)
  let ψ : I → Space (d + 1) → ℂ := fun j ξ => χ j.1 j.2 (j.1.val ξ)
  let R : I → Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1) := fun j =>
    j.1.val.trans (angularChartRotation (angularGridCenter (r j.1) γ j.2))
  have hj (i : s) := hpart i γ hγ hγ1
  change ∀ i : s,
    (Fintype.card (J i) : ℝ) ≤ ((2 * r i + 3) / γ) ^ d ∧
      (fun ξ => ∑ k : J i, χ i k ξ) = b i ∧
      ∀ k : J i, ContDiff ℝ ∞ (χ i k) ∧ HasCompactSupport (χ i k) ∧
        tsupport (χ i k) ⊆ tsupport (b i) ∧
        eLpNorm (𝓕⁻ (χ i k)) 1 volume ≤ ENNReal.ofReal (C i) ∧
        ∀ ξ ∈ tsupport (χ i k), ∀ l : Fin d,
          |ξ l.succ - angularGridCenter (r i) γ k l * ξ 0| ≤ γ * ξ 0 at hj
  refine ⟨I, inferInstance, ψ, R, ?_, ?_, ?_⟩
  · have he : (Fintype.card I : ℝ) = ∑ i : s, (Fintype.card (J i) : ℝ) := by
      simp [I, Fintype.card_sigma]
    rw [he]
    calc
      _ ≤ ∑ i : s, ((2 * r i + 3) / γ) ^ d := Finset.sum_le_sum (fun i _ => (hj i).1)
      _ = (∑ i : s, (2 * r i + 3) ^ d) * (γ⁻¹) ^ d := by
        simp_rw [div_eq_mul_inv, mul_pow]
        rw [Finset.sum_mul]
      _ ≤ Ccount * (γ⁻¹) ^ d := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [Ccount]
        linarith
  · funext ξ
    change (∑ j : (i : s) × J i, χ j.1 j.2 (j.1.val ξ)) = φ ξ
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ i : s, b i (i.val ξ) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact congrFun (hj i).2.1 (i.val ξ)
      _ = φ ξ := congrFun hsum ξ
  · rintro ⟨i, k⟩
    have hdata := (hj i).2.2 k
    have hsψ : tsupport (ψ ⟨i, k⟩) ⊆ tsupport φ := by
      intro ξ hξ
      have hx : i.val ξ ∈ tsupport (χ i k) :=
        tsupport_comp_subset_preimage (χ i k) i.val.continuous hξ
      have hx' := hdata.2.2.1 hx
      have hbpre : ξ ∈ tsupport (fun x => b i (i.val x)) := by
        change ξ ∈ tsupport (b i ∘ i.val.toHomeomorph)
        rw [tsupport_comp_eq_preimage]
        exact hx'
      exact (hb i).2.2.2.2 hbpre
    refine ⟨hdata.1.comp i.val.contDiff,
      hdata.2.1.comp_homeomorph i.val.toHomeomorph, hsψ, ?_, ?_⟩
    · have he : eLpNorm (𝓕⁻ (ψ ⟨i, k⟩)) 1 volume =
          eLpNorm (𝓕⁻ (χ i k)) 1 volume :=
        eLpNorm_fourierInv_comp_smooth hdata.1 hdata.2.1 i.val.toContinuousLinearEquiv
      rw [he]
      apply hdata.2.2.2.1.trans
      apply ENNReal.ofReal_le_ofReal
      exact Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
    · intro ξ hξ
      have hx : i.val ξ ∈ tsupport (χ i k) :=
        tsupport_comp_subset_preimage (χ i k) i.val.continuous hξ
      have hxi : a i ≤ i.val ξ 0 := (hb i).2.2.2.1 _ (hdata.2.2.1 hx)
      have hx0 : 0 < i.val ξ 0 := lt_of_lt_of_le (hb i).2.2.1 hxi
      have hw := hdata.2.2.2.2 (i.val ξ) hx
      have hv := angular_chart_gaussian_velocity_bound hγ.le hsmall
        (angularGridCenter (r i) γ k) hx0 hw
      have hpos := angular_chart_positive_rotated_axis hγ.le hsmall
        (angularGridCenter (r i) γ k) hx0.le hw
      change (OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm
          (angularChartRotation (angularGridCenter (r i) γ k) (i.val ξ)) ∈ K ∧ _
      refine ⟨mem_angularPacketCompact ?_ ?_ hv.1 (hv.2.trans hvelsmall), hv.2⟩
      · rw [(OAI.Analysis.PDE.Concentration.spatialFinIsometry d).symm.norm_map, (angularChartRotation _).norm_map,
          i.val.norm_map]
        exact hbound ξ (hsψ hξ)
      · simp only [OAI.Analysis.PDE.Concentration.spatialFinIsometry_symm_apply]
        change a₀ / 2 ≤ angularChartRotation (angularGridCenter (r i) γ k) (i.val ξ) 0
        have := ha₀le i
        linarith
end OAI.Analysis.Fourier.WavePackets
end
end

-- === MOD: OAI.Analysis.Calculus.Current.Physical.Volume ===
section
noncomputable section
namespace OAI.Analysis.Calculus.Current
theorem continuousAt_physicalInverseJacobian {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    ContinuousAt (fun p : ℂ × (Option (Fin d) → ℂ) => physicalInverseJacobian a p.1 p.2) (τ, u) := by
  let E := Option (Fin d) → ℂ
  let P := ℂ × E
  have hj := (contDiffAt_physicalFiberInverse_joint a τ u hD).restrict_scalars ℝ
  have hf : ContDiffAt ℝ ⊤
      (Function.uncurry (fun (p : P) (v : E) => physicalFiberInverse a p.1 v)) ((τ, u), u) := by
    have hg : ContDiffAt ℝ ⊤ (fun v : P × E => (v.1.1, v.2)) ((τ, u), u) := by
      dsimp only [P, E]
      fun_prop
    simpa only [Function.comp_def, Function.uncurry] using! hj.comp ((τ, u), u) hg
  have hp : ContDiffAt ℝ 0
      (fun p : P => fderiv ℝ (physicalFiberInverse a p.1) p.2) (τ, u) :=
    hf.fderiv contDiffAt_snd (by norm_num)
  exact ContinuousLinearMap.continuous_det.continuousAt.comp hp.continuousAt
public def normalizedInverseParameters (d : ℕ) : Set (ℂ × (Option (Fin d) → ℂ)) :=
  {τ : ℂ | 1 ≤ ‖τ‖ ∧ ‖τ‖ ≤ 4} ×ˢ fiberParameterBall d
theorem isCompact_normalizedInverseParameters (d : ℕ) :
    IsCompact (normalizedInverseParameters d) := by
  have hc : IsCompact {τ : ℂ | 1 ≤ ‖τ‖ ∧ ‖τ‖ ≤ 4} := by
    apply (isCompact_closedBall (0 : ℂ) 4).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    intro τ hτ
    simpa only [Metric.mem_closedBall, dist_zero_right] using (show ‖τ‖ ≤ 4 from hτ.2)
  exact hc.prod (isCompact_fiberParameterBall d)
theorem normalizedInverseParameters_nonempty (d : ℕ) :
    (normalizedInverseParameters d).Nonempty := by
  refine ⟨(1, 0), ?_, ?_⟩
  · norm_num
  · simp [fiberParameterBall]
theorem physicalInverseJacobian_normalized_bounds (d : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (τ : ℂ) (u : Option (Fin d) → ℂ),
      1 ≤ ‖τ‖ → ‖τ‖ ≤ 4 → u ∈ fiberParameterBall d →
      c ≤ |physicalInverseJacobian 1 τ u| ∧ |physicalInverseJacobian 1 τ u| ≤ C := by
  have hc : ContinuousOn
      (fun p : ℂ × (Option (Fin d) → ℂ) => |physicalInverseJacobian 1 p.1 p.2|)
      (normalizedInverseParameters d) := by
    intro p hp
    exact (continuousAt_physicalInverseJacobian 1 p.1 p.2
      (fiberParameterBall_denominator hp.2)).abs.continuousWithinAt
  have hpos (p : ℂ × (Option (Fin d) → ℂ)) (hp : p ∈ normalizedInverseParameters d) :
      0 < |physicalInverseJacobian 1 p.1 p.2| := by
    apply abs_pos.mpr
    exact physicalInverseJacobian_ne_zero 1 p.1 p.2 (by norm_num)
      (fiberParameterBall_numerator 1 p.1 (by norm_num) hp.1.1 hp.2)
      (fiberParameterBall_denominator hp.2)
  obtain ⟨p, hp, hmin⟩ := (isCompact_normalizedInverseParameters d).exists_isMinOn
    (normalizedInverseParameters_nonempty d) hc
  change ∀ q ∈ normalizedInverseParameters d,
    |physicalInverseJacobian 1 p.1 p.2| ≤ |physicalInverseJacobian 1 q.1 q.2| at hmin
  obtain ⟨B, hB⟩ := (isCompact_normalizedInverseParameters d).exists_bound_of_continuousOn hc
  refine ⟨|physicalInverseJacobian 1 p.1 p.2|, |B| + 1, hpos p hp, by positivity, ?_⟩
  intro τ u ht ht' hu
  have htu : (τ, u) ∈ normalizedInverseParameters d := ⟨⟨ht, ht'⟩, hu⟩
  constructor
  · exact hmin (τ, u) htu
  · have hb := hB (τ, u) htu
    simp only [Real.norm_eq_abs, abs_abs] at hb
    exact hb.trans (by linarith [le_abs_self B])
theorem physicalInverseJacobian_small_time_bounds (d : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a → u ∈ fiberParameterBall d →
      c * a ^ (2 * (d + 1)) ≤ |physicalInverseJacobian a τ u| ∧
      |physicalInverseJacobian a τ u| ≤ C * a ^ (2 * (d + 1)) := by
  obtain ⟨c, C, hc, hC, hb⟩ := physicalInverseJacobian_normalized_bounds d
  refine ⟨c, C, hc, hC, ?_⟩
  intro a τ u ha ht ht' hu
  have hn : ‖a⁻¹ • τ‖ = ‖τ‖ / a := by
    simp [Real.norm_eq_abs, abs_of_pos ha, div_eq_mul_inv, mul_comm]
  have ht1 : 1 ≤ ‖a⁻¹ • τ‖ := by rw [hn]; exact (le_div_iff₀ ha).mpr (by simpa using ht)
  have ht4 : ‖a⁻¹ • τ‖ ≤ 4 := by rw [hn]; exact (div_le_iff₀ ha).mpr (by nlinarith)
  obtain ⟨hl, hu'⟩ := hb (a⁻¹ • τ) u ht1 ht4 hu
  have hs := physicalInverseJacobian_scale a (a⁻¹ • τ) u (fiberParameterBall_denominator hu)
  rw [smul_inv_smul₀ ha.ne'] at hs
  rw [hs, abs_mul, abs_of_pos (pow_pos ha _)]
  constructor
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hl (pow_nonneg ha.le _)
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hu' (pow_nonneg ha.le _)
end OAI.Analysis.Calculus.Current
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.FiberVolume ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
theorem openFiberParameterBall_finite (d : ℕ) :
    volume (OAI.Analysis.PDE.Green.openFiberParameterBall d) ≠ ⊤ :=
  ne_top_of_le_ne_top (OAI.Analysis.Calculus.Current.isCompact_fiberParameterBall d).measure_ne_top
    (measure_mono (OAI.Analysis.PDE.Green.openFiberParameterBall_subset d))
theorem physical_imaginary_fiber_finite {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    volume {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} ≠ ⊤ := by
  have hc : ContinuousOn (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ) (OAI.Analysis.Calculus.Current.fiberParameterBall d) := by
    intro u hu
    exact (OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse a τ u
      (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)).continuousAt.continuousWithinAt
  rw [← OAI.Analysis.PDE.Green.physicalFiberInverse_image_open_ball a τ ha ht]
  exact ne_top_of_le_ne_top ((OAI.Analysis.Calculus.Current.isCompact_fiberParameterBall d).image_of_continuousOn hc).measure_ne_top
    (measure_mono (image_mono (OAI.Analysis.PDE.Green.openFiberParameterBall_subset d)))
theorem physical_imaginary_fiber_volume_upper (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (τ : ℂ), 0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a →
      volume.real {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} ≤
        C * a ^ (2 * (d + 1)) := by
  obtain ⟨c, C, hc, hC, hb⟩ := OAI.Analysis.Calculus.Current.physicalInverseJacobian_small_time_bounds d
  refine ⟨C * (volume.real (OAI.Analysis.PDE.Green.openFiberParameterBall d) + 1), by positivity, ?_⟩
  intro a τ ha ht ht'
  let : IsFiniteMeasure (volume.restrict (OAI.Analysis.PDE.Green.openFiberParameterBall d)) :=
    isFiniteMeasure_restrict.mpr (openFiberParameterBall_finite d)
  have he := OAI.Analysis.PDE.Green.physical_fiber_integral_change (d := d) a τ ha ht (fun _ => (1 : ℝ))
  simp only [mul_one, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at he
  rw [he]
  have hle : (∫ u in OAI.Analysis.PDE.Green.openFiberParameterBall d, |OAI.Analysis.Calculus.Current.physicalInverseJacobian a τ u|) ≤
      ∫ _u in OAI.Analysis.PDE.Green.openFiberParameterBall d, C * a ^ (2 * (d + 1)) := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_const _)
    filter_upwards [ae_restrict_mem (OAI.Analysis.PDE.Green.isOpen_openFiberParameterBall d).measurableSet] with u hu
    exact (hb a τ u ha ht ht' (OAI.Analysis.PDE.Green.openFiberParameterBall_subset d hu)).2
  simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at hle
  exact hle.trans (by nlinarith [pow_nonneg ha.le (2 * (d + 1))])
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.Geometry ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open OAI.Analysis.Calculus.Current _root_.MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise
theorem transverseRatio_norm_le_one {d : ℕ} (a : ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ)
    (hr : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z ≤ 0) : ‖transverseRatio z‖ ≤ 1 := by
  have hb := OAI.Analysis.Calculus.Current.fiber_ratio_bound (1 / 10) a z (by norm_num) hr
  have he : ‖transverseRatio z‖ ^ 2 = ∑ i, ‖OAI.Analysis.Calculus.Current.ratio z i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  nlinarith [norm_nonneg (transverseRatio z)]
theorem physical_input_height {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4 * a)
    (hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    a ≤ ‖OAI.Analysis.Calculus.Current.physicalEmbedding τ q none‖ ∧ ‖OAI.Analysis.Calculus.Current.physicalEmbedding τ q none‖ ≤ 12 * a := by
  have h := OAI.Analysis.Calculus.Current.fiber_collar_height_bounds a (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) ha
    (by simpa only [OAI.Analysis.Calculus.Current.imaginaryTime_physicalEmbedding] using ht) (hr.trans (by norm_num))
  rw [OAI.Analysis.Calculus.Current.imaginaryTime_physicalEmbedding] at h
  exact ⟨h.1, h.2.trans (by linarith)⟩
theorem timeComponent_fiberCofactor_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ), 0 < a → a ≤ ‖z none‖ →
      OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a z ≤ 0 →
      OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z) ≤ C / a ^ (2 * (d + 1)) := by
  obtain ⟨C, hC, hb⟩ := OAI.Analysis.Calculus.Current.fiberCofactor_norm_bound d
  refine ⟨2 * C, by positivity, ?_⟩
  intro a z ha hay hr
  have hre (q : Quaternion ℝ) : |q.re| ≤ ‖q‖ := by
    have he := Quaternion.normSq_eq_norm_mul_self q
    rw [Quaternion.normSq_def'] at he
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK, norm_nonneg q]
  have he (i j : OAI.Analysis.Calculus.Current.Index d) : |(OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z i j).re| ≤ C / a ^ (2 * (d + 1)) :=
    (hre _).trans (((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)).trans (hb a z ha hay hr))
  have h00 := abs_le.mp (he none none)
  have h01 := abs_le.mp (he none (some none))
  have h10 := abs_le.mp (he (some none) none)
  have h11 := abs_le.mp (he (some none) (some none))
  simp only [OAI.Analysis.Calculus.Current.timeComponent, Quaternion.re_add, Quaternion.re_sub]
  rw [mul_div_assoc]
  linarith [h00.2, h01.1, h10.1, h11.2]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.Scale ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
theorem input_rpow_square (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (L ^ (-(d : ℝ) / 2)) ^ 2 = (L ^ d)⁻¹ := by
  rw [← Real.rpow_mul_natCast hL]
  rw [show -(d : ℝ) / 2 * (2 : ℕ) = -(d : ℝ) by norm_num]
  rw [Real.rpow_neg hL, Real.rpow_natCast]
theorem input_density_scaling (d : ℕ) {h L : ℝ} (hh : 0 < h) (hL : 0 < L) :
    (h * L) ^ (2 * (d + 1)) * ((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) ^ 2 =
      h ^ 2 * L ^ (d + 2) := by
  rw [mul_pow, mul_pow, input_rpow_square d hL.le, inv_pow]
  rw [show 2 * (d + 1) = d * 2 + 2 by omega, pow_add, pow_add, pow_mul]
  rw [show d + 2 = d + 2 from rfl, pow_add]
  have hh' : h ^ d ≠ 0 := pow_ne_zero _ hh.ne'
  have hL' : L ^ d ≠ 0 := pow_ne_zero _ hL.ne'
  rw [pow_mul]
  field_simp
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SmoothingMass ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current Set
theorem smoothedSquare_eq_sourceIntegral {d : ℕ} {h : ℝ} (hh : 0 < h)
    (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (x : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    smoothedSquare h f x = ∫ y, ‖f (x - y)‖ ^ 2 ∂OAI.Analysis.Calculus.Current.sourceKernelMeasure d h := by
  rw [integral_sourceKernelMeasure h hh]
  change (∫ y, OAI.Analysis.Calculus.Current.smoothingKernel d h (x - y) * ‖f y‖ ^ 2) =
    ∫ y, OAI.Analysis.Calculus.Current.smoothingKernel d h y * ‖f (x - y)‖ ^ 2
  simpa only [sub_sub_cancel] using
    integral_sub_left_eq_self (fun y => OAI.Analysis.Calculus.Current.smoothingKernel d h y * ‖f (x - y)‖ ^ 2) volume x
theorem integral_smoothedSquare_eq_of_translate {d : ℕ} {h : ℝ} (hh : 0 < h)
    (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (hf : Continuous f) {A : ℝ} (hA : ∀ x, ‖f x‖ ≤ A)
    {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)} (hS : volume S ≠ ⊤) {M : ℝ}
    (htranslate : ∀ y, (∫ x in S, ‖f (x - y)‖ ^ 2) = M) :
    (∫ x in S, smoothedSquare h f x) = M := by
  let := OAI.Analysis.Calculus.Current.sourceKernelMeasure_isProbability d h hh
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS
  have hc : Continuous (fun p : OAI.Analysis.Calculus.Current.SpatialSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d => ‖f (p.2 - p.1)‖ ^ 2) := by fun_prop
  have hi : Integrable (fun p : OAI.Analysis.Calculus.Current.SpatialSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d => ‖f (p.2 - p.1)‖ ^ 2)
      ((OAI.Analysis.Calculus.Current.sourceKernelMeasure d h).prod (volume.restrict S)) := by
    apply Integrable.of_bound hc.aestronglyMeasurable (A ^ 2)
    filter_upwards [] with p
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f (p.2 - p.1)‖)] using
      pow_le_pow_left₀ (norm_nonneg _) (hA (p.2 - p.1)) 2
  simp_rw [smoothedSquare_eq_sourceIntegral hh f]
  rw [← integral_integral_swap hi]
  simp_rw [htranslate]
  simp
theorem integrableOn_smoothedSquare {d : ℕ} {h : ℝ} (hh : 0 < h)
    (f : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (hf : Continuous f) {A : ℝ} (hA : ∀ x, ‖f x‖ ≤ A)
    {S : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)} (hS : volume S ≠ ⊤) :
    IntegrableOn (smoothedSquare h f) S := by
  let := OAI.Analysis.Calculus.Current.sourceKernelMeasure_isProbability d h hh
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS
  have hc : Continuous (fun p : OAI.Analysis.Calculus.Current.SpatialSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d => ‖f (p.2 - p.1)‖ ^ 2) := by fun_prop
  have hi : Integrable (fun p : OAI.Analysis.Calculus.Current.SpatialSpace d × OAI.Analysis.Calculus.Current.SpatialSpace d => ‖f (p.2 - p.1)‖ ^ 2)
      ((OAI.Analysis.Calculus.Current.sourceKernelMeasure d h).prod (volume.restrict S)) := by
    apply Integrable.of_bound hc.aestronglyMeasurable (A ^ 2)
    filter_upwards [] with p
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f (p.2 - p.1)‖)] using
      pow_le_pow_left₀ (norm_nonneg _) (hA (p.2 - p.1)) 2
  have he : smoothedSquare h f = fun x => ∫ y, ‖f (x - y)‖ ^ 2 ∂OAI.Analysis.Calculus.Current.sourceKernelMeasure d h :=
    funext (smoothedSquare_eq_sourceIntegral hh f)
  rw [IntegrableOn, he]
  exact hi.integral_prod_right
theorem finiteWave_translate {d : ℕ} {ι : Type*} [Fintype ι]
    (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ι → ℂ) (x y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    finiteWave ξ a (x - y) = finiteWave ξ (fun i => a i * planeWave (ξ i) (-y)) x := by
  unfold finiteWave
  apply Finset.sum_congr rfl
  intro i _
  rw [planeWave_sub]
  have he : Complex.exp (((-2 * Real.pi * inner ℝ y (ξ i) : ℝ) : ℂ) * Complex.I) =
      planeWave (ξ i) (-y) := by
    unfold planeWave
    rw [inner_neg_left]
    congr 2
    ring_nf
  rw [he]
  ring
theorem physicalSpatialCell_finite {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    volume (physicalSpatialCell R) ≠ ⊤ := by
  let K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d) := (fun q => spatialCellMap R (spatialFromCoordinates q)) ''
    Icc (0 : Option (Fin d) → ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image ((spatialCellMap R).continuous.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm.continuous)
  have hs : physicalSpatialCell R ⊆ K := by
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y.ofLp, ⟨fun i => (hy i).1.le, fun i => (hy i).2⟩, rfl⟩
  exact ne_top_of_le_ne_top hK.measure_ne_top (measure_mono hs)
theorem integral_smoothed_finiteWave {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (ξ : ι → OAI.Analysis.Calculus.Current.SpatialSpace d)
    (m : ι → Option (Fin d) → ℤ) (hinj : Function.Injective m) (a : ι → ℂ)
    (hm : ∀ j i, inner ℝ (ξ j) (R (EuclideanSpace.single i 1)) = (m j i : ℝ) / 100)
    {h : ℝ} (hh : 0 < h) :
    (∫ x in physicalSpatialCell R, smoothedSquare h (finiteWave ξ a) x) =
      ∫ x in physicalSpatialCell R, ‖finiteWave ξ a x‖ ^ 2 := by
  apply integral_smoothedSquare_eq_of_translate hh _ (continuous_finiteWave ξ a)
    (norm_finiteWave_le ξ a) (physicalSpatialCell_finite R)
  intro y
  simp_rw [finiteWave_translate ξ a]
  rw [integral_sq_physicalSpatialCell R ξ m hinj _ hm,
    integral_sq_physicalSpatialCell R ξ m hinj a hm]
  simp
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.IntegratedDensity ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory OAI.Analysis.Calculus.Current
open scoped ContDiff
theorem integral_smoothed_packetGaussianField {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin 2)
    (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ)
    {h : ℝ} (hh : 0 < h) (L : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ)
    (hinj : Function.Injective m)
    (hm : ∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
      (m k i : ℝ) * (2 * Real.pi) / 100) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    (∫ y in physicalSpatialCell R, smoothedSquare h (packetGaussianField j ρ χ h L κ cR cI v x z) y) =
      ∫ y in physicalSpatialCell R, ‖packetGaussianField j ρ χ h L κ cR cI v x z y‖ ^ 2 :=
  integral_smoothed_finiteWave R _ m hinj _
    (fun k => packetCycleFrequency_basis R (κ k) (v k) (m k) (hm k)) hh
theorem packet_spatial_density_upper {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) (w₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
      (h L a : ℝ), 0 < h → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ),
      Function.Injective m → (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m k i : ℝ) * (2 * Real.pi) / 100) →
      ∀ (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ), ‖z none‖ = h * L → ‖transverseRatio z‖ ≤ w₀ →
      (∀ i, radialAngularCutoff ρ χ (Real.sqrt L) (h • packetSpatialFrequency (κ i) (v i)) = 1) →
      (∫ y in physicalSpatialCell R,
        OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h a κ cR cI v (x - nullSpatialShift y) z)) ≤
        C * ((h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)) ^ 2 *
          (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v x y‖ ^ 2) +
        volume.real (physicalSpatialCell R) *
          (h ^ (50 * (d + 1)) * OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z)) := by
  obtain ⟨C₀, hC₀, hc₀⟩ := packetGaussianField_L2 0 hρ hcρ hχ hcχ hpos w₀
  obtain ⟨C₁, hC₁, hc₁⟩ := packetGaussianField_L2 1 hρ hcρ hχ hcχ hpos w₀
  refine ⟨C₀ ^ 2 + C₁ ^ 2, by positivity, ?_⟩
  intro R h L a hh hL ι _ κ cR cI v m hinj hκ hm x z hz hW hcut
  let : IsFiniteMeasure (volume.restrict (physicalSpatialCell R)) :=
    isFiniteMeasure_restrict.mpr (physicalSpatialCell_finite R)
  have hi (j : Fin 2) : IntegrableOn
      (smoothedSquare h (packetGaussianField j ρ χ h L κ cR cI v x z)) (physicalSpatialCell R) :=
    integrableOn_smoothedSquare hh _ (continuous_packetGaussianField j ρ χ h L κ cR cI v x z)
      (norm_finiteWave_le _ _) (physicalSpatialCell_finite R)
  have he := fun y => latticeRegularizedCurrent_time_gaussian R ρ χ hh
    (show 0 < L by linarith) a κ cR cI v hκ x z hz hcut (fun k i => ⟨m k i, hm k i⟩) y
  simp_rw [he]
  have hsplit := integral_add (((hi 0).add (hi 1)).const_mul (OAI.Analysis.Calculus.Current.phaseCutoff (OAI.Analysis.Calculus.Current.phi z / (a : ℂ))))
    (integrable_const (h ^ (50 * (d + 1)) * OAI.Analysis.Calculus.Current.timeComponent (OAI.Analysis.Calculus.Current.fiberCofactor (1 / 10) a z)))
  have hsum := integral_add (hi 0) (hi 1)
  simp only [Pi.add_apply] at hsplit hsum
  rw [hsplit, integral_const_mul, hsum, integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
  rw [integral_smoothed_packetGaussianField R 0 ρ χ hh L κ cR cI v m hinj hm x z,
    integral_smoothed_packetGaussianField R 1 ρ χ hh L κ cR cI v m hinj hm x z]
  apply add_le_add _ le_rfl
  have hn : 0 ≤ (∫ y in physicalSpatialCell R, ‖packetGaussianField 0 ρ χ h L κ cR cI v x z y‖ ^ 2) +
      ∫ y in physicalSpatialCell R, ‖packetGaussianField 1 ρ χ h L κ cR cI v x z y‖ ^ 2 :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  apply (mul_le_of_le_one_left hn (OAI.Analysis.Calculus.Current.phaseCutoff_le_one _)).trans
  have hb := add_le_add (hc₀ R h L hh hL κ cR cI v m hinj hm x z hW)
    (hc₁ R h L hh hL κ cR cI v m hinj hm x z hW)
  convert hb using 1 ; ring
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.Density ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
open scoped ContDiff
theorem packet_input_density_integral {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hcρ : HasCompactSupport ρ)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hpos : ∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
      (h L : ℝ), 0 < h → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ),
      Function.Injective m → (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ ℓ : ℝ, L ≤ ℓ → ℓ ≤ 12 * L → ∀ i,
        radialAngularCutoff ρ χ (Real.sqrt ℓ) (h • packetSpatialFrequency (κ i) (v i)) = 1) →
      ∀ (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (τ : ℂ), h * L ≤ ‖τ‖ → ‖τ‖ ≤ 4 * (h * L) →
      (∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q < 0},
        ∫ y in physicalSpatialCell R,
          OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h (h * L) κ cR cI v
            (x - nullSpatialShift y) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q))) ≤
        C * (h ^ 2 * L ^ (d + 2) * (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v x y‖ ^ 2) +
          volume.real (physicalSpatialCell R) * h ^ (50 * (d + 1))) := by
  obtain ⟨Cs, hCs, hsp⟩ := packet_spatial_density_upper hρ hcρ hχ hcχ hpos 1
  obtain ⟨Co, hCo, hco⟩ := timeComponent_fiberCofactor_bound d
  obtain ⟨Cv, hCv, hvol⟩ := physical_imaginary_fiber_volume_upper d
  refine ⟨Cv * (Cs + Co), mul_pos hCv (add_pos_of_nonneg_of_pos hCs hCo), ?_⟩
  intro R h L hh hL ι _ κ cR cI v m hinj hκ hm hcut x τ ht ht'
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have ha : 0 < h * L := mul_pos hh hL0
  let S := {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q < 0}
  let E := ∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v x y‖ ^ 2
  let V := volume.real (physicalSpatialCell R)
  let Q := (h ^ d)⁻¹ * L ^ (-(d : ℝ) / 2)
  let B := Cs * Q ^ 2 * E + V * h ^ (50 * (d + 1)) * (Co / (h * L) ^ (2 * (d + 1)))
  have hE : 0 ≤ E := integral_nonneg (fun _ => sq_nonneg _)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr (physical_imaginary_fiber_finite (h * L) τ ha ht)
  have hS : MeasurableSet S := (OAI.Analysis.PDE.Green.isOpen_physical_fiber (h * L) τ ha ht).measurableSet
  have hbound (q) (hq : q ∈ S) :
      (∫ y in physicalSpatialCell R,
        OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h (h * L) κ cR cI v
          (x - nullSpatialShift y) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q))) ≤ B := by
    have hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q ≤ 0 := hq.le
    obtain ⟨hyl, hyu⟩ := physical_input_height (h * L) τ q ha ht ht' hr
    let ℓ := ‖OAI.Analysis.Calculus.Current.physicalEmbedding τ q none‖ / h
    have hl : L ≤ ℓ := (le_div_iff₀ hh).mpr (by nlinarith)
    have hu : ℓ ≤ 12 * L := (div_le_iff₀ hh).mpr (by nlinarith)
    have he : ‖OAI.Analysis.Calculus.Current.physicalEmbedding τ q none‖ = h * ℓ := by dsimp [ℓ]; field_simp
    have hb := hsp R h ℓ (h * L) hh (hL.trans hl) κ cR cI v m hinj hκ hm x
      (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) he (transverseRatio_norm_le_one (h * L) _ hr) (hcut ℓ hl hu)
    apply hb.trans
    apply add_le_add
    · have hp := Real.rpow_le_rpow_of_nonpos hL0 hl
        (show -(d : ℝ) / 2 ≤ 0 by have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
      have hq' : (h ^ d)⁻¹ * ℓ ^ (-(d : ℝ) / 2) ≤ Q :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq' 2) hCs) hE
    · have hc := hco (h * L) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) ha hyl hr
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hc
        (show 0 ≤ V * h ^ (50 * (d + 1)) by positivity)
  have hn (q) (hq : q ∈ S) : 0 ≤
      ∫ y in physicalSpatialCell R,
        OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h (h * L) κ cR cI v
          (x - nullSpatialShift y) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)) := by
    have hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q ≤ 0 := hq.le
    have hy := (physical_input_height (h * L) τ q ha ht ht' hr).1
    exact integral_nonneg fun y => (latticeRegularizedCurrent_time_pos R h (h * L) hh ha.ne'
      κ cR cI v _ _ (norm_ne_zero_iff.mp (ha.trans_le hy).ne') hr).le
  have hi : (∫ q in S, ∫ y in physicalSpatialCell R,
        OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h (h * L) κ cR cI v
          (x - nullSpatialShift y) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q))) ≤ volume.real S * B := by
    have he := integral_mono_of_nonneg
      ((ae_restrict_mem hS).mono fun q hq => hn q hq)
      (integrable_const B : Integrable (fun _ : Option (Fin d) → ℂ => B) (volume.restrict S))
      ((ae_restrict_mem hS).mono fun q hq => hbound q hq)
    simpa only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] using he
  have hv := hvol (h * L) τ ha ht ht'
  calc
    _ ≤ volume.real S * B := hi
    _ ≤ (Cv * (h * L) ^ (2 * (d + 1))) * B := mul_le_mul_of_nonneg_right hv hB
    _ = Cv * Cs * ((h * L) ^ (2 * (d + 1)) * Q ^ 2) * E +
        Cv * Co * (V * h ^ (50 * (d + 1))) := by
      dsimp only [B]
      field_simp
    _ = Cv * Cs * (h ^ 2 * L ^ (d + 2) * E) + Cv * Co * (V * h ^ (50 * (d + 1))) := by
      rw [show (h * L) ^ (2 * (d + 1)) * Q ^ 2 = h ^ 2 * L ^ (d + 2) from input_density_scaling d hh hL0]
      ring
    _ ≤ _ := by
      have hmain : 0 ≤ h ^ 2 * L ^ (d + 2) * E := by positivity
      have herr : 0 ≤ V * h ^ (50 * (d + 1)) := by positivity
      nlinarith [mul_nonneg (mul_nonneg hCv.le hCs) herr,
        mul_nonneg (mul_nonneg hCv.le hCo.le) hmain]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.SectorCutoffs ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set Metric OAI.Analysis.Calculus.Current
open scoped ContDiff
theorem exists_compact_complex_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : E → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      ∀ x ∈ K, f x = 1 := by
  obtain ⟨V, hVo, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨g, hgs, hg, hgr⟩ := hVo.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  obtain ⟨k, hks, hk, hkr⟩ := hK.isClosed.isOpen_compl.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hpos : ∀ x, 0 < g x + k x := fun x => by
    have hg0 : 0 ≤ g x := (hgr (mem_range_self x)).1
    have hk0 : 0 ≤ k x := (hkr (mem_range_self x)).1
    by_cases hx : x ∈ K
    · have : g x ≠ 0 := Function.mem_support.mp (hgs.symm ▸ hKV hx)
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hg0 (Ne.symm this)) hk0
    · have : k x ≠ 0 := by rwa [← Function.mem_support, hks]
      exact add_pos_of_nonneg_of_pos hg0 (lt_of_le_of_ne hk0 (Ne.symm this))
  let f : E → ℝ := fun x => g x / (g x + k x)
  have hf : ContDiff ℝ ∞ f := (hg.of_le (by norm_cast)).div (hg.add hk |>.of_le (by norm_cast)) (fun x => (hpos x).ne')
  have hfs : Function.support f = V := by
    ext x
    simp only [f, Function.mem_support, ne_eq, div_eq_zero_iff, (hpos x).ne', or_false]
    rw [← ne_eq, ← Function.mem_support, hgs]
  have he : tsupport (fun x => (f x : ℂ)) = closure V := by
    unfold tsupport; congr 1; ext x
    simpa only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using iff_of_eq (congrArg (x ∈ ·) hfs)
  refine ⟨fun x => (f x : ℂ), Complex.ofRealCLM.contDiff.comp hf, ?_, he ▸ hVU, ?_⟩
  · change IsCompact (tsupport (fun x => (f x : ℂ))); rw [he]; exact hVc
  · intro x hx
    have hkx : k x = 0 := by
      by_contra hne
      have : x ∈ Kᶜ := hks ▸ Function.mem_support.mpr hne
      exact this hx
    have hgx : g x ≠ 0 := Function.mem_support.mp (hgs.symm ▸ hKV hx)
    simp [f, hkx, div_self hgx]
theorem exists_sector_cutoffs {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η) (R : ℝ) (_ : 0 ≤ R) :
    ∃ (ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ) (χ : TransverseSpace d → ℂ),
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ η ∈ tsupport ρ, 0 < gaussianFrequencyK η) ∧
      (∀ η ∈ K, ρ η = 1) ∧
      (∀ W : TransverseSpace d, ‖W‖ ≤ Real.sqrt 12 * R → χ W = 1) := by
  obtain ⟨ρ, hρ, hcρ, hpρ, heρ⟩ := exists_compact_complex_cutoff hK
    (isOpen_lt continuous_const continuous_gaussianFrequencyK) hpos
  obtain ⟨χ, hχ, hcχ, hpχ, heχ⟩ := exists_compact_complex_cutoff
    (isCompact_closedBall (0 : TransverseSpace d) (Real.sqrt 12 * R))
    (isOpen_ball : IsOpen (ball (0 : TransverseSpace d) (Real.sqrt 12 * R + 1)))
    (closedBall_subset_ball (by linarith))
  refine ⟨ρ, χ, hρ, hcρ, hχ, hcχ, hpρ, heρ, ?_⟩
  intro W hW
  exact heχ W (by simpa only [mem_closedBall, dist_zero_right] using hW)
theorem scaled_sector_cutoff_eq_one {d : ℕ} {ρ : OAI.Analysis.Calculus.Current.SpatialSpace d → ℂ}
    {χ : TransverseSpace d → ℂ} {R L ℓ : ℝ} (_ : 0 ≤ R) (_ : 0 < L)
    (_ : 0 ≤ ℓ) (hu : ℓ ≤ 12 * L)
    (hχ : ∀ W : TransverseSpace d, ‖W‖ ≤ Real.sqrt 12 * R → χ W = 1)
    {η : OAI.Analysis.Calculus.Current.SpatialSpace d} (hρ : ρ η = 1) (hv : Real.sqrt L * ‖gaussianVelocity η‖ ≤ R) :
    radialAngularCutoff ρ χ (Real.sqrt ℓ) η = 1 := by
  have hs : Real.sqrt ℓ ≤ Real.sqrt 12 * Real.sqrt L := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12)]
    exact Real.sqrt_le_sqrt hu
  have hb : ‖Real.sqrt ℓ • gaussianVelocity η‖ ≤ Real.sqrt 12 * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (Real.sqrt 12 * Real.sqrt L) * ‖gaussianVelocity η‖ :=
        mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ = Real.sqrt 12 * (Real.sqrt L * ‖gaussianVelocity η‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)
  simp only [radialAngularCutoff, hρ, hχ _ hb, mul_one]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.Sector ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set OAI.Analysis.Calculus.Current
open scoped ContDiff
theorem packet_sector_input_density {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
      (h L : ℝ), 0 < h → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (m : ι → Option (Fin d) → ℤ),
      Function.Injective m → (∀ k, 0 < κ k) →
      (∀ k i, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m k i : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      ∀ (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (τ : ℂ), h * L ≤ ‖τ‖ → ‖τ‖ ≤ 4 * (h * L) →
      (∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q < 0},
        ∫ y in physicalSpatialCell R,
          OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h (h * L) κ cR cI v
            (x - nullSpatialShift y) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q))) ≤
        C * (h ^ 2 * L ^ (d + 2) * (∫ y in physicalSpatialCell R, ‖packetBaseWave κ cR cI v x y‖ ^ 2) +
          volume.real (physicalSpatialCell R) * h ^ (50 * (d + 1))) := by
  obtain ⟨ρ, χ, hρ, hcρ, hχ, hcχ, hpρ, heρ, heχ⟩ := exists_sector_cutoffs hK hpos A hA
  obtain ⟨C, hC, hb⟩ := packet_input_density_integral hρ hcρ hχ hcχ hpρ
  refine ⟨C, hC, ?_⟩
  intro R h L hh hL ι _ κ cR cI v m hinj hκ hm hfreq hsector x τ ht ht'
  apply hb R h L hh hL κ cR cI v m hinj hκ hm _ x τ ht ht'
  intro ℓ hl hu k
  exact scaled_sector_cutoff_eq_one hA (by linarith) (by linarith) hu heχ
    (heρ _ (hfreq k)) (hsector k)
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.Sup ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open _root_.MeasureTheory Set OAI.Analysis.Calculus.Current
open scoped ContDiff
theorem packet_sector_input_sup {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
      (h L : ℝ), 0 < h → 1 ≤ L → ∀ {ι : Type} [Fintype ι]
      (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ), (∀ k, 0 < κ k) →
      (∀ k i, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ k) (v k)) (R (EuclideanSpace.single i 1)) =
        (m : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      ∀ (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (B : ℝ), (∀ y, ‖packetBaseWave κ cR cI v x y‖ ≤ B) →
      ∀ (τ : ℂ), h * L ≤ ‖τ‖ → ‖τ‖ ≤ 4 * (h * L) →
      ∀ q : Option (Fin d) → ℂ, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) (h * L) τ q ≤ 0 →
      ∀ y, OAI.Analysis.Calculus.Current.timeComponent (latticeRegularizedCurrent R h (h * L) κ cR cI v
        (x - nullSpatialShift y) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)) ≤
        C * (((h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2)) ^ 2 * B ^ 2 +
          h ^ (50 * (d + 1)) / (h * L) ^ (2 * (d + 1))) := by
  obtain ⟨ρ, χ, hρ, hcρ, hχ, hcχ, hpρ, heρ, heχ⟩ := exists_sector_cutoffs hK hpos A hA
  obtain ⟨Cs, hCs, hb⟩ := packet_density_upper hρ hcρ hχ hcχ hpρ 1
  obtain ⟨Co, hCo, hco⟩ := timeComponent_fiberCofactor_bound d
  let σ : ℝ := ((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2
  have hσ : 0 ≤ σ := by
    dsimp [σ, gaussianDerivativeOrder]
    push_cast
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  let P : ℝ := (12 : ℝ) ^ σ
  have hP : 0 ≤ P := Real.rpow_nonneg (by norm_num) _
  refine ⟨Cs * P ^ 2 + Co, by positivity, ?_⟩
  intro R h L hh hL ι _ κ cR cI v hκ hm hfreq hsector x B hB τ ht ht' q hr y
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have ha : 0 < h * L := mul_pos hh hL0
  obtain ⟨hyl, hyu⟩ := physical_input_height (h * L) τ q ha ht ht' hr
  let ℓ := ‖OAI.Analysis.Calculus.Current.physicalEmbedding τ q none‖ / h
  have hl : L ≤ ℓ := (le_div_iff₀ hh).mpr (by nlinarith)
  have hu : ℓ ≤ 12 * L := (div_le_iff₀ hh).mpr (by nlinarith)
  have he : ‖OAI.Analysis.Calculus.Current.physicalEmbedding τ q none‖ = h * ℓ := by dsimp [ℓ]; field_simp
  have hcut (k : ι) : radialAngularCutoff ρ χ (Real.sqrt ℓ)
      (h • packetSpatialFrequency (κ k) (v k)) = 1 :=
    scaled_sector_cutoff_eq_one hA hL0 (hL0.le.trans hl) hu heχ (heρ _ (hfreq k)) (hsector k)
  have hraw := hb R h ℓ (h * L) hh (hL.trans hl) κ cR cI v hκ x (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)
    he (transverseRatio_norm_le_one (h * L) _ hr) hcut hm B hB y
  have hp : ℓ ^ σ ≤ P * L ^ σ := by
    calc
      _ ≤ (12 * L) ^ σ := Real.rpow_le_rpow (hL0.le.trans hl) hu hσ
      _ = _ := Real.mul_rpow (by norm_num) hL0.le
  have hq : ((h ^ d)⁻¹ * ℓ ^ σ) ^ 2 ≤
      P ^ 2 * ((h ^ d)⁻¹ * L ^ σ) ^ 2 := by
    have h := pow_le_pow_left₀ (show 0 ≤ (h ^ d)⁻¹ * ℓ ^ σ by positivity)
      (mul_le_mul_of_nonneg_left hp (show 0 ≤ (h ^ d)⁻¹ by positivity)) 2
    exact (le_trans (le_of_eq (by ring)) h).trans_eq (by ring)
  have hreg := hco (h * L) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) ha hyl hr
  have hmain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hCs) (sq_nonneg B)
  have herr := mul_le_mul_of_nonneg_left hreg (pow_nonneg hh.le (50 * (d + 1)))
  change OAI.Analysis.Calculus.Current.timeComponent _ ≤ (Cs * P ^ 2 + Co) *
    (((h ^ d)⁻¹ * L ^ σ) ^ 2 * B ^ 2 + h ^ (50 * (d + 1)) / (h * L) ^ (2 * (d + 1)))
  apply hraw.trans
  have hm0 : 0 ≤ ((h ^ d)⁻¹ * L ^ σ) ^ 2 * B ^ 2 := by positivity
  have he0 : 0 ≤ h ^ (50 * (d + 1)) / (h * L) ^ (2 * (d + 1)) := by positivity
  calc
    _ ≤ Cs * P ^ 2 * (((h ^ d)⁻¹ * L ^ σ) ^ 2 * B ^ 2) +
        Co * (h ^ (50 * (d + 1)) / (h * L) ^ (2 * (d + 1))) := by
      exact (add_le_add hmain herr).trans_eq (by ring)
    _ ≤ _ := by
      nlinarith [mul_nonneg hCo.le hm0, mul_nonneg (mul_nonneg hCs (sq_nonneg P)) he0]
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Concentration.Input.Exponent ===
section
noncomputable section
namespace OAI.Analysis.PDE.Concentration
open Set OAI.Analysis.Calculus.Current
theorem input_multiplier_square (d : ℕ) {h L : ℝ} (hL : 0 ≤ L) :
    (((h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2)) ^ 2) =
      ((h ^ d)⁻¹) ^ 2 * L ^ (d + 6) := by
  rw [mul_pow, ← Real.rpow_mul_natCast hL]
  congr 1
  rw [← Real.rpow_natCast]
  congr 1
  simp only [gaussianDerivativeOrder, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  ring
theorem input_regularization_error_le_one (d : ℕ) {h L : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hL : 1 ≤ L) :
    h ^ (50 * (d + 1)) / (h * L) ^ (2 * (d + 1)) ≤ 1 := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  apply (div_le_one (pow_pos (mul_pos hh hL0) _)).mpr
  exact (pow_le_pow_of_le_one hh.le hh1 (by omega : 2 * (d + 1) ≤ 50 * (d + 1))).trans
    (pow_le_pow_left₀ hh.le (by nlinarith : h ≤ h * L) _)
theorem input_multiplier_square_ge_one (d : ℕ) {h L : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hL : 1 ≤ L) :
    1 ≤ ((h ^ d)⁻¹) ^ 2 * L ^ (d + 6) := by
  have hp : 0 < h ^ d := pow_pos hh d
  have hq : h ^ d ≤ 1 := pow_le_one₀ hh.le hh1
  have hi : 1 ≤ (h ^ d)⁻¹ := (one_le_inv₀ hp).mpr hq
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hi) (one_le_pow₀ hL)
theorem input_barrier_power (d : ℕ) (hd : 0 < d) {h L : ℝ}
    (hh : 0 < h) (hL : 0 < L) (B c : ℝ) :
    (B * L ^ (1 + (gaussianDerivativeOrder d : ℝ) / d) * (c / (h * L) ^ 2)) ^ d =
      (B * c) ^ d * ((h ^ d)⁻¹) ^ 2 * L ^ (d + 6) := by
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hd)
  have hp : (L ^ (1 + (gaussianDerivativeOrder d : ℝ) / d)) ^ d = L ^ (3 * d + 6) := by
    rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_natCast]
    congr 1
    simp only [gaussianDerivativeOrder, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    field_simp
    ring
  rw [mul_pow, mul_pow, hp, div_pow, mul_pow]
  rw [show 3 * d + 6 = (d + 6) + 2 * d by omega, pow_add, pow_mul]
  simp only [mul_pow]
  field_simp
  ring
theorem exists_input_barrier_coefficient (d : ℕ) (hd : 0 < d)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ (h L : ℝ), 0 < h → h ≤ 1 → 1 ≤ L →
      C * (((h ^ d)⁻¹ * L ^ (((gaussianDerivativeOrder d : ℕ) : ℝ) / 2 - d / 2)) ^ 2 +
        h ^ (50 * (d + 1)) / (h * L) ^ (2 * (d + 1))) ≤
      (B * L ^ (1 + (gaussianDerivativeOrder d : ℝ) / d) * (c / (h * L) ^ 2)) ^ d := by
  refine ⟨(2 * C + 1) / c, by positivity, ?_⟩
  intro h L hh hh1 hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rw [input_multiplier_square d hL0.le, input_barrier_power d hd hh hL0]
  have hcoef : 2 * C ≤ (((2 * C + 1) / c) * c) ^ d := by
    rw [div_mul_cancel₀ _ hc.ne']
    exact (by linarith : 2 * C ≤ 2 * C + 1).trans
      (le_self_pow₀ (by linarith : 1 ≤ 2 * C + 1) hd.ne')
  have herr := input_regularization_error_le_one d hh hh1 hL
  have hmain := input_multiplier_square_ge_one d hh hh1 hL
  have hm0 : 0 ≤ ((h ^ d)⁻¹) ^ 2 * L ^ (d + 6) := by positivity
  have hbound := mul_le_mul_of_nonneg_right hcoef hm0
  nlinarith
end OAI.Analysis.PDE.Concentration
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Slope ===
section
open Filter Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem inward_absolute_derivative_bound {u w r : E → ℝ} {x v : E}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x)
    (hr : DifferentiableAt ℝ r x) (hux : u x = 0) (hwx : w x = 0) (hrx : r x = 0)
    (hcontrol : ∀ᶠ y in 𝓝 x, r y < 0 → |u y| ≤ w y)
    (hinward : fderiv ℝ r x v < 0) : |fderiv ℝ u x v| ≤ fderiv ℝ w x v := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hslope (f : E → ℝ) (hf : DifferentiableAt ℝ f x) (hfx : f x = 0) :
      Tendsto (fun t : ℝ ↦ f (x + t • v) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ f x v)) := by
    have hf' : DifferentiableAt ℝ f (x + (0 : ℝ) • v) := by simpa using hf
    simpa [hfx, div_eq_inv_mul] using
      (hf'.hasFDerivAt.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
  have hpoint : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, r (x + t • v) / t < 0 :=
    (hslope r hr hrx).eventually (eventually_lt_nhds hinward)
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, |u (x + t • v) / t| ≤ w (x + t • v) / t := by
    filter_upwards [hpoint.eventually hcontrol, hneg, self_mem_nhdsWithin] with t hc hn ht
    have htpos : 0 < t := ht
    have hrneg : r (x + t • v) < 0 := by simpa using (div_lt_iff₀ htpos).mp hn
    simpa only [abs_div, abs_of_pos htpos] using
      div_le_div_of_nonneg_right (hc hrneg) htpos.le
  exact le_of_tendsto_of_tendsto (hslope u hu hux).abs (hslope w hw hwx) hle
end Normed
section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem boundary_derivative_of_quadratic_barrier {u r : E → ℝ} {v : E} {M c : ℝ}
    (hu : DifferentiableAt ℝ u 0) (hr : DifferentiableAt ℝ r 0)
    (hu0 : u 0 = 0) (hr0 : r 0 = 0)
    (hcontrol : ∀ᶠ y in 𝓝 (0 : E), r y < 0 → |u y| ≤ M * ‖y‖ ^ 2 - c * r y)
    (hinward : fderiv ℝ r 0 v < 0) : |fderiv ℝ u 0 v| ≤ -c * fderiv ℝ r 0 v := by
  let w : E → ℝ := fun y ↦ M • ‖y‖ ^ 2 + (-c) • r y
  have hq : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ 2) 0 :=
    ((contDiff_norm_sq ℝ : ContDiff ℝ 1 (fun y : E ↦ ‖y‖ ^ 2)).differentiable (by norm_num)) 0
  have hw := (hq.hasFDerivAt.const_smul M).add (hr.hasFDerivAt.const_smul (-c))
  have hw0 : w 0 = 0 := by simp [w, hr0]
  have hwD : fderiv ℝ w 0 v = -c * fderiv ℝ r 0 v := by
    have heq : fderiv ℝ w 0 = M • fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) 0 +
        (-c) • fderiv ℝ r 0 := hw.fderiv
    rw [heq, fderiv_norm_sq_apply]
    simp
  have hbound : |fderiv ℝ u 0 v| ≤ fderiv ℝ w 0 v := by
    apply inward_absolute_derivative_bound (w := w) hu hw.differentiableAt hr hu0 hw0 hr0 ?_ hinward
    simpa only [w, smul_eq_mul, neg_mul, ← sub_eq_add_neg] using hcontrol
  simpa only [hwD] using hbound
theorem boundary_mixed_hessian_of_affine_barrier {u r : E → ℝ} {e v : E}
    {A : E →L[ℝ] E} {a M c : ℝ}
    (hu : ContDiff ℝ 2 u) (hr : DifferentiableAt ℝ r 0) (hr0 : r 0 = 0)
    (hfactor : fderiv ℝ u 0 = a • fderiv ℝ r 0)
    (he : fderiv ℝ r 0 e = 0) (hAv : fderiv ℝ r 0 (A v) = 0)
    (hinward : fderiv ℝ r 0 v < 0)
    (hcontrol : ∀ᶠ y in 𝓝 (0 : E), r y < 0 →
      |affineDerivative u e A y| ≤ M * ‖y‖ ^ 2 - c * r y) :
    |fderiv ℝ (fderiv ℝ u) 0 v e| ≤ -c * fderiv ℝ r 0 v := by
  have hX : ContDiff ℝ 1 (affineDerivative u e A) :=
    contDiff_affineDerivative hu (by norm_num) e A
  have hX0 : affineDerivative u e A 0 = 0 := by
    simp [affineDerivative, hfactor, he]
  have hDX : fderiv ℝ (affineDerivative u e A) 0 v = fderiv ℝ (fderiv ℝ u) 0 v e := by
    have h := directionalDerivative_affineDerivative hu e A v (0 : E)
    simpa only [directionalDerivative, map_zero, add_zero, hfactor, smul_apply,
      smul_eq_mul, hAv, mul_zero, zero_add] using h
  have hb := boundary_derivative_of_quadratic_barrier
    ((hX.differentiable (by norm_num)) 0) hr hX0 hr0 hcontrol hinward
  simpa only [hDX] using hb
end InnerProduct
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LocalBarrier ===
section
open Set
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem moore_linearized_absolute_comparison {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f w : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hw : ContDiff ℝ 2 w)
    (hA : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hL : ∀ x ∈ interior K, |mooreLinearization A f x| ≤ -mooreLinearization A w x)
    (hbd : ∀ x ∈ K, x ∉ interior K → |f x| ≤ w x) :
    ∀ x ∈ K, |f x| ≤ w x := by
  have hp : ∀ x ∈ K, f x + (-1 : ℝ) • w x ≤ 0 := by
    apply moore_maximum_principle_posDef hn hK (hf.add (hw.const_smul (-1 : ℝ))) hA
    · intro x hx
      rw [mooreLinearization_add_smul A hf hw]
      have := (abs_le.mp (hL x hx)).1
      linarith
    · intro x hx hxi
      have := (le_abs_self (f x)).trans (hbd x hx hxi)
      simp only [smul_eq_mul]
      linarith
  have hm : ∀ x ∈ K, (-1 : ℝ) • f x + (-1 : ℝ) • w x ≤ 0 := by
    apply moore_maximum_principle_posDef hn hK
      ((hf.const_smul (-1 : ℝ)).add (hw.const_smul (-1 : ℝ))) hA
    · intro x hx
      rw [mooreLinearization_add_smul A (hf.const_smul (-1 : ℝ)) hw,
        mooreLinearization_smul A hf]
      have := (abs_le.mp (hL x hx)).2
      linarith
    · intro x hx hxi
      have := (neg_le_abs (f x)).trans (hbd x hx hxi)
      simp only [smul_eq_mul]
      linarith
  intro x hx
  have hp' := hp x hx
  have hm' := hm x hx
  simp only [smul_eq_mul] at hp' hm'
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem mooreDifferential_ge_identity {n : ℕ}
    (A R : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef)
    (r₀ : ℝ)
    (hR : (OAI.LinearAlgebra.Moore.complexify (R - r₀ • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef) :
    r₀ * OAI.LinearAlgebra.Moore.mooreDifferential n A 1 ≤ OAI.LinearAlgebra.Moore.mooreDifferential n A R := by
  have hpos := OAI.LinearAlgebra.Moore.mooreDifferential_nonneg_of_posDef A (R - r₀ • 1) hA hR
  have hsplit : OAI.LinearAlgebra.Moore.mooreDifferential n A R =
      OAI.LinearAlgebra.Moore.mooreDifferential n A (R - r₀ • 1) + r₀ * OAI.LinearAlgebra.Moore.mooreDifferential n A 1 := by
    calc
      _ = OAI.LinearAlgebra.Moore.mooreDifferential n A ((R - r₀ • 1) + r₀ • 1) := by rw [sub_add_cancel]
      _ = _ := by rw [OAI.LinearAlgebra.Moore.mooreDifferential_add, OAI.LinearAlgebra.Moore.mooreDifferential_smul]
  linarith
theorem moore_linearized_quadratic_barrier {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f r : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    {C M r₀ : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hr₀ : 0 < r₀)
    (hK : IsCompact K) (hf : ContDiff ℝ 2 f) (hr : ContDiff ℝ 2 r)
    (hA : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hR : ∀ x ∈ interior K, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x -
      r₀ • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hL : ∀ x ∈ interior K, |mooreLinearization A f x| ≤ C * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) 1)
    (hbd : ∀ x ∈ K, x ∉ interior K →
      |f x| ≤ M * ‖x‖ ^ 2 - ((C + 8 * M) / r₀) * r x) :
    ∀ x ∈ K, |f x| ≤ M * ‖x‖ ^ 2 - ((C + 8 * M) / r₀) * r x := by
  let c := (C + 8 * M) / r₀
  have hc : 0 ≤ c := div_nonneg (by positivity) hr₀.le
  have hcr : c * r₀ = C + 8 * M := div_mul_cancel₀ _ hr₀.ne'
  let w : CoordinateSpace n 4 → ℝ := fun x ↦ M • ‖x‖ ^ 2 + (-c) • r x
  have hq : ContDiff ℝ 2 (fun x : CoordinateSpace n 4 ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hw : ContDiff ℝ 2 w := (hq.const_smul M).add (hr.const_smul (-c))
  have hresult := moore_linearized_absolute_comparison hn hK hf hw hA
    (fun x hx ↦ ?_) (fun x hx hxi ↦ ?_)
  · simpa only [w, c, smul_eq_mul, neg_mul, ← sub_eq_add_neg] using hresult
  · have hrLower := mooreDifferential_ge_identity (A x) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)
      (hA x hx) r₀ (hR x hx)
    have hscaled := mul_le_mul_of_nonneg_left hrLower hc
    have hcancel : c * (r₀ * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) 1) =
        (C + 8 * M) * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) 1 := by rw [← mul_assoc, hcr]
    rw [hcancel] at hscaled
    have hwL : mooreLinearization A w x =
        M * (8 * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) 1) - c * mooreLinearization A r x := by
      rw [show w = (fun y ↦ M • ‖y‖ ^ 2 + (-c) • r y) from rfl,
        mooreLinearization_add_smul A (hq.const_smul M) hr,
        mooreLinearization_smul A hq]
      simp only [mooreLinearization, quaternionHessian_four_norm_sq, OAI.LinearAlgebra.Moore.mooreDifferential_smul]
      ring
    rw [hwL]
    have hforce := hL x hx
    change (C + 8 * M) * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) 1 ≤ c * mooreLinearization A r x at hscaled
    nlinarith
  · simpa only [w, c, smul_eq_mul, neg_mul, ← sub_eq_add_neg] using hbd x hx hxi
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Patch ===
section
open Set Filter Metric
open scoped Topology ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def sublevelPatch (r : E → ℝ) (R : ℝ) : Set E :=
  {x | r x ≤ 0} ∩ closedBall 0 R
omit [NormedSpace ℝ E] in
theorem isCompact_sublevelPatch [ProperSpace E] {r : E → ℝ} (hr : Continuous r) (R : ℝ) :
    IsCompact (sublevelPatch r R) := by
  apply (isCompact_closedBall (0 : E) R).of_isClosed_subset
    ((isClosed_le hr continuous_const).inter isClosed_closedBall)
  exact fun _ h ↦ h.2
omit [NormedSpace ℝ E] in
theorem mem_interior_sublevelPatch {r : E → ℝ} (hr : Continuous r)
    {R : ℝ} {x : E} (hrx : r x < 0) (hx : ‖x‖ < R) :
    x ∈ interior (sublevelPatch r R) := by
  apply mem_interior_iff_mem_nhds.mpr
  have ho : IsOpen ({y | r y < 0} ∩ ball (0 : E) R) :=
    (isOpen_lt hr continuous_const).inter isOpen_ball
  have hm : x ∈ {y | r y < 0} ∩ ball (0 : E) R := ⟨hrx, by simpa using hx⟩
  apply Filter.mem_of_superset (ho.mem_nhds hm)
  intro y hy
  have hry : r y < 0 := hy.1
  exact ⟨hry.le, ball_subset_closedBall hy.2⟩
omit [NormedSpace ℝ E] in
theorem sublevelPatch_boundary_cases {r : E → ℝ} (hr : Continuous r)
    {R : ℝ} {x : E} (hx : x ∈ sublevelPatch r R)
    (hxi : x ∉ interior (sublevelPatch r R)) : r x = 0 ∨ ‖x‖ = R := by
  by_cases h : r x = 0
  · exact Or.inl h
  right
  by_contra hn
  have hnorm : ‖x‖ ≤ R := by simpa using hx.2
  exact hxi (mem_interior_sublevelPatch hr (lt_of_le_of_ne hx.1 h)
    (lt_of_le_of_ne hnorm hn))
omit [NormedSpace ℝ E] in
theorem eventually_in_sublevelPatch {r : E → ℝ} {R : ℝ} (hR : 0 < R) :
    ∀ᶠ y in 𝓝 (0 : E), r y < 0 → y ∈ sublevelPatch r R := by
  filter_upwards [ball_mem_nhds (0 : E) hR] with y hy
  exact fun hry ↦ ⟨hry.le, ball_subset_closedBall hy⟩
omit [NormedSpace ℝ E] in
theorem quadratic_barrier_patch_boundary {r f : E → ℝ} {R C D c : ℝ}
    (hr : Continuous r) (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hlevel : ∀ x ∈ sublevelPatch r R, r x = 0 → |f x| ≤ C * ‖x‖ ^ 2)
    (hsize : ∀ x ∈ sublevelPatch r R, |f x| ≤ D) :
    ∀ x ∈ sublevelPatch r R, x ∉ interior (sublevelPatch r R) →
      |f x| ≤ (C + D / R ^ 2) * ‖x‖ ^ 2 - c * r x := by
  intro x hx hxi
  have hrad : 0 < R ^ 2 := sq_pos_of_pos hR
  have hDC : 0 ≤ D / R ^ 2 := div_nonneg hD hrad.le
  have hrterm : c * r x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hx.1
  rcases sublevelPatch_boundary_cases hr hx hxi with hrx | hnorm
  · have h := hlevel x hx hrx
    have hm : C * ‖x‖ ^ 2 ≤ (C + D / R ^ 2) * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hDC) (sq_nonneg ‖x‖)
    exact (h.trans hm).trans (by linarith)
  · have h := hsize x hx
    have hcancel : (D / R ^ 2) * R ^ 2 = D := div_mul_cancel₀ _ hrad.ne'
    have hpos : 0 ≤ C * R ^ 2 := mul_nonneg hC hrad.le
    rw [hnorm]
    nlinarith
theorem moore_quadratic_estimate_on_patch {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {f r : CoordinateSpace n 4 → ℝ} {R C D F r₀ : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F) (hr₀ : 0 < r₀)
    (hf : ContDiff ℝ 2 f) (hr : ContDiff ℝ 2 r)
    (hA : ∀ x ∈ interior (sublevelPatch r R), (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hconvex : ∀ x ∈ interior (sublevelPatch r R),
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hL : ∀ x ∈ interior (sublevelPatch r R),
      |mooreLinearization A f x| ≤ F * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) 1)
    (hlevel : ∀ x ∈ sublevelPatch r R, r x = 0 → |f x| ≤ C * ‖x‖ ^ 2)
    (hsize : ∀ x ∈ sublevelPatch r R, |f x| ≤ D) :
    ∀ x ∈ sublevelPatch r R, |f x| ≤ (C + D / R ^ 2) * ‖x‖ ^ 2 -
      ((F + 8 * (C + D / R ^ 2)) / r₀) * r x := by
  have hM : 0 ≤ C + D / R ^ 2 := add_nonneg hC (div_nonneg hD (sq_nonneg _))
  apply moore_linearized_quadratic_barrier hn hF hM hr₀
    (isCompact_sublevelPatch hr.continuous R) hf hr hA hconvex hL
  exact quadratic_barrier_patch_boundary hr.continuous hR hC hD
    (div_nonneg (by positivity) hr₀.le) hlevel hsize
theorem boundary_mixed_hessian_on_patch {n : ℕ} (hn : 1 ≤ n)
    {A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {u r : CoordinateSpace n 4 → ℝ} {e v : CoordinateSpace n 4}
    {B : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4} {a R C D F r₀ : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F) (hr₀ : 0 < r₀)
    (hu : ContDiff ℝ 3 u) (hr : ContDiff ℝ 2 r) (hr0 : r 0 = 0)
    (hfactor : fderiv ℝ u 0 = a • fderiv ℝ r 0)
    (he : fderiv ℝ r 0 e = 0) (hBv : fderiv ℝ r 0 (B v) = 0)
    (hinward : fderiv ℝ r 0 v < 0)
    (hA : ∀ x ∈ interior (sublevelPatch r R), (OAI.LinearAlgebra.Moore.complexify (A x)).PosDef)
    (hconvex : ∀ x ∈ interior (sublevelPatch r R),
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).PosSemidef)
    (hL : ∀ x ∈ interior (sublevelPatch r R),
      |mooreLinearization A (affineDerivative u e B) x| ≤ F * OAI.LinearAlgebra.Moore.mooreDifferential n (A x) 1)
    (hlevel : ∀ x ∈ sublevelPatch r R, r x = 0 →
      |affineDerivative u e B x| ≤ C * ‖x‖ ^ 2)
    (hsize : ∀ x ∈ sublevelPatch r R, |affineDerivative u e B x| ≤ D) :
    |fderiv ℝ (fderiv ℝ u) 0 v e| ≤
      -((F + 8 * (C + D / R ^ 2)) / r₀) * fderiv ℝ r 0 v := by
  have hbound := moore_quadratic_estimate_on_patch hn hR hC hD hF hr₀
    (contDiff_affineDerivative hu (by norm_num) e B) hr hA hconvex hL hlevel hsize
  apply boundary_mixed_hessian_of_affine_barrier (hu.of_le (by norm_num))
    ((hr.differentiable (by norm_num)) 0) hr0 hfactor he hBv hinward
  filter_upwards [eventually_in_sublevelPatch (r := r) hR] with y hy
  exact fun hry ↦ hbound y (hy hry)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Translation ===
section
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
section Normed
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem second_fderiv_translation (f : E → F) (a x : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f (a + y))) x = fderiv ℝ (fderiv ℝ f) (a + x) := by
  have hD : fderiv ℝ (fun y ↦ f (a + y)) = fun y ↦ fderiv ℝ f (a + y) :=
    funext fun y ↦ fderiv_comp_add_left a
  rw [hD, fderiv_comp_add_left]
theorem affineDerivative_translation (f : E → ℝ) (a e x : E) (A : E →L[ℝ] E) :
    affineDerivative (fun y ↦ f (a + y)) e A x =
      affineDerivative f (e - A a) A (a + x) := by
  simp only [affineDerivative, fderiv_comp_add_left]
  have heq : e - A a + A (a + x) = e + A x := by rw [map_add]; abel
  rw [heq]
end Normed
theorem quaternionHessian_translation {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : CoordinateSpace n s → ℝ) (a x : CoordinateSpace n s) :
    quaternionHessian e (fun y ↦ f (a + y)) x = quaternionHessian e f (a + x) := by
  have heq : realHessian (fun y ↦ f (a + y)) x = realHessian f (a + x) := by
    apply Matrix.ext
    intro i j
    change fderiv ℝ (fderiv ℝ (fun y ↦ f (a + y))) x (coordinateVector i) (coordinateVector j) = _
    rw [second_fderiv_translation]
    rfl
  exact congrArg (OAI.Analysis.Calculus.Quaternion.hessianMap e) heq
theorem mooreLinearization_translation {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (f : CoordinateSpace n 4 → ℝ) (a x : CoordinateSpace n 4) :
    mooreLinearization (fun y ↦ A (a + y)) (fun y ↦ f (a + y)) x =
      mooreLinearization A f (a + x) := by
  simp only [mooreLinearization, quaternionHessian_translation]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Calculus ===
section
open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
omit [Fintype ι] in
theorem LatticePeriodic.comp {W X : Type*} {f : E → W} (hf : LatticePeriodic e b f)
    (g : W → X) : LatticePeriodic e b (fun x ↦ g (f x)) := by
  intro x l
  exact congrArg g (hf x l)
omit [Fintype ι] in
theorem LatticePeriodic.add {f g : E → ℝ} (hf : LatticePeriodic e b f)
    (hg : LatticePeriodic e b g) : LatticePeriodic e b (fun x ↦ f x + g x) := by
  intro x l
  exact congrArg₂ (· + ·) (hf x l) (hg x l)
omit [Fintype ι] in
theorem LatticePeriodic.smul {f : E → ℝ} (hf : LatticePeriodic e b f) (c : ℝ) :
    LatticePeriodic e b (fun x ↦ c • f x) := hf.comp (fun y ↦ c • y)
theorem lattice_translate_eq (e : E ≃L[ℝ] P × V) (x : E) (l : P) :
    e.symm ((e x).1 + l, (e x).2) = e.symm (l, 0) + x := by
  apply e.injective
  simp only [e.apply_symm_apply, map_add]
  exact Prod.ext (add_comm _ _) (zero_add _).symm
omit [Fintype ι] in
theorem LatticePeriodic.fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : LatticePeriodic e b f) : LatticePeriodic e b (_root_.fderiv ℝ f) := by
  intro x l
  let t : E := e.symm ((l : P), 0)
  have htranslate : (fun z ↦ f (t + z)) = f := by
    funext z
    rw [show t + z = e.symm ((e z).1 + (l : P), (e z).2) from
      (lattice_translate_eq e z (l : P)).symm]
    exact hf z l
  rw [lattice_translate_eq]
  change _root_.fderiv ℝ f (t + x) = _root_.fderiv ℝ f x
  calc
    _ = _root_.fderiv ℝ (fun z ↦ f (t + z)) x := (fderiv_comp_add_left t).symm
    _ = _ := by rw [htranslate]
omit [Fintype ι] in
theorem LatticePeriodic.quaternionHessian {n s : ℕ}
    {e : CoordinateSpace n s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {f : CoordinateSpace n s → ℝ} (hf : LatticePeriodic e b f)
    (slots : Fin s → Quaternion ℝ) :
    LatticePeriodic e b (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f) := by
  intro x l
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  rw [hf.fderiv.fderiv x l]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.Comparison ===
section
open Set Filter Module
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem quaternionHessian_gap_posDef_of_barrier {n : ℕ}
    {f g r : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    {ε : ℝ} (hε : 0 < ε) {x : CoordinateSpace n 4}
    (hrpos : (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) x) :
    (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x - quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef := by
  let F : CoordinateSpace n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
  have hF : ContDiff ℝ 2 F := (hf.add (hg.const_smul (-1 : ℝ))).add (hr.const_smul ε)
  have hN := OAI.LinearAlgebra.Moore.complexify_hessianMap_posSemidef OAI.Analysis.Calculus.Quaternion.fourSlots
    (realHessian_neg_posSemidef_of_localMax hF hmax)
  have hn : OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (-realHessian F x) = -quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots F x := by
    rw [← neg_one_smul ℝ (realHessian F x), OAI.Analysis.Calculus.Quaternion.hessianMap_smul]
    simp only [quaternionHessian, neg_one_smul]
  rw [hn] at hN
  have hHF : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots F x =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x + (-1 : ℝ) • quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x +
        ε • quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x := by
    dsimp only [F]
    rw [quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots (hf.add (hg.const_smul (-1 : ℝ))) hr,
      quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.fourSlots hf hg]
  have hgap : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x - quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x =
      -quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots F x + ε • quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x := by
    rw [hHF]
    simp only [neg_one_smul]
    abel
  rw [hgap, OAI.LinearAlgebra.Moore.complexify_add, OAI.LinearAlgebra.Moore.complexify_real_smul]
  exact Matrix.PosDef.posSemidef_add hN (hrpos.smul hε)
theorem quaternionic_dirichlet_comparison_representatives {n : ℕ} (hn : 1 ≤ n)
    {f g r : CoordinateSpace n 4 → ℝ} {K : Set (CoordinateSpace n 4)}
    (p : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0})
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hrp : ∀ x, r x ≤ 0 → r (p x) = r x)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hgp : ∀ x, r x ≤ 0 → g (p x) = g x)
    (hrpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x) ≤ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x - g x + ε * r x ≤ 0 := by
    let F : CoordinateSpace n 4 → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
    have hF : ContDiff ℝ 2 F := (hf.add (hg.const_smul (-1 : ℝ))).add (hr.const_smul ε)
    have hFp : ∀ z, r z ≤ 0 → F (p z) = F z := by
      intro z hz
      simp only [F, hfp z hz, hgp z hz, hrp z hz]
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ hF.continuous.continuousOn
    by_cases hyz : r y = 0
    · have hxy : F (p x) ≤ F y := hmax (hrep x hx)
      rw [hFp x hx] at hxy
      have hby := hbd y hyz
      dsimp only [F, smul_eq_mul] at hxy
      rw [hyz] at hxy
      linarith
    · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
      have hlocal := localMax_of_compact_representatives p hr.continuous hrep hFp hyneg hmax
      have hgap := quaternionHessian_gap_posDef_of_barrier hf hg hr hε (hrpos y hyneg) hlocal
      have hne : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y ≠ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y := by
        intro heq
        have hd := hgap.diag_pos (i := ((⟨0, by omega⟩ : Fin n), (0 : Fin 2)))
        have hr := (Complex.pos_iff.mp hd).1
        simp [heq, OAI.LinearAlgebra.Moore.complexify, OAI.LinearAlgebra.Moore.quaternionMatrix] at hr
      have hlt := OAI.LinearAlgebra.Moore.mooreDet_lt_of_posSemidef_difference
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)
        (hfpos y hyneg) hgap.posSemidef hne
      exact False.elim (not_lt_of_ge (hdet y hyneg) hlt)
  have ht : Tendsto (fun ε : ℝ ↦ f x - g x + ε * r x)
      (𝓝[>] 0) (𝓝 (f x - g x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x - g x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : f x - g x ≤ 0 :=
    le_of_tendsto ht (Filter.Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))
  exact sub_nonpos.mp hle
section Lattice
variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem quaternionic_dirichlet_comparison_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {f g r : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : LatticePeriodic e b r) (hfper : LatticePeriodic e b f)
    (hgper : LatticePeriodic e b g)
    (hrpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x) ≤ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  exact quaternionic_dirichlet_comparison_representatives hn (latticeRepresentative e b)
    (isCompact_latticeSublevelCell e b hC hr.continuous) inter_subset_right hf hg hr
    (fun x hx ↦ latticeRepresentative_mem_sublevelCell e b hrper hbounded hx)
    (fun x _ ↦ hrper.representative x) (fun x _ ↦ hfper.representative x)
    (fun x _ ↦ hgper.representative x) hrpos hfpos hdet hbd
theorem quaternionic_dirichlet_uniqueness_lattice {n : ℕ} (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {f g r : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : LatticePeriodic e b r) (hfper : LatticePeriodic e b f)
    (hgper : LatticePeriodic e b g)
    (hrpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hgpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x)).PosDef)
    (hdet : ∀ x, r x < 0 →
      OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) = OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x))
    (hbd : ∀ x, r x = 0 → f x = g x) : ∀ x, r x ≤ 0 → f x = g x := by
  intro x hx
  apply le_antisymm
  · exact quaternionic_dirichlet_comparison_lattice hn e b hC hf hg hr hbounded
      hrper hfper hgper hrpos hfpos (fun z hz ↦ (hdet z hz).ge)
      (fun z hz ↦ (hbd z hz).le) x hx
  · exact quaternionic_dirichlet_comparison_lattice hn e b hC hg hf hr hbounded
      hrper hgper hfper hrpos hgpos (fun z hz ↦ (hdet z hz).le)
      (fun z hz ↦ (hbd z hz).ge) x hx
end Lattice
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Contact ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem exists_support_point_of_small_tilt {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContinuousOn f K) {x₀ : E} (hx₀ : x₀ ∈ K)
    (_hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (_hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R)
    (l : E →L[ℝ] ℝ) (hl : ‖l‖ * R < -f x₀) :
    ∃ y ∈ interior K, ∀ z ∈ K, f y + l (z - y) ≤ f z := by
  let g : E → ℝ := fun x ↦ f x - l (x - x₀)
  have hg : ContinuousOn g K := hf.sub (l.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn ⟨x₀, hx₀⟩ hg
  have hyi : y ∈ interior K := by
    by_contra hyn
    have hb := hboundary y hy hyn
    have hmy : f y - l (y - x₀) ≤ f x₀ := by
      have h : g y ≤ g x₀ := hmin hx₀
      simpa only [g, sub_self, map_zero, sub_zero] using h
    have hly : l (y - x₀) ≤ ‖l‖ * R :=
      (le_abs_self _).trans ((l.le_opNorm (y - x₀)).trans
        (mul_le_mul_of_nonneg_left (hradius y hy) (norm_nonneg l)))
    linarith
  refine ⟨y, hyi, ?_⟩
  intro z hz
  have h : f y - l (y - x₀) ≤ f z - l (z - x₀) := hmin hz
  simp only [map_sub] at h ⊢
  linarith
theorem fderiv_eq_of_support {K : Set E} {f : E → ℝ} {y : E}
    (hy : y ∈ interior K) (hf : DifferentiableAt ℝ f y) (l : E →L[ℝ] ℝ)
    (hsupport : ∀ z ∈ K, f y + l (z - y) ≤ f z) : fderiv ℝ f y = l := by
  have hmin : IsLocalMin (fun z ↦ f z - l z) y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz
    have h := hsupport z hz
    rw [map_sub] at h
    linarith
  have hd := hf.hasFDerivAt.sub l.hasFDerivAt
  have hz : fderiv ℝ f y - l = 0 := hd.fderiv.symm.trans hmin.fderiv_eq_zero
  exact sub_eq_zero.mp hz
public def lowerContactSet (K : Set E) (f : E → ℝ) : Set E :=
  {y | y ∈ interior K ∧ ∀ z ∈ K, f y + fderiv ℝ f y (z - y) ≤ f z}
theorem hessian_nonneg_of_mem_lowerContactSet {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {y : E} (hy : y ∈ lowerContactSet K f) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) y v v := by
  let l := fderiv ℝ f y
  have hmax : IsLocalMax (fun z ↦ l z - f z) y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy.1] with z hz
    have h := hy.2 z hz
    change f y + l (z - y) ≤ f z at h
    rw [map_sub] at h
    linarith
  have hf₁ := hf.differentiable (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hD : fderiv ℝ (fun z ↦ l z - f z) = fun z ↦ l - fderiv ℝ f z := by
    funext z
    exact (l.hasFDerivAt.sub (hf₁ z).hasFDerivAt).fderiv
  have hD₂ : fderiv ℝ (fun z ↦ l - fderiv ℝ f z) y = -fderiv ℝ (fderiv ℝ f) y := by
    have hd : HasFDerivAt (fun z ↦ l - fderiv ℝ f z)
        (0 - fderiv ℝ (fderiv ℝ f) y) y :=
      (hasFDerivAt_const l y).sub (hf₂ y).hasFDerivAt
    simpa only [zero_sub] using hd.fderiv
  have h := OAI.Analysis.PDE.Dirichlet.hessian_nonpos_of_localMax (l.contDiff.sub hf) hmax v
  rw [hD, hD₂] at h
  simpa using h
theorem isClosed_supporting_tangent_set {K : Set E} {f : E → ℝ}
    (hf : Continuous f) (hDf : Continuous (fderiv ℝ f)) :
    IsClosed {y | ∀ z ∈ K, f y + fderiv ℝ f y (z - y) ≤ f z} := by
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro z
  apply isClosed_iInter
  intro _
  exact isClosed_le (hf.add (hDf.clm_apply (continuous_const.sub continuous_id))) continuous_const
theorem ball_subset_fderiv_image_lowerContactSet {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Differentiable ℝ f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    Metric.ball (0 : E →L[ℝ] ℝ) (-f x₀ / R) ⊆ fderiv ℝ f '' lowerContactSet K f := by
  intro l hl
  have hl' : ‖l‖ * R < -f x₀ := (lt_div_iff₀ hR).mp (by simpa using hl)
  obtain ⟨y, hy, hsupport⟩ := exists_support_point_of_small_tilt hK hf.continuous.continuousOn
    hx₀ hnegative hboundary hR hradius l hl'
  have heq := fderiv_eq_of_support hy (hf y) l hsupport
  exact ⟨y, ⟨hy, by simpa only [heq] using hsupport⟩, heq⟩
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.ContactMeasure ===
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [FiniteDimensional ℝ E] in
theorem measurableSet_lowerContactSet {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) : MeasurableSet (lowerContactSet K f) := by
  have hDf : Continuous (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous
  exact isOpen_interior.measurableSet.inter
    (isClosed_supporting_tangent_set hf.continuous hDf).measurableSet
omit [MeasurableSpace E] [BorelSpace E] in
theorem ball_subset_gradient_image_lowerContactSet {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Differentiable ℝ f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    Metric.ball (0 : E) (-f x₀ / R) ⊆ gradient f '' lowerContactSet K f := by
  intro v hv
  have hl : InnerProductSpace.toDual ℝ E v ∈ Metric.ball 0 (-f x₀ / R) := by
    simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hv
  obtain ⟨y, hy, heq⟩ := ball_subset_fderiv_image_lowerContactSet hK hf hx₀ hnegative
    hboundary hR hradius hl
  refine ⟨y, hy, ?_⟩
  simp only [gradient, heq, LinearIsometryEquiv.symm_apply_apply]
theorem contact_ball_measure_le_hessian_determinant
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    μ (Metric.ball (0 : E) (-f x₀ / R)) ≤
      ∫⁻ x in lowerContactSet K f, ENNReal.ofReal |(fderiv ℝ (gradient f) x).det| ∂μ := by
  have hgrad : Differentiable ℝ (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.differentiable.comp
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
  calc
    μ (Metric.ball (0 : E) (-f x₀ / R)) ≤ μ (gradient f '' lowerContactSet K f) :=
      measure_mono (ball_subset_gradient_image_lowerContactSet hK
        (hf.differentiable (by norm_num)) hx₀ hnegative hboundary hR hradius)
    _ ≤ _ := addHaar_image_le_lintegral_abs_det_fderiv μ (measurableSet_lowerContactSet hf)
      (fun x _ ↦ (hgrad x).hasFDerivAt.hasFDerivWithinAt)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Determinant ===
section
open Matrix
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
theorem abs_det_le_trace_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    |A.det| ≤ A.trace ^ Fintype.card ι := by
  rw [abs_of_nonneg hA.det_nonneg, hA.isHermitian.det_eq_prod_eigenvalues,
    hA.isHermitian.trace_eq_sum_eigenvalues]
  calc
    ∏ i, hA.isHermitian.eigenvalues i ≤
        ∏ _i : ι, ∑ j, hA.isHermitian.eigenvalues j := by
      apply Finset.prod_le_prod
      · intro i _
        exact hA.eigenvalues_nonneg i
      · intro i _
        exact Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)
    _ = _ := by simp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem abs_det_le_trace_pow_operator (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsPositive) :
    |A.det| ≤ (LinearMap.trace ℝ E A.toLinearMap) ^ Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have hM := (LinearMap.posSemidef_toMatrix_iff b).mpr hA
  have h := abs_det_le_trace_pow hM
  simpa only [LinearMap.det_toMatrix, ← LinearMap.trace_eq_matrix_trace,
    Fintype.card_fin] using h
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.HessianTrace ===
section
open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem inner_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v w : E) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = fderiv ℝ (fderiv ℝ f) x v w := by
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hd : fderiv ℝ (gradient f) x =
      (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    exact ((toDual ℝ E).symm.hasFDerivAt.comp x (hf₂ x).hasFDerivAt).fderiv
  rw [hd]
  change ((toDual ℝ E) ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x v))) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]
theorem fderiv_gradient_isSymmetric {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    (fderiv ℝ (gradient f) x).toLinearMap.IsSymmetric := by
  intro v w
  change inner ℝ (fderiv ℝ (gradient f) x v) w = inner ℝ v (fderiv ℝ (gradient f) x w)
  rw [real_inner_comm (fderiv ℝ (gradient f) x w) v,
    inner_fderiv_gradient hf, inner_fderiv_gradient hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w
theorem fderiv_gradient_isPositive_of_contact {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {x : E} (hx : x ∈ lowerContactSet K f) :
    (fderiv ℝ (gradient f) x).toLinearMap.IsPositive := by
  refine ⟨fderiv_gradient_isSymmetric hf x, ?_⟩
  intro v
  change 0 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v
  rw [inner_fderiv_gradient hf]
  exact hessian_nonneg_of_mem_lowerContactSet hf hx v
theorem trace_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (gradient f) x).toLinearMap = Laplacian.laplacian f x := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]
  change inner ℝ (fderiv ℝ (gradient f) x (b i)) (b i) = _
  rw [inner_fderiv_gradient hf]
  simp [iteratedFDeriv_two_apply]
theorem abs_det_fderiv_gradient_le_laplacian_pow {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {x : E} (hx : x ∈ lowerContactSet K f) :
    |(fderiv ℝ (gradient f) x).det| ≤ Laplacian.laplacian f x ^ Module.finrank ℝ E := by
  have h := abs_det_le_trace_pow_operator _ (fderiv_gradient_isPositive_of_contact hf hx)
  rwa [trace_fderiv_gradient hf] at h
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.TraceCoercivity ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem trace_comp_lower_of_positive (A H : E →L[ℝ] E)
    (hH : H.toLinearMap.IsPositive) {lam : ℝ}
    (hA : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A v)) :
    lam * LinearMap.trace ℝ E H.toLinearMap ≤
      LinearMap.trace ℝ E (A.comp H).toLinearMap := by
  let b := hH.isSymmetric.eigenvectorBasis rfl
  let e := hH.isSymmetric.eigenvalues rfl
  have he (i : Fin (Module.finrank ℝ E)) : 0 ≤ e i := by
    exact eigenvalue_nonneg_of_nonneg (hH.isSymmetric.hasEigenvalue_eigenvalues rfl i)
      hH.re_inner_nonneg_right
  have hHb (i : Fin (Module.finrank ℝ E)) : H (b i) = e i • b i :=
    hH.isSymmetric.apply_eigenvectorBasis rfl i
  rw [hH.isSymmetric.trace_eq_sum_eigenvalues rfl, LinearMap.trace_eq_sum_inner _ b]
  change lam * (∑ i, e i) ≤ ∑ i, inner ℝ (b i) (A (H (b i)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change lam * e i ≤ inner ℝ (b i) (A (H (b i)))
  rw [hHb, map_smul, real_inner_smul_right]
  have ha : lam ≤ inner ℝ (b i) (A (b i)) := by
    simpa only [b.orthonormal.norm_eq_one i, one_pow, mul_one] using hA (b i)
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left ha (he i)
public def ellipticTrace (A : E → E →L[ℝ] E) (f : E → ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E ((A x).comp (fderiv ℝ (gradient f) x)).toLinearMap
theorem laplacian_le_ellipticTrace_div_of_contact {K : Set E}
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (A : E → E →L[ℝ] E)
    {x : E} (hx : x ∈ lowerContactSet K f) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) :
    Laplacian.laplacian f x ≤ ellipticTrace A f x / lam := by
  have h := trace_comp_lower_of_positive (A x) (fderiv ℝ (gradient f) x)
    (fderiv_gradient_isPositive_of_contact hf hx) hA
  rw [trace_fderiv_gradient hf] at h
  exact (le_div_iff₀ hlam).mpr (by simpa only [ellipticTrace, mul_comm] using h)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.LinearCalculus ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem differentiable_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (gradient f) :=
  (toDual ℝ E).symm.differentiable.comp
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
theorem gradient_const_sub {f : E → ℝ} (hf : Differentiable ℝ f) (c : ℝ) (x : E) :
    gradient (fun y ↦ c - f y) x = -gradient f x := by
  simp only [gradient, ((hf x).hasFDerivAt.const_sub c).fderiv, map_neg]
theorem ellipticTrace_const_sub (A : E → E →L[ℝ] E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (c : ℝ) (x : E) :
    ellipticTrace A (fun y ↦ c - f y) x = -ellipticTrace A f x := by
  have hg : gradient (fun y ↦ c - f y) = fun y ↦ -gradient f y :=
    funext (gradient_const_sub (hf.differentiable (by norm_num)) c)
  have hD : fderiv ℝ (gradient (fun y ↦ c - f y)) x = -fderiv ℝ (gradient f) x := by
    rw [hg]
    exact ((differentiable_gradient hf x).hasFDerivAt.neg).fderiv
  unfold ellipticTrace
  rw [hD, ContinuousLinearMap.comp_neg, ContinuousLinearMap.toLinearMap_neg, map_neg]
theorem gradient_add_smul {f g : E → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (c : ℝ) (x : E) :
    gradient (fun y ↦ f y + c • g y) x = gradient f x + c • gradient g x := by
  have hD : fderiv ℝ (fun y ↦ f y + c • g y) x =
      fderiv ℝ f x + c • fderiv ℝ g x :=
    ((hf x).hasFDerivAt.add ((hg x).hasFDerivAt.const_smul c)).fderiv
  simp only [gradient, hD, map_add, map_smul]
theorem ellipticTrace_add_smul (A : E → E →L[ℝ] E) {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (c : ℝ) (x : E) :
    ellipticTrace A (fun y ↦ f y + c • g y) x =
      ellipticTrace A f x + c * ellipticTrace A g x := by
  have hgrad : gradient (fun y ↦ f y + c • g y) =
      fun y ↦ gradient f y + c • gradient g y :=
    funext (gradient_add_smul (hf.differentiable (by norm_num))
      (hg.differentiable (by norm_num)) c)
  have hD : fderiv ℝ (gradient (fun y ↦ f y + c • g y)) x =
      fderiv ℝ (gradient f) x + c • fderiv ℝ (gradient g) x := by
    rw [hgrad]
    exact ((differentiable_gradient hf x).hasFDerivAt.add
      ((differentiable_gradient hg x).hasFDerivAt.const_smul c)).fderiv
  unfold ellipticTrace
  rw [hD, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul]
  rfl
theorem trace_le_of_quadratic_upper (A : E →L[ℝ] E) {L : ℝ}
    (hA : ∀ v : E, inner ℝ v (A v) ≤ L * ‖v‖ ^ 2) :
    LinearMap.trace ℝ E A.toLinearMap ≤ L * Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc
    ∑ i, inner ℝ (b i) (A (b i)) ≤ ∑ _i : Fin (Module.finrank ℝ E), L := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [b.orthonormal.norm_eq_one i, one_pow, mul_one] using hA (b i)
    _ = _ := by simp [mul_comm]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Scaling ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def rescalePoint (z : E) (r : ℝ) (x : E) : E := z + r • x
omit [FiniteDimensional ℝ E] in
theorem rescalePoint_contDiff (z : E) (r : ℝ) :
    ContDiff ℝ ⊤ (rescalePoint z r) := contDiff_const.add (contDiff_id.const_smul r)
omit [FiniteDimensional ℝ E] in
theorem hasFDerivAt_rescalePoint (z : E) (r : ℝ) (x : E) :
    HasFDerivAt (rescalePoint z r) (r • ContinuousLinearMap.id ℝ E) x := by
  change HasFDerivAt (fun y : E ↦ z + r • y) _ x
  have h : HasFDerivAt (fun y : E ↦ z + r • y)
      (0 + r • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_const z x).add ((hasFDerivAt_id x).const_smul r)
  simpa only [zero_add] using h
theorem gradient_rescalePoint {f : E → ℝ} (hf : Differentiable ℝ f)
    (z : E) (r : ℝ) (x : E) :
    gradient (fun y ↦ f (rescalePoint z r y)) x = r • gradient f (rescalePoint z r x) := by
  have hd : fderiv ℝ (fun y ↦ f (rescalePoint z r y)) x =
      (fderiv ℝ f (rescalePoint z r x)).comp (r • ContinuousLinearMap.id ℝ E) :=
    ((hf (rescalePoint z r x)).hasFDerivAt.comp x (hasFDerivAt_rescalePoint z r x)).fderiv
  have heq : (fderiv ℝ f (rescalePoint z r x)).comp (r • ContinuousLinearMap.id ℝ E) =
      r • fderiv ℝ f (rescalePoint z r x) := by
    ext v
    simp
  rw [gradient, hd, heq, map_smul]
  rfl
theorem fderiv_gradient_rescalePoint {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (z : E) (r : ℝ) (x : E) :
    fderiv ℝ (gradient (fun y ↦ f (rescalePoint z r y))) x =
      r ^ 2 • fderiv ℝ (gradient f) (rescalePoint z r x) := by
  have hg : gradient (fun y ↦ f (rescalePoint z r y)) =
      fun y ↦ r • gradient f (rescalePoint z r y) :=
    funext (gradient_rescalePoint (hf.differentiable (by norm_num)) z r)
  have hd : HasFDerivAt (fun y ↦ r • gradient f (rescalePoint z r y))
      (r • (fderiv ℝ (gradient f) (rescalePoint z r x)).comp
        (r • ContinuousLinearMap.id ℝ E)) x :=
    (((differentiable_gradient hf (rescalePoint z r x)).hasFDerivAt.comp x
      (hasFDerivAt_rescalePoint z r x)).const_smul r)
  rw [hg, hd.fderiv]
  ext v
  simp [smul_smul, pow_two]
theorem ellipticTrace_rescalePoint (A : E → E →L[ℝ] E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (z : E) (r : ℝ) (x : E) :
    ellipticTrace (fun y ↦ A (rescalePoint z r y)) (fun y ↦ f (rescalePoint z r y)) x =
      r ^ 2 * ellipticTrace A f (rescalePoint z r x) := by
  unfold ellipticTrace
  rw [fderiv_gradient_rescalePoint hf, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_smul, map_smul]
  rfl
theorem ellipticTrace_zero (A : E → E →L[ℝ] E) (x : E) :
    ellipticTrace A (fun _ ↦ 0) x = 0 := by
  simp [ellipticTrace]
theorem ellipticTrace_smul (A : E → E →L[ℝ] E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (c : ℝ) (x : E) :
    ellipticTrace A (fun y ↦ c • f y) x = c * ellipticTrace A f x := by
  simpa only [zero_add, ellipticTrace_zero] using
    (ellipticTrace_add_smul A (f := fun _ ↦ 0) contDiff_const hf c x)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Quadratic ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem gradient_norm_sq (x : E) : gradient (fun y : E ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  rw [gradient, (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]
  change (toDual ℝ E).symm ((2 : ℕ) • (toDual ℝ E) x) = _
  rw [map_nsmul, LinearIsometryEquiv.symm_apply_apply]
  simp only [two_smul]
omit [FiniteDimensional ℝ E] in
theorem norm_sq_sub_contDiff (z : E) : ContDiff ℝ ⊤ (fun y : E ↦ ‖y - z‖ ^ 2) :=
  (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
theorem gradient_norm_sq_sub (z x : E) :
    gradient (fun y : E ↦ ‖y - z‖ ^ 2) x = (2 : ℝ) • (x - z) := by
  have hd : Differentiable ℝ (fun y : E ↦ ‖y‖ ^ 2) :=
    (contDiff_norm_sq ℝ : ContDiff ℝ ⊤ (fun y : E ↦ ‖y‖ ^ 2)).differentiable (by simp)
  have h := gradient_rescalePoint hd (-z) 1 x
  simpa only [rescalePoint, one_smul, gradient_norm_sq, sub_eq_add_neg, add_comm] using h
theorem fderiv_gradient_norm_sq_sub (z x : E) :
    fderiv ℝ (gradient (fun y : E ↦ ‖y - z‖ ^ 2)) x =
      (2 : ℝ) • ContinuousLinearMap.id ℝ E := by
  have hg : gradient (fun y : E ↦ ‖y - z‖ ^ 2) = fun y ↦ (2 : ℝ) • (y - z) :=
    funext (gradient_norm_sq_sub z)
  rw [hg]
  exact (((hasFDerivAt_id x).sub_const z).const_smul (2 : ℝ)).fderiv
theorem ellipticTrace_norm_sq_sub (A : E → E →L[ℝ] E) (z x : E) :
    ellipticTrace A (fun y : E ↦ ‖y - z‖ ^ 2) x =
      2 * LinearMap.trace ℝ E (A x).toLinearMap := by
  rw [ellipticTrace, fderiv_gradient_norm_sq_sub]
  have he : (A x).comp ((2 : ℝ) • ContinuousLinearMap.id ℝ E) = (2 : ℝ) • A x := by
    ext v
    simp
  rw [he, ContinuousLinearMap.toLinearMap_smul, map_smul]
  rfl
public def quadraticBarrier (z : E) (R : ℝ) (x : E) : ℝ := R ^ 2 - ‖x - z‖ ^ 2
omit [FiniteDimensional ℝ E] in
theorem quadraticBarrier_contDiff (z : E) (R : ℝ) :
    ContDiff ℝ ⊤ (quadraticBarrier z R) := contDiff_const.sub (norm_sq_sub_contDiff z)
theorem ellipticTrace_quadraticBarrier (A : E → E →L[ℝ] E) (z x : E) (R : ℝ) :
    ellipticTrace A (quadraticBarrier z R) x =
      -2 * LinearMap.trace ℝ E (A x).toLinearMap := by
  change ellipticTrace A (fun y ↦ R ^ 2 - ‖y - z‖ ^ 2) x = _
  rw [ellipticTrace_const_sub A ((norm_sq_sub_contDiff z).of_le (by simp)),
    ellipticTrace_norm_sq_sub]
  ring
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem quadraticBarrier_nonneg {z x : E} {R : ℝ} (hR : 0 ≤ R)
    (hx : x ∈ Metric.closedBall z R) : 0 ≤ quadraticBarrier z R x := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  dsimp [quadraticBarrier]
  nlinarith [norm_nonneg (x - z)]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem quadraticBarrier_le (z x : E) (R : ℝ) : quadraticBarrier z R x ≤ R ^ 2 := by
  dsimp [quadraticBarrier]
  nlinarith [sq_nonneg ‖x - z‖]
theorem trace_ge_of_quadratic_lower (A : E →L[ℝ] E) {lam : ℝ}
    (hA : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A v)) :
    lam * Module.finrank ℝ E ≤ LinearMap.trace ℝ E A.toLinearMap := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc
    lam * Module.finrank ℝ E = ∑ _i : Fin (Module.finrank ℝ E), lam := by simp [mul_comm]
    _ ≤ ∑ i, inner ℝ (b i) (A (b i)) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [b.orthonormal.norm_eq_one i, one_pow, mul_one] using hA (b i)
theorem ellipticTrace_quadratic_correction (A : E → E →L[ℝ] E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) (z x : E) (R : ℝ) {lam K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hLu : ellipticTrace A u x ≤ 2 * K * lam * Module.finrank ℝ E) :
    ellipticTrace A (fun y ↦ u y + K • quadraticBarrier z R y) x ≤ 0 := by
  rw [ellipticTrace_add_smul A hu ((quadraticBarrier_contDiff z R).of_le (by simp)),
    ellipticTrace_quadraticBarrier]
  have htr := mul_le_mul_of_nonneg_left (trace_ge_of_quadratic_lower (A x) hA) hK
  nlinarith
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Comparison ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem ellipticTrace_nonpos_of_localMax
    (A : E → E →L[ℝ] E) {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x : E}
    (hmax : IsLocalMax f x) (hA : ∀ v : E, 0 ≤ inner ℝ v (A x v)) :
    ellipticTrace A f x ≤ 0 := by
  have hH : (-fderiv ℝ (gradient f) x).toLinearMap.IsPositive := by
    constructor
    · intro v w
      change inner ℝ (-(fderiv ℝ (gradient f) x v)) w = inner ℝ v (-(fderiv ℝ (gradient f) x w))
      rw [inner_neg_left, inner_neg_right]
      exact congrArg (fun t : ℝ => -t) (fderiv_gradient_isSymmetric hf x v w)
    · intro v
      change 0 ≤ inner ℝ (-(fderiv ℝ (gradient f) x v)) v
      rw [inner_neg_left, inner_fderiv_gradient hf]
      exact neg_nonneg.mpr (OAI.Analysis.PDE.Dirichlet.hessian_nonpos_of_localMax hf hmax v)
  have ht := trace_comp_lower_of_positive (A x) (-fderiv ℝ (gradient f) x) hH
    (lam := 0) (fun v => by simpa using hA v)
  simpa only [zero_mul, ContinuousLinearMap.comp_neg, ContinuousLinearMap.toLinearMap_neg,
    map_neg, neg_nonneg, ellipticTrace] using ht
theorem ellipticTrace_strict_maximum
    (A : E → E →L[ℝ] E) {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hA : ∀ x ∈ interior K, ∀ v : E, 0 ≤ inner ℝ v (A x v))
    (hL : ∀ x ∈ interior K, 0 < ellipticTrace A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hf.continuous.continuousOn
  by_cases hyi : y ∈ interior K
  · exact False.elim ((not_lt_of_ge (ellipticTrace_nonpos_of_localMax A hf
      (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hyi)) (hA y hyi))) (hL y hyi))
  · exact (hmax hx).trans (hbd y hy hyi)
theorem ellipticTrace_maximum
    (A : E → E →L[ℝ] E) {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hA : ∀ x ∈ interior K, ∀ v : E, 0 ≤ inner ℝ v (A x v))
    (htrace : ∀ x ∈ interior K, 0 < LinearMap.trace ℝ E (A x).toLinearMap)
    (hL : ∀ x ∈ interior K, 0 ≤ ellipticTrace A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ M) : ∀ x ∈ K, f x ≤ M := by
  intro x hx
  let b := fun y : E => ‖y‖ ^ 2
  have hb : ContDiff ℝ 2 b := contDiff_norm_sq ℝ
  obtain ⟨z, hz, hbmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hb.continuous.continuousOn
  have hbL (y : E) : ellipticTrace A b y = 2 * LinearMap.trace ℝ E (A y).toLinearMap := by
    simpa only [sub_zero] using ellipticTrace_norm_sq_sub A (0 : E) y
  have hε (ε : ℝ) (hε : 0 < ε) : f x + ε * b x ≤ M + ε * b z := by
    apply ellipticTrace_strict_maximum A hK (hf.add (hb.const_smul ε)) hA _ _ x hx
    · intro y hy
      rw [ellipticTrace_add_smul A hf hb, hbL]
      exact add_pos_of_nonneg_of_pos (hL y hy) (mul_pos hε (mul_pos (by norm_num) (htrace y hy)))
    · intro y hy hyi
      exact add_le_add (hbd y hy hyi) (mul_le_mul_of_nonneg_left (hbmax hy) hε.le)
  have ht : Tendsto (fun ε : ℝ => f x + ε * b x - (M + ε * b z))
      (𝓝[>] 0) (𝓝 (f x - M)) := by
    have hc : Continuous (fun ε : ℝ => f x + ε * b x - (M + ε * b z)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, f x + ε * b x - (M + ε * b z) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hpos
    exact sub_nonpos.mpr (hε ε hpos)
  exact sub_nonpos.mp (le_of_tendsto ht he)
theorem ellipticTrace_comparison
    (A : E → E →L[ℝ] E) {K : Set E} (hK : IsCompact K)
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hA : ∀ x ∈ interior K, ∀ v : E, 0 ≤ inner ℝ v (A x v))
    (htrace : ∀ x ∈ interior K, 0 < LinearMap.trace ℝ E (A x).toLinearMap)
    (hL : ∀ x ∈ interior K, ellipticTrace A g x ≤ ellipticTrace A f x)
    (hbd : ∀ x ∈ K, x ∉ interior K → f x ≤ g x) : ∀ x ∈ K, f x ≤ g x := by
  have hh := ellipticTrace_maximum A hK (hf.add (hg.const_smul (-1 : ℝ)))
    (M := 0) hA htrace (fun x hx => ?_) (fun x hx hxi => ?_)
  · intro x hx
    simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_nonpos] using hh x hx
  · rw [ellipticTrace_add_smul A hf hg]
    linarith [hL x hx]
  · simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_nonpos] using hbd x hx hxi
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Gaussian ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def radialGaussian (a : ℝ) (x : E) : ℝ := Real.exp (-a * ‖x‖ ^ 2)
omit [FiniteDimensional ℝ E] in
theorem radialGaussian_contDiff (a : ℝ) : ContDiff ℝ ⊤ (radialGaussian (E := E) a) := by
  exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem radialGaussian_pos (a : ℝ) (x : E) : 0 < radialGaussian a x := Real.exp_pos _
omit [FiniteDimensional ℝ E] in
theorem hasFDerivAt_radialGaussian (a : ℝ) (x : E) :
    HasFDerivAt (radialGaussian a) ((-2 * a * radialGaussian a x) • innerSL ℝ x) x := by
  have h : HasFDerivAt (radialGaussian a)
      (radialGaussian a x • (-a • ((2 : ℕ) • innerSL ℝ x))) x :=
    (Real.hasDerivAt_exp (-a * ‖x‖ ^ 2)).comp_hasFDerivAt x
      (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (-a))
  have heq : radialGaussian a x • (-a • ((2 : ℕ) • innerSL ℝ x)) =
      (-2 * a * radialGaussian a x) • innerSL ℝ x := by
    ext v
    simp only [smul_apply, smul_eq_mul, two_smul, add_apply]
    ring
  rwa [heq] at h
theorem gradient_radialGaussian (a : ℝ) (x : E) :
    gradient (radialGaussian a) x = (-2 * a * radialGaussian a x) • x := by
  rw [gradient, (hasFDerivAt_radialGaussian a x).fderiv]
  change (toDual ℝ E).symm ((-2 * a * radialGaussian a x) • (toDual ℝ E) x) = _
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply]
theorem fderiv_gradient_radialGaussian (a : ℝ) (x : E) :
    fderiv ℝ (gradient (radialGaussian a)) x =
      (-2 * a * radialGaussian a x) • ContinuousLinearMap.id ℝ E +
        (4 * a ^ 2 * radialGaussian a x) • rankOne ℝ x x := by
  have hgrad : gradient (radialGaussian (E := E) a) =
      fun y ↦ (-2 * a * radialGaussian a y) • y := funext (gradient_radialGaussian a)
  rw [hgrad]
  have h : HasFDerivAt (fun y : E ↦ (-2 * a * radialGaussian a y) • y)
      ((-2 * a * radialGaussian a x) • ContinuousLinearMap.id ℝ E +
        ((-2 * a) • ((-2 * a * radialGaussian a x) • innerSL ℝ x)).smulRight x) x :=
    ((hasFDerivAt_radialGaussian a x).const_mul (-2 * a)).smul (hasFDerivAt_id x)
  rw [h.fderiv]
  ext v
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, rankOne_apply, smul_smul, smul_eq_mul]
  congr 2; ring
theorem trace_comp_scalar_id_rankOne (A : E →L[ℝ] E) (x : E) (c d : ℝ) :
    LinearMap.trace ℝ E (A.comp
      (c • ContinuousLinearMap.id ℝ E + d • rankOne ℝ x x)).toLinearMap =
      c * LinearMap.trace ℝ E A.toLinearMap + d * inner ℝ x (A x) := by
  have hop : A.comp (c • ContinuousLinearMap.id ℝ E + d • rankOne ℝ x x) =
      c • A + d • rankOne ℝ (A x) x := by
    ext v
    simp [ContinuousLinearMap.comp_apply, rankOne_apply]
  rw [hop]
  change LinearMap.trace ℝ E
    (c • A.toLinearMap + d • (rankOne ℝ (A x) x).toLinearMap) = _
  rw [map_add, map_smul, map_smul, trace_rankOne]
  rfl
theorem ellipticTrace_radialGaussian (A : E → E →L[ℝ] E) (a : ℝ) (x : E) :
    ellipticTrace A (radialGaussian a) x =
      2 * a * radialGaussian a x *
        (2 * a * inner ℝ x (A x x) - LinearMap.trace ℝ E (A x).toLinearMap) := by
  rw [ellipticTrace, fderiv_gradient_radialGaussian, trace_comp_scalar_id_rankOne]
  ring
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.GaussianBarrier ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def gaussianBarrier (a R : ℝ) (x : E) : ℝ := Real.exp (-a * R ^ 2) - radialGaussian a x
omit [FiniteDimensional ℝ E] in
theorem gaussianBarrier_contDiff (a R : ℝ) :
    ContDiff ℝ ⊤ (gaussianBarrier (E := E) a R) :=
  contDiff_const.sub (radialGaussian_contDiff a)
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem gaussianBarrier_zero (a R : ℝ) {x : E} (hx : ‖x‖ = R) :
    gaussianBarrier a R x = 0 := by simp [gaussianBarrier, radialGaussian, hx]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem radialGaussian_le_one {a : ℝ} (ha : 0 ≤ a) (x : E) :
    radialGaussian a x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _)
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem gaussianBarrier_lower {a : ℝ} (ha : 0 ≤ a) (R : ℝ) (x : E) :
    -1 ≤ gaussianBarrier a R x := by
  have h := radialGaussian_le_one ha x
  have hpos := Real.exp_pos (-a * R ^ 2)
  dsimp [gaussianBarrier]
  linarith
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem gaussianBarrier_inner_gap {a r R : ℝ} (ha : 0 < a)
    (hr : 0 ≤ r) (hrR : r < R) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ x : E, ‖x‖ ≤ r → gaussianBarrier a R x ≤ -eta := by
  refine ⟨Real.exp (-a * r ^ 2) - Real.exp (-a * R ^ 2), ?_, ?_⟩
  · apply sub_pos.mpr
    apply Real.exp_lt_exp.mpr
    have hs : r ^ 2 < R ^ 2 := by nlinarith
    nlinarith
  · intro x hx
    have hs : ‖x‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg x]
    have he : Real.exp (-a * r ^ 2) ≤ radialGaussian a x := by
      apply Real.exp_le_exp.mpr
      nlinarith
    dsimp [gaussianBarrier]
    linarith
theorem ellipticTrace_gaussianBarrier (A : E → E →L[ℝ] E) (a R : ℝ) (x : E) :
    ellipticTrace A (gaussianBarrier a R) x =
      2 * a * radialGaussian a x *
        (LinearMap.trace ℝ E (A x).toLinearMap - 2 * a * inner ℝ x (A x x)) := by
  change ellipticTrace A (fun y ↦ Real.exp (-a * R ^ 2) - radialGaussian a y) x = _
  rw [ellipticTrace_const_sub A ((radialGaussian_contDiff a).of_le (by simp)),
    ellipticTrace_radialGaussian]
  ring
theorem ellipticTrace_gaussianBarrier_nonpos
    (A : E → E →L[ℝ] E) {a lam L r : ℝ} (R : ℝ) (ha : 0 ≤ a) (hlam : 0 ≤ lam)
    (hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * r ^ 2)
    (x : E) (hx : r ^ 2 ≤ ‖x‖ ^ 2)
    (hlo : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ v : E, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) :
    ellipticTrace A (gaussianBarrier a R) x ≤ 0 := by
  rw [ellipticTrace_gaussianBarrier]
  apply mul_nonpos_of_nonneg_of_nonpos
  · exact mul_nonneg (by positivity) (radialGaussian_pos a x).le
  · have htr := trace_le_of_quadratic_upper (A x) hhi
    have hq := mul_le_mul_of_nonneg_left (hlo x) (show 0 ≤ 2 * a by positivity)
    have hr := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2 * a * lam by positivity)
    nlinarith
theorem ellipticTrace_gaussianBarrier_upper
    (A : E → E →L[ℝ] E) {a lam L : ℝ} (R : ℝ) (ha : 0 ≤ a) (hlam : 0 ≤ lam)
    (hL : 0 ≤ L) (x : E)
    (hlo : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ v : E, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) :
    ellipticTrace A (gaussianBarrier a R) x ≤ 2 * a * (L * Module.finrank ℝ E) := by
  rw [ellipticTrace_gaussianBarrier]
  have htr := trace_le_of_quadratic_upper (A x) hhi
  have hq : 0 ≤ inner ℝ x (A x x) :=
    (mul_nonneg hlam (sq_nonneg _)).trans (hlo x)
  have hterm : LinearMap.trace ℝ E (A x).toLinearMap - 2 * a * inner ℝ x (A x x) ≤
      L * Module.finrank ℝ E := by nlinarith
  calc
    _ ≤ (2 * a * radialGaussian a x) * (L * Module.finrank ℝ E) :=
      mul_le_mul_of_nonneg_left hterm
        (mul_nonneg (by positivity) (radialGaussian_pos a x).le)
    _ ≤ _ := by
      have hg := mul_le_mul_of_nonneg_left (radialGaussian_le_one ha x)
        (show 0 ≤ (2 * a) * (L * (Module.finrank ℝ E : ℝ)) by positivity)
      nlinarith only [hg]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.GaussianHopf ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
public def hopfBarrier (a R l k : ℝ) (x : E) : ℝ :=
  (-l) • gaussianBarrier a R x + (-k) • quadraticBarrier 0 R x
omit [FiniteDimensional ℝ E] in
theorem hopfBarrier_contDiff (a R l k : ℝ) : ContDiff ℝ 2 (hopfBarrier (E := E) a R l k) :=
  ((gaussianBarrier_contDiff a R).of_le (by simp)).const_smul (-l) |>.add
    (((quadraticBarrier_contDiff 0 R).of_le (by simp)).const_smul (-k))
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem hopfBarrier_zero (a R l k : ℝ) {x : E} (hx : ‖x‖ = R) :
    hopfBarrier a R l k x = 0 := by
  simp [hopfBarrier, gaussianBarrier_zero a R hx, quadraticBarrier, hx]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem hopfBarrier_le_level {a R l k : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hl : 0 ≤ l) (hk : 0 ≤ k) {x : E} (hx : ‖x‖ ≤ R) : hopfBarrier a R l k x ≤ l := by
  have hg := mul_le_mul_of_nonneg_left (gaussianBarrier_lower ha R x) hl
  have hq := mul_nonneg hk (quadraticBarrier_nonneg hR
    (show x ∈ Metric.closedBall (0 : E) R by simpa using hx))
  dsimp only [hopfBarrier, smul_eq_mul]
  linarith
theorem ellipticTrace_hopfBarrier (A : E → E →L[ℝ] E) (a R l k : ℝ) (x : E) :
    ellipticTrace A (hopfBarrier a R l k) x =
      -l * ellipticTrace A (gaussianBarrier a R) x +
        2 * k * LinearMap.trace ℝ E (A x).toLinearMap := by
  unfold hopfBarrier
  rw [ellipticTrace_add_smul A
    (((gaussianBarrier_contDiff a R).of_le (by simp)).const_smul (-l))
    ((quadraticBarrier_contDiff 0 R).of_le (by simp)),
    ellipticTrace_smul A ((gaussianBarrier_contDiff a R).of_le (by simp)),
    ellipticTrace_quadraticBarrier]
  ring
theorem hopfBarrier_subsolution (A : E → E →L[ℝ] E)
    {a R l k lam L r : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hk : 0 ≤ k) (hlam : 0 ≤ lam)
    (hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * r ^ 2)
    (x : E) (hx : r ^ 2 ≤ ‖x‖ ^ 2)
    (hlo : ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ v : E, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) :
    2 * k * lam * Module.finrank ℝ E ≤ ellipticTrace A (hopfBarrier a R l k) x := by
  rw [ellipticTrace_hopfBarrier]
  have hg := ellipticTrace_gaussianBarrier_nonpos A R ha hlam hscale x hx hlo hhi
  have ht := mul_le_mul_of_nonneg_left (trace_ge_of_quadratic_lower (A x) hlo)
    (show 0 ≤ 2 * k by positivity)
  have hp : 0 ≤ -l * ellipticTrace A (gaussianBarrier a R) x := mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr hl) hg
  nlinarith only [ht, hp]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem hopfBarrier_gap_lower {a R l k : ℝ} (hl : 0 ≤ l) (x : E) :
    (l * a * Real.exp (-a * R ^ 2) - k) * (R ^ 2 - ‖x‖ ^ 2) ≤ hopfBarrier a R l k x := by
  have he : Real.exp (-a * ‖x‖ ^ 2) =
      Real.exp (-a * R ^ 2) * Real.exp (a * (R ^ 2 - ‖x‖ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a * (R ^ 2 - ‖x‖ ^ 2)))
    (Real.exp_pos (-a * R ^ 2)).le
  rw [← he] at hh
  have hlh := mul_le_mul_of_nonneg_left hh hl
  dsimp only [hopfBarrier, gaussianBarrier, radialGaussian, quadraticBarrier, smul_eq_mul]
  simp only [sub_zero]
  nlinarith only [hlh]
omit [FiniteDimensional ℝ E] in
theorem hopfBarrier_normal_lower {a R l k : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hk : 0 ≤ k)
    (v : E) (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) :
    (l * a * R * Real.exp (-a * R ^ 2) - 2 * k * R) * t ≤
      hopfBarrier a R l k ((t - R) • v) := by
  have hn : ‖(t - R) • v‖ ^ 2 = (R - t) ^ 2 := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hg := hopfBarrier_gap_lower (a := a) (R := R) (k := k) hl ((t - R) • v)
  rw [hn] at hg
  have hc : 0 ≤ l * a * Real.exp (-a * R ^ 2) := by positivity
  have hgaplo : R * t ≤ R ^ 2 - (R - t) ^ 2 := by nlinarith
  have hgaphi : R ^ 2 - (R - t) ^ 2 ≤ 2 * R * t := by nlinarith
  have hp := mul_le_mul_of_nonneg_left hgaplo hc
  have hq := mul_le_mul_of_nonneg_left hgaphi hk
  nlinarith only [hg, hp, hq]
theorem gaussian_hopf_annulus [Nontrivial E]
    (A : E → E →L[ℝ] E) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {a R r l k lam L : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hrR : r < R)
    (hl : 0 ≤ l) (hk : 0 ≤ k) (hlam : 0 < lam)
    (hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * r ^ 2)
    (hlo : ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → ∀ v : E, lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (hhi : ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → ∀ v : E, inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2)
    (hLu : ∀ x, r ≤ ‖x‖ → ‖x‖ < R → ellipticTrace A u x ≤ 2 * k * lam * Module.finrank ℝ E)
    (hinner : ∀ x, ‖x‖ = r → l ≤ u x) (houter : ∀ x, ‖x‖ = R → 0 ≤ u x) :
    ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → hopfBarrier a R l k x ≤ u x := by
  let K : Set E := {x | r ≤ ‖x‖} ∩ Metric.closedBall 0 R
  have hK : IsCompact K := by
    simpa only [K, inter_comm] using (isCompact_closedBall (0 : E) R).inter_right
      (isClosed_le (f := fun _ : E => r) continuous_const continuous_norm)
  have hmem (x : E) : x ∈ K ↔ r ≤ ‖x‖ ∧ ‖x‖ ≤ R := by simp [K]
  have hi (x : E) (hx : x ∈ interior K) : ‖x‖ < R := by
    have hiBall : x ∈ interior (Metric.closedBall (0 : E) R) :=
      interior_mono (show K ⊆ Metric.closedBall 0 R from inter_subset_right) hx
    simpa only [interior_closedBall', Metric.mem_ball, dist_zero_right] using hiBall
  have hcompare := ellipticTrace_comparison A hK (hopfBarrier_contDiff a R l k) hu
    (fun x hx v => (mul_nonneg hlam.le (sq_nonneg ‖v‖)).trans
      (hlo x ((hmem x).mp (interior_subset hx)).1 ((hmem x).mp (interior_subset hx)).2 v))
    (fun x hx => (mul_pos hlam (by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E))).trans_le
      (trace_ge_of_quadratic_lower (A x)
        (hlo x ((hmem x).mp (interior_subset hx)).1 ((hmem x).mp (interior_subset hx)).2)))
    (fun x hx => (hLu x ((hmem x).mp (interior_subset hx)).1 (hi x hx)).trans
      (hopfBarrier_subsolution A ha hl hk hlam.le hscale x
        (by nlinarith [(hmem x).mp (interior_subset hx)])
        (hlo x ((hmem x).mp (interior_subset hx)).1 ((hmem x).mp (interior_subset hx)).2)
        (hhi x ((hmem x).mp (interior_subset hx)).1 ((hmem x).mp (interior_subset hx)).2)))
    (fun x hx hxi => ?_)
  · intro x hrx hxR
    exact hcompare x ((hmem x).mpr ⟨hrx, hxR⟩)
  · have hx' := (hmem x).mp hx
    by_cases hxr : ‖x‖ = r
    · exact (hopfBarrier_le_level ha (hr.trans hrR.le) hl hk hx'.2).trans (hinner x hxr)
    by_cases hxR : ‖x‖ = R
    · rw [hopfBarrier_zero a R l k hxR]
      exact houter x hxR
    apply False.elim ∘ hxi
    have hU : IsOpen {y : E | r < ‖y‖ ∧ ‖y‖ < R} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (hU.mem_nhds
      (show r < ‖x‖ ∧ ‖x‖ < R from ⟨lt_of_le_of_ne hx'.1 (Ne.symm hxr), lt_of_le_of_ne hx'.2 hxR⟩))
    intro y hy
    exact (hmem y).mpr ⟨hy.1.le, hy.2.le⟩
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.HalfBall ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
public def closedHalfBall (v : E) : Set E := {x | ‖x‖ ≤ 1 ∧ 0 ≤ inner ℝ v x}
public def openHalfBall (v : E) : Set E := {x | ‖x‖ < 1 ∧ 0 < inner ℝ v x}
omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem norm_tangential_part_le (v x : E) (hv : ‖v‖ = 1) :
    ‖x - (inner ℝ v x) • v‖ ≤ ‖x‖ := by
  have he : ‖x - (inner ℝ v x) • v‖ ^ 2 = ‖x‖ ^ 2 - (inner ℝ v x) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hv, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_comm x v]
    ring
  nlinarith [norm_nonneg x, norm_nonneg (x - (inner ℝ v x) • v), sq_nonneg (inner ℝ v x)]
theorem half_ball_hopf_lower
    (v : E) (hv : ‖v‖ = 1) (A : E → E →L[ℝ] E) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {a R r l k lam L : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hRsmall : R ≤ 1 / 4)
    (hr : 0 < r) (hrsmall : r ≤ R / 4) (hl : 0 ≤ l) (hk : 0 ≤ k) (hlam : 0 < lam)
    (hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * r ^ 2)
    (hpos : ∀ y ∈ closedHalfBall v, 0 ≤ u y)
    (hlo : ∀ y ∈ closedHalfBall v, ∀ w : E, lam * ‖w‖ ^ 2 ≤ inner ℝ w (A y w))
    (hhi : ∀ y ∈ closedHalfBall v, ∀ w : E, inner ℝ w (A y w) ≤ L * ‖w‖ ^ 2)
    (hLu : ∀ y ∈ openHalfBall v, ellipticTrace A u y ≤ 2 * k * lam * Module.finrank ℝ E)
    (hinner : ∀ y ∈ Metric.closedBall (R • v) (2 * r), l ≤ u y) :
    ∀ x, ‖x‖ ≤ r → 0 ≤ inner ℝ v x →
      (l * a * R * Real.exp (-a * R ^ 2) - 2 * k * R) * inner ℝ v x ≤ u x := by
  intro x hxr ht
  let t := inner ℝ v x
  let w := x - t • v
  let z := w + R • v
  have ht_norm : t ≤ ‖x‖ := by
    simpa only [hv, one_mul] using real_inner_le_norm v x
  have ht_le : t ≤ r := ht_norm.trans hxr
  have hw : ‖w‖ ≤ r := (norm_tangential_part_le v x hv).trans hxr
  have hwv : inner ℝ v w = 0 := by simp [w, t, inner_sub_right, real_inner_smul_right,
    hv]
  have hzv : inner ℝ v z = R := by simp [z, inner_add_right, hwv, real_inner_smul_right,
    hv]
  have hznorm : ‖z‖ ≤ r + R := by
    exact (norm_add_le w (R • v)).trans (add_le_add hw (by simp [norm_smul, hv, abs_of_pos hR]))
  have hheight (y : E) : -‖y‖ ≤ inner ℝ v y := by
    have hh := abs_real_inner_le_norm v y
    rw [hv, one_mul, abs_le] at hh
    exact hh.1
  have hclosed (y : E) (hy : ‖y‖ ≤ R) : z + y ∈ closedHalfBall v := by
    constructor
    · have hn := (norm_add_le z y).trans (add_le_add hznorm hy)
      nlinarith
    · rw [inner_add_right, hzv]
      linarith [hheight y]
  have hopen (y : E) (hy : ‖y‖ < R) : z + y ∈ openHalfBall v := by
    constructor
    · have hn := (norm_add_le z y).trans (add_le_add hznorm hy.le)
      nlinarith
    · rw [inner_add_right, hzv]
      linarith [hheight y]
  have hutrans : ContDiff ℝ 2 (fun y => u (z + y)) :=
    hu.comp (contDiff_const.add contDiff_id)
  have htrace (y : E) : ellipticTrace (fun q => A (z + q)) (fun q => u (z + q)) y =
      ellipticTrace A u (z + y) := by
    simpa only [rescalePoint, one_smul, one_pow, one_mul] using ellipticTrace_rescalePoint A hu z 1 y
  have hcomp := gaussian_hopf_annulus (fun y => A (z + y)) hutrans ha hr.le
    (by linarith : r < R) hl hk hlam hscale
    (fun y _ hy => hlo (z + y) (hclosed y hy))
    (fun y _ hy => hhi (z + y) (hclosed y hy))
    (fun y _ hy => by rw [htrace]; exact hLu (z + y) (hopen y hy))
    (fun y hy => hinner (z + y) (by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have he : z + y - R • v = w + y := by dsimp [z]; module
      rw [he]
      exact (norm_add_le w y).trans (by linarith)))
    (fun y hy => hpos (z + y) (hclosed y hy.le))
  have hynorm : ‖(t - R) • v‖ = R - t := by
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith : t - R ≤ 0)]
    ring
  have hylo : r ≤ ‖(t - R) • v‖ := by rw [hynorm]; linarith
  have hyhi : ‖(t - R) • v‖ ≤ R := by rw [hynorm]; linarith
  have hux := hcomp ((t - R) • v) hylo hyhi
  have he : z + (t - R) • v = x := by dsimp [z, w]; module
  rw [he] at hux
  exact (hopfBarrier_normal_lower ha hl hk v hv ht (by linarith : t ≤ R)).trans hux
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.ABP ===
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem contact_ball_measure_le_laplacian_pow
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    μ (Metric.ball (0 : E) (-f x₀ / R)) ≤
      ∫⁻ x in lowerContactSet K f,
        ENNReal.ofReal (Laplacian.laplacian f x ^ Module.finrank ℝ E) ∂μ := by
  refine (contact_ball_measure_le_hessian_determinant μ hK hf hx₀ hnegative
    hboundary hR hradius).trans ?_
  exact setLIntegral_mono' (measurableSet_lowerContactSet hf) fun x hx ↦
    ENNReal.ofReal_le_ofReal (abs_det_fderiv_gradient_le_laplacian_pow hf hx)
theorem abp_laplacian_power_bound
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    ENNReal.ofReal (-f x₀ / R) ^ Module.finrank ℝ E * μ (Metric.ball (0 : E) 1) ≤
      ∫⁻ x in lowerContactSet K f,
        ENNReal.ofReal (Laplacian.laplacian f x ^ Module.finrank ℝ E) ∂μ := by
  have h := contact_ball_measure_le_laplacian_pow μ hK hf hx₀ hnegative hboundary hR hradius
  rwa [addHaar_ball_of_pos μ 0 (div_pos (neg_pos.mpr hnegative) hR),
    ENNReal.ofReal_pow (div_pos (neg_pos.mpr hnegative) hR).le] at h
theorem abp_ellipticTrace_bound
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R)
    (A : E → E →L[ℝ] E) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ x ∈ lowerContactSet K f, ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (g : E → ℝ) (hg : ∀ x ∈ lowerContactSet K f, ellipticTrace A f x ≤ g x) :
    μ (Metric.ball (0 : E) (-f x₀ / R)) ≤
      ∫⁻ x in lowerContactSet K f,
        ENNReal.ofReal ((max (g x) 0 / lam) ^ Module.finrank ℝ E) ∂μ := by
  refine (contact_ball_measure_le_laplacian_pow μ hK hf hx₀ hnegative
    hboundary hR hradius).trans ?_
  apply setLIntegral_mono' (measurableSet_lowerContactSet hf)
  intro x hx
  apply ENNReal.ofReal_le_ofReal
  have hnonneg : 0 ≤ Laplacian.laplacian f x := by
    have h := (fderiv_gradient_isPositive_of_contact hf hx).trace_nonneg
    rwa [trace_fderiv_gradient hf] at h
  have hupper : Laplacian.laplacian f x ≤ max (g x) 0 / lam :=
    (laplacian_le_ellipticTrace_div_of_contact hf A hx hlam (hA x hx)).trans
      (div_le_div_of_nonneg_right ((hg x hx).trans (le_max_left _ _)) hlam.le)
  exact pow_le_pow_left₀ hnonneg hupper _
theorem abp_ellipticTrace_power_bound
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R)
    (A : E → E →L[ℝ] E) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ x ∈ lowerContactSet K f, ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (g : E → ℝ) (hg : ∀ x ∈ lowerContactSet K f, ellipticTrace A f x ≤ g x) :
    ENNReal.ofReal (-f x₀ / R) ^ Module.finrank ℝ E * μ (Metric.ball (0 : E) 1) ≤
      ∫⁻ x in lowerContactSet K f,
        ENNReal.ofReal ((max (g x) 0 / lam) ^ Module.finrank ℝ E) ∂μ := by
  have h := abp_ellipticTrace_bound μ hK hf hx₀ hnegative hboundary hR hradius A hlam hA g hg
  rwa [addHaar_ball_of_pos μ 0 (div_pos (neg_pos.mpr hnegative) hR),
    ENNReal.ofReal_pow (div_pos (neg_pos.mpr hnegative) hR).le] at h
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.NegativeABP ===
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def negativeContactSet (K : Set E) (f : E → ℝ) : Set E :=
  lowerContactSet K f ∩ {x | f x < 0}
omit [FiniteDimensional ℝ E] in
theorem measurableSet_negativeContactSet {K : Set E} {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) : MeasurableSet (negativeContactSet K f) :=
  (measurableSet_lowerContactSet hf).inter (isOpen_lt hf.continuous continuous_const).measurableSet
omit [MeasurableSpace E] [BorelSpace E] in
theorem ball_subset_gradient_image_negativeContactSet {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : Differentiable ℝ f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    Metric.ball (0 : E) (-f x₀ / R) ⊆ gradient f '' negativeContactSet K f := by
  intro v hv
  obtain ⟨y, hy, heq⟩ := ball_subset_gradient_image_lowerContactSet hK hf hx₀ hnegative
    hboundary hR hradius hv
  refine ⟨y, ⟨hy, ?_⟩, heq⟩
  have hs := hy.2 x₀ hx₀
  have hnorm : ‖fderiv ℝ f y‖ = ‖v‖ := by
    rw [← toDual_gradient, heq, LinearIsometryEquiv.norm_map]
  have hsmall : ‖v‖ * R < -f x₀ := (lt_div_iff₀ hR).mp (by simpa using hv)
  have hl : fderiv ℝ f y (y - x₀) ≤ ‖v‖ * R := by
    calc
      _ ≤ ‖fderiv ℝ f y‖ * ‖y - x₀‖ := (le_abs_self _).trans ((fderiv ℝ f y).le_opNorm _)
      _ ≤ ‖v‖ * R := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_left
          (hradius y (interior_subset hy.1)) (norm_nonneg v)
  rw [map_sub] at hs hl
  change f y < 0
  linarith
theorem negative_contact_measure_le_hessian_determinant
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R) :
    μ (Metric.ball (0 : E) (-f x₀ / R)) ≤
      ∫⁻ x in negativeContactSet K f, ENNReal.ofReal |(fderiv ℝ (gradient f) x).det| ∂μ := by
  have hgrad : Differentiable ℝ (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.differentiable.comp
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
  exact (measure_mono (ball_subset_gradient_image_negativeContactSet hK
    (hf.differentiable (by norm_num)) hx₀ hnegative hboundary hR hradius)).trans
      (addHaar_image_le_lintegral_abs_det_fderiv μ (measurableSet_negativeContactSet hf)
        (fun x _ ↦ (hgrad x).hasFDerivAt.hasFDerivWithinAt))
theorem abp_negative_contact_bound
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R)
    (A : E → E →L[ℝ] E) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ x ∈ negativeContactSet K f, ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    (g : E → ℝ) (hg : ∀ x ∈ negativeContactSet K f, ellipticTrace A f x ≤ g x) :
    μ (Metric.ball (0 : E) (-f x₀ / R)) ≤
      ∫⁻ x in negativeContactSet K f,
        ENNReal.ofReal ((max (g x) 0 / lam) ^ Module.finrank ℝ E) ∂μ := by
  refine (negative_contact_measure_le_hessian_determinant μ hK hf hx₀ hnegative
    hboundary hR hradius).trans ?_
  apply setLIntegral_mono' (measurableSet_negativeContactSet hf)
  intro x hx
  apply ENNReal.ofReal_le_ofReal
  refine (abs_det_fderiv_gradient_le_laplacian_pow hf hx.1).trans ?_
  have hnonneg : 0 ≤ Laplacian.laplacian f x := by
    have h := (fderiv_gradient_isPositive_of_contact hf hx.1).trace_nonneg
    rwa [trace_fderiv_gradient hf] at h
  have hupper : Laplacian.laplacian f x ≤ max (g x) 0 / lam :=
    (laplacian_le_ellipticTrace_div_of_contact hf A hx.1 hlam (hA x hx)).trans
      (div_le_div_of_nonneg_right ((hg x hx).trans (le_max_left _ _)) hlam.le)
  exact pow_le_pow_left₀ hnonneg hupper _
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.LocalizedABP ===
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
theorem abp_localized_forcing
    (μ : Measure E) [IsAddHaarMeasure μ] {K : Set E} (hK : IsCompact K)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hnegative : f x₀ < 0) (hboundary : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x)
    {R : ℝ} (hR : 0 < R) (hradius : ∀ x ∈ K, ‖x - x₀‖ ≤ R)
    (A : E → E →L[ℝ] E) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ x ∈ negativeContactSet K f, ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v))
    {S : Set E} (hS : MeasurableSet S) {B : ℝ} (hB : 0 ≤ B)
    (hinside : ∀ x ∈ negativeContactSet K f, x ∈ S → ellipticTrace A f x ≤ B)
    (houtside : ∀ x ∈ negativeContactSet K f, x ∉ S → ellipticTrace A f x ≤ 0) :
    μ (Metric.ball (0 : E) (-f x₀ / R)) ≤
      ENNReal.ofReal (B / lam) ^ Module.finrank ℝ E * μ (negativeContactSet K f ∩ S) := by
  classical
  let g : E → ℝ := fun x ↦ if x ∈ S then B else 0
  have hg : ∀ x ∈ negativeContactSet K f, ellipticTrace A f x ≤ g x := by
    intro x hx
    by_cases hs : x ∈ S
    · simpa only [g, if_pos hs] using hinside x hx hs
    · simpa only [g, if_neg hs] using houtside x hx hs
  have h := abp_negative_contact_bound μ hK hf hx₀ hnegative hboundary hR hradius A hlam hA g hg
  have hn : Module.finrank ℝ E ≠ 0 := (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have heq : (fun x ↦ ENNReal.ofReal ((max (g x) 0 / lam) ^ Module.finrank ℝ E)) =
      S.indicator (fun _ ↦ ENNReal.ofReal (B / lam) ^ Module.finrank ℝ E) := by
    funext x
    by_cases hs : x ∈ S
    · simp only [g, if_pos hs, max_eq_left hB, indicator_of_mem hs,
        ENNReal.ofReal_pow (div_nonneg hB hlam.le)]
    · simp only [g, if_neg hs, max_self, zero_div, zero_pow hn,
        ENNReal.ofReal_zero, indicator_of_notMem hs]
  rw [heq, lintegral_indicator hS, lintegral_const] at h
  simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Measure.restrict_apply hS, inter_comm S] using h
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Growth ===
section
open Set _root_.MeasureTheory _root_.MeasureTheory.Measure
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
theorem uniform_sublevel_growth_large (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M C : ℝ, 1 < M ∧ 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (0 : E) (2 * R), ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ interior (Metric.closedBall (0 : E) (2 * R)), ellipticTrace A u x ≤ 0) →
      ∀ x₀ ∈ Metric.closedBall (0 : E) R, u x₀ ≤ 1 →
        μ (Metric.ball (0 : E) (1 / (4 * R))) ≤
          ENNReal.ofReal C * μ {x : E | ‖x‖ < 1 ∧ u x ≤ M} := by
  have hRpos : 0 < R := by linarith
  let d : ℝ := Module.finrank ℝ E
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  let a : ℝ := L * d / (2 * lam) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hscale : L * Module.finrank ℝ E ≤ 2 * a * lam * (1 : ℝ) ^ 2 := by
    have ht : L * d ≤ a * (2 * lam) := (div_le_iff₀ (by positivity)).mp (by dsimp [a]; linarith)
    dsimp [d] at ht
    nlinarith
  obtain ⟨eta, heta, hgap⟩ := gaussianBarrier_inner_gap (E := E) ha (r := R) (R := 2 * R)
    hRpos.le (by linarith)
  let c : ℝ := 2 / eta
  have hc : 0 < c := by dsimp [c]; positivity
  have hceta : c * eta = 2 := by dsimp [c]; field_simp
  let D : ℝ := c * (2 * a * (L * d))
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨c + 1, (D / lam) ^ Module.finrank ℝ E, by linarith, by positivity, ?_⟩
  intro A u hu hunonneg hlow hupp hLu x₀ hx₀ hux₀
  let K : Set E := Metric.closedBall 0 (2 * R)
  let w : E → ℝ := gaussianBarrier a (2 * R)
  let f : E → ℝ := fun x ↦ u x + c • w x
  have hw : ContDiff ℝ 2 w := (gaussianBarrier_contDiff a (2 * R)).of_le (by simp)
  have hf : ContDiff ℝ 2 f := hu.add (hw.const_smul c)
  have hxnorm : ‖x₀‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx₀
  have hxK : x₀ ∈ K := by
    change dist x₀ 0 ≤ 2 * R
    simpa only [dist_zero_right] using hxnorm.trans (by linarith)
  have hfsmall : f x₀ ≤ -1 := by
    have hg := mul_le_mul_of_nonneg_left (hgap x₀ hxnorm) hc.le
    change u x₀ + c * gaussianBarrier a (2 * R) x₀ ≤ -1
    nlinarith
  have hbd : ∀ x ∈ K, x ∉ interior K → 0 ≤ f x := by
    intro x hx hxi
    have hxn : ‖x‖ ≤ 2 * R := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
    have hxe : ‖x‖ = 2 * R := by
      apply le_antisymm hxn
      by_contra hn
      have hxb : x ∈ Metric.ball (0 : E) (2 * R) := by
        simpa only [Metric.mem_ball, dist_zero_right] using lt_of_not_ge hn
      exact hxi ((interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball) hxb)
    have hwz : w x = 0 := gaussianBarrier_zero a (2 * R) hxe
    simpa only [f, hwz, smul_zero, add_zero] using hunonneg x hx
  have hrad : ∀ x ∈ K, ‖x - x₀‖ ≤ 4 * R := by
    intro x hx
    have hxn : ‖x‖ ≤ 2 * R := by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hx
    exact (norm_sub_le x x₀).trans (by linarith)
  have hLf (x : E) : ellipticTrace A f x = ellipticTrace A u x + c * ellipticTrace A w x :=
    ellipticTrace_add_smul A hu hw c x
  have hinside : ∀ x ∈ negativeContactSet K f, x ∈ Metric.ball (0 : E) 1 →
      ellipticTrace A f x ≤ D := by
    intro x hx _
    have hxK' : x ∈ K := interior_subset hx.1.1
    have hwupper := ellipticTrace_gaussianBarrier_upper A (2 * R) ha.le hlam.le hL.le x
      (hlow x hxK') (hupp x hxK')
    have h := mul_le_mul_of_nonneg_left hwupper hc.le
    rw [hLf]
    have hLu' := hLu x hx.1.1
    change ellipticTrace A u x + c * ellipticTrace A (gaussianBarrier a (2 * R)) x ≤ D
    dsimp [D, d]
    linarith
  have houtside : ∀ x ∈ negativeContactSet K f, x ∉ Metric.ball (0 : E) 1 →
      ellipticTrace A f x ≤ 0 := by
    intro x hx hxs
    have hxK' : x ∈ K := interior_subset hx.1.1
    have hxn : 1 ≤ ‖x‖ := by simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hxs
    have hwneg := ellipticTrace_gaussianBarrier_nonpos A (2 * R) ha.le hlam.le hscale x
      (by nlinarith : (1 : ℝ) ^ 2 ≤ ‖x‖ ^ 2) (hlow x hxK') (hupp x hxK')
    rw [hLf]
    exact add_nonpos (hLu x hx.1.1) (mul_nonpos_of_nonneg_of_nonpos hc.le hwneg)
  have habp := abp_localized_forcing μ (isCompact_closedBall (0 : E) (2 * R)) hf hxK
    (by linarith : f x₀ < 0) hbd (by positivity : (0 : ℝ) < 4 * R) hrad A hlam
    (fun x hx ↦ hlow x (interior_subset hx.1.1)) Metric.isOpen_ball.measurableSet hD.le hinside houtside
  have hsub : negativeContactSet K f ∩ Metric.ball (0 : E) 1 ⊆
      {x : E | ‖x‖ < 1 ∧ u x ≤ c + 1} := by
    intro x hx
    refine ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hx.2, ?_⟩
    have hfneg : u x + c * w x < 0 := hx.1.2
    have hwlower := mul_le_mul_of_nonneg_left (gaussianBarrier_lower ha.le (2 * R) x) hc.le
    change c * (-1) ≤ c * w x at hwlower
    nlinarith
  calc
    μ (Metric.ball (0 : E) (1 / (4 * R))) ≤ μ (Metric.ball (0 : E) (-f x₀ / (4 * R))) :=
      measure_mono (Metric.ball_subset_ball (by gcongr; linarith))
    _ ≤ _ := habp
    _ ≤ ENNReal.ofReal (D / lam) ^ Module.finrank ℝ E * μ {x : E | ‖x‖ < 1 ∧ u x ≤ c + 1} :=
      mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
    _ = _ := by rw [ENNReal.ofReal_pow (div_pos hD hlam).le]
theorem uniform_sublevel_growth (μ : Measure E) [IsAddHaarMeasure μ]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ M C : ℝ, 1 < M ∧ 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (u : E → ℝ), ContDiff ℝ 2 u →
      (∀ x ∈ Metric.closedBall (0 : E) 2, 0 ≤ u x) →
      (∀ x ∈ Metric.closedBall (0 : E) 2, ∀ v : E,
        lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ Metric.closedBall (0 : E) 2, ∀ v : E,
        inner ℝ v (A x v) ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ interior (Metric.closedBall (0 : E) 2), ellipticTrace A u x ≤ 0) →
      ∀ x₀ ∈ Metric.closedBall (0 : E) 1, u x₀ ≤ 1 →
        μ (Metric.ball (0 : E) (1 / 4)) ≤
          ENNReal.ofReal C * μ {x : E | ‖x‖ < 1 ∧ u x ≤ M} := by
  simpa using uniform_sublevel_growth_large μ hlam hL (R := 1) le_rfl
end OAI.Analysis.PDE.Elliptic
end
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m6 : Prop := ContDiff ℝ (⊤ : ℕ∞) (dslope Complex.exp 0)
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.LS_SM.m6
def H2 : Prop := OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → OAI.LS_SM.m5 → OAI.LS_SM.m6 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 => h a0 a1 a2 a3 a4 hk
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
