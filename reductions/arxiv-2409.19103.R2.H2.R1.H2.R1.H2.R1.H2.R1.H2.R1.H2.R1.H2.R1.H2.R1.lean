import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.CircleDomains.Topology.BoundedRoundDisks ===
section
open Set Function
open scoped ComplexConjugate
noncomputable section
namespace CircleDomainRigidity
theorem mobius_smul_mem_unit_disk_iff (M : Mobius) (z : ℂ) :
    M • (z : Sphere) ∈ ((↑) : ℂ → Sphere) '' Metric.closedBall 0 1 ↔
      ‖M 0 0 * z + M 0 1‖ ≤ ‖M 1 0 * z + M 1 1‖ := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    simpa only [Matrix.det_fin_two] using M.det_ne_zero
  by_cases hden : M 1 0 * z + M 1 1 = 0
  · have hnum : M 0 0 * z + M 0 1 ≠ 0 := by
      intro hn
      apply hdet
      calc
        M 0 0 * M 1 1 - M 0 1 * M 1 0 =
            M 0 0 * (M 1 0 * z + M 1 1) - M 1 0 * (M 0 0 * z + M 0 1) := by ring
        _ = 0 := by rw [hden, hn]; ring
    simp only [OnePoint.smul_some_eq_ite, hden, ite_true, OnePoint.infty_notMem_image_coe,
      norm_zero, norm_le_zero_iff, hnum]
  · rw [OnePoint.smul_some_eq_ite, if_neg hden,
      OnePoint.coe_injective.mem_set_image, Metric.mem_closedBall, dist_zero_right,
      norm_div, div_le_one (norm_pos_iff.mpr hden)]
theorem mobius_leading_normSq_pos (M : Mobius)
    (hinf : M • (OnePoint.infty : Sphere) ∉ ((↑) : ℂ → Sphere) '' Metric.closedBall 0 1) :
    0 < Complex.normSq (M 0 0) - Complex.normSq (M 1 0) := by
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    simpa only [Matrix.det_fin_two] using M.det_ne_zero
  by_cases hc : M 1 0 = 0
  · have ha : M 0 0 ≠ 0 := by
      intro ha
      apply hdet
      simp only [ha, hc, zero_mul, mul_zero, sub_zero]
    rw [hc, Complex.normSq_zero, sub_zero]
    exact Complex.normSq_pos.mpr ha
  · rw [OnePoint.smul_infty_eq_ite, if_neg hc,
      OnePoint.coe_injective.mem_set_image, Metric.mem_closedBall, dist_zero_right,
      norm_div, not_le] at hinf
    have hn : ‖M 1 0‖ < ‖M 0 0‖ := by
      simpa only [one_mul] using (lt_div_iff₀ (norm_pos_iff.mpr hc)).mp hinf
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (M 1 0)]
theorem isRoundClosedDisk_eq_euclidean
    {K : Set Sphere} (hK : IsRoundClosedDisk K) (hinf : OnePoint.infty ∉ K) :
    ∃ (c : ℂ) (r : ℝ), 0 < r ∧ K = ((↑) : ℂ → Sphere) '' Metric.closedBall c r := by
  obtain ⟨M, rfl⟩ := hK
  let N : Mobius := M⁻¹
  let S : Set Sphere := ((↑) : ℂ → Sphere) '' Metric.closedBall 0 1
  have hmem (p : Sphere) : p ∈ (fun q : Sphere => M • q) '' S ↔ N • p ∈ S := by
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa only [N, inv_smul_smul] using hq
    · intro hp
      exact ⟨N • p, hp, smul_inv_smul M p⟩
  have hNinf : N • (OnePoint.infty : Sphere) ∉ S := by
    intro h
    exact hinf ((hmem _).mpr h)
  have hA := mobius_leading_normSq_pos N hNinf
  have hdet : N 0 0 * N 1 1 - N 0 1 * N 1 0 ≠ 0 := by
    simpa only [Matrix.det_fin_two] using N.det_ne_zero
  let c : ℂ := -(conj (N 0 0) * N 0 1 - conj (N 1 0) * N 1 1) /
    ((Complex.normSq (N 0 0) - Complex.normSq (N 1 0) : ℝ) : ℂ)
  let r : ℝ := ‖N 0 0 * N 1 1 - N 0 1 * N 1 0‖ /
    (Complex.normSq (N 0 0) - Complex.normSq (N 1 0))
  have hregion : {z : ℂ | ‖N 0 0 * z + N 0 1‖ ≤ ‖N 1 0 * z + N 1 1‖} =
      Metric.closedBall c r := fractional_norm_region_eq_closedBall _ _ _ _ hA
  refine ⟨c, r, div_pos (norm_pos_iff.mpr hdet) hA, ?_⟩
  ext p
  cases p using OnePoint.rec with
  | infty => exact iff_of_false hinf OnePoint.infty_notMem_image_coe
  | coe z =>
    rw [hmem, mobius_smul_mem_unit_disk_iff,
      OnePoint.coe_injective.mem_set_image, ← hregion]
    rfl
theorem isRoundClosedDisk_coe_closedBall (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsRoundClosedDisk (((↑) : ℂ → Sphere) '' Metric.closedBall c r) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨affineMobius (r : ℂ) c hrc, ?_⟩
  rw [closedBall_eq_affine_image hr.le c, image_image, image_image]
  congr 1
  funext u
  rw [← affineSphere_eq_smul, affineSphere_coe]
  congr 1
  simp only [Complex.real_smul, mul_comm, add_comm]
theorem coe_closedBall_is_singleton_or_round (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (∃ p : Sphere, ((↑) : ℂ → Sphere) '' Metric.closedBall c r = {p}) ∨
      IsRoundClosedDisk (((↑) : ℂ → Sphere) '' Metric.closedBall c r) := by
  rcases hr.eq_or_lt with he | hp
  · left
    refine ⟨(c : Sphere), ?_⟩
    rw [← he, Metric.closedBall_zero, image_singleton]
  · exact Or.inr (isRoundClosedDisk_coe_closedBall c hp)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ConformalLocalInverse ===
section
open Set Filter Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem IsConformalOn.analyticAt_sphereLocalMap
    {f : Sphere → Sphere} {U : Set Sphere} (hf : IsConformalOn f U)
    (hU : IsOpen U) {p : Sphere} (hp : p ∈ U) :
    AnalyticAt ℂ (sphereLocalMap f p) (chart p p) := by
  let g : Sphere → Sphere := chartTransform (f p) ∘ f ∘ chartTransform p
  let V : Set Sphere := (chartTransform p) ⁻¹' U
  have hV : IsOpen V := hU.preimage (chartTransform p).continuous
  have hg : IsConformalOn g V := by
    intro q hq
    exact (isConformalAt_chartTransform _ _).comp
      ((hf _ hq).comp (isConformalAt_chartTransform _ q))
  have hcenter : chartTransform p ((chart p p : ℂ) : Sphere) = p := by
    rw [← chartSymm_eq_transform]
    exact chartSymm_chart_self p
  have hzV : ((chart p p : ℂ) : Sphere) ∈ V := by
    change chartTransform p ((chart p p : ℂ) : Sphere) ∈ U
    rwa [hcenter]
  have hfin : g ((chart p p : ℂ) : Sphere) ≠ OnePoint.infty := by
    change chartTransform (f p) (f (chartTransform p ((chart p p : ℂ) : Sphere))) ≠ _
    rw [hcenter]
    exact chartTransform_center_ne_infty _
  have ha := analyticAt_finite_map_of_conformal hV hg hzV hfin
  have heq : (fun w : ℂ => finiteCoord (g (w : Sphere))) = sphereLocalMap f p := by
    funext w
    rw [sphereLocalMap, chart_eq_coordinate_transform, chartSymm_eq_transform]
    rfl
  rwa [heq] at ha
theorem map_chartSymm_nhds (p : Sphere) :
    map (chartSymm p) (𝓝 (chart p p)) = 𝓝 p := by
  have he : chartSymm p = fun z : ℂ => chartTransform p (z : Sphere) :=
    funext (chartSymm_eq_transform p)
  rw [he]
  change map (chartTransform p ∘ ((↑) : ℂ → Sphere)) (𝓝 (chart p p)) = _
  rw [← map_map, ← OnePoint.nhds_coe_eq, (chartTransform p).map_nhds_eq]
  congr 1
  rw [← chartSymm_eq_transform, chartSymm_chart_self]
theorem IsConformalOn.map_nhds_eq
    {f : Sphere → Sphere} {U : Set Sphere} (hf : IsConformalOn f U)
    (hU : IsOpen U) {p : Sphere} (hp : p ∈ U) : map f (𝓝 p) = 𝓝 (f p) := by
  obtain ⟨hc, d, hd, hder⟩ := hf p hp
  have ha : ContDiffAt ℂ 1 (sphereLocalMap f p) (chart p p) :=
    (hf.analyticAt_sphereLocalMap hU hp).contDiffAt
  have hstrict : HasStrictDerivAt (sphereLocalMap f p) d (chart p p) :=
    ha.hasStrictDerivAt' hder (by norm_num)
  have hcenter : sphereLocalMap f p (chart p p) = chart (f p) (f p) := by
    simp only [sphereLocalMap, chartSymm_chart_self]
  have heq : (f ∘ chartSymm p) =ᶠ[𝓝 (chart p p)]
      (chartSymm (f p) ∘ sphereLocalMap f p) := by
    have ht : Tendsto (f ∘ chartSymm p) (𝓝 (chart p p)) (𝓝 (f p)) := by
      have hc' : ContinuousAt f (chartSymm p (chart p p)) := by
        rwa [chartSymm_chart_self]
      simpa only [Function.comp_apply, chartSymm_chart_self] using
        (hc'.comp (continuous_chartSymm p).continuousAt).tendsto
    filter_upwards [ht.eventually (eventually_chartSymm_chart (f p))] with z hz
    exact hz.symm
  calc
    map f (𝓝 p) = map (f ∘ chartSymm p) (𝓝 (chart p p)) := by
      rw [← map_map, map_chartSymm_nhds]
    _ = map (chartSymm (f p) ∘ sphereLocalMap f p) (𝓝 (chart p p)) := map_congr heq
    _ = map (chartSymm (f p)) (𝓝 (chart (f p) (f p))) := by
      rw [← map_map, hstrict.map_nhds_eq hd, hcenter]
    _ = 𝓝 (f p) := map_chartSymm_nhds (f p)
theorem IsConformalOn.isOpen_image
    {f : Sphere → Sphere} {U O : Set Sphere} (hf : IsConformalOn f U)
    (hU : IsOpen U) (hO : IsOpen O) (hOU : O ⊆ U) : IsOpen (f '' O) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p, hp, rfl⟩
  rw [← hf.map_nhds_eq hU (hOU hp)]
  exact image_mem_map (hO.mem_nhds hp)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.ConformalInverse ===
section
open Set Filter Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem continuousAt_conformal_invFunOn
    {f : Sphere → Sphere} {U : Set Sphere} (hf : IsConformalOn f U)
    (hU : IsOpen U) (hinj : InjOn f U) {p : Sphere} (hp : p ∈ U) :
    ContinuousAt (invFunOn f U) (f p) := by
  have hleft : (invFunOn f U ∘ f) =ᶠ[𝓝 p] id := by
    filter_upwards [hU.mem_nhds hp] with x hx
    exact hinj.leftInvOn_invFunOn hx
  change map (invFunOn f U) (𝓝 (f p)) ≤ 𝓝 (invFunOn f U (f p))
  rw [hinj.leftInvOn_invFunOn hp, ← hf.map_nhds_eq hU hp, map_map, map_congr hleft, map_id]
theorem isConformalAt_invFunOn
    {f : Sphere → Sphere} {U : Set Sphere} (hf : IsConformalOn f U)
    (hU : IsOpen U) (hinj : InjOn f U) {p : Sphere} (hp : p ∈ U) :
    IsConformalAt (invFunOn f U) (f p) := by
  obtain ⟨hfc, d, hd, hder⟩ := hf p hp
  have ha : ContDiffAt ℂ 1 (sphereLocalMap f p) (chart p p) :=
    (hf.analyticAt_sphereLocalMap hU hp).contDiffAt
  have hstrict : HasStrictDerivAt (sphereLocalMap f p) d (chart p p) :=
    ha.hasStrictDerivAt' hder (by norm_num)
  let g := invFunOn f U
  have hgp : g (f p) = p := hinj.leftInvOn_invFunOn hp
  let G : ℂ → ℂ := fun z => chart p (g (chartSymm (f p) z))
  have hsource : ∀ᶠ z in 𝓝 (chart p p), chartSymm p z ∈ U := by
    have ht : Tendsto (chartSymm p) (𝓝 (chart p p)) (𝓝 p) := by
      simpa only [chartSymm_chart_self] using
        (continuous_chartSymm p).continuousAt.tendsto (x := chart p p)
    exact ht.eventually (hU.mem_nhds hp)
  have htarget : ∀ᶠ z in 𝓝 (chart p p),
      chartSymm (f p) (chart (f p) (f (chartSymm p z))) = f (chartSymm p z) := by
    have ht : Tendsto (f ∘ chartSymm p) (𝓝 (chart p p)) (𝓝 (f p)) := by
      have hc' : ContinuousAt f (chartSymm p (chart p p)) := by
        rwa [chartSymm_chart_self]
      simpa only [Function.comp_apply, chartSymm_chart_self] using
        (hc'.comp (continuous_chartSymm p).continuousAt).tendsto
    exact ht.eventually (eventually_chartSymm_chart (f p))
  have hleft : ∀ᶠ z in 𝓝 (chart p p), G (sphereLocalMap f p z) = z := by
    filter_upwards [hsource, htarget] with z hz hs
    change chart p (g (chartSymm (f p) (chart (f p) (f (chartSymm p z))))) = z
    rw [hs]
    change chart p (invFunOn f U (f (chartSymm p z))) = z
    rw [hinj.leftInvOn_invFunOn hz, chart_chartSymm]
  have hgd := (hstrict.to_local_left_inverse hd hleft).hasDerivAt
  have hcenter : sphereLocalMap f p (chart p p) = chart (f p) (f p) := by
    simp only [sphereLocalMap, chartSymm_chart_self]
  rw [hcenter] at hgd
  refine ⟨continuousAt_conformal_invFunOn hf hU hinj hp, d⁻¹, inv_ne_zero hd, ?_⟩
  simpa only [G, g, hinj.leftInvOn_invFunOn hp] using hgd
theorem isConformalEquivalence_of_injOn
    {f : Sphere → Sphere} {U : Set Sphere} (hf : IsConformalOn f U)
    (hU : IsOpen U) (hinj : InjOn f U) : IsConformalEquivalence f U (f '' U) := by
  refine ⟨hf, mapsTo_image _ _, invFunOn f U, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact isConformalAt_invFunOn hf hU hinj hp
  · rintro _ ⟨p, hp, rfl⟩
    exact invFunOn_apply_mem hp
  · exact hinj.leftInvOn_invFunOn
  · rintro _ ⟨p, hp, rfl⟩
    exact invFunOn_apply_eq hp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ExteriorDecay ===
section
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem norm_exterior_series_le_two_inv {c : ℕ → ℂ} {z w : ℂ}
    (hc : ∀ n, ‖c n‖ ≤ 1) (hz : 2 ≤ ‖z‖)
    (hw : HasSum (fun n => c n * (z⁻¹) ^ (n + 1)) w) : ‖w‖ ≤ 2 * ‖z‖⁻¹ := by
  let r : ℝ := ‖z‖⁻¹
  have hr0 : 0 ≤ r := inv_nonneg.mpr (norm_nonneg z)
  have hrhalf : r ≤ 1 / 2 := by
    dsimp only [r]
    simpa only [one_div] using
      (inv_le_inv₀ (by linarith : 0 < ‖z‖) (by norm_num : (0 : ℝ) < 2)).mpr hz
  have hr1 : r < 1 := by linarith
  have hg : HasSum (fun n : ℕ => r ^ (n + 1)) (r / (1 - r)) := by
    simpa only [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
  have hle := hw.norm_le_of_bounded hg (fun n => show ‖c n * (z⁻¹) ^ (n + 1)‖ ≤ r ^ (n + 1) from by
    rw [norm_mul, norm_pow, norm_inv]
    exact mul_le_of_le_one_left (pow_nonneg hr0 _) (hc n))
  refine hle.trans ?_
  change r / (1 - r) ≤ 2 * r
  apply (div_le_iff₀ (by linarith : 0 < 1 - r)).mpr
  nlinarith [mul_nonneg hr0 (show 0 ≤ 1 - 2 * r by linarith)]
theorem ExteriorCoefficientAreaTheorem.exterior_decay
    (harea : ExteriorCoefficientAreaTheorem) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z | 1 < ‖z‖}) (hinj : InjOn F {z | 1 < ‖z‖})
    (hnorm : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    ∀ z : ℂ, 2 ≤ ‖z‖ → ‖F z - z‖ ≤ 2 * ‖z‖⁻¹ := by
  obtain ⟨c, hc, hbound, hseries⟩ := harea F hF hinj hnorm
  intro z hz
  exact norm_exterior_series_le_two_inv (norm_coefficient_le_one hc hbound) hz
    (hseries z (by linarith))
theorem ExteriorCoefficientAreaTheorem.scaled_exterior_decay
    (harea : ExteriorCoefficientAreaTheorem) {F : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F {z | R < ‖z‖}) (hinj : InjOn F {z | R < ‖z‖})
    (hnorm : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    ∀ z : ℂ, 2 * R ≤ ‖z‖ → ‖F z - z‖ ≤ 2 * R ^ 2 / ‖z‖ := by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hnormR : ‖(R : ℂ)‖ = R := by simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  let H : ℂ → ℂ := fun z => F ((R : ℂ) * z) / (R : ℂ)
  have harg {z : ℂ} (hz : 1 < ‖z‖) : R < ‖(R : ℂ) * z‖ := by
    rw [norm_mul, hnormR]
    nlinarith
  have hH : DifferentiableOn ℂ H {z | 1 < ‖z‖} := by
    intro z hz
    have hfd := (hF _ (harg hz)).differentiableAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds (harg hz))
    exact ((hfd.comp z ((differentiableAt_id.const_mul (R : ℂ)))).div_const _).differentiableWithinAt
  have hHi : InjOn H {z | 1 < ‖z‖} := by
    intro z hz w hw heq
    have heq' : F ((R : ℂ) * z) = F ((R : ℂ) * w) := (div_left_inj' hRc).mp heq
    exact mul_left_cancel₀ hRc (hinj (harg hz) (harg hw) heq')
  have hnH := principal_remainder_rescale hRc hnorm
  intro z hz
  have hnormquot : ‖z / (R : ℂ)‖ = ‖z‖ / R := by rw [norm_div, hnormR]
  have hquot : 2 ≤ ‖z / (R : ℂ)‖ := by
    rw [hnormquot]
    exact (le_div_iff₀ hR).mpr (by linarith)
  have hb := harea.exterior_decay hH hHi hnH (z / (R : ℂ)) hquot
  have heq : H (z / (R : ℂ)) - z / (R : ℂ) = (F z - z) / (R : ℂ) := by
    dsimp only [H]
    rw [mul_div_cancel₀ z hRc]
    ring
  rw [heq, norm_div, hnormR, hnormquot] at hb
  have hzn : 0 < ‖z‖ := by linarith
  have hb' := (div_le_iff₀ hR).mp hb
  calc
    ‖F z - z‖ ≤ 2 * (‖z‖ / R)⁻¹ * R := hb'
    _ = 2 * R ^ 2 / ‖z‖ := by field_simp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NormalFamilyInputs ===
section
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def MontelExhaustion : Prop :=
  ∀ (D : ℕ → Set ℂ) (F : ℕ → ℂ → ℂ),
    (∀ n, IsOpen (D n)) → Monotone D →
    (∀ n, DifferentiableOn ℂ (F n) (D n)) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ ⋃ n, D n →
      ∃ M : ℝ, ∀ n z, z ∈ K → z ∈ D n → ‖F n z‖ ≤ M) →
    ∃ (s : ℕ → ℕ) (f : ℂ → ℂ), StrictMono s ∧
      TendstoLocallyUniformlyOn (fun n => F (s n)) f atTop (⋃ n, D n)
public def HurwitzUnivalentLimit : Prop :=
  ∀ (D : Set ℂ) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ),
    IsOpen D → IsConnected D →
    (∀ᶠ n in atTop, DifferentiableOn ℂ (F n) D ∧ InjOn (F n) D) →
    TendstoLocallyUniformlyOn F f atTop D →
    (¬ ∃ c : ℂ, ∀ z ∈ D, f z = c) → InjOn f D
theorem holomorphic_limit_on_exhaustion
    {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {s : ℕ → ℕ} {f : ℂ → ℂ}
    (hD : ∀ n, IsOpen (D n)) (hmono : Monotone D)
    (hF : ∀ n, DifferentiableOn ℂ (F n) (D n)) (hs : StrictMono s)
    (hlim : TendstoLocallyUniformlyOn (fun n => F (s n)) f atTop (⋃ n, D n)) :
    DifferentiableOn ℂ f (⋃ n, D n) := by
  intro z hz
  obtain ⟨m, hm⟩ := mem_iUnion.mp hz
  have hFm : ∀ᶠ n in atTop, DifferentiableOn ℂ (F (s n)) (D m) := by
    filter_upwards [hs.tendsto_atTop.eventually_ge_atTop m] with n hn
    exact (hF (s n)).mono (hmono hn)
  have hf := (hlim.mono (subset_iUnion D m)).differentiableOn hFm (hD m)
  exact (hf.differentiableAt ((hD m).mem_nhds hm)).differentiableWithinAt
theorem univalent_limit_on_exhaustion
    (hhurwitz : HurwitzUnivalentLimit)
    {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {s : ℕ → ℕ} {f : ℂ → ℂ}
    (hD : ∀ n, IsOpen (D n)) (hconn : ∀ n, IsConnected (D n))
    (hmono : Monotone D) (hF : ∀ n, DifferentiableOn ℂ (F n) (D n))
    (hFi : ∀ n, InjOn (F n) (D n)) (hs : StrictMono s)
    (hlim : TendstoLocallyUniformlyOn (fun n => F (s n)) f atTop (⋃ n, D n))
    (hnonconst : ∀ n, ¬ ∃ c : ℂ, ∀ z ∈ D n, f z = c) :
    InjOn f (⋃ n, D n) := by
  have hfm (m : ℕ) : InjOn f (D m) := by
    apply hhurwitz (D m) (fun n => F (s n)) f (hD m) (hconn m)
    · filter_upwards [hs.tendsto_atTop.eventually_ge_atTop m] with n hn
      exact ⟨(hF (s n)).mono (hmono hn), (hFi (s n)).mono (hmono hn)⟩
    · exact hlim.mono (subset_iUnion D m)
    · exact hnonconst m
  intro z hz w hw heq
  obtain ⟨m, hm⟩ := mem_iUnion.mp hz
  obtain ⟨n, hn⟩ := mem_iUnion.mp hw
  exact hfm (max m n) (hmono (le_max_left _ _) hm) (hmono (le_max_right _ _) hn) heq
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NormalizedLimits ===
section
open Set Filter Function Asymptotics Bornology Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem exterior_decay_le_radius {R t : ℝ} (hR : 0 < R) (ht : 2 * R ≤ t) :
    2 * R ^ 2 / t ≤ R := by
  apply (div_le_iff₀ (by linarith : 0 < t)).mpr
  nlinarith
theorem not_constant_of_exterior_decay
    {D : Set ℂ} {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hD : {z : ℂ | 2 * R ≤ ‖z‖} ⊆ D)
    (hbound : ∀ z : ℂ, 2 * R ≤ ‖z‖ → ‖f z - z‖ ≤ 2 * R ^ 2 / ‖z‖) :
    ¬ ∃ c : ℂ, ∀ z ∈ D, f z = c := by
  rintro ⟨c, hc⟩
  let t : ℝ := 2 * R + ‖c‖ + 1
  have ht : 0 < t := by dsimp only [t]; positivity
  have htn : ‖(t : ℂ)‖ = t := by simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hlarge : 2 * R ≤ ‖(t : ℂ)‖ := by
    rw [htn]
    dsimp only [t]
    linarith [norm_nonneg c]
  have hb := (hbound (t : ℂ) hlarge).trans (exterior_decay_le_radius hR hlarge)
  rw [hc _ (hD hlarge)] at hb
  have hnorm := norm_le_norm_sub_add (t : ℂ) c
  rw [norm_sub_rev, htn] at hnorm
  dsimp only [t] at hnorm
  linarith
theorem principal_remainder_of_exterior_decay
    {f : ℂ → ℂ} {R : ℝ}
    (hbound : ∀ z : ℂ, 2 * R ≤ ‖z‖ → ‖f z - z‖ ≤ 2 * R ^ 2 / ‖z‖) :
    (fun z => f z - z) =O[cobounded ℂ] (fun z => z⁻¹) := by
  apply isBigO_iff.mpr
  refine ⟨2 * R ^ 2, ?_⟩
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) (2 * R)] with z hz
  simpa only [norm_inv, div_eq_mul_inv] using hbound z hz
theorem exists_normalized_univalent_limit
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit)
    {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hD : ∀ n, IsOpen (D n)) (hconn : ∀ n, IsConnected (D n))
    (hmono : Monotone D) (hF : ∀ n, DifferentiableOn ℂ (F n) (D n))
    (hFi : ∀ n, InjOn (F n) (D n))
    (hext : {z : ℂ | 2 * R ≤ ‖z‖} ⊆ D 0)
    (hbounded : ∀ n z, z ∈ D n → ‖z‖ ≤ 4 * R → ‖F n z‖ ≤ 5 * R)
    (hdecay : ∀ n z, 2 * R ≤ ‖z‖ → ‖F n z - z‖ ≤ 2 * R ^ 2 / ‖z‖) :
    ∃ (s : ℕ → ℕ) (f : ℂ → ℂ), StrictMono s ∧
      TendstoLocallyUniformlyOn (fun n => F (s n)) f atTop (⋃ n, D n) ∧
      DifferentiableOn ℂ f (⋃ n, D n) ∧ InjOn f (⋃ n, D n) ∧
      (fun z => f z - z) =O[cobounded ℂ] (fun z => z⁻¹) ∧
      ∀ z : ℂ, 2 * R ≤ ‖z‖ → ‖f z - z‖ ≤ 2 * R ^ 2 / ‖z‖ := by
  have hlocal : ∀ K : Set ℂ, IsCompact K → K ⊆ ⋃ n, D n →
      ∃ M : ℝ, ∀ n z, z ∈ K → z ∈ D n → ‖F n z‖ ≤ M := by
    intro K hK _
    obtain ⟨A, hA⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨A + 5 * R, ?_⟩
    intro n z hzK hzD
    have hzA : ‖z‖ ≤ A := by simpa only [mem_closedBall, dist_zero_right] using hA hzK
    by_cases hz : ‖z‖ ≤ 4 * R
    · linarith [hbounded n z hzD hz, norm_nonneg z]
    · have hlarge : 2 * R ≤ ‖z‖ := by linarith
      have hb := (hdecay n z hlarge).trans (exterior_decay_le_radius hR hlarge)
      have hn := norm_le_norm_sub_add (F n z) z
      linarith
  obtain ⟨s, f, hs, hlim⟩ := hmontel D F hD hmono hF hlocal
  have hlimdecay : ∀ z : ℂ, 2 * R ≤ ‖z‖ → ‖f z - z‖ ≤ 2 * R ^ 2 / ‖z‖ := by
    intro z hz
    have hzU : z ∈ ⋃ n, D n := mem_iUnion.mpr ⟨0, hext hz⟩
    exact le_of_tendsto ((hlim.tendsto_at hzU).sub tendsto_const_nhds).norm
      (Eventually.of_forall (fun n => hdecay (s n) z hz))
  have hnonconst (n : ℕ) : ¬ ∃ c : ℂ, ∀ z ∈ D n, f z = c :=
    not_constant_of_exterior_decay hR (hext.trans (hmono (Nat.zero_le n))) hlimdecay
  exact ⟨s, f, hs, hlim, holomorphic_limit_on_exhaustion hD hmono hF hs hlim,
    univalent_limit_on_exhaustion hhurwitz hD hconn hmono hF hFi hs hlim hnonconst,
    principal_remainder_of_exterior_decay hlimdecay, hlimdecay⟩
theorem locally_uniform_subsequence
    {D : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {s : ℕ → ℕ}
    (hlim : TendstoLocallyUniformlyOn F f atTop D) (hs : StrictMono s) :
    TendstoLocallyUniformlyOn (fun n => F (s n)) f atTop D := by
  intro u hu z hz
  obtain ⟨O, hO, h⟩ := hlim u hu z hz
  exact ⟨O, hO, hs.tendsto_atTop.eventually h⟩
theorem exists_normalized_marked_limit
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit)
    {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hD : ∀ n, IsOpen (D n)) (hconn : ∀ n, IsConnected (D n))
    (hmono : Monotone D) (hF : ∀ n, DifferentiableOn ℂ (F n) (D n))
    (hFi : ∀ n, InjOn (F n) (D n))
    (hext : {z : ℂ | 2 * R ≤ ‖z‖} ⊆ D 0)
    (hbounded : ∀ n z, z ∈ D n → ‖z‖ ≤ 4 * R → ‖F n z‖ ≤ 5 * R)
    (hdecay : ∀ n z, 2 * R ≤ ‖z‖ → ‖F n z - z‖ ≤ 2 * R ^ 2 / ‖z‖)
    {B : Type*} [Countable B] (c : ℕ → B → ℂ) (r : ℕ → B → ℝ) {L : ℝ}
    (hc : ∀ n b, ‖c n b‖ ≤ L) (hr : ∀ n b, r n b ∈ Icc 0 L) :
    ∃ (s : ℕ → ℕ) (f : ℂ → ℂ) (c₀ : B → ℂ) (r₀ : B → ℝ),
      StrictMono s ∧
      TendstoLocallyUniformlyOn (fun n => F (s n)) f atTop (⋃ n, D n) ∧
      DifferentiableOn ℂ f (⋃ n, D n) ∧ InjOn f (⋃ n, D n) ∧
      (fun z => f z - z) =O[cobounded ℂ] (fun z => z⁻¹) ∧
      (∀ b, ‖c₀ b‖ ≤ L ∧ r₀ b ∈ Icc 0 L) ∧
      ∀ b, Tendsto (fun n => hausdorffDist (closedBall (c (s n) b) (r (s n) b))
        (closedBall (c₀ b) (r₀ b))) atTop (𝓝 0) := by
  obtain ⟨s, f, hs, hlim, hf, hfi, hnorm, _⟩ := exists_normalized_univalent_limit
    hmontel hhurwitz hR hD hconn hmono hF hFi hext hbounded hdecay
  obtain ⟨t, c₀, r₀, ht, hb, hdisks⟩ :=
    exists_marked_disk_hausdorff_limits (fun n => c (s n)) (fun n => r (s n))
      (fun n b => hc (s n) b) (fun n b => hr (s n) b)
  exact ⟨s ∘ t, f, c₀, r₀, hs.comp ht,
    locally_uniform_subsequence (F := fun n => F (s n)) (s := t) hlim ht,
    hf, hfi, hnorm, hb, hdisks⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SphereModelLimits ===
section
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem finite_part_injOn
    {f fi : Sphere → Sphere} {Q V : Set Sphere}
    (heq : IsSmoothSphereEquivalence f fi Q V)
    (hinf : OnePoint.infty ∈ Q) (hfix : f OnePoint.infty = OnePoint.infty)
    {D : Set ℂ} (hDQ : ∀ z ∈ D, (z : Sphere) ∈ Q) :
    InjOn (fun z : ℂ => finiteCoord (f (z : Sphere))) D := by
  intro z hz w hw he
  apply OnePoint.coe_injective
  apply heq.bijOn.injOn (hDQ z hz) (hDQ w hw)
  calc
    f (z : Sphere) = ((finiteCoord (f (z : Sphere)) : ℂ) : Sphere) :=
      (coe_finiteCoord (heq.finite_forward hinf hfix (hDQ z hz))).symm
    _ = ((finiteCoord (f (w : Sphere)) : ℂ) : Sphere) := congrArg ((↑) : ℂ → Sphere) he
    _ = f (w : Sphere) := coe_finiteCoord (heq.finite_forward hinf hfix (hDQ w hw))
theorem finite_part_differentiableOn
    {f fi : Sphere → Sphere} {Q V : Set Sphere}
    (heq : IsSmoothSphereEquivalence f fi Q V)
    (hinf : OnePoint.infty ∈ Q) (hfix : f OnePoint.infty = OnePoint.infty)
    {D : Set ℂ} (hD : IsOpen D) (hDQ : ∀ z ∈ D, (z : Sphere) ∈ Q)
    (hconf : IsConformalOn f (((↑) : ℂ → Sphere) '' D)) :
    DifferentiableOn ℂ (fun z : ℂ => finiteCoord (f (z : Sphere))) D := by
  intro z hz
  exact (analyticAt_finite_map_of_conformal (OnePoint.isOpenMap_coe D hD)
    hconf (mem_image_of_mem _ hz)
    (heq.finite_forward hinf hfix (hDQ z hz))).differentiableAt.differentiableWithinAt
theorem normalized_sphere_model_exterior_decay
    (harea : ExteriorCoefficientAreaTheorem)
    {f fi : Sphere → Sphere} {Q V : Set Sphere}
    (heq : IsSmoothSphereEquivalence f fi Q V) {R : ℝ} (hR : 0 < R)
    (hsource : ((((↑) : ℂ → Sphere) '' Metric.ball 0 R)ᶜ) ⊆ Q)
    (hconf : IsConformalOn f ((((↑) : ℂ → Sphere) '' Metric.closedBall 0 R)ᶜ))
    (hnorm : IsPrincipalNormalized f) :
    ∀ z : ℂ, 2 * R ≤ ‖z‖ →
      ‖finiteCoord (f (z : Sphere)) - z‖ ≤ 2 * R ^ 2 / ‖z‖ := by
  have hinf : OnePoint.infty ∈ Q := hsource (by simp)
  have hDQ : ∀ z : ℂ, z ∈ {z | R < ‖z‖} → (z : Sphere) ∈ Q := by
    intro z hz
    apply hsource
    simpa only [OnePoint.coe_injective.mem_set_image, Metric.mem_ball,
      dist_zero_right, mem_compl_iff, not_lt] using hz.le
  apply harea.scaled_exterior_decay hR
  · apply finite_part_differentiableOn heq hinf hnorm.1
      (isOpen_lt continuous_const continuous_norm) hDQ
    apply hconf.mono
    rintro _ ⟨z, hz, rfl⟩
    simpa only [OnePoint.coe_injective.mem_set_image, Metric.mem_closedBall,
      dist_zero_right, mem_compl_iff, not_le] using (show R < ‖z‖ from hz)
  · exact finite_part_injOn heq hinf hnorm.1 hDQ
  · exact hnorm.2
theorem exists_normalized_limit_of_sphere_models
    (harea : ExteriorCoefficientAreaTheorem)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit)
    (f fi : ℕ → Sphere → Sphere) (Q V : ℕ → Set Sphere)
    (heq : ∀ n, IsSmoothSphereEquivalence (f n) (fi n) (Q n) (V n))
    (hV : ∀ n, IsOpen (V n))
    {D : ℕ → Set ℂ} (hD : ∀ n, IsOpen (D n))
    (hconn : ∀ n, IsConnected (D n)) (hmono : Monotone D)
    (hDQ : ∀ n z, z ∈ D n → (z : Sphere) ∈ Q n)
    (hcore : ∀ n, IsConformalOn (f n) (((↑) : ℂ → Sphere) '' D n))
    {R : ℝ} (hR : 0 < R)
    (hsource : ∀ n, ((((↑) : ℂ → Sphere) '' Metric.ball 0 R)ᶜ) ⊆ Q n)
    (hconf : ∀ n, IsConformalOn (f n)
      ((((↑) : ℂ → Sphere) '' Metric.closedBall 0 R)ᶜ))
    (hnorm : ∀ n, IsPrincipalNormalized (f n))
    (hext : {z : ℂ | 2 * R ≤ ‖z‖} ⊆ D 0) :
    ∃ (s : ℕ → ℕ) (F : ℂ → ℂ), StrictMono s ∧
      TendstoLocallyUniformlyOn (fun n (z : ℂ) => finiteCoord (f (s n) (z : Sphere))) F
        atTop (⋃ n, D n) ∧
      DifferentiableOn ℂ F (⋃ n, D n) ∧ InjOn F (⋃ n, D n) ∧
      (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹) ∧
      ∀ z : ℂ, 2 * R ≤ ‖z‖ → ‖F z - z‖ ≤ 2 * R ^ 2 / ‖z‖ := by
  have hinf (n : ℕ) : OnePoint.infty ∈ Q n := hsource n (by simp)
  apply exists_normalized_univalent_limit hmontel hhurwitz hR hD hconn hmono
    (fun n => finite_part_differentiableOn (heq n) (hinf n) (hnorm n).1
      (hD n) (hDQ n) (hcore n))
    (fun n => finite_part_injOn (heq n) (hinf n) (hnorm n).1 (hDQ n)) hext
  · intro n z hz hzn
    obtain ⟨_, hbound⟩ := normalized_model_uniform_bound harea (heq n) (hV n)
      hR (hsource n) (hconf n) (hnorm n)
    obtain ⟨w, hw, hweq⟩ := hbound z (hDQ n z hz) hzn
    have he : w = finiteCoord (f n (z : Sphere)) := by
      have := congrArg finiteCoord hweq
      simpa only [finiteCoord_coe] using this
    simpa only [Metric.mem_closedBall, dist_zero_right, he] using hw
  · intro n
    exact normalized_sphere_model_exterior_decay harea (heq n) hR
      (hsource n) (hconf n) (hnorm n)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.LimitSphereExtension ===
section
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def extendAtInfinity (F : ℂ → ℂ) : Sphere → Sphere :=
  fun p => p.elim OnePoint.infty (fun z => (F z : Sphere))
@[simp] theorem extendAtInfinity_infty (F : ℂ → ℂ) :
    extendAtInfinity F OnePoint.infty = OnePoint.infty := rfl
@[simp] theorem extendAtInfinity_coe (F : ℂ → ℂ) (z : ℂ) :
    extendAtInfinity F (z : Sphere) = (F z : Sphere) := rfl
theorem principal_remainder_tendsto_zero {F : ℂ → ℂ}
    (hF : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    Tendsto (fun z => F z - z) (cobounded ℂ) (𝓝 0) :=
  hF.trans_tendsto (tendsto_inv₀_cobounded (α := ℂ))
theorem principal_tendsto_cobounded {F : ℂ → ℂ}
    (hF : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    Tendsto F (cobounded ℂ) (cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  apply tendsto_atTop.mpr
  intro A
  have hb : ∀ᶠ z in cobounded ℂ, ‖F z - z‖ ≤ 1 := by
    have hn : Tendsto (fun z => ‖F z - z‖) (cobounded ℂ) (𝓝 (0 : ℝ)) := by
      simpa only [norm_zero] using (principal_remainder_tendsto_zero hF).norm
    have h := hn.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    exact h.mono (fun _ hz => hz.le)
  filter_upwards [hb, eventually_cobounded_le_norm (E := ℂ) (A + 1)] with z hz hzn
  have hn := norm_le_norm_sub_add z (F z)
  rw [norm_sub_rev] at hn
  linarith
theorem continuousAt_extendAtInfinity_infty {F : ℂ → ℂ}
    (hF : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    ContinuousAt (extendAtInfinity F) OnePoint.infty := by
  rw [OnePoint.continuousAt_infty']
  change Tendsto (fun z : ℂ => (F z : Sphere)) (coclosedCompact ℂ) (𝓝 OnePoint.infty)
  have hcoe : Tendsto ((↑) : ℂ → Sphere) (cobounded ℂ) (𝓝 OnePoint.infty) := by
    simpa only [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] using
      (OnePoint.tendsto_coe_infty (X := ℂ))
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  exact hcoe.comp (principal_tendsto_cobounded hF)
theorem hasDerivAt_extendAtInfinity_chart {F : ℂ → ℂ}
    (hF : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    HasDerivAt (fun u => chart OnePoint.infty
      (extendAtInfinity F (chartSymm OnePoint.infty u))) 1 0 := by
  let G : ℂ → ℂ := fun u => chart OnePoint.infty
    (extendAtInfinity F (chartSymm OnePoint.infty u))
  have hG0 : G 0 = 0 := by simp [G, chart, chartSymm, sphereInv, finiteCoord]
  have hGu (u : ℂ) (hu : u ≠ 0) : G u = (F u⁻¹)⁻¹ := by
    simp only [G, chart, chartSymm, ite_true]
    have hsu : sphereInv (u : Sphere) = (u⁻¹ : ℂ) := by simp [sphereInv, hu]
    rw [hsu, extendAtInfinity_coe, finiteCoord_sphereInv_coe]
  have hid : Tendsto (fun u : ℂ => u) (𝓝[≠] (0 : ℂ)) (𝓝 0) := nhdsWithin_le_nhds
  have he := hid.mul ((principal_remainder_tendsto_zero hF).comp
    (tendsto_inv₀_nhdsNE_zero (α := ℂ)))
  have hprod : Tendsto (fun u : ℂ => u * F u⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℂ))).add he
    simp only [zero_mul, add_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u ≠ 0 := hu
    change 1 + u * (F u⁻¹ - u⁻¹) = u * F u⁻¹
    rw [mul_sub, mul_inv_cancel₀ hu']
    ring
  apply hasDerivAt_iff_tendsto_slope.mpr
  have h := hprod.inv₀ one_ne_zero
  simp only [inv_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u ≠ 0 := hu
  change (u * F u⁻¹)⁻¹ = slope G 0 u
  rw [slope_def_field, hG0, sub_zero, sub_zero, hGu u hu', div_eq_mul_inv, mul_inv_rev]
theorem isConformalAt_extendAtInfinity_infty {F : ℂ → ℂ}
    (hF : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    IsConformalAt (extendAtInfinity F) OnePoint.infty := by
  refine ⟨continuousAt_extendAtInfinity_infty hF, 1, one_ne_zero, ?_⟩
  simpa only [extendAtInfinity_infty, chart_infty_self] using hasDerivAt_extendAtInfinity_chart hF
theorem isPrincipalNormalized_extendAtInfinity {F : ℂ → ℂ}
    (hF : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    IsPrincipalNormalized (extendAtInfinity F) :=
  ⟨rfl, by simpa only [extendAtInfinity_coe, finiteCoord_coe] using hF⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.LimitConformality ===
section
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def HurwitzZeroFreeLimit : Prop :=
  ∀ (D : Set ℂ) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ),
    IsOpen D → IsConnected D →
    (∀ᶠ n in atTop, DifferentiableOn ℂ (F n) D ∧ ∀ z ∈ D, F n z ≠ 0) →
    TendstoLocallyUniformlyOn F f atTop D →
    (∀ z ∈ D, f z = 0) ∨ (∀ z ∈ D, f z ≠ 0)
theorem finite_part_deriv_ne_zero
    {f : Sphere → Sphere} {z : ℂ}
    (hf : IsConformalAt f (z : Sphere)) (hfinite : f (z : Sphere) ≠ OnePoint.infty) :
    deriv (fun w : ℂ => finiteCoord (f (w : Sphere))) z ≠ 0 := by
  obtain ⟨_, d, hd, hder⟩ := hf
  have he : (fun w => chart (f (z : Sphere)) (f (chartSymm (z : Sphere) w))) =
      (fun w : ℂ => finiteCoord (f (w : Sphere))) := by
    funext w
    simp only [chart, hfinite, ite_false, chartSymm_coe_apply]
  rw [he, chart_coe_self] at hder
  rwa [hder.deriv]
theorem deriv_ne_zero_of_holomorphic_limits
    (hhurwitz : HurwitzZeroFreeLimit)
    {D : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hD : IsOpen D) (hconn : IsConnected D)
    (hF : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) D ∧ ∀ z ∈ D, deriv (F n) z ≠ 0)
    (hlim : TendstoLocallyUniformlyOn F f atTop D)
    (hnonconst : ¬ ∃ c : ℂ, ∀ z ∈ D, f z = c) :
    ∀ z ∈ D, deriv f z ≠ 0 := by
  have hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) D := hF.mono fun _ h => h.1
  have hderdiff : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (deriv (F n)) D ∧ ∀ z ∈ D, deriv (F n) z ≠ 0 := by
    filter_upwards [hF] with n hn
    exact ⟨hn.1.deriv hD, hn.2⟩
  have hderlim := hlim.deriv hdiff hD
  rcases hhurwitz D (fun n => deriv (F n)) (deriv f) hD hconn hderdiff hderlim with hz | hn
  · exact (hnonconst (hD.exists_is_const_of_deriv_eq_zero hconn.isPreconnected
      (hlim.differentiableOn hdiff hD) (fun z hzD => hz z hzD))).elim
  · exact hn
theorem deriv_ne_zero_on_exhaustion
    (hhurwitz : HurwitzZeroFreeLimit)
    {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {s : ℕ → ℕ} {f : ℂ → ℂ}
    (hD : ∀ n, IsOpen (D n)) (hconn : ∀ n, IsConnected (D n)) (hmono : Monotone D)
    (hF : ∀ n, DifferentiableOn ℂ (F n) (D n))
    (hFn : ∀ n z, z ∈ D n → deriv (F n) z ≠ 0) (hs : StrictMono s)
    (hlim : TendstoLocallyUniformlyOn (fun n => F (s n)) f atTop (⋃ n, D n))
    (hnonconst : ∀ n, ¬ ∃ c : ℂ, ∀ z ∈ D n, f z = c) :
    ∀ z ∈ ⋃ n, D n, deriv f z ≠ 0 := by
  intro z hz
  obtain ⟨m, hm⟩ := mem_iUnion.mp hz
  apply deriv_ne_zero_of_holomorphic_limits hhurwitz (hD m) (hconn m) ?_
    (hlim.mono (subset_iUnion D m)) (hnonconst m) z hm
  filter_upwards [hs.tendsto_atTop.eventually_ge_atTop m] with n hn
  exact ⟨(hF (s n)).mono (hmono hn), fun w hw => hFn (s n) w (hmono hn hw)⟩
theorem isConformalAt_extendAtInfinity_coe
    {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z) (hd : deriv F z ≠ 0) :
    IsConformalAt (extendAtInfinity F) (z : Sphere) := by
  refine ⟨OnePoint.continuousAt_coe.mpr ?_, deriv F z, hd, ?_⟩
  · exact OnePoint.continuous_coe.continuousAt.comp hF.continuousAt
  · simpa only [extendAtInfinity_coe, chart_coe_apply, chartSymm_coe_apply,
      chart_coe_self, finiteCoord_coe] using hF.hasDerivAt
theorem isConformalOn_extendAtInfinity
    {D : Set ℂ} {F : ℂ → ℂ} (hD : IsOpen D) (hF : DifferentiableOn ℂ F D)
    (hd : ∀ z ∈ D, deriv F z ≠ 0)
    (hnorm : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹)) :
    IsConformalOn (extendAtInfinity F) (((↑) : ℂ → Sphere) '' D ∪ {OnePoint.infty}) := by
  rintro p (⟨z, hz, rfl⟩ | hp)
  · exact isConformalAt_extendAtInfinity_coe
      ((hF z hz).differentiableAt (hD.mem_nhds hz)) (hd z hz)
  · rw [mem_singleton_iff] at hp
    subst p
    exact isConformalAt_extendAtInfinity_infty hnorm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NormalizedLimitEquivalence ===
section
open Set Filter Function Asymptotics Bornology
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem isOpen_finite_domain_with_infty
    {D : Set ℂ} (hD : IsOpen D) {R : ℝ}
    (hext : {z : ℂ | R ≤ ‖z‖} ⊆ D) :
    IsOpen (((↑) : ℂ → Sphere) '' D ∪ {OnePoint.infty}) := by
  have hc : IsCompact Dᶜ := by
    apply (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hD.isClosed_compl
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hn
    exact hz (hext (le_of_lt (lt_of_not_ge hn)))
  apply (OnePoint.isOpen_iff_of_mem' (by simp)).mpr
  simpa only [preimage_union, OnePoint.coe_injective.preimage_image,
    OnePoint.coe_preimage_infty, union_empty] using And.intro hc hD
theorem injOn_extendAtInfinity
    {D : Set ℂ} {F : ℂ → ℂ} (hF : InjOn F D) :
    InjOn (extendAtInfinity F) (((↑) : ℂ → Sphere) '' D ∪ {OnePoint.infty}) := by
  rintro p (⟨z, hz, rfl⟩ | hp) q (⟨w, hw, rfl⟩ | hq) he
  · exact congrArg ((↑) : ℂ → Sphere) (hF hz hw (OnePoint.coe_injective he))
  · rw [mem_singleton_iff] at hq
    subst q
    exact (OnePoint.coe_ne_infty (F z) he).elim
  · rw [mem_singleton_iff] at hp
    subst p
    exact (OnePoint.coe_ne_infty (F w) he.symm).elim
  · rw [mem_singleton_iff] at hp hq
    exact hp.trans hq.symm
theorem normalized_limit_conformal_equivalence
    {D : Set ℂ} {F : ℂ → ℂ} (hD : IsOpen D)
    (hF : DifferentiableOn ℂ F D) (hFi : InjOn F D)
    (hd : ∀ z ∈ D, deriv F z ≠ 0)
    (hnorm : (fun z => F z - z) =O[cobounded ℂ] (fun z => z⁻¹))
    {R : ℝ} (hext : {z : ℂ | R ≤ ‖z‖} ⊆ D) :
    IsConformalEquivalence (extendAtInfinity F)
      (((↑) : ℂ → Sphere) '' D ∪ {OnePoint.infty})
      (extendAtInfinity F '' (((↑) : ℂ → Sphere) '' D ∪ {OnePoint.infty})) :=
  isConformalEquivalence_of_injOn (isConformalOn_extendAtInfinity hD hF hd hnorm)
    (isOpen_finite_domain_with_infty hD hext) (injOn_extendAtInfinity hFi)
theorem exists_conformal_limit_of_sphere_models
    (harea : ExteriorCoefficientAreaTheorem)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit)
    (hzero : HurwitzZeroFreeLimit)
    (f fi : ℕ → Sphere → Sphere) (Q V : ℕ → Set Sphere)
    (heq : ∀ n, IsSmoothSphereEquivalence (f n) (fi n) (Q n) (V n))
    (hV : ∀ n, IsOpen (V n))
    {D : ℕ → Set ℂ} (hD : ∀ n, IsOpen (D n))
    (hconn : ∀ n, IsConnected (D n)) (hmono : Monotone D)
    (hDQ : ∀ n z, z ∈ D n → (z : Sphere) ∈ Q n)
    (hcore : ∀ n, IsConformalOn (f n) (((↑) : ℂ → Sphere) '' D n))
    {R : ℝ} (hR : 0 < R)
    (hsource : ∀ n, ((((↑) : ℂ → Sphere) '' Metric.ball 0 R)ᶜ) ⊆ Q n)
    (hconf : ∀ n, IsConformalOn (f n)
      ((((↑) : ℂ → Sphere) '' Metric.closedBall 0 R)ᶜ))
    (hnorm : ∀ n, IsPrincipalNormalized (f n))
    (hext : {z : ℂ | 2 * R ≤ ‖z‖} ⊆ D 0) :
    ∃ (s : ℕ → ℕ) (F : ℂ → ℂ), StrictMono s ∧
      TendstoLocallyUniformlyOn (fun n (z : ℂ) => finiteCoord (f (s n) (z : Sphere))) F
        atTop (⋃ n, D n) ∧
      IsPrincipalNormalized (extendAtInfinity F) ∧
      IsConformalEquivalence (extendAtInfinity F)
        (((↑) : ℂ → Sphere) '' (⋃ n, D n) ∪ {OnePoint.infty})
        (extendAtInfinity F '' (((↑) : ℂ → Sphere) '' (⋃ n, D n) ∪ {OnePoint.infty})) := by
  obtain ⟨s, F, hs, hlim, hF, hFi, hFnorm, hdecay⟩ :=
    exists_normalized_limit_of_sphere_models harea hmontel hhurwitz f fi Q V heq hV
      hD hconn hmono hDQ hcore hR hsource hconf hnorm hext
  have hinf (n : ℕ) : OnePoint.infty ∈ Q n := hsource n (by simp)
  have hdiff (n : ℕ) :
      DifferentiableOn ℂ (fun z : ℂ => finiteCoord (f n (z : Sphere))) (D n) :=
    finite_part_differentiableOn (heq n) (hinf n) (hnorm n).1 (hD n) (hDQ n) (hcore n)
  have hnonzero (n : ℕ) (z : ℂ) (hz : z ∈ D n) :
      deriv (fun w : ℂ => finiteCoord (f n (w : Sphere))) z ≠ 0 :=
    finite_part_deriv_ne_zero (hcore n _ (mem_image_of_mem _ hz))
      ((heq n).finite_forward (hinf n) (hnorm n).1 (hDQ n z hz))
  have hnonconst (n : ℕ) : ¬ ∃ c : ℂ, ∀ z ∈ D n, F z = c :=
    not_constant_of_exterior_decay hR (hext.trans (hmono (Nat.zero_le n))) hdecay
  have hd := deriv_ne_zero_on_exhaustion hzero hD hconn hmono hdiff hnonzero hs hlim hnonconst
  refine ⟨s, F, hs, hlim, isPrincipalNormalized_extendAtInfinity hFnorm, ?_⟩
  exact normalized_limit_conformal_equivalence (isOpen_iUnion hD) hF hFi hd hFnorm
    (hext.trans (subset_iUnion D 0))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ConnectedCoreExhaustion ===
section
open Set Filter Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_connected_plane_exhaustion
    {G : Set ℂ} (hG : IsOpen G) (hconn : IsConnected G)
    {z₀ : ℂ} (hz₀ : z₀ ∈ G) :
    ∃ U : ℕ → Set ℂ,
      (∀ n, IsOpen (U n)) ∧ (∀ n, IsConnected (U n)) ∧ Monotone U ∧
      (∀ n, IsCompact (closure (U n)) ∧ closure (U n) ⊆ G) ∧
      (⋃ n, U n) = G ∧ z₀ ∈ U 0 := by
  let : LocallyCompactSpace G := hG.locallyCompactSpace
  let : LocallyPathConnectedSpace G := hG.locallyPathConnectedSpace
  let C := CompactExhaustion.choice G
  let x₀ : G := ⟨z₀, hz₀⟩
  obtain ⟨k₀, hk₀⟩ := C.exists_mem x₀
  let A : ℕ → Set G := fun n => connectedComponentIn (interior (C (n + k₀ + 1))) x₀
  have hxA (n : ℕ) : x₀ ∈ A n := by
    apply mem_connectedComponentIn
    apply C.subset_interior (by omega : k₀ < n + k₀ + 1)
    exact hk₀
  have hAo (n : ℕ) : IsOpen (A n) := isOpen_interior.connectedComponentIn
  have hAc (n : ℕ) : IsConnected (A n) :=
    ⟨⟨x₀, hxA n⟩, isPreconnected_connectedComponentIn⟩
  have hAm : Monotone A := by
    intro m n hmn
    exact connectedComponentIn_mono _ (interior_mono (C.subset (by omega)))
  let U : ℕ → Set ℂ := fun n => Subtype.val '' A n
  have hUclosed (n : ℕ) : closure (U n) ⊆ Subtype.val '' C (n + k₀ + 1) := by
    apply closure_minimal _ ((C.isCompact _).image continuous_subtype_val).isClosed
    exact image_mono ((connectedComponentIn_subset _ _).trans interior_subset)
  refine ⟨U, fun n => hG.isOpenMap_subtype_val _ (hAo n),
    fun n => (hAc n).image _ continuous_subtype_val.continuousOn,
    fun m n hmn => image_mono (hAm hmn), ?_, ?_, ⟨x₀, hxA 0, rfl⟩⟩
  · intro n
    exact ⟨((C.isCompact _).image continuous_subtype_val).of_isClosed_subset
      isClosed_closure (hUclosed n), (hUclosed n).trans (by rintro _ ⟨x, _, rfl⟩; exact x.property)⟩
  · apply Subset.antisymm
    · exact iUnion_subset fun n => by rintro _ ⟨x, _, rfl⟩; exact x.property
    · intro z hz
      let x : G := ⟨z, hz⟩
      have hj : Joined x₀ x := (hG.isConnected_iff_isPathConnected.mp hconn).joinedIn
        z₀ hz₀ z hz |>.joined_subtype
      let γ := hj.somePath
      obtain ⟨k, hk⟩ := C.exists_superset_of_isCompact (isCompact_range γ.continuous)
      have hrange : range γ ⊆ interior (C (k + k₀ + 1)) :=
        hk.trans (C.subset_interior (by omega : k < k + k₀ + 1))
      have hx : x ∈ A k :=
        (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn
          (by exact ⟨0, γ.source⟩) hrange (by exact ⟨1, γ.target⟩)
      exact mem_iUnion.mpr ⟨k, x, hx, rfl⟩
theorem exists_cofinite_connected_plane_exhaustion
    {G : Set ℂ} (hG : IsOpen G) (hconn : IsConnected G)
    {R : ℝ} (hR : 0 < R) (hext : {z : ℂ | R ≤ ‖z‖} ⊆ G) :
    ∃ D : ℕ → Set ℂ,
      (∀ n, IsOpen (D n)) ∧ (∀ n, IsConnected (D n)) ∧ Monotone D ∧
      (∀ n, closure (D n) ⊆ G) ∧ (⋃ n, D n) = G ∧
      {z : ℂ | 2 * R ≤ ‖z‖} ⊆ D 0 := by
  let z₀ : ℂ := (2 * R : ℝ)
  have hnorm : ‖z₀‖ = 2 * R := by
    simp only [z₀, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * R)]
  have hz₀ : z₀ ∈ G := hext (by change R ≤ ‖z₀‖; rw [hnorm]; linarith)
  obtain ⟨U, hUo, hUc, hUm, hUcl, hUunion, hbase⟩ :=
    exists_connected_plane_exhaustion hG hconn hz₀
  let E : Set ℂ := (closedBall (0 : ℂ) R)ᶜ
  have hEo : IsOpen E := isClosed_closedBall.isOpen_compl
  have hEc : IsConnected E := isConnected_complex_exterior_closedBall hR.le
  have hzE : z₀ ∈ E := by
    simpa only [E, mem_compl_iff, mem_closedBall, dist_zero_right, not_le, hnorm] using
      (by linarith : R < 2 * R)
  have hEcl : closure E ⊆ G := by
    rw [closure_compl, interior_closedBall (0 : ℂ) hR.ne']
    intro z hz
    apply hext
    change R ≤ ‖z‖
    simpa only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hz
  refine ⟨fun n => U n ∪ E, fun n => (hUo n).union hEo,
    fun n => (hUc n).union ⟨z₀, hUm (Nat.zero_le n) hbase, hzE⟩ hEc,
    fun m n hmn => union_subset_union_left E (hUm hmn), ?_, ?_, ?_⟩
  · intro n
    rw [closure_union]
    exact union_subset (hUcl n).2 hEcl
  · ext z
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨n, hz | hz⟩
      · exact (hUcl n).2 (subset_closure hz)
      · exact hEcl (subset_closure hz)
    · intro hz
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hUunion.symm ▸ hz)
      exact ⟨n, Or.inl hn⟩
  · intro z hz
    right
    have hz' : 2 * R ≤ ‖z‖ := hz
    change z ∉ closedBall (0 : ℂ) R
    rw [mem_closedBall, dist_zero_right, not_le]
    linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SphereCoreExhaustion ===
section
open Set Filter Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem isClosed_finite_set_with_infty {C : Set ℂ} (hC : IsClosed C) :
    IsClosed (((↑) : ℂ → Sphere) '' C ∪ {OnePoint.infty}) := by
  have he : (((↑) : ℂ → Sphere) '' C ∪ {OnePoint.infty})ᶜ =
      ((↑) : ℂ → Sphere) '' Cᶜ := by
    ext p
    cases p using OnePoint.rec with
    | infty => simp
    | coe z => simp only [mem_compl_iff, mem_union, OnePoint.coe_injective.mem_set_image,
        mem_singleton_iff, OnePoint.coe_ne_infty, or_false]
  rw [← isOpen_compl_iff, he]
  exact OnePoint.isOpen_image_coe.mpr hC.isOpen_compl
theorem exists_sphere_connected_core_exhaustion
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) :
    ∃ (R : ℝ) (D : ℕ → Set ℂ) (K : ℕ → Set Sphere),
      0 < R ∧ (∀ n, IsOpen (D n)) ∧ (∀ n, IsConnected (D n)) ∧ Monotone D ∧
      (∀ n, K n = ((↑) : ℂ → Sphere) '' closure (D n) ∪ {OnePoint.infty}) ∧
      (∀ n, IsCompact (K n) ∧ K n ⊆ G) ∧
      (∀ n, ((↑) : ℂ → Sphere) '' D n ∪ {OnePoint.infty} ⊆ interior (K n)) ∧
      (⋃ n, ((↑) : ℂ → Sphere) '' D n ∪ {OnePoint.infty}) = G ∧
      {z : ℂ | 2 * R ≤ ‖z‖} ⊆ D 0 ∧
      ((((↑) : ℂ → Sphere) '' ball 0 R)ᶜ) ⊆ G := by
  let A : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' G
  have hA : IsOpen A := hG.preimage OnePoint.continuous_coe
  have hAc : IsCompact Aᶜ := ((OnePoint.isOpen_iff_of_mem hinf).mp hG).2
  obtain ⟨R, hR, hbound⟩ := hAc.isBounded.exists_pos_norm_lt
  have hext : {z : ℂ | R ≤ ‖z‖} ⊆ A := by
    intro z hz
    by_contra hzA
    exact (not_lt_of_ge hz) (hbound z hzA)
  have hAn : A.Nonempty := by
    refine ⟨(R : ℂ), hext ?_⟩
    change R ≤ ‖(R : ℂ)‖
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, le_refl]
  have hconnA : IsConnected A := ⟨hAn,
    (finite_part_connected_unbounded hconn.isPreconnected (mem_interior_iff_mem_nhds.mpr (hG.mem_nhds hinf))).1⟩
  obtain ⟨D, hDo, hDc, hDm, hDcl, hDunion, hDexterior⟩ :=
    exists_cofinite_connected_plane_exhaustion hA hconnA hR hext
  let K : ℕ → Set Sphere := fun n => ((↑) : ℂ → Sphere) '' closure (D n) ∪ {OnePoint.infty}
  have hDG (n : ℕ) : ((↑) : ℂ → Sphere) '' D n ∪ {OnePoint.infty} ⊆ G := by
    rintro p (⟨z, hz, rfl⟩ | hp)
    · exact hDcl n (subset_closure hz)
    · exact mem_singleton_iff.mp hp ▸ hinf
  have hDE (n : ℕ) : {z : ℂ | 2 * R ≤ ‖z‖} ⊆ D n :=
    hDexterior.trans (hDm (Nat.zero_le n))
  refine ⟨R, D, K, hR, hDo, hDc, hDm, fun _ => rfl, ?_, ?_, ?_, hDexterior, ?_⟩
  · intro n
    refine ⟨(isClosed_finite_set_with_infty isClosed_closure).isCompact, ?_⟩
    rintro p (⟨z, hz, rfl⟩ | hp)
    · exact hDcl n hz
    · exact mem_singleton_iff.mp hp ▸ hinf
  · intro n
    apply interior_maximal ?_ (isOpen_finite_domain_with_infty (hDo n) (hDE n))
    exact union_subset_union_left _ (image_mono subset_closure)
  · apply Subset.antisymm (iUnion_subset hDG)
    intro p hp
    cases p using OnePoint.rec with
    | infty => exact mem_iUnion.mpr ⟨0, Or.inr rfl⟩
    | coe z =>
      have hz : z ∈ A := hp
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hDunion.symm ▸ hz)
      exact mem_iUnion.mpr ⟨n, Or.inl ⟨z, hn, rfl⟩⟩
  · intro p hp
    cases p using OnePoint.rec with
    | infty => exact hinf
    | coe z =>
      apply hext
      change R ≤ ‖z‖
      simpa only [OnePoint.coe_injective.mem_set_image, mem_compl_iff, mem_ball,
        dist_zero_right, not_lt] using hp
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ConnectedCoreNeighborhood ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem closure_finite_domain_with_infty (D : Set ℂ) :
    closure (((↑) : ℂ → Sphere) '' D ∪ {OnePoint.infty}) =
      ((↑) : ℂ → Sphere) '' closure D ∪ {OnePoint.infty} := by
  apply Subset.antisymm
  · exact closure_minimal (union_subset_union_left _ (image_mono subset_closure))
      (isClosed_finite_set_with_infty isClosed_closure)
  · apply union_subset
    · exact (image_closure_subset_closure_image OnePoint.continuous_coe).trans
        (closure_mono subset_union_left)
    · exact subset_union_right.trans subset_closure
theorem isConnected_finite_domain_with_infty
    {D : Set ℂ} (hD : IsConnected D) {R : ℝ}
    (hext : {z : ℂ | R ≤ ‖z‖} ⊆ D) :
    IsConnected (((↑) : ℂ → Sphere) '' D ∪ {OnePoint.infty}) := by
  have hunbounded : ¬ Bornology.IsBounded D := by
    intro h
    have hc := (isBounded_closedBall (x := (0 : ℂ)) (r := R)).union h
    apply NormedSpace.unbounded_univ ℝ ℂ
    apply hc.subset
    intro z _
    by_cases hz : ‖z‖ ≤ R
    · exact Or.inl (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)
    · exact Or.inr (hext (le_of_lt (lt_of_not_ge hz)))
  have hinf := infty_mem_closure_image_of_unbounded hunbounded
  apply (hD.image _ OnePoint.continuous_coe.continuousOn).subset_closure subset_union_left
  exact union_subset subset_closure (singleton_subset_iff.mpr hinf)
theorem exists_compact_connected_core_neighborhood
    {G S : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hS : IsCompact S) (hSG : S ⊆ G) :
    ∃ P : Set Sphere, IsCompact P ∧ IsConnected P ∧ P ⊆ G ∧
      S ⊆ interior P ∧ OnePoint.infty ∈ interior P := by
  obtain ⟨R, D, K, hR, hDo, hDc, hDm, hKdef, hK, hDK, hcover, hext, _⟩ :=
    exists_sphere_connected_core_exhaustion hG hconn hinf
  let U : ℕ → Set Sphere := fun n => ((↑) : ℂ → Sphere) '' D n ∪ {OnePoint.infty}
  have hUo (n : ℕ) : IsOpen (U n) :=
    isOpen_finite_domain_with_infty (hDo n) (hext.trans (hDm (Nat.zero_le n)))
  have hUm : Monotone U := fun _ _ h => union_subset_union_left _ (image_mono (hDm h))
  obtain ⟨n, hn⟩ := hS.elim_directed_cover U hUo
    (fun p hp => hcover.symm ▸ hSG hp) hUm.directed_le
  refine ⟨K n, (hK n).1, ?_, (hK n).2, hn.trans (hDK n), hDK n (Or.inr rfl)⟩
  rw [hKdef n, ← closure_finite_domain_with_infty]
  exact (isConnected_finite_domain_with_infty (hDc n)
    (hext.trans (hDm (Nat.zero_le n)))).closure
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ClosedJordanCore ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def closedJordanCore {I : Type*} (H : I → ℂ ≃ₜ ℂ) : Set Sphere :=
  (⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (H i))ᶜ
theorem interior_finite_disjoint_closed
    {I : Type*} [Finite I] (C : I → Set Sphere)
    (hC : ∀ i, IsClosed (C i)) (hd : Pairwise (Disjoint on C)) :
    interior (⋃ i, C i) = ⋃ i, interior (C i) := by
  classical
  apply Subset.antisymm
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp (interior_subset hp)
    let B : Set Sphere := ⋃ j : {j : I // j ≠ i}, C j
    have hB : IsClosed B := isClosed_iUnion_of_finite fun j => hC j
    have hpB : p ∉ B := by
      intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact Set.disjoint_left.mp (hd j.property.symm) hi hj
    have hsub : interior (⋃ j, C j) ∩ Bᶜ ⊆ C i := by
      rintro q ⟨hq, hqB⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (interior_subset hq)
      by_cases hji : j = i
      · exact hji ▸ hj
      · exact (hqB (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)).elim
    exact mem_iUnion.mpr ⟨i, interior_maximal hsub (isOpen_interior.inter hB.isOpen_compl) ⟨hp, hpB⟩⟩
  · exact iUnion_subset fun i => interior_mono (subset_iUnion C i)
theorem interior_closedTerminalCap (H : ℂ ≃ₜ ℂ) :
    interior (closedTerminalCap H) = ((↑) : ℂ → Sphere) '' jordanInterior H := by
  ext p
  cases p using OnePoint.rec with
  | infty =>
    have hnot : OnePoint.infty ∉ closedTerminalCap H := by
      rintro ⟨z, _, hz⟩
      exact OnePoint.coe_ne_infty z hz
    simp only [OnePoint.infty_notMem_image_coe, iff_false]
    exact fun h => hnot (interior_subset h)
  | coe z =>
    change z ∈ ((↑) : ℂ → Sphere) ⁻¹' interior (closedTerminalCap H) ↔ _
    rw [OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_interior_eq_interior_preimage
      OnePoint.continuous_coe]
    simp only [closedTerminalCap, OnePoint.coe_injective.preimage_image,
      interior_closure_jordanInterior, OnePoint.coe_injective.mem_set_image]
theorem interior_closedJordanCore {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ) :
    interior (closedJordanCore H) = openCompletedRegion H := by
  rw [closedJordanCore, interior_compl, closure_iUnion_of_finite]
  simp only [closure_sphere_image_jordanInterior]
  rfl
theorem closure_interior_closedJordanCore
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hd : Pairwise (Disjoint on fun i => closure (jordanInterior (H i)))) :
    closure (interior (closedJordanCore H)) = closedJordanCore H := by
  rw [interior_closedJordanCore, openCompletedRegion, closure_compl,
    interior_finite_disjoint_closed (fun i => closedTerminalCap (H i))
      (fun i => (isCompact_closedTerminalCap (H i)).isClosed) (disjoint_closedTerminalCaps H hd)]
  simp only [interior_closedTerminalCap, closedJordanCore]
theorem frontier_closedJordanCore
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hd : Pairwise (Disjoint on fun i => closure (jordanInterior (H i)))) :
    frontier (closedJordanCore H) =
      ⋃ i, ((↑) : ℂ → Sphere) '' frontier (jordanInterior (H i)) := by
  rw [closedJordanCore, frontier_compl]
  have hUo : IsOpen (⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (H i)) :=
    isOpen_iUnion fun i => OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen (H i))
  rw [hUo.frontier_eq, closure_iUnion_of_finite]
  simp only [closure_sphere_image_jordanInterior]
  apply Subset.antisymm
  · rintro p ⟨hp, hnot⟩
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hp
    refine mem_iUnion.mpr ⟨i, z, ?_, rfl⟩
    rw [(jordanInterior_isOpen (H i)).frontier_eq]
    exact ⟨hz, fun hi => hnot (mem_iUnion.mpr ⟨i, z, hi, rfl⟩)⟩
  · intro p hp
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hp
    refine ⟨mem_iUnion.mpr ⟨i, z, frontier_subset_closure hz, rfl⟩, ?_⟩
    intro hi
    obtain ⟨j, w, hw, he⟩ := mem_iUnion.mp hi
    have hwz : w = z := OnePoint.coe_injective he
    subst w
    by_cases hij : i = j
    · subst j
      exact hz.2 ((jordanInterior_isOpen (H i)).interior_eq.symm ▸ hw)
    · exact Set.disjoint_left.mp (hd hij) (frontier_subset_closure hz) (subset_closure hw)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PrescribedJordanCore ===
section
open Set Function
open scoped Topology Manifold ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem exists_prescribed_jordan_core
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {G P : Set Sphere} (hG : IsOpen G) (hP : IsCompact P) (hPG : P ⊆ G)
    (hconn : IsPreconnected P) (hinf : OnePoint.infty ∈ interior P) :
    ∃ (n : ℕ) (H : Fin n → ℂ ≃ₜ ℂ) (γ : Fin n → Circle → ℂ),
      Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) ∧
      closedJordanCore H ⊆ G ∧ P ⊆ interior (closedJordanCore H) ∧
      (∀ i, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ i) ∧ Topology.IsEmbedding (γ i) ∧
        frontier (jordanInterior (H i)) = range (γ i)) := by
  let A : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' Gᶜ
  let V : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' Pᶜ
  have hinfG : OnePoint.infty ∈ G := hPG (interior_subset hinf)
  have hAc : IsCompact A := isCompact_finite_preimage hG.isClosed_compl
    (by simpa only [mem_compl_iff, not_not] using hinfG)
  have hVo : IsOpen V := hP.isClosed.isOpen_compl.preimage OnePoint.continuous_coe
  have hAV : A ⊆ V := preimage_mono (compl_subset_compl.mpr hPG)
  have hVc : IsPreconnected Vᶜ ∧ ¬ Bornology.IsBounded Vᶜ := by
    simpa only [V, ← preimage_compl, compl_compl] using
      finite_part_connected_unbounded hconn hinf
  obtain ⟨f, t, γ₀, H₀, s, hs, hcover, hdisj, hinside, hcurves⟩ :=
    exists_finite_smooth_jordan_cover hsard hschoenflies hAc (Subset.refl A)
      (by simp only [sdiff_self, isClosed_empty]) hVo hAV hVc.1 hVc.2
  let : Fintype s := hs.fintype
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  let H : Fin (Fintype.card s) → ℂ ≃ₜ ℂ := fun i => H₀ (e.symm i)
  let γ : Fin (Fintype.card s) → Circle → ℂ := fun i => γ₀ (e.symm i)
  have hd : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) := by
    intro i j hij
    exact hdisj (e.symm i).property (e.symm j).property
      (fun h => hij (e.symm.injective (Subtype.ext h)))
  have hcover' : A ⊆ ⋃ i, jordanInterior (H i) := by
    intro z hz
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp (hcover hz)
    refine mem_iUnion.mpr ⟨e ⟨j, hj⟩, ?_⟩
    simpa only [H, e.symm_apply_apply] using hzj
  have hinside' (i : Fin (Fintype.card s)) : closure (jordanInterior (H i)) ⊆ V :=
    hinside _ (e.symm i).property
  refine ⟨Fintype.card s, H, γ, hd, ?_, ?_, ?_⟩
  · intro p hp
    by_contra hpG
    cases p using OnePoint.rec with
    | infty => exact hpG hinfG
    | coe z =>
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover' hpG)
      exact hp (mem_iUnion.mpr ⟨i, z, hi, rfl⟩)
  · rw [interior_closedJordanCore]
    intro p hp hbad
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hbad
    exact hinside' i hz hp
  · intro i
    obtain ⟨hsm, hemb, hfront, _⟩ := hcurves _ (e.symm i).property
    exact ⟨hsm, hemb, hfront⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothJordanExhaustion ===
section
open Set Function
open scoped Topology Manifold ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public structure SmoothJordanCore (G : Set Sphere) where
  count : ℕ
  disk : Fin count → ℂ ≃ₜ ℂ
  curve : Fin count → Circle → ℂ
  disjoint : Pairwise (Disjoint on fun i => closure (jordanInterior (disk i)))
  subset_domain : closedJordanCore disk ⊆ G
  smooth : ∀ i, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (curve i)
  embedding : ∀ i, Topology.IsEmbedding (curve i)
  boundary : ∀ i, frontier (jordanInterior (disk i)) = range (curve i)
namespace SmoothJordanCore
variable {G : Set Sphere} (C : SmoothJordanCore G)
public def carrier : Set Sphere := closedJordanCore C.disk
theorem isCompact : IsCompact C.carrier :=
  (isOpen_iUnion fun i => OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen (C.disk i))).isClosed_compl.isCompact
theorem subset : C.carrier ⊆ G := C.subset_domain
theorem regular : closure (interior C.carrier) = C.carrier :=
  closure_interior_closedJordanCore C.disk C.disjoint
theorem connected_interior : IsConnected (interior C.carrier) := by
  rw [carrier, interior_closedJordanCore]
  exact isConnected_openCompletedRegion C.disk C.disjoint
theorem infty_interior : OnePoint.infty ∈ interior C.carrier := by
  rw [carrier, interior_closedJordanCore]
  intro h
  obtain ⟨i, z, _, hz⟩ := mem_iUnion.mp h
  exact OnePoint.coe_ne_infty z hz
end SmoothJordanCore
theorem exists_smooth_jordan_core_containing
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {G S : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hS : IsCompact S) (hSG : S ⊆ G) :
    ∃ C : SmoothJordanCore G, S ⊆ interior C.carrier := by
  obtain ⟨P, hPc, hPconn, hPG, hSP, hinfP⟩ :=
    exists_compact_connected_core_neighborhood hG hconn hinf hS hSG
  obtain ⟨n, H, γ, hd, hKG, hPK, hcurves⟩ :=
    exists_prescribed_jordan_core hsard hschoenflies hG hPc hPG hPconn.isPreconnected hinfP
  let C : SmoothJordanCore G := ⟨n, H, γ, hd, hKG,
    fun i => (hcurves i).1, fun i => (hcurves i).2.1, fun i => (hcurves i).2.2⟩
  exact ⟨C, (hSP.trans interior_subset).trans hPK⟩
theorem exists_smooth_jordan_exhaustion
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) :
    ∃ C : ℕ → SmoothJordanCore G,
      (∀ n, (C n).carrier ⊆ interior (C (n + 1)).carrier) ∧
      (⋃ n, interior (C n).carrier) = G := by
  classical
  obtain ⟨R, D, K, _, _, _, _, _, hK, hDK, hcover, _, _⟩ :=
    exists_sphere_connected_core_exhaustion hG hconn hinf
  have hex (S : Set Sphere) (hS : IsCompact S) (hSG : S ⊆ G) :=
    exists_smooth_jordan_core_containing hsard hschoenflies hG hconn hinf hS hSG
  let initial : SmoothJordanCore G := Classical.choose (hex (K 0) (hK 0).1 (hK 0).2)
  have hinitial : K 0 ⊆ interior initial.carrier :=
    Classical.choose_spec (hex (K 0) (hK 0).1 (hK 0).2)
  let next (n : ℕ) (C : SmoothJordanCore G) : SmoothJordanCore G :=
    Classical.choose (hex (C.carrier ∪ K (n + 1))
      (C.isCompact.union (hK (n + 1)).1) (union_subset C.subset (hK (n + 1)).2))
  have hnext (n : ℕ) (C : SmoothJordanCore G) :
      C.carrier ∪ K (n + 1) ⊆ interior (next n C).carrier :=
    Classical.choose_spec (hex (C.carrier ∪ K (n + 1))
      (C.isCompact.union (hK (n + 1)).1) (union_subset C.subset (hK (n + 1)).2))
  let C : ℕ → SmoothJordanCore G := fun n => Nat.rec initial next n
  have hstep (n : ℕ) : C (n + 1) = next n (C n) := rfl
  have hretain (n : ℕ) : K n ⊆ interior (C n).carrier := by
    cases n with
    | zero => exact hinitial
    | succ n => exact subset_union_right.trans (hnext n (C n))
  refine ⟨C, fun n => subset_union_left.trans (hnext n (C n)), ?_⟩
  apply Subset.antisymm
  · exact iUnion_subset fun n => interior_subset.trans (C n).subset
  · intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover.symm ▸ hp)
    exact mem_iUnion.mpr ⟨n, hretain n (interior_subset (hDK n hn))⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ImageCoreBoundary ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem interior_image_of_continuous_open
    {f : Sphere → Sphere} {G K : Set Sphere}
    (hc : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S))
    (hG : IsOpen G) (hi : InjOn f G) (hKG : K ⊆ G) :
    interior (f '' K) = f '' interior K := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    have hO : IsOpen (G ∩ f ⁻¹' interior (f '' K)) :=
      hc.isOpen_inter_preimage hG isOpen_interior
    have hsub : G ∩ f ⁻¹' interior (f '' K) ⊆ K := by
      rintro z ⟨hzG, hz⟩
      obtain ⟨w, hw, he⟩ := interior_subset hz
      exact (hi (hKG hw) hzG he) ▸ hw
    exact ⟨x, interior_maximal hsub hO ⟨hKG hx, hy⟩, rfl⟩
  · exact interior_maximal (image_mono interior_subset)
      (ho _ isOpen_interior (interior_subset.trans hKG))
theorem interior_image_compact_core
    {f : Sphere → Sphere} {G K : Set Sphere}
    (hf : IsConformalOn f G) (hG : IsOpen G) (hi : InjOn f G)
    (hKG : K ⊆ G) :
    interior (f '' K) = f '' interior K :=
  interior_image_of_continuous_open (fun p hp => (hf p hp).1.continuousWithinAt)
    (fun _ hS hSG => hf.isOpen_image hG hS hSG) hG hi hKG
theorem frontier_image_of_continuous_open
    {f : Sphere → Sphere} {G K : Set Sphere}
    (hc : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S))
    (hG : IsOpen G) (hi : InjOn f G) (hK : IsCompact K) (hKG : K ⊆ G) :
    frontier (f '' K) = f '' frontier K := by
  have hfc : IsClosed (f '' K) := (hK.image_of_continuousOn (hc.mono hKG)).isClosed
  rw [frontier, hfc.closure_eq, interior_image_of_continuous_open hc ho hG hi hKG,
    frontier, hK.isClosed.closure_eq]
  exact ((hi.mono hKG).image_sdiff_subset interior_subset).symm
theorem frontier_image_compact_core
    {f : Sphere → Sphere} {G K : Set Sphere}
    (hf : IsConformalOn f G) (hG : IsOpen G) (hi : InjOn f G)
    (hK : IsCompact K) (hKG : K ⊆ G) :
    frontier (f '' K) = f '' frontier K :=
  frontier_image_of_continuous_open (fun p hp => (hf p hp).1.continuousWithinAt)
    (fun _ hS hSG => hf.isOpen_image hG hS hSG) hG hi hK hKG
theorem closure_image_interior_of_continuous
    {f : Sphere → Sphere} {G K : Set Sphere}
    (hf : ContinuousOn f G) (hK : IsCompact K) (hKG : K ⊆ G)
    (hregular : closure (interior K) = K) :
    closure (f '' interior K) = f '' K := by
  have hc : ContinuousOn f K := hf.mono hKG
  apply Subset.antisymm
  · exact closure_minimal (image_mono interior_subset) (hK.image_of_continuousOn hc).isClosed
  · have hci : ContinuousOn f (closure (interior K)) := hregular.symm ▸ hc
    simpa only [hregular] using hci.image_closure
theorem closure_image_core_interior
    {f : Sphere → Sphere} {G K : Set Sphere}
    (hf : IsConformalOn f G) (hK : IsCompact K) (hKG : K ⊆ G)
    (hregular : closure (interior K) = K) :
    closure (f '' interior K) = f '' K :=
  closure_image_interior_of_continuous (fun p hp => (hf p hp).1.continuousWithinAt)
    hK hKG hregular
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JordanCoreRecognition ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem unbounded_preconnected_subset_jordan_exterior
    {T : Set ℂ} (hT : IsPreconnected T) (hunbounded : ¬ Bornology.IsBounded T)
    (H : ℂ ≃ₜ ℂ) (havoid : Disjoint T (frontier (jordanInterior H))) :
    T ⊆ (closure (jordanInterior H))ᶜ := by
  have hsplit : T ⊆ jordanInterior H ∨ T ⊆ (closure (jordanInterior H))ᶜ := by
    apply hT.subset_or_subset (jordanInterior_isOpen H) isClosed_closure.isOpen_compl
    · exact Set.disjoint_left.mpr fun _ hx hy => hy (subset_closure hx)
    · intro z hz
      by_cases hi : z ∈ jordanInterior H
      · exact Or.inl hi
      · right
        intro hc
        exact Set.disjoint_left.mp havoid hz (by
          rw [(jordanInterior_isOpen H).frontier_eq]
          exact ⟨hc, hi⟩)
  rcases hsplit with h | h
  · exact (hunbounded ((isCompact_closure_jordanInterior H).isBounded.subset
      (h.trans subset_closure))).elim
  · exact h
theorem sphere_jordan_core_recognition
    {I : Type*} [Finite I] {A : Set Sphere}
    (hregular : closure (interior A) = A)
    (hconn : IsPreconnected (interior A)) (hinf : OnePoint.infty ∈ interior A)
    (H : I → ℂ ≃ₜ ℂ)
    (hpair : Pairwise (fun i j => Disjoint (frontier (jordanInterior (H i)))
      (frontier (jordanInterior (H j)))))
    (hfront : frontier A = ⋃ i, ((↑) : ℂ → Sphere) '' frontier (jordanInterior (H i))) :
    Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) ∧
      Aᶜ = ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (H i) := by
  have hAclosed : IsClosed A := hregular ▸ isClosed_closure
  let T : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' interior A
  have hT := finite_part_connected_unbounded hconn (by
    simpa only [interior_interior] using hinf)
  have hfrontA (i : I) : ((↑) : ℂ → Sphere) '' frontier (jordanInterior (H i)) ⊆ frontier A := by
    rw [hfront]
    exact subset_iUnion (fun j : I => ((↑) : ℂ → Sphere) '' frontier (jordanInterior (H j))) i
  have hTout (i : I) : T ⊆ (closure (jordanInterior (H i)))ᶜ := by
    apply unbounded_preconnected_subset_jordan_exterior hT.1 hT.2 (H i)
    apply Set.disjoint_left.mpr
    intro z hz hzfront
    have hzf := hfrontA i (mem_image_of_mem _ hzfront)
    exact hzf.2 hz
  have hAout (i : I) : A ⊆ (((↑) : ℂ → Sphere) '' jordanInterior (H i))ᶜ := by
    rw [← hregular]
    apply closure_minimal ?_ (OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen (H i))).isClosed_compl
    intro p hp hinside
    obtain ⟨z, hz, rfl⟩ := hinside
    exact hTout i hp (subset_closure hz)
  have hd : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) := by
    intro i j hij
    rcases disjoint_or_nested_jordanInteriors (H i) (H j) (hpair hij) with hd | hn | hn
    · exact hd
    · obtain ⟨z, hz⟩ := (isConnected_frontier_jordanInterior (H i)).nonempty
      have hzA : (z : Sphere) ∈ A := by
        simpa only [hAclosed.closure_eq] using frontier_subset_closure
          (hfrontA i (mem_image_of_mem _ hz))
      exact (hAout j hzA (mem_image_of_mem _ (hn (frontier_subset_closure hz)))).elim
    · obtain ⟨z, hz⟩ := (isConnected_frontier_jordanInterior (H j)).nonempty
      have hzA : (z : Sphere) ∈ A := by
        simpa only [hAclosed.closure_eq] using frontier_subset_closure
          (hfrontA j (mem_image_of_mem _ hz))
      exact (hAout i hzA (mem_image_of_mem _ (hn (frontier_subset_closure hz)))).elim
  let U : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' Aᶜ
  have hUo : IsOpen U := hAclosed.isOpen_compl.preimage OnePoint.continuous_coe
  have hUb : Bornology.IsBounded U := by
    have hc := ((OnePoint.isOpen_iff_of_mem hinf).mp isOpen_interior).2
    apply hc.isBounded.subset
    intro z hz hzint
    exact hz (interior_subset hzint)
  have hprefront : frontier U = ((↑) : ℂ → Sphere) ⁻¹' frontier A := by
    change frontier (((↑) : ℂ → Sphere) ⁻¹' Aᶜ) = _
    rw [← OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage
      OnePoint.continuous_coe, frontier_compl]
  have hcover : frontier U ⊆ ⋃ i, closure (jordanInterior (H i)) := by
    intro z hz
    rw [hprefront] at hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hfront ▸ hz)
    have hzi : z ∈ frontier (jordanInterior (H i)) := OnePoint.coe_injective.mem_set_image.mp hi
    exact mem_iUnion.mpr ⟨i, frontier_subset_closure hzi⟩
  have hselected (i : I) : frontier (jordanInterior (H i)) ⊆ frontier U := by
    intro z hz
    rw [hprefront]
    exact hfrontA i (mem_image_of_mem _ hz)
  have hUfill := open_subset_finite_jordanInteriors_of_frontier_subset H hd hUo hUb hcover hselected
  refine ⟨hd, Subset.antisymm ?_ ?_⟩
  · intro p hp
    cases p using OnePoint.rec with
    | infty => exact (hp (interior_subset hinf)).elim
    | coe z =>
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hUfill hp)
      exact mem_iUnion.mpr ⟨i, z, hi, rfl⟩
  · intro p hp hpA
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact hAout i hpA hi
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ImageCoreJordan ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem continuousAt_finite_part_of_conformalAt
    {f : Sphere → Sphere} {z : ℂ}
    (hf : IsConformalAt f (z : Sphere)) (hfinite : f (z : Sphere) ≠ OnePoint.infty) :
    ContinuousAt (fun w : ℂ => finiteCoord (f (w : Sphere))) z := by
  obtain ⟨_, d, _, hd⟩ := hf
  have he : (fun w => chart (f (z : Sphere)) (f (chartSymm (z : Sphere) w))) =
      (fun w : ℂ => finiteCoord (f (w : Sphere))) := by
    funext w
    simp only [chart, hfinite, ite_false, chartSymm_coe_apply]
  rw [he, chart_coe_self] at hd
  exact hd.continuousAt
theorem exists_jordan_image_core_of_continuous_open
    (hschoenflies : PlanarSchoenflies)
    {f : Sphere → Sphere} {G K : Set Sphere}
    (hG : IsOpen G) (hf : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S)) (hi : InjOn f G)
    (hK : IsCompact K) (hKG : K ⊆ G)
    (hregular : closure (interior K) = K)
    (hconn : IsPreconnected (interior K)) (hinf : OnePoint.infty ∈ interior K)
    (hfix : f OnePoint.infty = OnePoint.infty)
    {I : Type*} [Finite I] (γ : I → Circle → ℂ)
    (hγ : ∀ i, Continuous (γ i)) (hγinj : ∀ i, Injective (γ i))
    (hγpair : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))))
    (hfront : frontier K = ⋃ i, ((↑) : ℂ → Sphere) '' range (γ i)) :
    ∃ H : I → ℂ ≃ₜ ℂ,
      (∀ i, frontier (jordanInterior (H i)) =
        range (fun t => finiteCoord (f ((γ i t : ℂ) : Sphere)))) ∧
      Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) ∧
      (f '' K)ᶜ = ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (H i) := by
  have hγK (i : I) (t : Circle) : ((γ i t : ℂ) : Sphere) ∈ K := by
    apply hK.isClosed.closure_eq ▸ frontier_subset_closure
    rw [hfront]
    exact mem_iUnion.mpr ⟨i, γ i t, ⟨t, rfl⟩, rfl⟩
  have hinfG : OnePoint.infty ∈ G := hKG (interior_subset hinf)
  have hfinite (i : I) (t : Circle) : f ((γ i t : ℂ) : Sphere) ≠ OnePoint.infty :=
    finite_image_of_fixes_infty hi hinfG hfix (hKG (hγK i t))
  let δ : I → Circle → ℂ := fun i t => finiteCoord (f ((γ i t : ℂ) : Sphere))
  have hcoords (i : I) (t : Circle) : (δ i t : Sphere) = f ((γ i t : ℂ) : Sphere) :=
    CannonMobius.coe_coordinate (hfinite i t)
  have hδ (i : I) : Continuous (δ i) := by
    apply OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
    have he : ((↑) : ℂ → Sphere) ∘ δ i = f ∘ ((↑) : ℂ → Sphere) ∘ γ i :=
      funext (hcoords i)
    rw [he]
    exact hf.comp_continuous (OnePoint.continuous_coe.comp (hγ i))
      (fun t => hKG (hγK i t))
  have hδinj (i : I) : Injective (δ i) := by
    intro x y hxy
    apply hγinj i
    apply OnePoint.coe_injective
    apply hi (hKG (hγK i x)) (hKG (hγK i y))
    exact (hcoords i x).symm.trans ((congrArg ((↑) : ℂ → Sphere) hxy).trans (hcoords i y))
  choose H hH using fun i => hschoenflies (δ i) (hδ i) (hδinj i)
  have hHfront (i : I) : frontier (jordanInterior (H i)) = range (δ i) :=
    frontier_jordanInterior_eq_circle_range (H i) (δ i) (hH i)
  have hHp : Pairwise (fun i j => Disjoint (frontier (jordanInterior (H i)))
      (frontier (jordanInterior (H j)))) := by
    intro i j hij
    rw [hHfront i, hHfront j]
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx⟩ ⟨y, hy⟩
    have he : ((γ i x : ℂ) : Sphere) = ((γ j y : ℂ) : Sphere) := by
      apply hi (hKG (hγK i x)) (hKG (hγK j y))
      exact (hcoords i x).symm.trans
        ((congrArg ((↑) : ℂ → Sphere) (hx.trans hy.symm)).trans (hcoords j y))
    exact Set.disjoint_left.mp (hγpair hij) ⟨x, rfl⟩ ⟨y, OnePoint.coe_injective he.symm⟩
  have himages (i : I) : f '' (((↑) : ℂ → Sphere) '' range (γ i)) =
      ((↑) : ℂ → Sphere) '' range (δ i) := by
    ext p
    constructor
    · rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
      exact ⟨δ i t, ⟨t, rfl⟩, hcoords i t⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨((γ i t : ℂ) : Sphere), ⟨γ i t, ⟨t, rfl⟩, rfl⟩, (hcoords i t).symm⟩
  have htargetfront : frontier (f '' K) =
      ⋃ i, ((↑) : ℂ → Sphere) '' frontier (jordanInterior (H i)) := by
    rw [frontier_image_of_continuous_open hf ho hG hi hK hKG, hfront, image_iUnion]
    congr 1
    funext i
    rw [hHfront i]
    exact himages i
  have htargetint := interior_image_of_continuous_open hf ho hG hi hKG
  have htargetregular : closure (interior (f '' K)) = f '' K := by
    rw [htargetint]
    exact closure_image_interior_of_continuous hf hK hKG hregular
  have htargetconn : IsPreconnected (interior (f '' K)) := by
    rw [htargetint]
    exact hconn.image f (hf.mono (interior_subset.trans hKG))
  have htargetinf : OnePoint.infty ∈ interior (f '' K) := by
    rw [htargetint]
    exact ⟨OnePoint.infty, hinf, hfix⟩
  obtain ⟨hd, he⟩ := sphere_jordan_core_recognition htargetregular htargetconn htargetinf H hHp htargetfront
  exact ⟨H, hHfront, hd, he⟩
theorem exists_jordan_image_core
    (hschoenflies : PlanarSchoenflies)
    {f : Sphere → Sphere} {G K : Set Sphere}
    (hG : IsOpen G) (hf : IsConformalOn f G) (hi : InjOn f G)
    (hK : IsCompact K) (hKG : K ⊆ G)
    (hregular : closure (interior K) = K)
    (hconn : IsPreconnected (interior K)) (hinf : OnePoint.infty ∈ interior K)
    (hfix : f OnePoint.infty = OnePoint.infty)
    {I : Type*} [Finite I] (γ : I → Circle → ℂ)
    (hγ : ∀ i, Continuous (γ i)) (hγinj : ∀ i, Injective (γ i))
    (hγpair : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))))
    (hfront : frontier K = ⋃ i, ((↑) : ℂ → Sphere) '' range (γ i)) :
    ∃ H : I → ℂ ≃ₜ ℂ,
      (∀ i, frontier (jordanInterior (H i)) =
        range (fun t => finiteCoord (f ((γ i t : ℂ) : Sphere)))) ∧
      Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) ∧
      (f '' K)ᶜ = ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (H i) :=
  exists_jordan_image_core_of_continuous_open hschoenflies hG
    (fun p hp => (hf p hp).1.continuousWithinAt)
    (fun _ hS hSG => hf.isOpen_image hG hS hSG) hi hK hKG hregular hconn hinf hfix
    γ hγ hγinj hγpair hfront
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JordanIntersectionConnectivity ===
section
open Set Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def radialClamp (r : ℝ) (z : ℂ) : ℂ := (r / max r ‖z‖) • z
theorem continuous_radialClamp {r : ℝ} (hr : 0 < r) : Continuous (radialClamp r) := by
  apply (continuous_const.div (continuous_const.max continuous_norm) ?_).smul continuous_id
  intro z
  exact ne_of_gt (lt_of_lt_of_le hr (le_max_left _ _))
theorem radialClamp_eq_self {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    radialClamp r z = z := by
  simp only [radialClamp, max_eq_left hz, div_self hr.ne', one_smul]
theorem norm_radialClamp_of_le {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : r ≤ ‖z‖) :
    ‖radialClamp r z‖ = r := by
  have hn : ‖z‖ ≠ 0 := ne_of_gt (hr.trans_le hz)
  rw [radialClamp, max_eq_right hz, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hr.le (norm_nonneg z)), div_mul_cancel₀ _ hn]
theorem inner_circle_subset_of_retained_boundary
    {W : Set ℂ} (hW : IsOpen W) (hboundary : sphere (0 : ℂ) 1 ⊆ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < 1 → 1 - r < δ → sphere (0 : ℂ) r ⊆ W := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_cthickening_subset_open hW hboundary
  refine ⟨δ, hδ, ?_⟩
  intro r hr hr1 hnear z hz
  have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
  let w : ℂ := r⁻¹ • z
  have hwn : ‖w‖ = 1 := by
    simp only [w, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, hzn,
      inv_mul_cancel₀ hr.ne']
  have hzw : z = r • w := by simp only [w, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  apply hsub
  apply mem_cthickening_of_dist_le z w δ (sphere (0 : ℂ) 1)
    (mem_sphere_zero_iff_norm.mpr hwn)
  calc
    dist z w = ‖(r - 1) • w‖ := by rw [hzw, dist_eq_norm, sub_smul, one_smul]
    _ = 1 - r := by rw [norm_smul, Real.norm_eq_abs, hwn, mul_one, abs_of_neg (sub_neg.mpr hr1)]; ring
    _ ≤ δ := hnear.le
theorem isPreconnected_inter_unitDisk
    {W : Set ℂ} (hW : IsOpen W) (hconn : IsPreconnected W)
    (hboundary : sphere (0 : ℂ) 1 ⊆ W) :
    IsPreconnected (W ∩ ball 0 1) := by
  obtain ⟨δ, hδ, hcircle⟩ := inner_circle_subset_of_retained_boundary hW hboundary
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  have hxn : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx.2
  have hyn : ‖y‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hy.2
  have hmax : max (max ‖x‖ ‖y‖) (1 - δ) < 1 :=
    max_lt (max_lt hxn hyn) (by linarith)
  obtain ⟨r, hrlo, hrhi⟩ := exists_between hmax
  have hxr : ‖x‖ < r := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hrlo)
  have hyr : ‖y‖ < r := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hrlo)
  have hr : 0 < r := (norm_nonneg x).trans_lt hxr
  have hnear : 1 - r < δ := by linarith [le_max_right (max ‖x‖ ‖y‖) (1 - δ)]
  have hmap : radialClamp r '' W ⊆ W ∩ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzr : ‖z‖ ≤ r
    · rw [radialClamp_eq_self hr hzr]
      exact ⟨hz, by simpa only [mem_ball, dist_zero_right] using hzr.trans_lt hrhi⟩
    · have he := norm_radialClamp_of_le hr (le_of_lt (lt_of_not_ge hzr))
      exact ⟨hcircle r hr hrhi hnear (mem_sphere_zero_iff_norm.mpr he), by
        simpa only [mem_ball, dist_zero_right, he] using hrhi⟩
  refine ⟨radialClamp r '' W, hmap, ?_, ?_, hconn.image _ (continuous_radialClamp hr).continuousOn⟩
  · exact ⟨x, hx.1, radialClamp_eq_self hr hxr.le⟩
  · exact ⟨y, hy.1, radialClamp_eq_self hr hyr.le⟩
theorem isPreconnected_inter_jordanInterior
    {W : Set ℂ} (hW : IsOpen W) (hconn : IsPreconnected W)
    (H : ℂ ≃ₜ ℂ) (hboundary : frontier (jordanInterior H) ⊆ W) :
    IsPreconnected (W ∩ jordanInterior H) := by
  have hpre : IsPreconnected (H ⁻¹' W) := H.isPreconnected_preimage.mpr hconn
  have hbd : sphere (0 : ℂ) 1 ⊆ H ⁻¹' W := by
    intro z hz
    apply hboundary
    rw [frontier_jordanInterior]
    exact mem_image_of_mem _ hz
  have hi := isPreconnected_inter_unitDisk (hW.preimage H.continuous) hpre hbd
  have he : H '' ((H ⁻¹' W) ∩ ball 0 1) = W ∩ jordanInterior H := by
    rw [image_preimage_inter]
    rfl
  exact he ▸ hi.image H H.continuous.continuousOn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JordanSideCorrespondence ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem isPreconnected_sphere_jordan_intersection
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsPreconnected G)
    (hinf : OnePoint.infty ∈ G) (H : ℂ ≃ₜ ℂ)
    (hboundary : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G) :
    IsPreconnected (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior H)) := by
  let W : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' G
  have hW : IsPreconnected W := (finite_part_connected_unbounded hconn
    (mem_interior_iff_mem_nhds.mpr (hG.mem_nhds hinf))).1
  have hi := isPreconnected_inter_jordanInterior (hG.preimage OnePoint.continuous_coe) hW H
    (fun z hz => hboundary (mem_image_of_mem _ hz))
  have he : ((↑) : ℂ → Sphere) '' (W ∩ jordanInterior H) =
      G ∩ (((↑) : ℂ → Sphere) '' jordanInterior H) := image_preimage_inter _ _ _
  exact he ▸ hi.image _ OnePoint.continuous_coe.continuousOn
theorem open_image_jordan_side_subset
    {I : Type*} [Finite I] (H J : I → ℂ ≃ₜ ℂ)
    (hd : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hKG : closedJordanCore H ⊆ G)
    {f : Sphere → Sphere} (hf : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S)) (hi : InjOn f G)
    (hboundary : ∀ i, f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (H i))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J i)))
    (himage : (f '' closedJordanCore H)ᶜ =
      ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (J i)) (i : I) :
    f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (H i))) ⊆
      ((↑) : ℂ → Sphere) '' jordanInterior (J i) := by
  classical
  let S : Set Sphere := G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (H i))
  let O : Set Sphere := ((↑) : ℂ → Sphere) '' jordanInterior (J i)
  have hOo : IsOpen O := OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen (J i))
  have hKclosed : IsClosed (closedJordanCore H) :=
    (isOpen_iUnion fun j => OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen (H j))).isClosed_compl
  have hsrcboundary (j : I) : ((↑) : ℂ → Sphere) '' frontier (jordanInterior (H j)) ⊆ G := by
    intro q hq
    apply hKG
    have hfq : q ∈ frontier (closedJordanCore H) := by
      rw [frontier_closedJordanCore H hd]
      exact mem_iUnion.mpr ⟨j, hq⟩
    simpa only [hKclosed.closure_eq] using frontier_subset_closure hfq
  have hS : IsPreconnected S :=
    isPreconnected_sphere_jordan_intersection hG hconn.isPreconnected hinf (H i) (hsrcboundary i)
  have hfrontO : frontier O = ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J i)) :=
    frontier_sphere_image_jordanInterior (J i)
  have havoid : Disjoint (f '' S) (frontier O) := by
    apply Set.disjoint_left.mpr
    rintro q ⟨x, hx, rfl⟩ hq
    rw [hfrontO, ← hboundary i] at hq
    obtain ⟨y, hy, he⟩ := hq
    have hyx : y = x := hi (hsrcboundary i hy) hx.1 he
    rw [hyx] at hy
    obtain ⟨z, hz, hez⟩ := hy
    obtain ⟨w, hw, hew⟩ := hx.2
    have hwz : w = z := OnePoint.coe_injective (hew.trans hez.symm)
    exact hz.2 ((jordanInterior_isOpen (H i)).interior_eq.symm ▸ (hwz ▸ hw))
  obtain ⟨z, hz⟩ := (isConnected_frontier_jordanInterior (H i)).nonempty
  let x : Sphere := (z : Sphere)
  have hxfront : x ∈ ((↑) : ℂ → Sphere) '' frontier (jordanInterior (H i)) := ⟨z, hz, rfl⟩
  let B : Set Sphere := ⋃ j : {j : I // j ≠ i}, closedTerminalCap (H j)
  have hBclosed : IsClosed B := isClosed_iUnion_of_finite fun j =>
    (isCompact_closedTerminalCap (H j)).isClosed
  have hxB : x ∉ B := by
    intro h
    obtain ⟨j, w, hw, he⟩ := mem_iUnion.mp h
    have hwz : w = z := OnePoint.coe_injective he
    exact Set.disjoint_left.mp (hd j.property.symm) (frontier_subset_closure hz) (hwz ▸ hw)
  let N : Set Sphere := G ∩ Bᶜ
  have hN : IsOpen N := hG.inter hBclosed.isOpen_compl
  have hxN : x ∈ N := ⟨hsrcboundary i hxfront, hxB⟩
  have hfN : IsOpen (f '' N) := ho _ hN inter_subset_left
  have hfxfront : f x ∈ frontier O := by
    rw [hfrontO, ← hboundary i]
    exact mem_image_of_mem _ hxfront
  obtain ⟨y, hyN, hyO⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hfxfront)
    (f '' N) (hfN.mem_nhds (mem_image_of_mem _ hxN))
  obtain ⟨w, hwN, rfl⟩ := hyN
  have hwK : w ∉ closedJordanCore H := by
    intro hw
    have htarget : f w ∈ (f '' closedJordanCore H)ᶜ := by
      rw [himage]
      exact mem_iUnion.mpr ⟨i, hyO⟩
    exact htarget (mem_image_of_mem _ hw)
  have hwS : w ∈ S := by
    refine ⟨hwN.1, ?_⟩
    have hwU : w ∈ ⋃ j, ((↑) : ℂ → Sphere) '' jordanInterior (H j) := not_not.mp hwK
    obtain ⟨j, v, hv, he⟩ := mem_iUnion.mp hwU
    by_cases hji : j = i
    · exact hji ▸ ⟨v, hv, he⟩
    · exact (hwN.2 (mem_iUnion.mpr ⟨⟨j, hji⟩, v, subset_closure hv, he⟩)).elim
  have hmeet : (f '' S ∩ O).Nonempty := ⟨f w, mem_image_of_mem _ hwS, hyO⟩
  have hcover : f '' S ⊆ O ∪ (closure O)ᶜ := by
    intro q hq
    by_cases hqo : q ∈ O
    · exact Or.inl hqo
    · right
      intro hqc
      exact Set.disjoint_left.mp havoid hq ⟨hqc, by
        simpa only [hOo.interior_eq] using hqo⟩
  exact (hS.image f (hf.mono inter_subset_left)).subset_left_of_subset_union
    hOo isClosed_closure.isOpen_compl
    (Set.disjoint_left.mpr fun _ h₁ h₂ => h₂ (subset_closure h₁)) hcover hmeet
theorem conformal_image_jordan_side_subset
    {I : Type*} [Finite I] (H J : I → ℂ ≃ₜ ℂ)
    (hd : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hKG : closedJordanCore H ⊆ G)
    {f : Sphere → Sphere} (hf : IsConformalOn f G) (hi : InjOn f G)
    (hboundary : ∀ i, f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (H i))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J i)))
    (himage : (f '' closedJordanCore H)ᶜ =
      ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (J i)) (i : I) :
    f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (H i))) ⊆
      ((↑) : ℂ → Sphere) '' jordanInterior (J i) :=
  open_image_jordan_side_subset H J hd hG hconn hinf hKG
    (fun p hp => (hf p hp).1.continuousWithinAt)
    (fun _ hS hSG => hf.isOpen_image hG hS hSG) hi hboundary himage i
theorem open_image_jordan_side_eq
    {I : Type*} [Finite I] (H J : I → ℂ ≃ₜ ℂ)
    (hd : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    (hJd : Pairwise (Disjoint on fun i => closure (jordanInterior (J i))))
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hKG : closedJordanCore H ⊆ G)
    {f : Sphere → Sphere} (hf : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S)) (hi : InjOn f G)
    (hboundary : ∀ i, f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (H i))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J i)))
    (himage : (f '' closedJordanCore H)ᶜ =
      ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (J i)) (i : I) :
    f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (H i))) =
      f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (J i)) := by
  have hsides := open_image_jordan_side_subset H J hd hG hconn hinf hKG hf ho hi hboundary himage
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨mem_image_of_mem _ hx.1, hsides i (mem_image_of_mem _ hx)⟩
  · rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    have hnotK : x ∉ closedJordanCore H := by
      intro hxK
      have hnot : f x ∈ (f '' closedJordanCore H)ᶜ := by
        rw [himage]
        exact mem_iUnion.mpr ⟨i, hy⟩
      exact hnot (mem_image_of_mem _ hxK)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (not_not.mp hnotK)
    have hj' := hsides j (mem_image_of_mem f ⟨hx, hj⟩)
    have hji : j = i := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_closedTerminalCaps J hJd hne)
        (by obtain ⟨z, hz, he⟩ := hj'; exact ⟨z, subset_closure hz, he⟩)
        (by obtain ⟨z, hz, he⟩ := hy; exact ⟨z, subset_closure hz, he⟩)
    exact ⟨x, ⟨hx, hji ▸ hj⟩, rfl⟩
theorem conformal_image_jordan_side_eq
    {I : Type*} [Finite I] (H J : I → ℂ ≃ₜ ℂ)
    (hd : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    (hJd : Pairwise (Disjoint on fun i => closure (jordanInterior (J i))))
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G) (hKG : closedJordanCore H ⊆ G)
    {f : Sphere → Sphere} (hf : IsConformalOn f G) (hi : InjOn f G)
    (hboundary : ∀ i, f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (H i))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J i)))
    (himage : (f '' closedJordanCore H)ᶜ =
      ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (J i)) (i : I) :
    f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (H i))) =
      f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (J i)) :=
  open_image_jordan_side_eq H J hd hJd hG hconn hinf hKG
    (fun p hp => (hf p hp).1.continuousWithinAt)
    (fun _ hS hSG => hf.isOpen_image hG hS hSG) hi hboundary himage i
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedImageCores ===
section
open Set Function
open scoped Topology Manifold ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem exists_matched_image_core_of_continuous_open
    (hschoenflies : PlanarSchoenflies)
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G)
    {f : Sphere → Sphere} (hf : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S)) (hi : InjOn f G)
    (hfix : f OnePoint.infty = OnePoint.infty) (C : SmoothJordanCore G) :
    ∃ J : Fin C.count → ℂ ≃ₜ ℂ,
      Pairwise (Disjoint on fun i => closure (jordanInterior (J i))) ∧
      (f '' C.carrier)ᶜ = ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (J i) ∧
      (∀ i, f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (C.disk i))) =
        ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J i))) ∧
      ∀ i, f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (C.disk i))) =
        f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (J i)) := by
  have hsrcfront : frontier C.carrier = ⋃ i, ((↑) : ℂ → Sphere) '' range (C.curve i) := by
    rw [SmoothJordanCore.carrier, frontier_closedJordanCore C.disk C.disjoint]
    simp only [C.boundary]
  have hcurvesG (i : Fin C.count) (t : Circle) : ((C.curve i t : ℂ) : Sphere) ∈ G := by
    apply C.subset
    have hfront : ((C.curve i t : ℂ) : Sphere) ∈ frontier C.carrier := by
      rw [hsrcfront]
      exact mem_iUnion.mpr ⟨i, C.curve i t, ⟨t, rfl⟩, rfl⟩
    simpa only [C.isCompact.isClosed.closure_eq] using frontier_subset_closure hfront
  obtain ⟨J, hJfront, hJd, hJe⟩ := exists_jordan_image_core_of_continuous_open hschoenflies hG hf ho hi
    C.isCompact C.subset C.regular C.connected_interior.isPreconnected C.infty_interior hfix
    C.curve (fun i => (C.embedding i).continuous) (fun i => (C.embedding i).injective)
    (by
      intro i j hij
      apply (C.disjoint hij).mono
      · rw [← C.boundary i]
        exact frontier_subset_closure
      · rw [← C.boundary j]
        exact frontier_subset_closure) hsrcfront
  have hboundary (i : Fin C.count) :
      f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (C.disk i))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J i)) := by
    rw [C.boundary i, hJfront i, image_image, ← range_comp, ← range_comp]
    congr 1
    funext t
    exact (CannonMobius.coe_coordinate
      (finite_image_of_fixes_infty hi hinf hfix (hcurvesG i t))).symm
  refine ⟨J, hJd, hJe, hboundary, ?_⟩
  exact open_image_jordan_side_eq C.disk J C.disjoint hJd hG hconn hinf C.subset
    hf ho hi hboundary hJe
theorem exists_matched_image_core
    (hschoenflies : PlanarSchoenflies)
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G)
    {f : Sphere → Sphere} (hf : IsConformalOn f G) (hi : InjOn f G)
    (hfix : f OnePoint.infty = OnePoint.infty) (C : SmoothJordanCore G) :
    ∃ J : Fin C.count → ℂ ≃ₜ ℂ,
      Pairwise (Disjoint on fun i => closure (jordanInterior (J i))) ∧
      (f '' C.carrier)ᶜ = ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (J i) ∧
      (∀ i, f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (C.disk i))) =
        ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J i))) ∧
      ∀ i, f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (C.disk i))) =
        f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (J i)) :=
  exists_matched_image_core_of_continuous_open hschoenflies hG hconn hinf
    (fun p hp => (hf p hp).1.continuousWithinAt)
    (fun _ hS hSG => hf.isOpen_image hG hS hSG) hi hfix C
theorem exists_matched_jordan_exhaustion_of_continuous_open
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G)
    {f : Sphere → Sphere} (hf : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S)) (hi : InjOn f G)
    (hfix : f OnePoint.infty = OnePoint.infty) :
    ∃ (C : ℕ → SmoothJordanCore G) (J : (n : ℕ) → Fin (C n).count → ℂ ≃ₜ ℂ),
      (∀ n, (C n).carrier ⊆ interior (C (n + 1)).carrier) ∧
      (⋃ n, interior (C n).carrier) = G ∧
      (∀ n, Pairwise (Disjoint on fun i => closure (jordanInterior (J n i)))) ∧
      (∀ n, (f '' (C n).carrier)ᶜ = ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (J n i)) ∧
      (∀ n i, f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior ((C n).disk i))) =
        ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J n i))) ∧
      ∀ n i, f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior ((C n).disk i))) =
        f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (J n i)) := by
  classical
  obtain ⟨C, hs, hc⟩ := exists_smooth_jordan_exhaustion hsard hschoenflies hG hconn hinf
  choose J hd he hb hi' using fun n => exists_matched_image_core_of_continuous_open hschoenflies hG hconn hinf hf ho hi hfix (C n)
  exact ⟨C, J, hs, hc, hd, he, hb, hi'⟩
theorem exists_matched_jordan_exhaustion
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G)
    {f : Sphere → Sphere} (hf : IsConformalOn f G) (hi : InjOn f G)
    (hfix : f OnePoint.infty = OnePoint.infty) :
    ∃ (C : ℕ → SmoothJordanCore G) (J : (n : ℕ) → Fin (C n).count → ℂ ≃ₜ ℂ),
      (∀ n, (C n).carrier ⊆ interior (C (n + 1)).carrier) ∧
      (⋃ n, interior (C n).carrier) = G ∧
      (∀ n, Pairwise (Disjoint on fun i => closure (jordanInterior (J n i)))) ∧
      (∀ n, (f '' (C n).carrier)ᶜ = ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (J n i)) ∧
      (∀ n i, f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior ((C n).disk i))) =
        ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J n i))) ∧
      ∀ n i, f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior ((C n).disk i))) =
        f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (J n i)) :=
  exists_matched_jordan_exhaustion_of_continuous_open hsard hschoenflies hG hconn hinf
    (fun p hp => (hf p hp).1.continuousWithinAt)
    (fun _ hS hSG => hf.isOpen_image hG hS hSG) hi hfix
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.NestedEndComponents ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem nested_sphere_sets_eventually_subset
    {C : ℕ → Set Sphere} (hclosed : ∀ n, IsClosed (C n))
    (hnest : Antitone C) {O : Set Sphere} (hO : IsOpen O)
    (hsub : (⋂ n, C n) ⊆ O) : ∃ n, C n ⊆ O := by
  obtain ⟨n, hn⟩ := hO.isClosed_compl.isCompact.elim_directed_family_closed C hclosed
    (disjoint_iff_inter_eq_empty.mp (disjoint_compl_left_iff_subset.mpr hsub)) hnest.directed_ge
  exact ⟨n, disjoint_compl_left_iff_subset.mp (disjoint_iff_inter_eq_empty.mpr hn)⟩
theorem isConnected_nested_sphere_intersection
    {C : ℕ → Set Sphere} (hclosed : ∀ n, IsClosed (C n))
    (hconn : ∀ n, IsConnected (C n)) (hnest : Antitone C) :
    IsConnected (⋂ n, C n) := by
  refine ⟨IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n => hnest (Nat.le_succ n)) (fun n => (hconn n).nonempty)
    (hclosed 0).isCompact hclosed, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_iInter hclosed)]
  intro a b ha hb hab hdisj
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := normal_separation ha hb hdisj
  obtain ⟨n, hn⟩ := nested_sphere_sets_eventually_subset hclosed hnest (hu.union hv)
    (hab.trans (union_subset_union hau hbv))
  rcases (hconn n).isPreconnected.subset_or_subset hu hv huv hn with hn_u | hn_v
  · left
    exact Disjoint.left_le_of_le_sup_right hab
      (huv.mono ((iInter_subset C n).trans hn_u) hbv)
  · right
    exact (huv.symm.mono ((iInter_subset C n).trans hn_v) hau).left_le_of_le_sup_left hab
theorem connectedComponentIn_subset_finite_closed_piece
    {I : Type*} [Finite I] {E : Set Sphere}
    (C : I → Set Sphere) (hC : ∀ i, IsClosed (C i))
    (hdisj : Pairwise (Disjoint on C)) (hcover : E ⊆ ⋃ i, C i)
    {i : I} {p : Sphere} (hp : p ∈ E) (hpi : p ∈ C i) :
    connectedComponentIn E p ⊆ C i := by
  classical
  let R : Set Sphere := ⋃ j : {j : I // j ≠ i}, C j
  have hR : IsClosed R := isClosed_iUnion_of_finite (fun j => hC j)
  have hCR : Disjoint (C i) R := by
    apply Set.disjoint_left.mpr
    rintro x hx hxR
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxR
    exact Set.disjoint_left.mp (hdisj j.property.symm) hx hj
  have hcover' : E ⊆ C i ∪ R := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hx)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_connectedComponentIn (F := E) (x := p))
      (C i) R (hC i) hR ((connectedComponentIn_subset _ _).trans hcover')
      (by rw [hCR.inter_eq, inter_empty]) with h | h
  · exact h
  · exact fun _ _ => (Set.disjoint_left.mp hCR hpi (h (mem_connectedComponentIn hp))).elim
theorem connectedComponentIn_eq_nested_end
    {I : ℕ → Type*} [∀ n, Finite (I n)] {E : Set Sphere}
    (C : (n : ℕ) → I n → Set Sphere) (b : (n : ℕ) → I n)
    (hclosed : ∀ n i, IsClosed (C n i))
    (hconn : ∀ n, IsConnected (C n (b n)))
    (hdisj : ∀ n, Pairwise (Disjoint on C n))
    (hcover : ∀ n, E ⊆ ⋃ i, C n i)
    (hnest : Antitone (fun n => C n (b n)))
    (hmiss : (⋂ n, C n (b n)) ⊆ E)
    {p : Sphere} (hp : p ∈ ⋂ n, C n (b n)) :
    connectedComponentIn E p = ⋂ n, C n (b n) := by
  apply Subset.antisymm
  · apply subset_iInter
    intro n
    exact connectedComponentIn_subset_finite_closed_piece (C n) (hclosed n)
      (hdisj n) (hcover n) (hmiss hp) (mem_iInter.mp hp n)
  · exact (isConnected_nested_sphere_intersection (fun n => hclosed n (b n)) hconn
      hnest).isPreconnected.subset_connectedComponentIn hp hmiss
theorem nested_end_subset_interior
    {C : ℕ → Set Sphere} (hstrict : ∀ n, C (n + 1) ⊆ interior (C n)) (n : ℕ) :
    (⋂ k, C k) ⊆ interior (C n) :=
  (iInter_subset C (n + 1)).trans (hstrict n)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JordanEndComponents ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem component_eq_nested_jordan_end
    {I : ℕ → Type*} [∀ n, Finite (I n)]
    (H : (n : ℕ) → I n → ℂ ≃ₜ ℂ)
    (hd : ∀ n, Pairwise (Disjoint on fun i => closure (jordanInterior (H n i))))
    (A : ℕ → Set Sphere) {V : Set Sphere}
    (hA : ∀ n, (A n)ᶜ = ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (H n i))
    (hstrict : ∀ n, A n ⊆ interior (A (n + 1))) (hcover : (⋃ n, A n) = V)
    {p : Sphere} (hp : p ∈ Vᶜ) :
    ∃ b : (n : ℕ) → I n,
      connectedComponentIn Vᶜ p = ⋂ n, closedTerminalCap (H n (b n)) ∧
      (∀ n, closedTerminalCap (H (n + 1) (b (n + 1))) ⊆
        ((↑) : ℂ → Sphere) '' jordanInterior (H n (b n))) ∧
      ∀ n, connectedComponentIn Vᶜ p ⊆
        ((↑) : ℂ → Sphere) '' jordanInterior (H n (b n)) := by
  classical
  have hAV (n : ℕ) : A n ⊆ V := by rw [← hcover]; exact subset_iUnion A n
  have hAe (n : ℕ) : A n = closedJordanCore (H n) := by
    apply compl_injective
    simpa only [closedJordanCore, compl_compl] using hA n
  have hcap (n : ℕ) (i : I n) : closedTerminalCap (H n i) ⊆ (interior (A n))ᶜ := by
    rw [hAe n, interior_closedJordanCore]
    intro q hq hqint
    exact hqint (mem_iUnion.mpr ⟨i, hq⟩)
  have hCclosed (n : ℕ) (i : I n) : IsClosed (closedTerminalCap (H n i)) :=
    (isCompact_closedTerminalCap (H n i)).isClosed
  have hCd (n : ℕ) : Pairwise (Disjoint on fun i => closedTerminalCap (H n i)) :=
    disjoint_closedTerminalCaps (H n) (hd n)
  have hCcover (n : ℕ) : Vᶜ ⊆ ⋃ i, closedTerminalCap (H n i) := by
    intro q hq
    have hqa : q ∈ (A n)ᶜ := fun h => hq (hAV n h)
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp (hA n ▸ hqa)
    exact mem_iUnion.mpr ⟨i, z, subset_closure hz, rfl⟩
  have hpopen (n : ℕ) : ∃ i : I n, p ∈ ((↑) : ℂ → Sphere) '' jordanInterior (H n i) := by
    have hpa : p ∈ (A n)ᶜ := fun h => hp (hAV n h)
    exact mem_iUnion.mp (hA n ▸ hpa)
  choose b hb using hpopen
  have hpb (n : ℕ) : p ∈ closedTerminalCap (H n (b n)) := by
    obtain ⟨z, hz, he⟩ := hb n
    exact ⟨z, subset_closure hz, he⟩
  have hsmall (n : ℕ) : closedTerminalCap (H (n + 1) (b (n + 1))) ⊆ (A n)ᶜ := by
    intro q hq hqa
    exact hcap (n + 1) (b (n + 1)) hq (hstrict n hqa)
  have hnest (n : ℕ) : closedTerminalCap (H (n + 1) (b (n + 1))) ⊆
      ((↑) : ℂ → Sphere) '' jordanInterior (H n (b n)) := by
    have hsub : closedTerminalCap (H (n + 1) (b (n + 1))) ⊆
        ⋃ i, closedTerminalCap (H n i) := by
      intro q hq
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp (hA n ▸ hsmall n hq)
      exact mem_iUnion.mpr ⟨i, z, subset_closure hz, rfl⟩
    have hpiece := connectedComponentIn_subset_finite_closed_piece
      (fun i => closedTerminalCap (H n i)) (hCclosed n) (hCd n) hsub (hpb (n + 1)) (hpb n)
    have hconnected := (isPreconnected_closedTerminalCap (H (n + 1) (b (n + 1)))).subset_connectedComponentIn
      (hpb (n + 1)) (Subset.refl _)
    intro q hq
    have hqold := hpiece (hconnected hq)
    obtain ⟨i, z, hz, he⟩ := mem_iUnion.mp (hA n ▸ hsmall n hq)
    have hqi : q ∈ closedTerminalCap (H n i) := ⟨z, subset_closure hz, he⟩
    by_cases hi : i = b n
    · exact hi ▸ ⟨z, hz, he⟩
    · exact (Set.disjoint_left.mp (hCd n hi) hqi hqold).elim
  have hanti : Antitone (fun n => closedTerminalCap (H n (b n))) := by
    apply antitone_nat_of_succ_le
    intro n q hq
    obtain ⟨z, hz, he⟩ := hnest n hq
    exact ⟨z, subset_closure hz, he⟩
  have hmiss : (⋂ n, closedTerminalCap (H n (b n))) ⊆ Vᶜ := by
    intro q hq hqV
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover.symm ▸ hqV)
    exact hsmall n (mem_iInter.mp hq (n + 1)) hn
  have he := connectedComponentIn_eq_nested_end
    (fun n i => closedTerminalCap (H n i)) b hCclosed
    (fun n => ⟨⟨p, hpb n⟩, isPreconnected_closedTerminalCap (H n (b n))⟩)
    hCd hCcover hanti hmiss (mem_iInter.mpr hpb)
  refine ⟨b, he, hnest, ?_⟩
  intro n
  rw [he]
  exact (iInter_subset _ (n + 1)).trans (hnest n)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedEndChains ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem matched_jordan_disk_subset_iff
    {G : Set Sphere} {f : Sphere → Sphere} (hi : InjOn f G)
    (H₀ H₁ J₀ J₁ : ℂ ≃ₜ ℂ)
    (hfrontG : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H₁) ⊆ G)
    (hboundary : f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H₁)) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior J₁))
    (hside : f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior H₀)) =
      f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior J₀)) :
    (closedTerminalCap H₁ ⊆ ((↑) : ℂ → Sphere) '' jordanInterior H₀) ↔
      (closedTerminalCap J₁ ⊆ ((↑) : ℂ → Sphere) '' jordanInterior J₀) := by
  constructor
  · intro hsub
    apply image_mono
    apply closed_jordanInterior_subset_of_frontier_subset J₁ J₀
    intro z hz
    have hzimg : (z : Sphere) ∈ f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H₁)) := by
      rw [hboundary]
      exact mem_image_of_mem _ hz
    obtain ⟨x, hx, hfx⟩ := hzimg
    have hxcap : x ∈ closedTerminalCap H₁ := by
      obtain ⟨w, hw, rfl⟩ := hx
      exact ⟨w, frontier_subset_closure hw, rfl⟩
    have hxside : f x ∈ f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior J₀) := by
      rw [← hside]
      exact mem_image_of_mem _ ⟨hfrontG hx, hsub hxcap⟩
    have hzsphere : (z : Sphere) ∈ ((↑) : ℂ → Sphere) '' jordanInterior J₀ := hfx ▸ hxside.2
    exact OnePoint.coe_injective.mem_set_image.mp hzsphere
  · intro hsub
    apply image_mono
    apply closed_jordanInterior_subset_of_frontier_subset H₁ H₀
    intro z hz
    have hzG := hfrontG (mem_image_of_mem _ hz)
    have hzfront : f (z : Sphere) ∈ ((↑) : ℂ → Sphere) '' frontier (jordanInterior J₁) := by
      rw [← hboundary]
      exact mem_image_of_mem _ (mem_image_of_mem _ hz)
    have hzcap : f (z : Sphere) ∈ closedTerminalCap J₁ := by
      obtain ⟨w, hw, he⟩ := hzfront
      exact ⟨w, frontier_subset_closure hw, he⟩
    have hzside : f (z : Sphere) ∈ f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior H₀)) := by
      rw [hside]
      exact ⟨mem_image_of_mem _ hzG, hsub hzcap⟩
    obtain ⟨w, hw, he⟩ := hzside
    have hwz : w = (z : Sphere) := hi hw.1 hzG he
    exact OnePoint.coe_injective.mem_set_image.mp (hwz ▸ hw.2)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.SourceTargetEnds ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem corresponding_target_end_of_source_of_continuous_open
    {G : Set Sphere} (hG : IsOpen G) {f : Sphere → Sphere}
    (hf : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S)) (hi : InjOn f G)
    (C : ℕ → SmoothJordanCore G) (J : (n : ℕ) → Fin (C n).count → ℂ ≃ₜ ℂ)
    (hstrict : ∀ n, (C n).carrier ⊆ interior (C (n + 1)).carrier)
    (hcover : (⋃ n, interior (C n).carrier) = G)
    (hJd : ∀ n, Pairwise (Disjoint on fun i => closure (jordanInterior (J n i))))
    (hJe : ∀ n, (f '' (C n).carrier)ᶜ = ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (J n i))
    (hboundary : ∀ n i, f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior ((C n).disk i))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J n i)))
    (hside : ∀ n i, f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior ((C n).disk i))) =
      f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (J n i)))
    {q : Sphere} (hq : q ∈ Gᶜ) :
    ∃ (b : (n : ℕ) → Fin (C n).count) (p : Sphere), p ∈ (f '' G)ᶜ ∧
      connectedComponentIn Gᶜ q = ⋂ n, closedTerminalCap ((C n).disk (b n)) ∧
      connectedComponentIn (f '' G)ᶜ p = ⋂ n, closedTerminalCap (J n (b n)) ∧
      ∀ n, closedTerminalCap (J (n + 1) (b (n + 1))) ⊆
        ((↑) : ℂ → Sphere) '' jordanInterior (J n (b n)) := by
  have hcarriercover : (⋃ n, (C n).carrier) = G := by
    apply Subset.antisymm (iUnion_subset fun n => (C n).subset)
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover.symm ▸ hx)
    exact mem_iUnion.mpr ⟨n, interior_subset hn⟩
  obtain ⟨b, hb, hsourcenest, _⟩ := component_eq_nested_jordan_end
    (fun n => (C n).disk) (fun n => (C n).disjoint) (fun n => (C n).carrier)
    (fun _ => compl_compl _) hstrict hcarriercover hq
  have hfrontG (n : ℕ) (i : Fin (C n).count) :
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior ((C n).disk i)) ⊆ G := by
    intro x hx
    apply (C n).subset
    have hxfront : x ∈ frontier (C n).carrier := by
      rw [SmoothJordanCore.carrier, frontier_closedJordanCore (C n).disk (C n).disjoint]
      exact mem_iUnion.mpr ⟨i, hx⟩
    simpa only [(C n).isCompact.isClosed.closure_eq] using frontier_subset_closure hxfront
  have htargetnest (n : ℕ) : closedTerminalCap (J (n + 1) (b (n + 1))) ⊆
      ((↑) : ℂ → Sphere) '' jordanInterior (J n (b n)) :=
    (matched_jordan_disk_subset_iff hi ((C n).disk (b n)) ((C (n + 1)).disk (b (n + 1)))
      (J n (b n)) (J (n + 1) (b (n + 1))) (hfrontG _ _) (hboundary _ _) (hside _ _)).mp
      (hsourcenest n)
  have hanti : Antitone (fun n => closedTerminalCap (J n (b n))) := by
    apply antitone_nat_of_succ_le
    intro n x hx
    obtain ⟨z, hz, he⟩ := htargetnest n hx
    exact ⟨z, subset_closure hz, he⟩
  have hclosed (n : ℕ) (i : Fin (C n).count) : IsClosed (closedTerminalCap (J n i)) :=
    (isCompact_closedTerminalCap (J n i)).isClosed
  have hconnected (n : ℕ) : IsConnected (closedTerminalCap (J n (b n))) :=
    ⟨(nontrivial_closedTerminalCap (J n (b n))).nonempty,
      isPreconnected_closedTerminalCap (J n (b n))⟩
  have hnonempty := (isConnected_nested_sphere_intersection (fun n => hclosed n (b n)) hconnected hanti).nonempty
  obtain ⟨p, hp⟩ := hnonempty
  have hAe (n : ℕ) : f '' (C n).carrier = closedJordanCore (J n) := by
    apply compl_injective
    simpa only [closedJordanCore, compl_compl] using hJe n
  have hcap (n : ℕ) (i : Fin (C n).count) :
      closedTerminalCap (J n i) ⊆ (interior (f '' (C n).carrier))ᶜ := by
    rw [hAe n, interior_closedJordanCore]
    intro x hx hxint
    exact hxint (mem_iUnion.mpr ⟨i, hx⟩)
  have hmiss : (⋂ n, closedTerminalCap (J n (b n))) ⊆ (f '' G)ᶜ := by
    rintro x hx ⟨y, hy, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover.symm ▸ hy)
    apply hcap n (b n) (mem_iInter.mp hx n)
    rw [interior_image_of_continuous_open hf ho hG hi (C n).subset]
    exact mem_image_of_mem _ hn
  have hEcover (n : ℕ) : (f '' G)ᶜ ⊆ ⋃ i, closedTerminalCap (J n i) := by
    intro x hx
    have hxa : x ∈ (f '' (C n).carrier)ᶜ := fun h => hx (image_mono (C n).subset h)
    obtain ⟨i, z, hz, he⟩ := mem_iUnion.mp (hJe n ▸ hxa)
    exact mem_iUnion.mpr ⟨i, z, subset_closure hz, he⟩
  have hcomponent := connectedComponentIn_eq_nested_end (fun n i => closedTerminalCap (J n i)) b
    hclosed hconnected (fun n => disjoint_closedTerminalCaps (J n) (hJd n)) hEcover hanti hmiss hp
  exact ⟨b, p, hmiss hp, hb, hcomponent, htargetnest⟩
theorem corresponding_target_end_of_source
    {G : Set Sphere} (hG : IsOpen G) {f : Sphere → Sphere}
    (hf : IsConformalOn f G) (hi : InjOn f G)
    (C : ℕ → SmoothJordanCore G) (J : (n : ℕ) → Fin (C n).count → ℂ ≃ₜ ℂ)
    (hstrict : ∀ n, (C n).carrier ⊆ interior (C (n + 1)).carrier)
    (hcover : (⋃ n, interior (C n).carrier) = G)
    (hJd : ∀ n, Pairwise (Disjoint on fun i => closure (jordanInterior (J n i))))
    (hJe : ∀ n, (f '' (C n).carrier)ᶜ = ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (J n i))
    (hboundary : ∀ n i, f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior ((C n).disk i))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J n i)))
    (hside : ∀ n i, f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior ((C n).disk i))) =
      f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (J n i)))
    {q : Sphere} (hq : q ∈ Gᶜ) :
    ∃ (b : (n : ℕ) → Fin (C n).count) (p : Sphere), p ∈ (f '' G)ᶜ ∧
      connectedComponentIn Gᶜ q = ⋂ n, closedTerminalCap ((C n).disk (b n)) ∧
      connectedComponentIn (f '' G)ᶜ p = ⋂ n, closedTerminalCap (J n (b n)) ∧
      ∀ n, closedTerminalCap (J (n + 1) (b (n + 1))) ⊆
        ((↑) : ℂ → Sphere) '' jordanInterior (J n (b n)) :=
  corresponding_target_end_of_source_of_continuous_open hG
    (fun p hp => (hf p hp).1.continuousWithinAt)
    (fun _ hS hSG => hf.isOpen_image hG hS hSG) hi C J hstrict hcover hJd hJe hboundary hside hq
theorem corresponding_source_end_of_target_of_continuous_open
    {G : Set Sphere} (hG : IsOpen G) {f : Sphere → Sphere}
    (hf : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S)) (hi : InjOn f G)
    (C : ℕ → SmoothJordanCore G) (J : (n : ℕ) → Fin (C n).count → ℂ ≃ₜ ℂ)
    (hstrict : ∀ n, (C n).carrier ⊆ interior (C (n + 1)).carrier)
    (hcover : (⋃ n, interior (C n).carrier) = G)
    (hJd : ∀ n, Pairwise (Disjoint on fun i => closure (jordanInterior (J n i))))
    (hJe : ∀ n, (f '' (C n).carrier)ᶜ = ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (J n i))
    (hboundary : ∀ n i, f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior ((C n).disk i))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J n i)))
    (hside : ∀ n i, f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior ((C n).disk i))) =
      f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (J n i)))
    {p : Sphere} (hp : p ∈ (f '' G)ᶜ) :
    ∃ (b : (n : ℕ) → Fin (C n).count) (q : Sphere), q ∈ Gᶜ ∧
      connectedComponentIn Gᶜ q = ⋂ n, closedTerminalCap ((C n).disk (b n)) ∧
      connectedComponentIn (f '' G)ᶜ p = ⋂ n, closedTerminalCap (J n (b n)) ∧
      ∀ n, closedTerminalCap ((C (n + 1)).disk (b (n + 1))) ⊆
        ((↑) : ℂ → Sphere) '' jordanInterior ((C n).disk (b n)) := by
  have hAstrict (n : ℕ) : f '' (C n).carrier ⊆ interior (f '' (C (n + 1)).carrier) := by
    rw [interior_image_of_continuous_open hf ho hG hi (C (n + 1)).subset]
    exact image_mono (hstrict n)
  have hAcover : (⋃ n, f '' (C n).carrier) = f '' G := by
    apply Subset.antisymm (iUnion_subset fun n => image_mono (C n).subset)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover.symm ▸ hx)
    exact mem_iUnion.mpr ⟨n, x, interior_subset hn, rfl⟩
  obtain ⟨b, hb, htargetnest, _⟩ := component_eq_nested_jordan_end J hJd
    (fun n => f '' (C n).carrier) hJe hAstrict hAcover hp
  have hfrontG (n : ℕ) (i : Fin (C n).count) :
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior ((C n).disk i)) ⊆ G := by
    intro x hx
    apply (C n).subset
    have hxfront : x ∈ frontier (C n).carrier := by
      rw [SmoothJordanCore.carrier, frontier_closedJordanCore (C n).disk (C n).disjoint]
      exact mem_iUnion.mpr ⟨i, hx⟩
    simpa only [(C n).isCompact.isClosed.closure_eq] using frontier_subset_closure hxfront
  have hsourcenest (n : ℕ) : closedTerminalCap ((C (n + 1)).disk (b (n + 1))) ⊆
      ((↑) : ℂ → Sphere) '' jordanInterior ((C n).disk (b n)) :=
    (matched_jordan_disk_subset_iff hi ((C n).disk (b n)) ((C (n + 1)).disk (b (n + 1)))
      (J n (b n)) (J (n + 1) (b (n + 1))) (hfrontG _ _) (hboundary _ _) (hside _ _)).mpr
      (htargetnest n)
  have hanti : Antitone (fun n => closedTerminalCap ((C n).disk (b n))) := by
    apply antitone_nat_of_succ_le
    intro n x hx
    obtain ⟨z, hz, he⟩ := hsourcenest n hx
    exact ⟨z, subset_closure hz, he⟩
  have hclosed (n : ℕ) (i : Fin (C n).count) : IsClosed (closedTerminalCap ((C n).disk i)) :=
    (isCompact_closedTerminalCap ((C n).disk i)).isClosed
  have hconnected (n : ℕ) : IsConnected (closedTerminalCap ((C n).disk (b n))) :=
    ⟨(nontrivial_closedTerminalCap ((C n).disk (b n))).nonempty,
      isPreconnected_closedTerminalCap ((C n).disk (b n))⟩
  obtain ⟨q, hq⟩ := (isConnected_nested_sphere_intersection
    (fun n => hclosed n (b n)) hconnected hanti).nonempty
  have hmiss : (⋂ n, closedTerminalCap ((C n).disk (b n))) ⊆ Gᶜ := by
    intro x hx hxG
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover.symm ▸ hxG)
    rw [SmoothJordanCore.carrier, interior_closedJordanCore] at hn
    exact hn (mem_iUnion.mpr ⟨b n, mem_iInter.mp hx n⟩)
  have hEcover (n : ℕ) : Gᶜ ⊆ ⋃ i, closedTerminalCap ((C n).disk i) := by
    intro x hx
    have hxa : x ∉ (C n).carrier := fun h => hx ((C n).subset h)
    have hxU : x ∈ ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior ((C n).disk i) := not_not.mp hxa
    obtain ⟨i, z, hz, he⟩ := mem_iUnion.mp hxU
    exact mem_iUnion.mpr ⟨i, z, subset_closure hz, he⟩
  have hcomponent := connectedComponentIn_eq_nested_end
    (fun n i => closedTerminalCap ((C n).disk i)) b hclosed hconnected
    (fun n => disjoint_closedTerminalCaps (C n).disk (C n).disjoint) hEcover hanti hmiss hq
  exact ⟨b, q, hmiss hq, hcomponent, hb, hsourcenest⟩
theorem corresponding_source_end_of_target
    {G : Set Sphere} (hG : IsOpen G) {f : Sphere → Sphere}
    (hf : IsConformalOn f G) (hi : InjOn f G)
    (C : ℕ → SmoothJordanCore G) (J : (n : ℕ) → Fin (C n).count → ℂ ≃ₜ ℂ)
    (hstrict : ∀ n, (C n).carrier ⊆ interior (C (n + 1)).carrier)
    (hcover : (⋃ n, interior (C n).carrier) = G)
    (hJd : ∀ n, Pairwise (Disjoint on fun i => closure (jordanInterior (J n i))))
    (hJe : ∀ n, (f '' (C n).carrier)ᶜ = ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (J n i))
    (hboundary : ∀ n i, f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior ((C n).disk i))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J n i)))
    (hside : ∀ n i, f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior ((C n).disk i))) =
      f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (J n i)))
    {p : Sphere} (hp : p ∈ (f '' G)ᶜ) :
    ∃ (b : (n : ℕ) → Fin (C n).count) (q : Sphere), q ∈ Gᶜ ∧
      connectedComponentIn Gᶜ q = ⋂ n, closedTerminalCap ((C n).disk (b n)) ∧
      connectedComponentIn (f '' G)ᶜ p = ⋂ n, closedTerminalCap (J n (b n)) ∧
      ∀ n, closedTerminalCap ((C (n + 1)).disk (b (n + 1))) ⊆
        ((↑) : ℂ → Sphere) '' jordanInterior ((C n).disk (b n)) :=
  corresponding_source_end_of_target_of_continuous_open hG
    (fun p hp => (hf p hp).1.continuousWithinAt)
    (fun _ hS hSG => hf.isOpen_image hG hS hSG) hi C J hstrict hcover hJd hJe hboundary hside hp
theorem exists_matched_component_exhaustion_of_continuous_open
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G)
    {f : Sphere → Sphere} (hf : ContinuousOn f G)
    (ho : ∀ S, IsOpen S → S ⊆ G → IsOpen (f '' S)) (hi : InjOn f G)
    (hfix : f OnePoint.infty = OnePoint.infty) :
    ∃ (C : ℕ → SmoothJordanCore G) (J : (n : ℕ) → Fin (C n).count → ℂ ≃ₜ ℂ),
      (∀ n, (C n).carrier ⊆ interior (C (n + 1)).carrier) ∧
      (⋃ n, interior (C n).carrier) = G ∧
      (∀ q ∈ Gᶜ, ∃ (b : (n : ℕ) → Fin (C n).count) (p : Sphere),
        p ∈ (f '' G)ᶜ ∧
        connectedComponentIn Gᶜ q = ⋂ n, closedTerminalCap ((C n).disk (b n)) ∧
        connectedComponentIn (f '' G)ᶜ p = ⋂ n, closedTerminalCap (J n (b n))) ∧
      (∀ p ∈ (f '' G)ᶜ, ∃ (b : (n : ℕ) → Fin (C n).count) (q : Sphere),
        q ∈ Gᶜ ∧
        connectedComponentIn Gᶜ q = ⋂ n, closedTerminalCap ((C n).disk (b n)) ∧
        connectedComponentIn (f '' G)ᶜ p = ⋂ n, closedTerminalCap (J n (b n))) := by
  obtain ⟨C, J, hs, hc, hd, he, hb, hi'⟩ :=
    exists_matched_jordan_exhaustion_of_continuous_open hsard hschoenflies hG hconn hinf hf ho hi hfix
  refine ⟨C, J, hs, hc, ?_, ?_⟩
  · intro q hq
    obtain ⟨b, p, hp, hsource, htarget, _⟩ :=
      corresponding_target_end_of_source_of_continuous_open hG hf ho hi C J hs hc hd he hb hi' hq
    exact ⟨b, p, hp, hsource, htarget⟩
  · intro p hp
    obtain ⟨b, q, hq, hsource, htarget, _⟩ :=
      corresponding_source_end_of_target_of_continuous_open hG hf ho hi C J hs hc hd he hb hi' hp
    exact ⟨b, q, hq, hsource, htarget⟩
theorem exists_matched_component_exhaustion
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (hinf : OnePoint.infty ∈ G)
    {f : Sphere → Sphere} (hf : IsConformalOn f G) (hi : InjOn f G)
    (hfix : f OnePoint.infty = OnePoint.infty) :
    ∃ (C : ℕ → SmoothJordanCore G) (J : (n : ℕ) → Fin (C n).count → ℂ ≃ₜ ℂ),
      (∀ n, (C n).carrier ⊆ interior (C (n + 1)).carrier) ∧
      (⋃ n, interior (C n).carrier) = G ∧
      (∀ q ∈ Gᶜ, ∃ (b : (n : ℕ) → Fin (C n).count) (p : Sphere),
        p ∈ (f '' G)ᶜ ∧
        connectedComponentIn Gᶜ q = ⋂ n, closedTerminalCap ((C n).disk (b n)) ∧
        connectedComponentIn (f '' G)ᶜ p = ⋂ n, closedTerminalCap (J n (b n))) ∧
      (∀ p ∈ (f '' G)ᶜ, ∃ (b : (n : ℕ) → Fin (C n).count) (q : Sphere),
        q ∈ Gᶜ ∧
        connectedComponentIn Gᶜ q = ⋂ n, closedTerminalCap ((C n).disk (b n)) ∧
        connectedComponentIn (f '' G)ᶜ p = ⋂ n, closedTerminalCap (J n (b n))) :=
  exists_matched_component_exhaustion_of_continuous_open hsard hschoenflies hG hconn hinf
    (fun p hp => (hf p hp).1.continuousWithinAt)
    (fun _ hS hSG => hf.isOpen_image hG hS hSG) hi hfix
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ProjectionJordanCap ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem inverse_projection_fiber_on_domain
    {G : Set Sphere} {f P : Sphere → Sphere}
    (hInv : ∀ x ∈ G, P (f x) = x)
    (hOut : ∀ y ∉ f '' G, P y ∈ Gᶜ)
    {x y : Sphere} (hx : x ∈ G) : P y = x ↔ y = f x := by
  constructor
  · intro h
    by_cases hy : y ∈ f '' G
    · obtain ⟨z, hz, rfl⟩ := hy
      have he : z = x := (hInv z hz).symm.trans h
      exact congrArg f he
    · exact ((hOut y hy) (h ▸ hx)).elim
  · rintro rfl
    exact hInv x hx
 theorem inverse_projection_matched_cap
    {G : Set Sphere} (hG : IsOpen G) {f P : Sphere → Sphere}
    (hP : Continuous P)
    (hInv : ∀ x ∈ G, P (f x) = x)
    (hOut : ∀ y ∉ f '' G, P y ∈ Gᶜ)
    (H J : ℂ ≃ₜ ℂ)
    (hFront : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G)
    (hBoundary : f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior J))
    (hSide : f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior H)) =
      f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior J)) :
    P '' closedTerminalCap J ⊆ closedTerminalCap H := by
  let U : Set Sphere := ((↑) : ℂ → Sphere) '' jordanInterior H
  let V : Set Sphere := ((↑) : ℂ → Sphere) '' jordanInterior J
  have hU : IsOpen U := OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen H)
  have hV : IsOpen V := OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen J)
  have hUF : frontier U = ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) :=
    frontier_sphere_image_jordanInterior H
  have hVF : frontier V = ((↑) : ℂ → Sphere) '' frontier (jordanInterior J) :=
    frontier_sphere_image_jordanInterior J
  have hAvoid : Disjoint (P '' V) (frontier U) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨y, hy, rfl⟩ hpy
    have hpyG : P y ∈ G := hFront (hUF ▸ hpy)
    have hyf : y = f (P y) :=
      (inverse_projection_fiber_on_domain hInv hOut hpyG).mp rfl
    have hyFront : y ∈ frontier V := by
      rw [hVF, ← hBoundary, hyf]
      exact mem_image_of_mem _ (hUF ▸ hpy)
    exact hyFront.2 (hV.interior_eq.symm ▸ hy)
  have hMeet : (P '' V ∩ U).Nonempty := by
    obtain ⟨z, hz⟩ := (isConnected_frontier_jordanInterior H).nonempty
    have hzF : (z : Sphere) ∈ frontier U := hUF.symm ▸ ⟨z, hz, rfl⟩
    obtain ⟨x, hxG, hxU⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hzF)
      G (hG.mem_nhds (hFront ⟨z, hz, rfl⟩))
    have hfx : f x ∈ V := by
      have hh : f x ∈ f '' G ∩ V := hSide ▸ mem_image_of_mem f ⟨hxG, hxU⟩
      exact hh.2
    exact ⟨P (f x), ⟨f x, hfx, rfl⟩, by simpa only [hInv x hxG] using hxU⟩
  have hCover : P '' V ⊆ U ∪ (closure U)ᶜ := by
    intro y hy
    by_cases hyU : y ∈ U
    · exact Or.inl hyU
    · exact Or.inr fun hycl => Set.disjoint_left.mp hAvoid hy
        ⟨hycl, by simpa only [hU.interior_eq] using hyU⟩
  have hconn : IsPreconnected V :=
    (isConnected_jordanInterior J).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hsub : P '' V ⊆ U := (hconn.image P hP.continuousOn).subset_left_of_subset_union
    hU isClosed_closure.isOpen_compl
    (Set.disjoint_left.mpr fun _ h₁ h₂ => h₂ (subset_closure h₁)) hCover hMeet
  have hcl : P '' closure V ⊆ closure U :=
    hP.continuousOn.image_closure.trans (closure_mono hsub)
  simpa only [U, V, closedTerminalCap, closure_sphere_image_jordanInterior] using hcl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ProjectionEndFibers ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem inverse_projection_component_eq_fiber
    {G : Set Sphere} (hG : IsOpen G) (hTD : IsTotallyDisconnected Gᶜ)
    {f P : Sphere → Sphere} (hf : IsConformalOn f G) (hi : InjOn f G)
    (hP : Continuous P) (hInv : ∀ x ∈ G, P (f x) = x)
    (hOut : ∀ y ∉ f '' G, P y ∈ Gᶜ)
    (C : ℕ → SmoothJordanCore G) (J : (n : ℕ) → Fin (C n).count → ℂ ≃ₜ ℂ)
    (hstrict : ∀ n, (C n).carrier ⊆ interior (C (n+1)).carrier)
    (hcover : (⋃ n, interior (C n).carrier) = G)
    (hJd : ∀ n, Pairwise (Disjoint on fun i => closure (jordanInterior (J n i))))
    (hJe : ∀ n, (f '' (C n).carrier)ᶜ = ⋃ i, ((↑) : ℂ → Sphere) '' jordanInterior (J n i))
    (hboundary : ∀ n i, f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior ((C n).disk i))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J n i)))
    (hside : ∀ n i, f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior ((C n).disk i))) =
      f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (J n i)))
    {p : Sphere} (hp : p ∈ (f '' G)ᶜ) :
    connectedComponentIn (f '' G)ᶜ p = P ⁻¹' {P p} := by
  have hfront (n : ℕ) (i : Fin (C n).count) :
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior ((C n).disk i)) ⊆ G := by
    intro x hx
    apply (C n).subset
    have hh : x ∈ frontier (C n).carrier := by
      rw [SmoothJordanCore.carrier, frontier_closedJordanCore (C n).disk (C n).disjoint]
      exact mem_iUnion.mpr ⟨i, hx⟩
    simpa only [(C n).isCompact.isClosed.closure_eq] using frontier_subset_closure hh
  have hcap (n : ℕ) (i : Fin (C n).count) := inverse_projection_matched_cap hG hP hInv hOut
    ((C n).disk i) (J n i) (hfront n i) (hboundary n i) (hside n i)
  have hvalue (b : (n : ℕ) → Fin (C n).count) (q : Sphere) (hq : q ∈ Gᶜ)
      (hs : connectedComponentIn Gᶜ q = ⋂ n, closedTerminalCap ((C n).disk (b n)))
      {z : Sphere} (hz : z ∈ ⋂ n, closedTerminalCap (J n (b n))) : P z = q := by
    have hmem : P z ∈ connectedComponentIn Gᶜ q := by
      rw [hs]
      exact mem_iInter.mpr fun n => hcap n (b n) (mem_image_of_mem P (mem_iInter.mp hz n))
    have hsingle : connectedComponentIn Gᶜ q = {q} :=
      (hTD _ (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn).eq_singleton_of_mem
        (mem_connectedComponentIn hq)
    simpa only [hsingle, mem_singleton_iff] using hmem
  obtain ⟨b, q, hq, hs, ht, _⟩ := corresponding_source_end_of_target hG hf hi C J
    hstrict hcover hJd hJe hboundary hside hp
  have hpp : P p = q := hvalue b q hq hs (ht ▸ mem_connectedComponentIn hp)
  apply Subset.antisymm
  · intro z hz
    change P z = P p
    exact (hvalue b q hq hs (ht ▸ hz)).trans hpp.symm
  · intro z hz
    have he : P z = P p := hz
    have hzOut : z ∈ (f '' G)ᶜ := by
      rintro ⟨x, hx, rfl⟩
      exact hOut p hp (by rw [← he, hInv x hx]; exact hx)
    obtain ⟨b', q', hq', hs', ht', _⟩ := corresponding_source_end_of_target hG hf hi C J
      hstrict hcover hJd hJe hboundary hside hzOut
    have hqq : q' = q := (hvalue b' q' hq' hs' (ht' ▸ mem_connectedComponentIn hzOut)).symm.trans
      (he.trans hpp)
    have hb : b' = b := by
      funext n
      by_contra hne
      have hq₁ : q ∈ closedTerminalCap ((C n).disk (b n)) :=
        mem_iInter.mp (hs ▸ mem_connectedComponentIn hq) n
      have hq₂ : q ∈ closedTerminalCap ((C n).disk (b' n)) := by
        rw [← hqq]
        exact mem_iInter.mp (hs' ▸ mem_connectedComponentIn hq') n
      exact Set.disjoint_left.mp (disjoint_closedTerminalCaps (C n).disk (C n).disjoint hne) hq₂ hq₁
    rw [ht]
    rw [hb] at ht'
    exact ht' ▸ mem_connectedComponentIn hzOut
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.FiniteGapPayment ===
section
open Set MeasureTheory
namespace CircleDomainRigidity
theorem abs_sub_le_sum_segments_and_jumps (n : ℕ) (left right : Fin (n + 1) → ℝ) :
    |right (Fin.last n) - left 0| ≤
      (∑ i, |right i - left i|) +
        ∑ i : Fin n, |left i.succ - right i.castSucc| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprior := ih (fun i => left i.castSucc) (fun i => right i.castSucc)
    have htriangle : |right (Fin.last (n + 1)) - left 0| ≤
        |right (Fin.last (n + 1)) - left (Fin.last (n + 1))| +
        |left (Fin.last (n + 1)) - right (Fin.last n).castSucc| +
        |right (Fin.last n).castSucc - left 0| := by
      have heq : right (Fin.last (n + 1)) - left 0 =
          (right (Fin.last (n + 1)) - left (Fin.last (n + 1))) +
          (left (Fin.last (n + 1)) - right (Fin.last n).castSucc) +
          (right (Fin.last n).castSucc - left 0) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    calc
      _ ≤ |right (Fin.last (n + 1)) - left (Fin.last (n + 1))| +
          |left (Fin.last (n + 1)) - right (Fin.last n).castSucc| +
          ((∑ i : Fin (n + 1), |right i.castSucc - left i.castSucc|) +
            ∑ i : Fin n, |left i.succ.castSucc - right i.castSucc.castSucc|) :=
        htriangle.trans (add_le_add le_rfl (by simpa only [Fin.castSucc_zero] using hprior))
      _ = _ := by
        rw [Fin.sum_univ_castSucc (fun i : Fin (n + 2) => |right i - left i|),
          Fin.sum_univ_castSucc (fun i : Fin (n + 1) => |left i.succ - right i.castSucc|)]
        simp only [Fin.castSucc_succ, Fin.succ_last]
        ring
theorem variation_le_integral_abs_deriv {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b) :
    |f b - f a| ≤ ∫ x in a..b, |deriv f x| := by
  rw [← hf.integral_deriv_eq_sub]
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_integral_norm (f := deriv f) hab)
theorem line_payment_across_finite_gaps
    (n : ℕ) (a b : Fin (n + 1) → ℝ) (f : Fin (n + 1) → ℝ → ℝ)
    (A : Fin n → ℝ) (hab : ∀ i, a i ≤ b i)
    (hf : ∀ i, AbsolutelyContinuousOnInterval (f i) (a i) (b i))
    (hzero : f 0 (a 0) = 0) (hone : f (Fin.last n) (b (Fin.last n)) = 1)
    (hjumps : ∀ i : Fin n,
      |f i.succ (a i.succ) - f i.castSucc (b i.castSucc)| ≤ A i) :
    1 ≤ (∑ i, ∫ x in a i..b i, |deriv (f i) x|) + ∑ i, A i := by
  have hchain := abs_sub_le_sum_segments_and_jumps n
    (fun i => f i (a i)) (fun i => f i (b i))
  rw [hone, hzero] at hchain
  norm_num only [sub_zero, abs_one] at hchain
  exact hchain.trans (add_le_add
    (Finset.sum_le_sum (fun i _ => variation_le_integral_abs_deriv (hab i) (hf i)))
    (Finset.sum_le_sum (fun i _ => hjumps i)))
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SourceArea ===
section
open MeasureTheory Metric Set Function
open scoped ENNReal
namespace CircleDomainRigidity
theorem measure_source_add_disks_le {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (μ : Measure X) {U O : Set X} (D : ι → Set X)
    (hD : ∀ j, MeasurableSet (D j))
    (hpair : Pairwise (Disjoint on D))
    (hdisj : ∀ j, Disjoint U (D j))
    (hUO : U ⊆ O) (hDO : ∀ j, D j ⊆ O) :
    μ U + ∑' j, μ (D j) ≤ μ O := by
  have hd : Disjoint U (⋃ j, D j) := disjoint_iUnion_right.mpr hdisj
  calc
    μ U + ∑' j, μ (D j) = μ (U ∪ ⋃ j, D j) := by
      rw [measure_union hd (MeasurableSet.iUnion hD), measure_iUnion hpair hD]
    _ ≤ μ O := measure_mono (union_subset hUO (iUnion_subset hDO))
theorem sourceArea_le {ι : Type*} [Countable ι] {U : Set ℂ}
    (centers : ι → ℂ) (radii : ι → ℝ) (R : ℝ)
    (hpair : Pairwise (Disjoint on fun j => ball (centers j) (radii j)))
    (hdisj : ∀ j, Disjoint U (ball (centers j) (radii j)))
    (hUO : U ⊆ ball 0 R)
    (hDO : ∀ j, ball (centers j) (radii j) ⊆ ball 0 R) :
    volume U + ∑' j, volume (ball (centers j) (radii j)) ≤ volume (ball (0 : ℂ) R) :=
  measure_source_add_disks_le volume (fun j => ball (centers j) (radii j))
    (fun _ => measurableSet_ball) hpair hdisj hUO hDO
theorem real_volume_ball (center : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (volume (ball center r)).toReal = Real.pi * r ^ 2 := by
  rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring
theorem summable_radii_sq {ι : Type*} [Countable ι]
    (centers : ι → ℂ) (radii : ι → ℝ) (R : ℝ)
    (hr : ∀ j, 0 ≤ radii j)
    (hpair : Pairwise (Disjoint on fun j => ball (centers j) (radii j)))
    (hDO : ∀ j, ball (centers j) (radii j) ⊆ ball 0 R) :
    Summable (fun j => radii j ^ 2) := by
  have hbound := sourceArea_le (U := ∅) centers radii R hpair
    (fun _ => by simp) (empty_subset _) hDO
  simp only [measure_empty, zero_add] at hbound
  have hfinite : (∑' j, volume (ball (centers j) (radii j))) ≠ ∞ :=
    ne_of_lt (hbound.trans_lt (measure_ball_lt_top))
  have hs := ENNReal.summable_toReal hfinite
  have hs' : Summable (fun j => Real.pi * radii j ^ 2) :=
    hs.congr (fun j => real_volume_ball (centers j) (hr j))
  exact (summable_mul_left_iff Real.pi_ne_zero).mp hs'
theorem sourceArea_real_le {ι : Type*} [Countable ι] {U : Set ℂ}
    (centers : ι → ℂ) (radii : ι → ℝ) (R : ℝ)
    (hr : ∀ j, 0 ≤ radii j) (hR : 0 ≤ R)
    (hpair : Pairwise (Disjoint on fun j => ball (centers j) (radii j)))
    (hdisj : ∀ j, Disjoint U (ball (centers j) (radii j)))
    (hUO : U ⊆ ball 0 R)
    (hDO : ∀ j, ball (centers j) (radii j) ⊆ ball 0 R) :
    (volume U).toReal + Real.pi * (∑' j, radii j ^ 2) ≤ Real.pi * R ^ 2 := by
  have hbound := sourceArea_le centers radii R hpair hdisj hUO hDO
  have hsumBound : (∑' j, volume (ball (centers j) (radii j))) ≤
      volume (ball (0 : ℂ) R) :=
    le_trans (le_add_left le_rfl) hbound
  have hfinite : (∑' j, volume (ball (centers j) (radii j))) ≠ ∞ :=
    ne_of_lt (hsumBound.trans_lt measure_ball_lt_top)
  have hUfinite : volume U ≠ ∞ :=
    ne_of_lt ((measure_mono hUO).trans_lt measure_ball_lt_top)
  have hreal := ENNReal.toReal_mono (ne_of_lt measure_ball_lt_top) hbound
  rw [ENNReal.toReal_add hUfinite hfinite,
    ENNReal.tsum_toReal_eq (fun _ => ne_of_lt measure_ball_lt_top),
    real_volume_ball 0 hR] at hreal
  have heq : (∑' j, (volume (ball (centers j) (radii j))).toReal) =
      Real.pi * (∑' j, radii j ^ 2) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    exact real_volume_ball (centers j) (hr j)
  rw [heq] at hreal
  exact hreal
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ParallelDiskTolls ===
section
open Set Function Metric MeasureTheory
namespace CircleDomainRigidity
theorem horizontal_line_meets_closedBall (c : ℂ) {r y : ℝ} :
    (∃ x : ℝ, (⟨x, y⟩ : ℂ) ∈ closedBall c r) ↔ y ∈ Icc (c.im - r) (c.im + r) := by
  constructor
  · rintro ⟨x, hx⟩
    have hb : |y - c.im| ≤ r := by
      have hx' : ‖(⟨x, y⟩ : ℂ) - c‖ ≤ r := by
        simpa only [mem_closedBall, dist_eq_norm] using hx
      exact (Complex.abs_im_le_norm ((⟨x, y⟩ : ℂ) - c)).trans hx'
    exact ⟨by linarith [(abs_le.mp hb).1], by linarith [(abs_le.mp hb).2]⟩
  · intro hy
    refine ⟨c.re, ?_⟩
    have heq : dist (⟨c.re, y⟩ : ℂ) c = |y - c.im| := by
      rw [dist_eq_norm, ← Complex.abs_im_eq_norm.mpr (by simp)]
      rfl
    rw [mem_closedBall, heq]
    exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
theorem integral_parallel_disk_tolls
    {I : Type*} [Fintype I] (c : I → ℂ) (r A : I → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (∫ y : ℝ, ∑ i, (Icc ((c i).im - r i) ((c i).im + r i)).indicator (fun _ => A i) y) =
      ∑ i, 2 * r i * A i := by
  have hi (i : I) : Integrable
      ((Icc ((c i).im - r i) ((c i).im + r i)).indicator (fun _ => A i)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator_const _ measurableSet_Icc]
  simp only [smul_eq_mul, measureReal_def, Real.volume_Icc]
  rw [ENNReal.toReal_ofReal (by linarith [hr i])]
  ring
theorem real_volume_closedBall (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (volume (closedBall c r)).toReal = Real.pi * r ^ 2 := by
  simpa only [Complex.volume_closedBall, Complex.volume_ball] using real_volume_ball c hr
theorem sum_radii_sq_le_of_disjoint_closed_disks
    {I : Type*} [Fintype I] (c : I → ℂ) (r : I → ℝ) {L : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hL : 0 ≤ L)
    (hdisj : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hsub : ∀ i, closedBall (c i) (r i) ⊆ closedBall 0 L) :
    ∑ i, r i ^ 2 ≤ L ^ 2 := by
  have hm : (∑' i, volume (closedBall (c i) (r i))) ≤ volume (closedBall (0 : ℂ) L) := by
    rw [← measure_iUnion hdisj (fun _ => measurableSet_closedBall)]
    exact measure_mono (iUnion_subset hsub)
  have hreal := ENNReal.toReal_mono measure_closedBall_lt_top.ne hm
  rw [ENNReal.tsum_toReal_eq (fun _ => measure_closedBall_lt_top.ne), tsum_fintype] at hreal
  simp_rw [real_volume_closedBall _ (hr _)] at hreal
  rw [real_volume_closedBall 0 hL, ← Finset.mul_sum] at hreal
  exact (mul_le_mul_iff_right₀ Real.pi_pos).mp hreal
theorem parallel_disk_tolls_le_square_norm
    {I : Type*} [Fintype I] (c : I → ℂ) (r A : I → ℝ) {L : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hL : 0 ≤ L)
    (hdisj : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hsub : ∀ i, closedBall (c i) (r i) ⊆ closedBall 0 L) :
    (∫ y : ℝ, ∑ i, (Icc ((c i).im - r i) ((c i).im + r i)).indicator (fun _ => A i) y) ≤
      2 * L * Real.sqrt (∑ i, A i ^ 2) := by
  rw [integral_parallel_disk_tolls c r A hr]
  have hs : Real.sqrt (∑ i, r i ^ 2) ≤ L := by
    simpa only [Real.sqrt_sq hL] using Real.sqrt_le_sqrt
      (sum_radii_sq_le_of_disjoint_closed_disks c r hr hL hdisj hsub)
  calc
    _ = 2 * ∑ i, r i * A i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ 2 * (Real.sqrt (∑ i, r i ^ 2) * Real.sqrt (∑ i, A i ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ r A) (by norm_num)
    _ ≤ 2 * (L * Real.sqrt (∑ i, A i ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)) (by norm_num)
    _ = _ := by ring
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ParallelLineIntegration ===
section
open Set Function Metric MeasureTheory
namespace CircleDomainRigidity
theorem integral_le_sqrt_measure_mul_L2
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {g : X → ℝ} (hg : MemLp g 2 μ) (hpos : 0 ≤ᵐ[μ] g) :
    (∫ x, g x ∂μ) ≤ Real.sqrt (μ.real univ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun _ : X => (1 : ℝ)) (g := g)
    (Filter.Eventually.of_forall (fun _ => zero_le_one)) hpos
    (memLp_const 1) (by simpa using hg)
  simpa only [one_mul, Real.rpow_two, one_pow, integral_const, smul_eq_mul, mul_one,
    Real.sqrt_eq_rpow] using h
theorem integral_le_disk_L2 {ρ : ℂ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hρ : MemLp ρ 2 volume) (hpos : ∀ z, 0 ≤ ρ z)
    (hsupport : support ρ ⊆ closedBall 0 L) :
    Integrable ρ ∧ (∫ z, ρ z) ≤
      Real.sqrt Real.pi * L * Real.sqrt (∫ z, ρ z ^ 2) := by
  let : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) L)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hi : IntegrableOn ρ (closedBall 0 L) :=
    (hρ.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have heq : (closedBall (0 : ℂ) L).indicator ρ = ρ := indicator_eq_self.mpr hsupport
  have heq2 : (closedBall (0 : ℂ) L).indicator (fun z => ρ z ^ 2) = (fun z => ρ z ^ 2) := by
    apply indicator_eq_self.mpr
    intro z hz
    exact hsupport (by simpa only [mem_support, ne_eq, pow_eq_zero_iff (by norm_num : 2 ≠ 0)] using hz)
  refine ⟨(integrableOn_iff_integrable_of_support_subset hsupport).mp hi, ?_⟩
  have h := integral_le_sqrt_measure_mul_L2 (μ := volume.restrict (closedBall (0 : ℂ) L))
    (hρ.mono_measure Measure.restrict_le_self)
    (Filter.Eventually.of_forall hpos)
  rw [Measure.real, Measure.restrict_apply_univ, real_volume_closedBall 0 hL,
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hL] at h
  rw [← integral_indicator measurableSet_closedBall, heq,
    ← integral_indicator measurableSet_closedBall, heq2] at h
  exact h
theorem integral_horizontal_slices {ρ : ℂ → ℝ} (hρ : Integrable ρ) :
    Integrable (fun y : ℝ => ∫ x : ℝ, ρ ⟨x, y⟩) ∧
      (∫ y : ℝ, ∫ x : ℝ, ρ ⟨x, y⟩) = ∫ z : ℂ, ρ z := by
  have he := (Complex.volume_preserving_equiv_real_prod.symm
    Complex.measurableEquivRealProd).integrable_comp hρ.aestronglyMeasurable
  have hp : Integrable (fun p : ℝ × ℝ => ρ ⟨p.1, p.2⟩) := he.mpr hρ
  refine ⟨hp.integral_prod_right, ?_⟩
  calc
    _ = ∫ p : ℝ × ℝ, ρ ⟨p.1, p.2⟩ := (integral_prod_symm _ hp).symm
    _ = _ := (Complex.volume_preserving_equiv_real_prod.symm
      Complex.measurableEquivRealProd).integral_comp' ρ
theorem integrated_parallel_line_payment
    {I : Type*} [Fintype I] (c : I → ℂ) (r A : I → ℝ)
    {ρ : ℂ → ℝ} {J : Set ℝ} {L : ℝ}
    (hJfinite : volume J ≠ ⊤)
    (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i) (hL : 0 ≤ L)
    (hρ : MemLp ρ 2 volume) (hpos : ∀ z, 0 ≤ ρ z)
    (hsupport : support ρ ⊆ closedBall 0 L)
    (hpay : ∀ᵐ y ∂volume.restrict J, 1 ≤ (∫ x : ℝ, ρ ⟨x, y⟩) +
      ∑ i, (Icc ((c i).im - r i) ((c i).im + r i)).indicator (fun _ => A i) y) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt (∫ z, ρ z ^ 2) +
      ∑ i, 2 * r i * A i := by
  let : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict.mpr hJfinite
  have hiρ := integral_le_disk_L2 hL hρ hpos hsupport
  have hslices := integral_horizontal_slices hiρ.1
  let toll : ℝ → ℝ := fun y =>
    ∑ i, (Icc ((c i).im - r i) ((c i).im + r i)).indicator (fun _ => A i) y
  have hitoll : Integrable toll := by
    apply integrable_finsetSum
    intro i _
    exact (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hsumpos : ∀ y, 0 ≤ (∫ x : ℝ, ρ ⟨x, y⟩) + toll y := by
    intro y
    exact add_nonneg (integral_nonneg (fun _ => hpos _))
      (Finset.sum_nonneg (fun i _ => indicator_nonneg (fun _ _ => hA i) y))
  calc
    (volume J).toReal = ∫ _y in J, (1 : ℝ) := by simp [measureReal_def]
    _ ≤ ∫ y in J, (∫ x : ℝ, ρ ⟨x, y⟩) + toll y :=
      integral_mono_ae (integrable_const _) (hslices.1.add hitoll).integrableOn hpay
    _ ≤ ∫ y : ℝ, (∫ x : ℝ, ρ ⟨x, y⟩) + toll y :=
      setIntegral_le_integral (hslices.1.add hitoll) (Filter.Eventually.of_forall hsumpos)
    _ = (∫ z, ρ z) + ∑ i, 2 * r i * A i := by
      rw [integral_add hslices.1 hitoll, hslices.2]
      exact congrArg _ (integral_parallel_disk_tolls c r A hr)
    _ ≤ _ := add_le_add hiρ.2 le_rfl
theorem integrated_parallel_line_payment_square_norm
    {I : Type*} [Fintype I] (c : I → ℂ) (r A : I → ℝ)
    {ρ : ℂ → ℝ} {J : Set ℝ} {L : ℝ}
    (hJfinite : volume J ≠ ⊤)
    (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i) (hL : 0 ≤ L)
    (hdisj : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hsub : ∀ i, closedBall (c i) (r i) ⊆ closedBall 0 L)
    (hρ : MemLp ρ 2 volume) (hpos : ∀ z, 0 ≤ ρ z)
    (hsupport : support ρ ⊆ closedBall 0 L)
    (hpay : ∀ᵐ y ∂volume.restrict J, 1 ≤ (∫ x : ℝ, ρ ⟨x, y⟩) +
      ∑ i, (Icc ((c i).im - r i) ((c i).im + r i)).indicator (fun _ => A i) y) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt (∫ z, ρ z ^ 2) +
      2 * L * Real.sqrt (∑ i, A i ^ 2) := by
  have h := integrated_parallel_line_payment c r A hJfinite hr hA hL hρ hpos hsupport hpay
  have ht := parallel_disk_tolls_le_square_norm c r A hr hL hdisj hsub
  rw [integral_parallel_disk_tolls c r A hr] at ht
  exact h.trans (add_le_add le_rfl ht)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.IntervalTraceExtension ===
section
open Set Filter MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
theorem exists_absolutelyContinuous_extension_of_integrable_derivative
    {f d : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x)
    (hi : IntervalIntegrable d volume a b) :
    ∃ g : ℝ → ℝ, AbsolutelyContinuousOnInterval g a b ∧ EqOn g f (Ioo a b) ∧
      Tendsto f (𝓝[Ioo a b] a) (𝓝 (g a)) ∧
      Tendsto f (𝓝[Ioo a b] b) (𝓝 (g b)) := by
  let c := (a + b) / 2
  have hc : c ∈ Ioo a b := by dsimp [c]; constructor <;> linarith
  have hcu : c ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hc
  let g : ℝ → ℝ := fun x => f c + ∫ t in c..x, d t
  have hg : AbsolutelyContinuousOnInterval g a b := by
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => f c) a b :=
      (LipschitzWith.const (f c)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact hconst.add (hi.absolutelyContinuousOnInterval_intervalIntegral hcu)
  have heq : EqOn g f (Ioo a b) := by
    intro x hx
    have hcx : uIcc c x ⊆ Ioo a b := by
      intro y hy
      rcases le_total c x with h | h
      · rw [uIcc_of_le h] at hy
        exact ⟨hc.1.trans_le hy.1, hy.2.trans_lt hx.2⟩
      · rw [uIcc_of_ge h] at hy
        exact ⟨hx.1.trans_le hy.1, hy.2.trans_lt hc.2⟩
    have hint : IntervalIntegrable d volume c x :=
      hi.mono_set (uIcc_subset_uIcc hcu (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hx))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => hd y (hcx hy)) hint
    dsimp only [g]
    rw [hFTC]
    ring
  have hgc : ContinuousOn g (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hg.continuousOn
  refine ⟨g, hg, heq, ?_, ?_⟩
  · apply ((hgc a ⟨le_rfl, hab.le⟩).mono
      Ioo_subset_Icc_self).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact heq hx
  · apply ((hgc b ⟨hab.le, le_rfl⟩).mono
      Ioo_subset_Icc_self).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact heq hx
theorem exists_absolutelyContinuous_extension_of_memLp_derivative
    {f d : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (d x) x)
    (hd2 : MemLp d 2 (volume.restrict (Ioo a b))) :
    ∃ g : ℝ → ℝ, AbsolutelyContinuousOnInterval g a b ∧ EqOn g f (Ioo a b) ∧
      Tendsto f (𝓝[Ioo a b] a) (𝓝 (g a)) ∧
      Tendsto f (𝓝[Ioo a b] b) (𝓝 (g b)) := by
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hi : IntegrableOn d (Ioo a b) := hd2.integrable (by norm_num)
  exact exists_absolutelyContinuous_extension_of_integrable_derivative hab hd
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hi)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.OpenGapPayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
theorem line_payment_from_open_gaps
    (n : ℕ) (a b : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (d ρ : ℝ → ℝ)
    (A : Fin n → ℝ) (hab : ∀ i, a i < b i)
    (hd : ∀ i x, x ∈ Ioo (a i) (b i) → HasDerivAt f (d x) x)
    (hi : ∀ i, IntervalIntegrable d volume (a i) (b i))
    (hρ : Integrable ρ) (hpos : ∀ x, 0 ≤ ρ x)
    (hdom : ∀ i x, x ∈ Ioo (a i) (b i) → |d x| ≤ ρ x)
    (hdisj : Pairwise (Disjoint on fun i => Ioo (a i) (b i)))
    (hzero : Tendsto f (𝓝[Ioo (a 0) (b 0)] (a 0)) (𝓝 0))
    (hone : Tendsto f (𝓝[Ioo (a (Fin.last n)) (b (Fin.last n))]
      (b (Fin.last n))) (𝓝 1))
    (hjump : ∀ (i : Fin n) u v,
      Tendsto f (𝓝[Ioo (a i.castSucc) (b i.castSucc)] (b i.castSucc)) (𝓝 u) →
      Tendsto f (𝓝[Ioo (a i.succ) (b i.succ)] (a i.succ)) (𝓝 v) → |v - u| ≤ A i) :
    1 ≤ (∫ x, ρ x) + ∑ i, A i := by
  choose g hg heq hleft hright using fun i =>
    exists_absolutelyContinuous_extension_of_integrable_derivative (hab i) (hd i) (hi i)
  have hgderiv (i : Fin (n + 1)) (x : ℝ) (hx : x ∈ Ioo (a i) (b i)) :
      deriv (g i) x = d x := by
    have hevent : g i =ᶠ[𝓝 x] f := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
      exact heq i hz
    exact ((hd i x hx).congr_of_eventuallyEq hevent).deriv
  have hfirst : g 0 (a 0) = 0 := by
    have : NeBot (𝓝[Ioo (a 0) (b 0)] (a 0)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by simpa [closure_Ioo (hab 0).ne] using (hab 0).le)
    exact tendsto_nhds_unique (hleft 0) hzero
  have hlast : g (Fin.last n) (b (Fin.last n)) = 1 := by
    have : NeBot (𝓝[Ioo (a (Fin.last n)) (b (Fin.last n))] (b (Fin.last n))) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioo (hab (Fin.last n)).ne]
        exact right_mem_Icc.mpr (hab (Fin.last n)).le)
    exact tendsto_nhds_unique (hright (Fin.last n)) hone
  have hline := line_payment_across_finite_gaps n a b g A (fun i => (hab i).le)
    hg hfirst hlast (fun i => hjump i _ _ (hright i.castSucc) (hleft i.succ))
  have hbound (i : Fin (n + 1)) :
      (∫ x in a i..b i, |deriv (g i) x|) ≤ ∫ x in Ioo (a i) (b i), ρ x := by
    rw [intervalIntegral.integral_of_le (hab i).le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on ?_ hρ.integrableOn measurableSet_Ioo ?_
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (hab i).le).mp
        (hg i).intervalIntegrable_deriv.abs
    · intro x hx
      rw [hgderiv i x hx]
      exact hdom i x hx
  have hsum : (∑ i, ∫ x in a i..b i, |deriv (g i) x|) ≤ ∫ x, ρ x := by
    calc
      _ ≤ ∑ i, ∫ x in Ioo (a i) (b i), ρ x := Finset.sum_le_sum (fun i _ => hbound i)
      _ = ∫ x in ⋃ i, Ioo (a i) (b i), ρ x :=
        (integral_iUnion_fintype (fun _ => measurableSet_Ioo) hdisj
          (fun _ => hρ.integrableOn)).symm
      _ ≤ _ := setIntegral_le_integral hρ (Eventually.of_forall hpos)
  exact hline.trans (add_le_add hsum le_rfl)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteLineGaps ===
section
open Set Function
namespace CircleDomainRigidity
public noncomputable def gapsAfterHoles {n : ℕ} (a b : ℝ) (H : Fin n → ℝ × ℝ)
    (i : Fin (n + 1)) : ℝ × ℝ :=
  (Fin.cons (α := fun _ => ℝ) a (fun j => (H j).2) i, Fin.snoc (α := fun _ => ℝ) (fun j => (H j).1) b i)
@[simp] theorem gapsAfterHoles_zero_fst {n : ℕ} (a b : ℝ) (H : Fin n → ℝ × ℝ) :
    (gapsAfterHoles a b H 0).1 = a := by simp [gapsAfterHoles]
@[simp] theorem gapsAfterHoles_last_snd {n : ℕ} (a b : ℝ) (H : Fin n → ℝ × ℝ) :
    (gapsAfterHoles a b H (Fin.last n)).2 = b := by simp [gapsAfterHoles]
@[simp] theorem gapsAfterHoles_succ_fst {n : ℕ} (a b : ℝ) (H : Fin n → ℝ × ℝ)
    (i : Fin n) : (gapsAfterHoles a b H i.succ).1 = (H i).2 := by
  simp [gapsAfterHoles]
@[simp] theorem gapsAfterHoles_castSucc_snd {n : ℕ} (a b : ℝ) (H : Fin n → ℝ × ℝ)
    (i : Fin n) : (gapsAfterHoles a b H i.castSucc).2 = (H i).1 := by
  simp [gapsAfterHoles]
theorem gapsAfterHoles_strict {n : ℕ} {a b : ℝ} (hab : a < b) (H : Fin n → ℝ × ℝ)
    (hinside : ∀ i, a < (H i).1 ∧ (H i).1 ≤ (H i).2 ∧ (H i).2 < b)
    (hsep : ∀ i j, i < j → (H i).2 < (H j).1) (i : Fin (n + 1)) :
    (gapsAfterHoles a b H i).1 < (gapsAfterHoles a b H i).2 := by
  cases n with
  | zero => fin_cases i; simpa [gapsAfterHoles, Fin.snoc] using hab
  | succ n =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change a < Fin.snoc (α := fun _ => ℝ) (fun j => (H j).1) b (0 : Fin (n + 2))
      simpa only [← Fin.castSucc_zero, Fin.snoc_castSucc] using (hinside 0).1
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [gapsAfterHoles_succ_fst, Fin.succ_last, gapsAfterHoles_last_snd]
        exact (hinside (Fin.last n)).2.2
      · rw [gapsAfterHoles_succ_fst, ← Fin.castSucc_succ, gapsAfterHoles_castSucc_snd]
        exact hsep j.castSucc j.succ (by simp)
theorem gapsAfterHoles_avoid {n : ℕ} (a b : ℝ) (H : Fin n → ℝ × ℝ)
    (hfirst : Monotone (fun i => (H i).1)) (hlast : Monotone (fun i => (H i).2))
    (i : Fin (n + 1)) {x : ℝ} (hx : x ∈ Ioo
      (gapsAfterHoles a b H i).1 (gapsAfterHoles a b H i).2) :
    ∀ j, x ∉ Icc (H j).1 (H j).2 := by
  intro j hj
  by_cases hji : j.val < i.val
  · obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero (show i ≠ 0 by intro he; simp [he] at hji)
    rw [gapsAfterHoles_succ_fst] at hx
    have hjk : j ≤ k := by
      simpa only [Fin.le_iff_val_le_val] using Nat.le_of_lt_succ hji
    exact (not_lt_of_ge (hj.2.trans (hlast hjk))) hx.1
  · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last
      (show i ≠ Fin.last n by intro he; subst i; exact hji j.isLt)
    rw [gapsAfterHoles_castSucc_snd] at hx
    have hkj : k ≤ j := by
      exact Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hji)
    exact (not_lt_of_ge ((hfirst hkj).trans hj.1)) hx.2
theorem gapsAfterHoles_disjoint {n : ℕ} (a b : ℝ) (H : Fin n → ℝ × ℝ)
    (hvalid : ∀ i, (H i).1 ≤ (H i).2)
    (hfirst : Monotone (fun i => (H i).1)) :
    Pairwise (Disjoint on fun i => Ioo
      (gapsAfterHoles a b H i).1 (gapsAfterHoles a b H i).2) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
  obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last
    (show i ≠ Fin.last n by
      intro he
      subst i
      exact (not_lt_of_ge (Fin.le_last j)) hlt)
  obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero
    (show j ≠ 0 by intro he; simp [he] at hlt)
  have hkl : k ≤ l := by
    exact Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hlt)
  apply disjoint_left.mpr
  intro x hx hy
  dsimp only at hx hy
  rw [gapsAfterHoles_castSucc_snd] at hx
  rw [gapsAfterHoles_succ_fst] at hy
  exact (not_lt_of_ge (((hfirst hkl).trans (hvalid l)).trans hy.1.le)) hx.2
theorem interval_right_lt_left_of_disjoint {z w : ℝ × ℝ}
    (hw : w.1 ≤ w.2)
    (hfirst : z.1 ≤ w.1) (hdisj : Disjoint (Icc z.1 z.2) (Icc w.1 w.2)) :
    z.2 < w.1 := by
  by_contra h
  exact (disjoint_left.mp hdisj ⟨hfirst, le_of_not_gt h⟩ ⟨le_rfl, hw⟩)
theorem sorted_holes_separated (F : Finset (ℝ × ℝ))
    (hvalid : ∀ z ∈ F, z.1 ≤ z.2)
    (hdisj : (↑F : Set (ℝ × ℝ)).PairwiseDisjoint (fun z => Icc z.1 z.2)) :
    ∀ i j : Fin F.card, i < j →
      (F.orderEmbOfFin (α := ℝ ×ₗ ℝ) rfl i).2 <
        (F.orderEmbOfFin (α := ℝ ×ₗ ℝ) rfl j).1 := by
  intro i j hij
  let H := F.orderEmbOfFin (α := ℝ ×ₗ ℝ) rfl
  have hi := F.orderEmbOfFin_mem (α := ℝ ×ₗ ℝ) rfl i
  have hj := F.orderEmbOfFin_mem (α := ℝ ×ₗ ℝ) rfl j
  exact interval_right_lt_left_of_disjoint (hvalid _ hj)
    (Prod.Lex.le_iff'.mp (H.monotone hij.le)).1
    (hdisj hi hj (H.injective.ne hij.ne))
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.OrderedHolePayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
theorem line_payment_of_ordered_holes
    {n : ℕ} {a b : ℝ} (hab : a < b) (H : Fin n → ℝ × ℝ)
    (hinside : ∀ i, a < (H i).1 ∧ (H i).1 ≤ (H i).2 ∧ (H i).2 < b)
    (hsep : ∀ i j, i < j → (H i).2 < (H j).1)
    {f d ρ : ℝ → ℝ} (A : Fin n → ℝ)
    (hd : ∀ x ∈ Icc a b ∩ (⋃ i, Icc (H i).1 (H i).2)ᶜ, HasDerivAt f (d x) x)
    (hcd : ContinuousOn d (Icc a b ∩ (⋃ i, Icc (H i).1 (H i).2)ᶜ))
    (hρ : Integrable ρ) (hpos : ∀ x, 0 ≤ ρ x)
    (hdom : ∀ x ∈ Icc a b ∩ (⋃ i, Icc (H i).1 (H i).2)ᶜ, |d x| ≤ ρ x)
    (ha : ContinuousAt f a) (hb : ContinuousAt f b) (hzero : f a = 0) (hone : f b = 1)
    (hjump : ∀ i u v,
      MapClusterPt u (𝓝[Icc a b ∩ (⋃ j, Icc (H j).1 (H j).2)ᶜ] (H i).1) f →
      MapClusterPt v (𝓝[Icc a b ∩ (⋃ j, Icc (H j).1 (H j).2)ᶜ] (H i).2) f → |v - u| ≤ A i) :
    1 ≤ (∫ x, ρ x) + ∑ i, A i := by
  let gap := gapsAfterHoles a b H
  let D := Icc a b ∩ (⋃ i, Icc (H i).1 (H i).2)ᶜ
  have hfirst : Monotone (fun i => (H i).1) := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hij
    · rfl
    · exact (hinside i).2.1.trans (hsep i j hij).le
  have hlast : Monotone (fun i => (H i).2) := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hij
    · rfl
    · exact (hsep i j hij).le.trans (hinside j).2.1
  have hgap (i : Fin (n + 1)) : (gap i).1 < (gap i).2 :=
    gapsAfterHoles_strict hab H hinside hsep i
  have hgapAB (i : Fin (n + 1)) : Ioo (gap i).1 (gap i).2 ⊆ Icc a b := by
    have hleft : a ≤ (gap i).1 := by
      change a ≤ (gapsAfterHoles a b H i).1
      refine Fin.cases ?_ (fun j => ?_) i
      · exact le_rfl
      · exact (hinside j).1.le.trans (hinside j).2.1
    have hright : (gap i).2 ≤ b := by
      change (gapsAfterHoles a b H i).2 ≤ b
      refine Fin.lastCases (motive := fun j : Fin (n + 1) =>
        (gapsAfterHoles a b H j).2 ≤ b) ?_ (fun j => ?_) i
      · simp only [gapsAfterHoles_last_snd, le_refl]
      · simpa only [gapsAfterHoles_castSucc_snd] using (hinside j).2.1.trans (hinside j).2.2.le
    exact fun _ hx => ⟨hleft.trans hx.1.le, hx.2.le.trans hright⟩
  have hgapD (i : Fin (n + 1)) : Ioo (gap i).1 (gap i).2 ⊆ D := by
    intro x hx
    refine ⟨hgapAB i hx, ?_⟩
    exact fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact gapsAfterHoles_avoid a b H hfirst hlast i hx j hj
  have hgi (i : Fin (n + 1)) : IntervalIntegrable d volume (gap i).1 (gap i).2 := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (hgap i).le).mpr
    apply hρ.integrableOn.mono' ((hcd.mono (hgapD i)).aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa only [Real.norm_eq_abs] using hdom x (hgapD i hx)
  apply line_payment_from_open_gaps n (fun i => (gap i).1) (fun i => (gap i).2)
    f d ρ A hgap (fun i x hx => hd x (hgapD i hx)) hgi hρ hpos
    (fun i x hx => hdom x (hgapD i hx))
    (gapsAfterHoles_disjoint a b H (fun i => (hinside i).2.1) hfirst)
  · simpa only [gap, gapsAfterHoles_zero_fst, ← hzero] using
      ha.mono_left nhdsWithin_le_nhds
  · simpa only [gap, gapsAfterHoles_last_snd, ← hone] using
      hb.mono_left nhdsWithin_le_nhds
  · intro i u v hu hv
    have hnleft : NeBot (𝓝[Ioo (gap i.castSucc).1 (gap i.castSucc).2] (gap i.castSucc).2) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioo (hgap i.castSucc).ne]
        exact right_mem_Icc.mpr (hgap i.castSucc).le)
    have hnright : NeBot (𝓝[Ioo (gap i.succ).1 (gap i.succ).2] (gap i.succ).1) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioo (hgap i.succ).ne]
        exact left_mem_Icc.mpr (hgap i.succ).le)
    have hlu := hu.mapClusterPt.mono (nhdsWithin_mono _ (hgapD i.castSucc))
    have hlv := hv.mapClusterPt.mono (nhdsWithin_mono _ (hgapD i.succ))
    apply hjump i u v
    · simpa only [gap, gapsAfterHoles_castSucc_snd] using hlu
    · simpa only [gap, gapsAfterHoles_succ_fst] using hlv
end CircleDomainRigidity
end
-- === MOD: OAI.Analysis.CircleDomains.Modulus.DisjointHolePayment ===
section
open Set Function Filter MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
theorem line_payment_of_disjoint_holes
    {a b : ℝ} (hab : a < b) (F : Finset (ℝ × ℝ))
    (hinside : ∀ z ∈ F, a < z.1 ∧ z.1 ≤ z.2 ∧ z.2 < b)
    (hdisj : (↑F : Set (ℝ × ℝ)).PairwiseDisjoint (fun z => Icc z.1 z.2))
    {f d ρ : ℝ → ℝ} (A : ℝ × ℝ → ℝ)
    (hd : ∀ x ∈ Icc a b ∩ (⋃ z ∈ F, Icc z.1 z.2)ᶜ, HasDerivAt f (d x) x)
    (hcd : ContinuousOn d (Icc a b ∩ (⋃ z ∈ F, Icc z.1 z.2)ᶜ))
    (hρ : Integrable ρ) (hpos : ∀ x, 0 ≤ ρ x)
    (hdom : ∀ x ∈ Icc a b ∩ (⋃ z ∈ F, Icc z.1 z.2)ᶜ, |d x| ≤ ρ x)
    (ha : ContinuousAt f a) (hb : ContinuousAt f b) (hzero : f a = 0) (hone : f b = 1)
    (hjump : ∀ z ∈ F, ∀ u v,
      MapClusterPt u (𝓝[Icc a b ∩ (⋃ w ∈ F, Icc w.1 w.2)ᶜ] z.1) f →
      MapClusterPt v (𝓝[Icc a b ∩ (⋃ w ∈ F, Icc w.1 w.2)ᶜ] z.2) f → |v - u| ≤ A z) :
    1 ≤ (∫ x, ρ x) + ∑ z ∈ F, A z := by
  classical
  let H := F.orderEmbOfFin (α := ℝ ×ₗ ℝ) rfl
  have hmem (i : Fin F.card) : H i ∈ F := F.orderEmbOfFin_mem (α := ℝ ×ₗ ℝ) rfl i
  have honto (z : ℝ × ℝ) (hz : z ∈ F) : ∃ i : Fin F.card, H i = z := by
    let z' : (F : Finset (ℝ ×ₗ ℝ)) := ⟨z, hz⟩
    refine ⟨(F.orderIsoOfFin (α := ℝ ×ₗ ℝ) rfl).symm z', ?_⟩
    exact congrArg Subtype.val ((F.orderIsoOfFin (α := ℝ ×ₗ ℝ) rfl).apply_symm_apply z')
  have hcover : (⋃ i, Icc (H i).1 (H i).2) = ⋃ z ∈ F, Icc z.1 z.2 := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨H i, mem_iUnion.mpr ⟨hmem i, hi⟩⟩
    · intro hx
      obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨i, rfl⟩ := honto z hz
      exact mem_iUnion.mpr ⟨i, hx⟩
  have h := line_payment_of_ordered_holes hab H (fun i => hinside _ (hmem i))
    (sorted_holes_separated F (fun z hz => (hinside z hz).2.1) hdisj)
    (fun i => A (H i))
    (by simpa only [hcover] using hd) (by simpa only [hcover] using hcd) hρ hpos
    (by simpa only [hcover] using hdom) ha hb hzero hone
    (by
      intro i u v hu hv
      apply hjump (H i) (hmem i) u v
      · simpa only [hcover] using hu
      · simpa only [hcover] using hv)
  have hsum : (∑ i : Fin F.card, A (H i)) = ∑ z ∈ F, A z := by
    apply Finset.sum_bij (fun i _ => H i)
    · exact fun i _ => hmem i
    · exact fun i _ j _ hij => H.injective hij
    · intro z hz
      obtain ⟨i, hi⟩ := honto z hz
      exact ⟨i, Finset.mem_univ _, hi⟩
    · exact fun _ _ => rfl
  exact h.trans_eq (congrArg (fun t => (∫ x, ρ x) + t) hsum)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RoundDiskSlices ===
section
open Set Function Metric
namespace CircleDomainRigidity
public noncomputable def horizontalChord (c : ℂ) (r y : ℝ) : ℝ × ℝ :=
  (c.re - Real.sqrt (r ^ 2 - (y - c.im) ^ 2),
   c.re + Real.sqrt (r ^ 2 - (y - c.im) ^ 2))
theorem horizontalChord_nonneg (c : ℂ) {r y : ℝ} (hr : 0 ≤ r)
    (hy : y ∈ Icc (c.im - r) (c.im + r)) :
    0 ≤ r ^ 2 - (y - c.im) ^ 2 := by
  have h : |y - c.im| ≤ r := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hs := (sq_le_sq₀ (abs_nonneg (y - c.im)) hr).mpr h
  nlinarith [sq_abs (y - c.im)]
theorem horizontalChord_valid (c : ℂ) (r y : ℝ) :
    (horizontalChord c r y).1 ≤ (horizontalChord c r y).2 := by
  dsimp [horizontalChord]
  linarith [Real.sqrt_nonneg (r ^ 2 - (y - c.im) ^ 2)]
theorem mem_closedBall_iff_mem_horizontalChord (c : ℂ) {r y x : ℝ}
    (hr : 0 ≤ r) (hy : y ∈ Icc (c.im - r) (c.im + r)) :
    (⟨x, y⟩ : ℂ) ∈ closedBall c r ↔
      x ∈ Icc (horizontalChord c r y).1 (horizontalChord c r y).2 := by
  have hsq := Real.sq_sqrt (horizontalChord_nonneg c hr hy)
  have hsqrt := Real.sqrt_nonneg (r ^ 2 - (y - c.im) ^ 2)
  have hn := Complex.sq_norm ((⟨x, y⟩ : ℂ) - c)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hn
  dsimp only [horizontalChord, Prod.fst, Prod.snd]
  rw [mem_closedBall, dist_eq_norm]
  constructor
  · intro h
    have hnorm := norm_nonneg ((⟨x, y⟩ : ℂ) - c)
    have hbound : (x - c.re) ^ 2 ≤ r ^ 2 - (y - c.im) ^ 2 := by nlinarith
    constructor <;> nlinarith [sq_nonneg (x - c.re - Real.sqrt (r ^ 2 - (y - c.im) ^ 2)),
      sq_nonneg (x - c.re + Real.sqrt (r ^ 2 - (y - c.im) ^ 2))]
  · rintro ⟨hx1, hx2⟩
    have hbound : (x - c.re) ^ 2 ≤ r ^ 2 - (y - c.im) ^ 2 := by nlinarith
    nlinarith [norm_nonneg ((⟨x, y⟩ : ℂ) - c)]
theorem horizontalChord_disjoint {c d : ℂ} {r s y : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hyc : y ∈ Icc (c.im - r) (c.im + r))
    (hyd : y ∈ Icc (d.im - s) (d.im + s))
    (hdisj : Disjoint (closedBall c r) (closedBall d s)) :
    Disjoint (Icc (horizontalChord c r y).1 (horizontalChord c r y).2)
      (Icc (horizontalChord d s y).1 (horizontalChord d s y).2) := by
  apply disjoint_left.mpr
  intro x hxc hxd
  exact disjoint_left.mp hdisj
    ((mem_closedBall_iff_mem_horizontalChord c hr hyc).mpr hxc)
    ((mem_closedBall_iff_mem_horizontalChord d hs hyd).mpr hxd)
theorem horizontalChord_inside_segment {c : ℂ} {r y a b : ℝ}
    (hr : 0 ≤ r) (hy : y ∈ Icc (c.im - r) (c.im + r))
    (ha : (⟨a, y⟩ : ℂ) ∉ closedBall c r)
    (hb : (⟨b, y⟩ : ℂ) ∉ closedBall c r)
    (hinter : (Icc a b ∩ Icc (horizontalChord c r y).1
      (horizontalChord c r y).2).Nonempty) :
    a < (horizontalChord c r y).1 ∧ (horizontalChord c r y).2 < b := by
  rw [mem_closedBall_iff_mem_horizontalChord c hr hy] at ha hb
  obtain ⟨x, hx, hx'⟩ := hinter
  constructor
  · by_contra h
    exact ha ⟨le_of_not_gt h, hx.1.trans hx'.2⟩
  · by_contra h
    exact hb ⟨hx'.1.trans hx.2, le_of_not_gt h⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CrossingChords ===
section
open Set Function Metric
namespace CircleDomainRigidity
public noncomputable def crossingDisks {I : Type*} [Fintype I]
    (c : I → ℂ) (r : I → ℝ) (y a b : ℝ) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ∃ x ∈ Icc a b, (⟨x, y⟩ : ℂ) ∈ closedBall (c i) (r i))
public noncomputable def crossingChords {I : Type*} [Fintype I]
    (c : I → ℂ) (r : I → ℝ) (y a b : ℝ) : Finset (ℝ × ℝ) := by
  classical
  exact (crossingDisks c r y a b).image (fun i => horizontalChord (c i) (r i) y)
@[simp] theorem mem_crossingDisks {I : Type*} [Fintype I]
    {c : I → ℂ} {r : I → ℝ} {y a b : ℝ} {i : I} :
    i ∈ crossingDisks c r y a b ↔
      ∃ x ∈ Icc a b, (⟨x, y⟩ : ℂ) ∈ closedBall (c i) (r i) := by
  classical
  simp [crossingDisks]
theorem crossingDisk_line_hit {I : Type*} [Fintype I]
    {c : I → ℂ} {r : I → ℝ} {y a b : ℝ} {i : I}
    (hi : i ∈ crossingDisks c r y a b) :
    y ∈ Icc ((c i).im - r i) ((c i).im + r i) := by
  obtain ⟨x, _, hx⟩ := mem_crossingDisks.mp hi
  exact (horizontal_line_meets_closedBall (c i)).mp ⟨x, hx⟩
theorem crossingChords_inside {I : Type*} [Fintype I]
    (c : I → ℂ) (r : I → ℝ) {y a b : ℝ} (hr : ∀ i, 0 ≤ r i)
    (ha : ∀ i, (⟨a, y⟩ : ℂ) ∉ closedBall (c i) (r i))
    (hb : ∀ i, (⟨b, y⟩ : ℂ) ∉ closedBall (c i) (r i)) :
    ∀ z ∈ crossingChords c r y a b, a < z.1 ∧ z.1 ≤ z.2 ∧ z.2 < b := by
  classical
  intro z hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  have hy := crossingDisk_line_hit hi
  obtain ⟨x, hx, hxi⟩ := mem_crossingDisks.mp hi
  have hends := horizontalChord_inside_segment (hr i) hy (ha i) (hb i)
    ⟨x, hx, (mem_closedBall_iff_mem_horizontalChord _ (hr i) hy).mp hxi⟩
  exact ⟨hends.1, horizontalChord_valid _ _ _, hends.2⟩
theorem crossingChords_disjoint {I : Type*} [Fintype I]
    (c : I → ℂ) (r : I → ℝ) {y a b : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hdisj : Pairwise (Disjoint on fun i => closedBall (c i) (r i))) :
    (↑(crossingChords c r y a b) : Set (ℝ × ℝ)).PairwiseDisjoint (fun z => Icc z.1 z.2) := by
  classical
  intro z hz w hw hzw
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
  have hij : i ≠ j := by intro he; exact hzw (he ▸ rfl)
  exact horizontalChord_disjoint (hr i) (hr j)
    (crossingDisk_line_hit hi) (crossingDisk_line_hit hj) (hdisj hij)
theorem crossingChords_domain {I : Type*} [Fintype I]
    (c : I → ℂ) (r : I → ℝ) {y a b x : ℝ} (hr : ∀ i, 0 ≤ r i) (hx : x ∈ Icc a b) :
    x ∈ (⋃ z ∈ crossingChords c r y a b, Icc z.1 z.2)ᶜ ↔
      (⟨x, y⟩ : ℂ) ∈ (⋃ i, closedBall (c i) (r i))ᶜ := by
  classical
  constructor
  · intro h hball
    obtain ⟨i, hi⟩ := mem_iUnion.mp hball
    have hit : i ∈ crossingDisks c r y a b := mem_crossingDisks.mpr ⟨x, hx, hi⟩
    apply h
    refine mem_iUnion₂.mpr ⟨horizontalChord (c i) (r i) y, Finset.mem_image.mpr ⟨i, hit, rfl⟩, ?_⟩
    exact (mem_closedBall_iff_mem_horizontalChord _ (hr i) (crossingDisk_line_hit hit)).mp hi
  · intro h hchord
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hchord
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    apply h
    exact mem_iUnion.mpr ⟨i,
      (mem_closedBall_iff_mem_horizontalChord _ (hr i) (crossingDisk_line_hit hi)).mpr hxz⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ChordTolls ===
section
open Set Function
namespace CircleDomainRigidity
public noncomputable def chordToll {I : Type*} [Fintype I]
    (c : I → ℂ) (r A : I → ℝ) (y a b : ℝ) (z : ℝ × ℝ) : ℝ := by
  classical
  exact ∑ i ∈ crossingDisks c r y a b,
    if horizontalChord (c i) (r i) y = z then A i else 0
theorem le_chordToll {I : Type*} [Fintype I]
    (c : I → ℂ) (r A : I → ℝ) (y a b : ℝ) (hA : ∀ i, 0 ≤ A i)
    {i : I} (hi : i ∈ crossingDisks c r y a b) :
    A i ≤ chordToll c r A y a b (horizontalChord (c i) (r i) y) := by
  classical
  have h := Finset.single_le_sum
    (s := crossingDisks c r y a b)
    (f := fun j => if horizontalChord (c j) (r j) y = horizontalChord (c i) (r i) y
      then A j else 0) (fun j _ => by split <;> simp_all) hi
  simpa [chordToll] using h
theorem sum_chordToll {I : Type*} [Fintype I]
    (c : I → ℂ) (r A : I → ℝ) (y a b : ℝ) :
    (∑ z ∈ crossingChords c r y a b, chordToll c r A y a b z) =
      ∑ i ∈ crossingDisks c r y a b, A i := by
  classical
  unfold chordToll
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hmem : horizontalChord (c i) (r i) y ∈ crossingChords c r y a b :=
    Finset.mem_image.mpr ⟨i, hi, rfl⟩
  simp [eq_comm, hmem]
theorem sum_chordToll_le_line_hits {I : Type*} [Fintype I]
    (c : I → ℂ) (r A : I → ℝ) (y a b : ℝ) (hA : ∀ i, 0 ≤ A i) :
    (∑ z ∈ crossingChords c r y a b, chordToll c r A y a b z) ≤
      ∑ i, (Icc ((c i).im - r i) ((c i).im + r i)).indicator (fun _ => A i) y := by
  classical
  rw [sum_chordToll]
  calc
    _ = ∑ i, if i ∈ crossingDisks c r y a b then A i else 0 := by
      rw [← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ crossingDisks c r y a b
      · simp only [hi, ↓reduceIte, indicator_of_mem (crossingDisk_line_hit hi), le_refl]
      · simp only [hi, ↓reduceIte]
        exact indicator_nonneg (fun _ _ => hA i) y
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.DiskLinePayment ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
namespace CircleDomainRigidity
public def diskLineDomain {I : Type*} (c : I → ℂ) (r : I → ℝ) (y : ℝ) : Set ℝ :=
  {x | (⟨x, y⟩ : ℂ) ∈ (⋃ i, closedBall (c i) (r i))ᶜ}
theorem isOpen_diskLineDomain {I : Type*} [Finite I] (c : I → ℂ) (r : I → ℝ) (y : ℝ) :
    IsOpen (diskLineDomain c r y) := by
  have hc : Continuous (fun x : ℝ => (⟨x, y⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  exact (isClosed_iUnion_of_finite (fun i => isClosed_closedBall)).isOpen_compl.preimage hc
theorem line_payment_through_disks
    {I : Type*} [Fintype I] (c : I → ℂ) (r A : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i)
    (hdisj : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    {y a b : ℝ} (hab : a < b)
    (ha : a ∈ diskLineDomain c r y) (hb : b ∈ diskLineDomain c r y)
    {f ρ : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (diskLineDomain c r y))
    (hzero : f a = 0) (hone : f b = 1)
    (hρ : Integrable ρ) (hpos : ∀ x, 0 ≤ ρ x)
    (hmajor : ∀ x ∈ Icc a b ∩ diskLineDomain c r y, |deriv f x| ≤ ρ x)
    (hcluster : ∀ i p q u v,
      (⟨p, y⟩ : ℂ) ∈ closedBall (c i) (r i) →
      (⟨q, y⟩ : ℂ) ∈ closedBall (c i) (r i) →
      MapClusterPt u (𝓝[diskLineDomain c r y] p) f →
      MapClusterPt v (𝓝[diskLineDomain c r y] q) f → |v - u| ≤ A i) :
    1 ≤ (∫ x, ρ x) +
      ∑ i, (Icc ((c i).im - r i) ((c i).im + r i)).indicator (fun _ => A i) y := by
  classical
  let F := crossingChords c r y a b
  let E := Icc a b ∩ (⋃ z ∈ F, Icc z.1 z.2)ᶜ
  have hED : E ⊆ diskLineDomain c r y := by
    intro x hx
    exact (crossingChords_domain c r hr hx.1).mp hx.2
  have hD := isOpen_diskLineDomain c r y
  have hfa := hf.contDiffAt (hD.mem_nhds ha)
  have hfb := hf.contDiffAt (hD.mem_nhds hb)
  have hp := line_payment_of_disjoint_holes hab F
    (crossingChords_inside c r hr
      (fun i hi => ha (mem_iUnion.mpr ⟨i, hi⟩))
      (fun i hi => hb (mem_iUnion.mpr ⟨i, hi⟩)))
    (crossingChords_disjoint c r hr hdisj) (chordToll c r A y a b)
    (fun x hx => (hf.contDiffAt (hD.mem_nhds (hED hx))).differentiableAt (by norm_num) |>.hasDerivAt)
    ((hf.continuousOn_deriv_of_isOpen hD le_rfl).mono hED)
    hρ hpos (fun x hx => hmajor x ⟨hx.1, hED hx⟩)
    hfa.continuousAt hfb.continuousAt hzero hone (by
      intro z hz u v hu hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      have hy := crossingDisk_line_hit hi
      have hp := (mem_closedBall_iff_mem_horizontalChord (c i) (hr i) hy).mpr
        (left_mem_Icc.mpr (horizontalChord_valid _ _ _))
      have hq := (mem_closedBall_iff_mem_horizontalChord (c i) (hr i) hy).mpr
        (right_mem_Icc.mpr (horizontalChord_valid _ _ _))
      exact (hcluster i _ _ u v hp hq
        (hu.mono (nhdsWithin_mono _ hED))
        (hv.mono (nhdsWithin_mono _ hED))).trans (le_chordToll c r A y a b hA hi))
  exact hp.trans (add_le_add le_rfl (sum_chordToll_le_line_hits c r A y a b hA))
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PlanarGradientDensity ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def horizontalLine (y : ℝ) (x : ℝ) : ℂ := ⟨x, y⟩
theorem continuous_horizontalLine (y : ℝ) : Continuous (horizontalLine y) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
theorem contDiff_horizontalLine (y : ℝ) : ContDiff ℝ 1 (horizontalLine y) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
theorem hasDerivAt_horizontalLine (x y : ℝ) : HasDerivAt (horizontalLine y) 1 x := by
  exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
public def euclideanGradientEnergy (v : ℂ → ℝ) (z : ℂ) : ℝ :=
  (fderiv ℝ v z 1) ^ 2 + (fderiv ℝ v z Complex.I) ^ 2
public def euclideanGradientNorm (v : ℂ → ℝ) (z : ℂ) : ℝ :=
  Real.sqrt (euclideanGradientEnergy v z)
theorem euclideanGradientEnergy_nonneg (v : ℂ → ℝ) (z : ℂ) :
    0 ≤ euclideanGradientEnergy v z := add_nonneg (sq_nonneg _) (sq_nonneg _)
theorem euclideanGradientNorm_sq (v : ℂ → ℝ) (z : ℂ) :
    euclideanGradientNorm v z ^ 2 = euclideanGradientEnergy v z :=
  Real.sq_sqrt (euclideanGradientEnergy_nonneg v z)
theorem measurable_euclideanGradientNorm (v : ℂ → ℝ) : Measurable (euclideanGradientNorm v) :=
  (((measurable_fderiv_apply_const ℝ v 1).pow_const 2).add
    ((measurable_fderiv_apply_const ℝ v Complex.I).pow_const 2)).sqrt
theorem memLp_indicator_euclideanGradientNorm {v : ℂ → ℝ} {E : Set ℂ}
    (hE : MeasurableSet E) (henergy : IntegrableOn (euclideanGradientEnergy v) E) :
    MemLp (E.indicator (euclideanGradientNorm v)) 2 volume := by
  apply (memLp_two_iff_integrable_sq
    ((measurable_euclideanGradientNorm v).indicator hE).aestronglyMeasurable).mpr
  have heq : (fun z => (E.indicator (euclideanGradientNorm v) z) ^ 2) =
      E.indicator (euclideanGradientEnergy v) := by
    funext z
    by_cases hz : z ∈ E
    · simp only [indicator_of_mem hz, euclideanGradientNorm_sq]
    · simp only [indicator_of_notMem hz, zero_pow (by norm_num : 2 ≠ 0)]
  rw [heq]; exact henergy.integrable_indicator hE
theorem horizontal_derivative_le_gradient {v : ℂ → ℝ} {x y : ℝ}
    (hv : DifferentiableAt ℝ v (horizontalLine y x)) :
    |deriv (v ∘ horizontalLine y) x| ≤ euclideanGradientNorm v (horizontalLine y x) := by
  rw [(hv.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_horizontalLine x y)).deriv]
  apply Real.le_sqrt_of_sq_le
  simp only [sq_abs, euclideanGradientEnergy]
  exact le_add_of_nonneg_right (sq_nonneg _)
theorem horizontal_cluster_is_planar {U : Set ℂ} {v : ℂ → ℝ} {x y t : ℝ}
    (h : MapClusterPt t (𝓝[horizontalLine y ⁻¹' U] x) (v ∘ horizontalLine y)) :
    MapClusterPt t (𝓝[U] (horizontalLine y x)) v := by
  apply MapClusterPt.of_comp _ h
  exact tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_horizontalLine y).continuousAt.mono_left nhdsWithin_le_nhds,
      self_mem_nhdsWithin⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.FiniteCircleLinePayment ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem parallel_line_payment_on_finite_disk_complement
    {I : Type*} [Fintype I] (c : I → ℂ) (r A : I → ℝ) {L : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i) (hL : 0 ≤ L)
    (hdisj : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v (⋃ i, closedBall (c i) (r i))ᶜ)
    (henergy : IntegrableOn (euclideanGradientEnergy v)
      ((⋃ i, closedBall (c i) (r i))ᶜ ∩ closedBall 0 L))
    (hcluster : ∀ i p q u w, p ∈ closedBall (c i) (r i) → q ∈ closedBall (c i) (r i) →
      MapClusterPt u (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] p) v →
      MapClusterPt w (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] q) v → |w - u| ≤ A i)
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ y ∈ J, ∃ a b : ℝ, a < b ∧ a ∈ diskLineDomain c r y ∧
      b ∈ diskLineDomain c r y ∧ horizontalLine y a ∈ closedBall 0 L ∧
      horizontalLine y b ∈ closedBall 0 L ∧ v (horizontalLine y a) = 0 ∧
      v (horizontalLine y b) = 1) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
      (∫ z in (⋃ i, closedBall (c i) (r i))ᶜ ∩ closedBall 0 L, euclideanGradientEnergy v z) +
      ∑ i, 2 * r i * A i := by
  let U := (⋃ i, closedBall (c i) (r i))ᶜ
  let E := U ∩ closedBall (0 : ℂ) L
  let ρ := E.indicator (euclideanGradientNorm v)
  have hU : IsOpen U := (isClosed_iUnion_of_finite (fun i => isClosed_closedBall)).isOpen_compl
  have hE : MeasurableSet E := hU.measurableSet.inter measurableSet_closedBall
  have hρ : MemLp ρ 2 volume := memLp_indicator_euclideanGradientNorm hE henergy
  have hρpos : ∀ z, 0 ≤ ρ z := fun _ => indicator_nonneg
    (fun z _ => Real.sqrt_nonneg (euclideanGradientEnergy v z)) _
  have hρsupport : support ρ ⊆ closedBall 0 L := by
    intro z hz
    by_contra h
    exact hz (indicator_of_notMem (fun he : z ∈ E => h he.2) _)
  have hρint := (integral_le_disk_L2 hL hρ hρpos hρsupport).1
  have hp : Integrable (fun p : ℝ × ℝ => ρ ⟨p.1, p.2⟩) :=
    ((Complex.volume_preserving_equiv_real_prod.symm
      Complex.measurableEquivRealProd).integrable_comp hρint.aestronglyMeasurable).mpr hρint
  have hJsub : J ⊆ Icc (-L) L := by
    intro y hy
    obtain ⟨a, _, _, _, _, ha, _⟩ := hcross y hy
    simpa only [Complex.zero_im, zero_sub, zero_add] using
      (horizontal_line_meets_closedBall (0 : ℂ)).mp ⟨a, ha⟩
  have hJfinite : volume J ≠ ⊤ := ne_of_lt ((measure_mono hJsub).trans_lt measure_Icc_lt_top)
  have hpay : ∀ᵐ y ∂volume.restrict J, 1 ≤ (∫ x : ℝ, ρ ⟨x, y⟩) +
      ∑ i, (Icc ((c i).im - r i) ((c i).im + r i)).indicator (fun _ => A i) y := by
    filter_upwards [ae_restrict_of_ae hp.prod_left_ae, ae_restrict_mem hJ] with y hiy hy
    obtain ⟨a, b, hab, haD, hbD, haB, hbB, hzero, hone⟩ := hcross y hy
    have hf : ContDiffOn ℝ 1 (v ∘ horizontalLine y) (diskLineDomain c r y) :=
      hv.comp (contDiff_horizontalLine y).contDiffOn (fun _ hx => hx)
    apply line_payment_through_disks c r A hr hA hdisj hab haD hbD hf hzero hone hiy
      (fun x => hρpos _) _ _
    · intro x hx
      have hyL := (horizontal_line_meets_closedBall (0 : ℂ)).mp ⟨a, haB⟩
      have hai := (mem_closedBall_iff_mem_horizontalChord (0 : ℂ) hL hyL).mp haB
      have hbi := (mem_closedBall_iff_mem_horizontalChord (0 : ℂ) hL hyL).mp hbB
      have hxB : horizontalLine y x ∈ closedBall 0 L :=
        (mem_closedBall_iff_mem_horizontalChord (0 : ℂ) hL hyL).mpr
          ⟨hai.1.trans hx.1.1, hx.1.2.trans hbi.2⟩
      have hxE : horizontalLine y x ∈ E := ⟨hx.2, hxB⟩
      change |deriv (v ∘ horizontalLine y) x| ≤ E.indicator (euclideanGradientNorm v) (horizontalLine y x)
      rw [indicator_of_mem hxE]
      exact horizontal_derivative_le_gradient ((hv.contDiffAt (hU.mem_nhds hx.2)).differentiableAt (by norm_num))
    · intro i p q u w hp hq hu hw
      exact hcluster i _ _ u w hp hq (horizontal_cluster_is_planar hu)
        (horizontal_cluster_is_planar hw)
  have h := integrated_parallel_line_payment c r A hJfinite hr hA hL hρ hρpos hρsupport hpay
  have hsq : (fun z => ρ z ^ 2) = E.indicator (euclideanGradientEnergy v) := by
    funext z
    by_cases hz : z ∈ E
    · simp only [ρ, indicator_of_mem hz, euclideanGradientNorm_sq]
    · simp only [ρ, indicator_of_notMem hz, zero_pow (by norm_num : 2 ≠ 0)]
  rw [hsq, integral_indicator hE] at h
  exact h
theorem parallel_line_payment_on_finite_disk_complement_square_norm
    {I : Type*} [Fintype I] (c : I → ℂ) (r A : I → ℝ) {L : ℝ}
    (hr : ∀ i, 0 ≤ r i) (hA : ∀ i, 0 ≤ A i) (hL : 0 ≤ L)
    (hdisj : Pairwise (Disjoint on fun i => closedBall (c i) (r i)))
    (hsub : ∀ i, closedBall (c i) (r i) ⊆ closedBall 0 L)
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v (⋃ i, closedBall (c i) (r i))ᶜ)
    (henergy : IntegrableOn (euclideanGradientEnergy v)
      ((⋃ i, closedBall (c i) (r i))ᶜ ∩ closedBall 0 L))
    (hcluster : ∀ i p q u w, p ∈ closedBall (c i) (r i) → q ∈ closedBall (c i) (r i) →
      MapClusterPt u (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] p) v →
      MapClusterPt w (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] q) v → |w - u| ≤ A i)
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ y ∈ J, ∃ a b : ℝ, a < b ∧ a ∈ diskLineDomain c r y ∧
      b ∈ diskLineDomain c r y ∧ horizontalLine y a ∈ closedBall 0 L ∧
      horizontalLine y b ∈ closedBall 0 L ∧ v (horizontalLine y a) = 0 ∧
      v (horizontalLine y b) = 1) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
      (∫ z in (⋃ i, closedBall (c i) (r i))ᶜ ∩ closedBall 0 L, euclideanGradientEnergy v z) +
      2 * L * Real.sqrt (∑ i, A i ^ 2) := by
  have h := parallel_line_payment_on_finite_disk_complement c r A hr hA hL hdisj hv henergy
    hcluster hJ hcross
  have ht := parallel_disk_tolls_le_square_norm c r A hr hL hdisj hsub
  rw [integral_parallel_disk_tolls c r A hr] at ht
  exact h.trans (add_le_add le_rfl ht)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.FiniteCircleBarrierCollapse ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem measure_zero_of_vanishing_finite_circle_barriers
    {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (c : (n : ℕ) → I n → ℂ) (r A : (n : ℕ) → I n → ℝ)
    {L : ℝ} (hL : 0 ≤ L)
    (hr : ∀ n i, 0 ≤ r n i) (hA : ∀ n i, 0 ≤ A n i)
    (hdisj : ∀ n, Pairwise (Disjoint on fun i => closedBall (c n i) (r n i)))
    (hsub : ∀ n i, closedBall (c n i) (r n i) ⊆ closedBall 0 L)
    (v : ℕ → ℂ → ℝ)
    (hv : ∀ n, ContDiffOn ℝ 1 (v n) (⋃ i, closedBall (c n i) (r n i))ᶜ)
    (henergy : ∀ n, IntegrableOn (euclideanGradientEnergy (v n))
      ((⋃ i, closedBall (c n i) (r n i))ᶜ ∩ closedBall 0 L))
    (hcluster : ∀ n i p q u w,
      p ∈ closedBall (c n i) (r n i) → q ∈ closedBall (c n i) (r n i) →
      MapClusterPt u (𝓝[(⋃ j, closedBall (c n j) (r n j))ᶜ] p) (v n) →
      MapClusterPt w (𝓝[(⋃ j, closedBall (c n j) (r n j))ᶜ] q) (v n) → |w - u| ≤ A n i)
    (hE : Tendsto (fun n => Real.sqrt (∫ z in
      (⋃ i, closedBall (c n i) (r n i))ᶜ ∩ closedBall 0 L,
        euclideanGradientEnergy (v n) z)) atTop (𝓝 0))
    (hosc : Tendsto (fun n => Real.sqrt (∑ i, A n i ^ 2)) atTop (𝓝 0))
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ᶠ n in atTop, ∀ y ∈ J, ∃ a b : ℝ, a < b ∧
      a ∈ diskLineDomain (c n) (r n) y ∧ b ∈ diskLineDomain (c n) (r n) y ∧
      horizontalLine y a ∈ closedBall 0 L ∧ horizontalLine y b ∈ closedBall 0 L ∧
      v n (horizontalLine y a) = 0 ∧ v n (horizontalLine y b) = 1) :
    volume J = 0 := by
  have hpay : ∀ᶠ n in atTop, (volume J).toReal ≤
      Real.sqrt Real.pi * L * Real.sqrt (∫ z in
        (⋃ i, closedBall (c n i) (r n i))ᶜ ∩ closedBall 0 L,
          euclideanGradientEnergy (v n) z) + 2 * L * Real.sqrt (∑ i, A n i ^ 2) := by
    filter_upwards [hcross] with n hn
    exact parallel_line_payment_on_finite_disk_complement_square_norm
      (c n) (r n) (A n) (hr n) (hA n) hL (hdisj n) (hsub n) (hv n) (henergy n)
      (hcluster n) hJ hn
  have ht : Tendsto (fun n => Real.sqrt Real.pi * L * Real.sqrt (∫ z in
      (⋃ i, closedBall (c n i) (r n i))ᶜ ∩ closedBall 0 L,
        euclideanGradientEnergy (v n) z) + 2 * L * Real.sqrt (∑ i, A n i ^ 2)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds.mul hE).add (tendsto_const_nhds.mul hosc))
  have hz : (volume J).toReal = 0 := le_antisymm (ge_of_tendsto ht hpay) ENNReal.toReal_nonneg
  have hfinite : volume J ≠ ⊤ := by
    obtain ⟨n, hn⟩ := hcross.exists
    have hJsub : J ⊆ Icc (-L) L := by
      intro y hy
      obtain ⟨a, _, _, _, _, ha, _⟩ := hn y hy
      simpa only [Complex.zero_im, zero_sub, zero_add] using
        (horizontal_line_meets_closedBall (0 : ℂ)).mp ⟨a, ha⟩
    exact ne_of_lt ((measure_mono hJsub).trans_lt measure_Icc_lt_top)
  simpa only [ENNReal.toReal_eq_zero_iff, hfinite, or_false] using hz
theorem subsingleton_of_zero_projection_measure {K : Set ℂ}
    (hK : IsCompact K) (hconn : IsConnected K)
    (hre : volume (Complex.re '' K) = 0) (him : volume (Complex.im '' K) = 0) :
    K.Subsingleton := by
  have hRe : Complex.re '' K = Icc (sInf (Complex.re '' K)) (sSup (Complex.re '' K)) :=
    eq_Icc_of_connected_compact
      (hconn.image _ Complex.continuous_re.continuousOn) (hK.image Complex.continuous_re)
  have hIm : Complex.im '' K = Icc (sInf (Complex.im '' K)) (sSup (Complex.im '' K)) :=
    eq_Icc_of_connected_compact
      (hconn.image _ Complex.continuous_im.continuousOn) (hK.image Complex.continuous_im)
  have hRele : sInf (Complex.re '' K) ≤ sSup (Complex.re '' K) :=
    nonempty_Icc.mp (hRe ▸ hconn.nonempty.image Complex.re)
  have hImle : sInf (Complex.im '' K) ≤ sSup (Complex.im '' K) :=
    nonempty_Icc.mp (hIm ▸ hconn.nonempty.image Complex.im)
  rw [hRe, Real.volume_Icc, ENNReal.ofReal_eq_zero] at hre
  rw [hIm, Real.volume_Icc, ENNReal.ofReal_eq_zero] at him
  intro z hz w hw
  have hzr : z.re ∈ Icc (sInf (Complex.re '' K)) (sSup (Complex.re '' K)) :=
    hRe ▸ mem_image_of_mem _ hz
  have hwr : w.re ∈ Icc (sInf (Complex.re '' K)) (sSup (Complex.re '' K)) :=
    hRe ▸ mem_image_of_mem _ hw
  have hzi : z.im ∈ Icc (sInf (Complex.im '' K)) (sSup (Complex.im '' K)) :=
    hIm ▸ mem_image_of_mem _ hz
  have hwi : w.im ∈ Icc (sInf (Complex.im '' K)) (sSup (Complex.im '' K)) :=
    hIm ▸ mem_image_of_mem _ hw
  apply Complex.ext <;> linarith [hzr.1, hzr.2, hwr.1, hwr.2, hzi.1, hzi.2, hwi.1, hwi.2]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.TerminalNormBudget ===
section
open Set
namespace CircleDomainRigidity
theorem sqrt_sum_sq_add_le {I : Type*} [Fintype I] (a b : I → ℝ) :
    Real.sqrt (∑ i, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have ha := Real.sq_sqrt (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (a i)))
  have hb := Real.sq_sqrt (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (b i)))
  have hab := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
  have hsum : (∑ i, (a i + b i) ^ 2) =
      (∑ i, a i ^ 2) + 2 * (∑ i, a i * b i) + ∑ i, b i ^ 2 := by
    simp_rw [add_sq]
    simp only [Finset.sum_add_distrib]
    congr 2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  nlinarith
theorem sqrt_sum_sq_le_band_add_excess {I : Type*} [Fintype I]
    (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    Real.sqrt (∑ i, a i ^ 2) ≤ Real.sqrt (∑ i, b i ^ 2) +
      Real.sqrt (∑ i, max (a i - b i) 0 ^ 2) := by
  calc
    _ ≤ Real.sqrt (∑ i, (b i + max (a i - b i) 0) ^ 2) := by
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro i _
      apply (sq_le_sq₀ (ha i) (add_nonneg (hb i) (le_max_right _ _))).mpr
      linarith [le_max_left (a i - b i) 0]
    _ ≤ _ := sqrt_sum_sq_add_le b (fun i => max (a i - b i) 0)
theorem sqrt_sum_sq_le_of_excess_budget {I : Type*} [Fintype I]
    (a b : I → ℝ) {B ε : ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hband : Real.sqrt (∑ i, b i ^ 2) ≤ B)
    (hexcess : Real.sqrt (∑ i, max (a i - b i) 0 ^ 2) ≤ ε) :
    Real.sqrt (∑ i, a i ^ 2) ≤ B + ε :=
  (sqrt_sum_sq_le_band_add_excess a b ha hb).trans (add_le_add hband hexcess)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.FiniteBandNorm ===
section
open Function
namespace CircleDomainRigidity
theorem finite_label_band_norm_le {I S : Type*} [Fintype I]
    (label : I → S) (hinj : Injective label) (b : S → ℝ)
    (hb : Summable (fun s => b s ^ 2)) :
    Real.sqrt (∑ i, b (label i) ^ 2) ≤ Real.sqrt (∑' s, b s ^ 2) := by
  classical
  apply Real.sqrt_le_sqrt
  have heq : (∑ s ∈ Finset.univ.image label, b s ^ 2) = ∑ i, b (label i) ^ 2 :=
    Finset.sum_image (fun i _ j _ hij => hinj hij)
  rw [← heq]
  exact hb.sum_le_tsum _ (fun s _ => sq_nonneg (b s))
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleComponentCoordinates ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
theorem circleDomain_component_eq_closedBall
    {V : Set Sphere} (hV : IsCircleDomain V) (hinf : OnePoint.infty ∈ V)
    {p : Sphere} (hp : p ∈ Vᶜ) :
    ∃ (c : ℂ) (r : ℝ), 0 ≤ r ∧
      connectedComponentIn Vᶜ p = ((↑) : ℂ → Sphere) '' Metric.closedBall c r := by
  have hnot : OnePoint.infty ∉ connectedComponentIn Vᶜ p := by
    intro h
    exact connectedComponentIn_subset Vᶜ p h hinf
  rcases hV.2.2 p hp with ⟨q, hq⟩ | hq
  · have hqfinite : q ≠ OnePoint.infty := by
      intro h
      apply hnot
      rw [hq, ← h]
      exact mem_singleton q
    refine ⟨finiteCoord q, 0, le_rfl, ?_⟩
    rw [Metric.closedBall_zero, image_singleton, coe_finiteCoord hqfinite]
    exact hq
  · obtain ⟨c, r, hr, he⟩ := isRoundClosedDisk_eq_euclidean hq hnot
    exact ⟨c, r, hr.le, he⟩
theorem closedBall_parameters_bound
    {c : ℂ} {r L : ℝ} (hr : 0 ≤ r)
    (hsub : Metric.closedBall c r ⊆ Metric.closedBall (0 : ℂ) L) :
    ‖c‖ ≤ L ∧ r ≤ L := by
  have hcenter : ‖c‖ ≤ L := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      hsub (Metric.mem_closedBall_self hr)
  have hplus : c + (r : ℂ) ∈ Metric.closedBall c r := by
    simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, le_refl]
  have hminus : c - (r : ℂ) ∈ Metric.closedBall c r := by
    simp only [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, le_refl]
  have hp : ‖c + (r : ℂ)‖ ≤ L := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hsub hplus
  have hm : ‖c - (r : ℂ)‖ ≤ L := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hsub hminus
  have hdiam := norm_sub_le (c + (r : ℂ)) (c - (r : ℂ))
  have heq : c + (r : ℂ) - (c - (r : ℂ)) = (2 * r : ℝ) := by push_cast; ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hdiam
  exact ⟨hcenter, by linarith⟩
theorem bounded_circleDomain_component_parameters
    {V : Set Sphere} (hV : IsCircleDomain V) (hinf : OnePoint.infty ∈ V)
    {L : ℝ} (hbound : Vᶜ ⊆ ((↑) : ℂ → Sphere) '' Metric.closedBall 0 L)
    {p : Sphere} (hp : p ∈ Vᶜ) :
    ∃ (c : ℂ) (r : ℝ), ‖c‖ ≤ L ∧ r ∈ Icc 0 L ∧
      connectedComponentIn Vᶜ p = ((↑) : ℂ → Sphere) '' Metric.closedBall c r := by
  obtain ⟨c, r, hr, he⟩ := circleDomain_component_eq_closedBall hV hinf hp
  have hsub : Metric.closedBall c r ⊆ Metric.closedBall (0 : ℂ) L := by
    intro z hz
    have hzs : (z : Sphere) ∈ connectedComponentIn Vᶜ p := by
      rw [he]
      exact mem_image_of_mem _ hz
    have hb := hbound (connectedComponentIn_subset Vᶜ p hzs)
    exact OnePoint.coe_injective.mem_set_image.mp hb
  obtain ⟨hc, hrL⟩ := closedBall_parameters_bound hr hsub
  exact ⟨c, r, hc, ⟨hr, hrL⟩, he⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedCircleMetric ===
section
open Set Filter MeasureTheory Finset
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def natCovectorFamily {n : ℕ} (v : Fin n → (ℝ × ℝ) → ℝ × ℝ) :
    ℕ → (ℝ × ℝ) → ℝ × ℝ := fun i => if hi : i < n then v ⟨i, hi⟩ else fun _ => 0
public def maskedCircleWedges {n : ℕ} (M : Fin n → Set (ℝ × ℝ))
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle) (z : ℝ × ℝ) : ℝ :=
  ∑ p : UpperPairs n, |planarWedge
    ((M (upperPair p).1).indicator (circleGradient (f (upperPair p).1)) z)
    ((M (upperPair p).2).indicator (circleGradient (f (upperPair p).2)) z)|
theorem contDiff_natCovectorFamily
    {n : ℕ} {v : Fin n → (ℝ × ℝ) → ℝ × ℝ}
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (i : ℕ) :
    ContDiff ℝ ∞ (natCovectorFamily v i) := by
  by_cases hi : i < n
  · simpa only [natCovectorFamily, dif_pos hi] using hv ⟨i, hi⟩
  · simp only [natCovectorFamily, dif_neg hi]
    exact contDiff_const
theorem fieldWedges_eq_sum_upperPairs {n : ℕ}
    (v : Fin n → (ℝ × ℝ) → ℝ × ℝ) (z : ℝ × ℝ) :
    fieldWedges (natCovectorFamily v) n z =
      ∑ p : UpperPairs n, |planarWedge (v (upperPair p).1 z) (v (upperPair p).2 z)| := by
  rw [fieldWedges, covectorWedges_eq_sum_upperPairs]
  apply sum_congr rfl
  intro p _
  have h₁ := p.2.isLt.trans p.1.isLt
  have h₂ := p.1.isLt
  simp only [natCovectorFamily, dif_pos h₁, dif_pos h₂, upperPair,
    planarWedge, mul_comm]
theorem fieldEnergy_indicator (M : Set (ℝ × ℝ)) (v : (ℝ × ℝ) → ℝ × ℝ)
    (g : (ℝ × ℝ) → PlanarMetric) (z : ℝ × ℝ) :
    fieldEnergy (M.indicator v) g z = M.indicator (fieldEnergy v g) z := by
  by_cases hz : z ∈ M
  · simp only [fieldEnergy, indicator_of_mem hz]
  · simp [fieldEnergy, indicator_of_notMem hz, covectorEnergy]
theorem exists_spherical_metric_for_masked_circles
    {n : ℕ} {Ω Q K : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (hK : IsClosed K) (M : Fin n → Set (ℝ × ℝ)) (hM : ∀ i, IsClosed (M i))
    (hboundary : ∀ i, frontier (M i) ⊆ interior K)
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hf : ∀ i, SmoothCircleOn (f i) (Ω ∩ interior (M i)))
    {ε : ℝ} (hbudget : (∫ z in Q \ K, 2 * maskedCircleWedges M f z) < ε) :
    ∃ (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric), 0 < R ∧ ContDiff ℝ ∞ g ∧
      (∀ z, (g z).PosDef) ∧
      (∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) ∧
      (∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) ∧
      (∑ i : Fin n, ∫ z in (Q \ K) ∩ M i, fieldEnergy (circleGradient (f i)) g z) < ε := by
  choose V hV hgrad using fun i => exists_smooth_masked_covector
    hΩ hQ hQΩ (hM i) (hboundary i)
    (contDiffOn_circleGradient (hΩ.inter isOpen_interior) (hf i))
  have hVn := contDiff_natCovectorFamily hV
  have hW {z : ℝ × ℝ} (hz : z ∈ Q \ K) :
      fieldWedges (natCovectorFamily V) n z = maskedCircleWedges M f z := by
    rw [fieldWedges_eq_sum_upperPairs]
    apply sum_congr rfl
    intro p _
    rw [hgrad _ z hz, hgrad _ z hz]
  have hbudget' : (∫ z in Q \ K, 2 * fieldWedges (natCovectorFamily V) n z) < ε := by
    have heq := setIntegral_congr_fun (μ := volume) (hQ.isClosed.measurableSet.diff hK.measurableSet)
      (fun z hz => congrArg (fun a : ℝ => 2 * a) (hW hz))
    exact heq.trans_lt hbudget
  obtain ⟨R, g, hR, hg, hPD, hcore, hfar, henergy⟩ :=
    exists_spherical_metric_for_covectors _ n hVn hQ hK hbudget'
  refine ⟨R, g, hR, hg, hPD, hcore, hfar, ?_⟩
  have heq : (∫ z in Q \ K, matrixEnergy (fieldGram (natCovectorFamily V) n z) (g z)) =
      ∑ i : Fin n, ∫ z in (Q \ K) ∩ M i, fieldEnergy (circleGradient (f i)) g z := by
    rw [integral_fieldGram_eq_sum hQ _ (fun i => (hVn i).continuous) n hg.continuous hPD,
      Finset.sum_range]
    apply sum_congr rfl
    intro i _
    simp only [natCovectorFamily, dif_pos i.isLt]
    calc
      (∫ z in Q \ K, fieldEnergy (V i) g z) =
          ∫ z in Q \ K, (M i).indicator (fieldEnergy (circleGradient (f i)) g) z := by
        apply setIntegral_congr_fun (hQ.isClosed.measurableSet.diff hK.measurableSet)
        intro z hz
        rw [← fieldEnergy_indicator]
        exact congrArg (fun v : ℝ × ℝ => covectorEnergy ![v.1, v.2] (g z)) (hgrad i z hz)
      _ = _ := setIntegral_indicator (hM i).measurableSet
  exact heq.symm.trans_lt henergy
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CircleStaircaseGradient ===
section
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem deriv_map_add_int_of_add_one {P : ℝ → ℝ}
    (hP : ∀ x, P (x + 1) = P x + 1) (x : ℝ) (m : ℤ) :
    deriv P (x + (m : ℝ)) = deriv P x := by
  have heq : (fun y => P (y + (m : ℝ))) = (fun y => P y + (m : ℝ)) :=
    funext (fun y => map_add_int_of_add_one hP y m)
  have hd := congrArg (fun f : ℝ → ℝ => deriv f x) heq
  simpa only [deriv_comp_add_const, deriv_add_const] using hd
theorem staircaseCovector_reciprocal_add_int
    (N : ℕ) (δ χ θ x : ℝ) (m : ℤ) (u c : ℝ × ℝ) :
    staircaseCovector (reciprocalGridStep N) δ χ θ (x + (m : ℝ)) u c =
      staircaseCovector (reciprocalGridStep N) δ χ θ x u c := by
  have hP (r : ℝ) : shiftedStaircase (reciprocalGridStep N) δ θ (r + 1) =
      shiftedStaircase (reciprocalGridStep N) δ θ r + 1 := by
    simpa only [reciprocalGridStep, Nat.cast_succ] using
      shiftedStaircase_add_one (Nat.succ_pos N) δ θ r
  unfold staircaseCovector
  rw [deriv_map_add_int_of_add_one hP, map_add_int_of_add_one hP]
  congr 2
  ring
theorem circleGradient_reciprocal_cutoff
    {f : (ℝ × ℝ) → UnitAddCircle} {u χ : (ℝ × ℝ) → ℝ} {x : ℝ × ℝ}
    (hf : ContinuousAt f x) (hu : ContDiffAt ℝ ∞ u x) (hχ : ContDiffAt ℝ ∞ χ x)
    (hproj : (fun y => (u y : UnitAddCircle)) =ᶠ[𝓝 x] f)
    (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδh : δ < reciprocalGridStep N / 4) (θ : ℝ) :
    circleGradient (circleCutoff f χ (shiftedStaircase (reciprocalGridStep N) δ θ)) x =
      staircaseCovector (reciprocalGridStep N) δ (χ x) θ
        (circleRepresentative (f x)) (circleGradient f x) (planarGradient χ x) := by
  let P := shiftedStaircase (reciprocalGridStep N) δ θ
  have hP (r : ℝ) : P (r + 1) = P r + 1 := by
    simpa only [P, reciprocalGridStep, Nat.cast_succ] using
      shiftedStaircase_add_one (Nat.succ_pos N) δ θ r
  let v := cutoffStaircase u χ P
  have hv : ContDiffAt ℝ ∞ v x := hu.add (hχ.mul
    (((contDiff_shiftedStaircase (reciprocalGridStep_pos N) hδ hδh θ).contDiffAt.comp x hu).sub hu))
  have hnew : (fun y => (v y : UnitAddCircle)) =ᶠ[𝓝 x] circleCutoff f χ P := by
    filter_upwards [hproj] with y hy
    exact (circleCutoff_eq_lift f χ hP hy).symm
  have hfnew : ContinuousAt (circleCutoff f χ P) x :=
    ((AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp hv.continuousAt).congr hnew
  have hbase := circleGradient_eq_lift hf hu.continuousAt hproj
  have hmod := circleGradient_eq_lift hfnew hv.continuousAt hnew
  have hxproj : (u x : UnitAddCircle) = f x := hproj.self_of_nhds
  obtain ⟨m, hm⟩ := (addCircle_eq_iff_exists_int 1 (circleRepresentative (f x)) (u x)).mp
    ((coe_circleRepresentative (f x)).trans hxproj.symm)
  have hr : circleRepresentative (f x) = u x + (m : ℝ) := by simpa only [mul_one] using hm
  rw [hmod, planarGradient_cutoffStaircase (hu.differentiableAt (by simp))
    (hχ.differentiableAt (by simp)) (reciprocalGridStep_pos N) hδ hδh θ, hbase, hr]
  exact (staircaseCovector_reciprocal_add_int N δ (χ x) θ (u x) m
    (planarGradient u x) (planarGradient χ x)).symm
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.CircleWedgeCost ===
section
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem measurable_circleRepresentative : Measurable circleRepresentative := by
  apply measurable_of_continuousOn_compl_singleton (0 : UnitAddCircle)
  intro t ht
  exact (continuous_subtype_val.continuousAt.comp
    (AddCircle.continuousAt_equivIco 1 0 ht)).continuousWithinAt
public def circleCutoffFamily {n : ℕ} (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (χ : (ℝ × ℝ) → ℝ) (N : ℕ) (δ : ℝ) (θ : Fin n → ℝ) :
    Fin n → (ℝ × ℝ) → UnitAddCircle :=
  fun i => circleCutoff (f i) χ (shiftedStaircase (reciprocalGridStep N) δ (θ i))
public def circleWedges {n : ℕ} (f : Fin n → (ℝ × ℝ) → UnitAddCircle) (z : ℝ × ℝ) : ℝ :=
  fieldWedges (natCovectorFamily (fun i => circleGradient (f i))) n z
theorem cutoff_circle_wedges_integrable_and_eq_cost
    {n : ℕ} {G : Set (ℝ × ℝ)} (hG : IsOpen G)
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle) (χ : (ℝ × ℝ) → ℝ)
    (hf : ∀ i, SmoothCircleOn (f i) G) (hmf : ∀ i, Measurable (f i))
    (hdf : ∀ i, Measurable (circleGradient (f i)))
    (hf2 : ∀ i, MemLp (circleGradient (f i)) 2 (volume.restrict G))
    (hχ : ContDiff ℝ ∞ χ) (hdχ : Measurable (planarGradient χ))
    (hχ2 : MemLp (planarGradient χ) 2 (volume.restrict G))
    (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδh : δ < reciprocalGridStep N / 4)
    (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∀ z, χ z ≤ 1) (θ : Fin n → ℝ) :
    IntegrableOn (circleWedges (circleCutoffFamily f χ N δ θ)) G ∧
      (∫ z in G, circleWedges (circleCutoffFamily f χ N δ θ) z) =
        staircaseWedgeCost (volume.restrict G) upperPair (fun i => circleGradient (f i))
          (planarGradient χ) (fun i z => circleRepresentative (f i z))
          χ (reciprocalGridStep N) δ θ := by
  let d : UpperPairs n → (ℝ × ℝ) → ℝ := fun p z => |planarWedge
    (staircaseCovector (reciprocalGridStep N) δ (χ z) (θ (upperPair p).1)
      (circleRepresentative (f (upperPair p).1 z))
      (circleGradient (f (upperPair p).1) z) (planarGradient χ z))
    (staircaseCovector (reciprocalGridStep N) δ (χ z) (θ (upperPair p).2)
      (circleRepresentative (f (upperPair p).2 z))
      (circleGradient (f (upperPair p).2) z) (planarGradient χ z))|
  have hi (p : UpperPairs n) : Integrable (d p) (volume.restrict G) :=
    integrable_staircase_pair_at_shifts_of_memLp _ _ _ _ _ _
      (hdf _) (hdf _) hdχ
      (measurable_circleRepresentative.comp (hmf _))
      (measurable_circleRepresentative.comp (hmf _)) hχ.continuous.measurable
      (hf2 _) (hf2 _) hχ2 (reciprocalGridStep_pos N) hδ hδh hχ0 hχ1 _ _
  have hformula (z : ℝ × ℝ) (hz : z ∈ G) (i : Fin n) :
      circleGradient (circleCutoffFamily f χ N δ θ i) z =
        staircaseCovector (reciprocalGridStep N) δ (χ z) (θ i)
          (circleRepresentative (f i z)) (circleGradient (f i) z) (planarGradient χ z) := by
    exact circleGradient_reciprocal_cutoff
      ((hf i).continuousOn.continuousAt (hG.mem_nhds hz))
      (hf i z hz _ (circleCut_ne (f i) z)) hχ.contDiffAt
      (Filter.Eventually.of_forall (coe_circleBranch (f i) (circleCut (f i) z)))
      N hδ hδh (θ i)
  have heq : circleWedges (circleCutoffFamily f χ N δ θ) =ᵐ[volume.restrict G]
      fun z => ∑ p, d p z := by
    filter_upwards [ae_restrict_mem hG.measurableSet] with z hz
    rw [circleWedges, fieldWedges_eq_sum_upperPairs]
    apply Finset.sum_congr rfl
    intro p _
    rw [hformula z hz _, hformula z hz _]
  refine ⟨(integrable_finsetSum _ (fun p _ => hi p)).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq]
  exact integral_finsetSum _ (fun p _ => hi p)
theorem exists_grid_for_actual_circle_wedges
    {n : ℕ} {S : Type*} [Countable S] {G : Set (ℝ × ℝ)} (hG : IsOpen G)
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle) (χ : (ℝ × ℝ) → ℝ)
    (hf : ∀ i, SmoothCircleOn (f i) G) (hmf : ∀ i, Measurable (f i))
    (hdf : ∀ i, Measurable (circleGradient (f i)))
    (hf2 : ∀ i, MemLp (circleGradient (f i)) 2 (volume.restrict G))
    (hχ : ContDiff ℝ ∞ χ) (hdχ : Measurable (planarGradient χ))
    (hχ2 : MemLp (planarGradient χ) 2 (volume.restrict G))
    (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∀ z, χ z ≤ 1)
    (F : Set S) (hF : F.Finite) (a b : Fin n → S → ℝ)
    (hwidth : ∀ i s, 0 ≤ b i s - a i s)
    (hwidth2 : ∀ i, Summable (fun s => (b i s - a i s) ^ 2))
    (P : ℕ → (Fin n → ℝ) → Prop)
    (hP : ∀ N, ∀ᵐ θ ∂reciprocalGridLaw n N, P N θ)
    {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hsmall : (∑ p : UpperPairs n, ∫ z in G,
      |planarWedge (circleGradient (f (upperPair p).1) z)
        (circleGradient (f (upperPair p).2) z)|) < η / 4) :
    ∃ (N : ℕ) (θ : Fin n → ℝ), reciprocalGridStep N < ρ ∧ P N θ ∧
      (gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ).Finite ∧
      reciprocalGridStep N *
        Real.sqrt ((gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ).ncard : ℝ) < η ∧
      (∀ k, IntegrableOn (circleWedges (circleCutoffFamily f χ N
        (staircaseWidth (reciprocalGridStep N) k) θ)) G) ∧
      ∃ᶠ k in atTop, (∫ z in G, circleWedges (circleCutoffFamily f χ N
        (staircaseWidth (reciprocalGridStep N) k) θ) z) < η := by
  obtain ⟨N, θ, hN, hPθ, hfin, hcard, hgood⟩ :=
    exists_grid_for_actual_wedge_cost upperPair upperPair_ne
      (fun i => circleGradient (f i)) (planarGradient χ)
      (fun i z => circleRepresentative (f i z)) χ hdf hdχ
      (fun i => measurable_circleRepresentative.comp (hmf i)) hχ.continuous.measurable
      hf2 hχ2 hχ0 hχ1 F hF a b hwidth hwidth2 P hP hη hρ hsmall
  have hcost (k : ℕ) := cutoff_circle_wedges_integrable_and_eq_cost hG f χ hf hmf hdf
    hf2 hχ hdχ hχ2 N (staircaseWidth_pos (reciprocalGridStep_pos N) k)
      (staircaseWidth_lt (reciprocalGridStep_pos N) k) hχ0 hχ1 θ
  refine ⟨N, θ, hN, hPθ, hfin, hcard, fun k => (hcost k).1, ?_⟩
  exact hgood.mono (fun k hk => (hcost k).2.trans_lt hk)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskTopology ===
section
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem connected_set_avoiding_mask_boundary
    {X : Type*} [TopologicalSpace X] {A M : Set X}
    (hA : IsPreconnected A) (hM : IsClosed M) (havoid : Disjoint A (frontier M)) :
    A ⊆ interior M ∨ A ⊆ Mᶜ := by
  apply hA.subset_or_subset isOpen_interior hM.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset)
  intro x hx
  by_cases hxM : x ∈ M
  · exact Or.inl ((mem_interior_iff_notMem_frontier hxM).mpr
      (Set.disjoint_left.mp havoid hx))
  · exact Or.inr hxM
public def maskCircleMap {X : Type*} (M : Set X) (f : X → UnitAddCircle) (x : X) : UnitAddCircle := by
  classical
  exact if x ∈ M then f x else 0
theorem maskCircleMap_eventuallyEq_inside
    {X : Type*} [TopologicalSpace X] (M : Set X) (f : X → UnitAddCircle)
    {x : X} (hx : x ∈ interior M) : maskCircleMap M f =ᶠ[𝓝 x] f := by
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  simp only [maskCircleMap, if_pos (interior_subset hy)]
theorem maskCircleMap_eventuallyEq_outside
    {X : Type*} [TopologicalSpace X] {M : Set X} (hM : IsClosed M) (f : X → UnitAddCircle)
    {x : X} (hx : x ∉ M) : maskCircleMap M f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [hM.isOpen_compl.mem_nhds hx] with y hy
  simp only [maskCircleMap, if_neg hy]
theorem circleGradient_zero (x : ℝ × ℝ) : circleGradient (fun _ => 0) x = 0 := by
  have heq : (fun _ : ℝ × ℝ => ((0 : ℝ) : UnitAddCircle)) =ᶠ[𝓝 x] fun _ => 0 := by simp
  simpa only [planarGradient_const] using
    circleGradient_eq_lift continuousAt_const continuousAt_const heq
theorem circleGradient_maskCircleMap
    {M : Set (ℝ × ℝ)} (hM : IsClosed M) (f : (ℝ × ℝ) → UnitAddCircle)
    {x : ℝ × ℝ} (hx : x ∉ frontier M) :
    circleGradient (maskCircleMap M f) x = M.indicator (circleGradient f) x := by
  by_cases hxM : x ∈ M
  · have hxi : x ∈ interior M := (mem_interior_iff_notMem_frontier hxM).mpr hx
    rw [circleGradient_congr_of_eventuallyEq (maskCircleMap_eventuallyEq_inside M f hxi),
      indicator_of_mem hxM]
  · rw [circleGradient_congr_of_eventuallyEq (maskCircleMap_eventuallyEq_outside hM f hxM),
      circleGradient_zero, indicator_of_notMem hxM]
theorem smoothCircleOn_mask_off_frontier
    {M G : Set (ℝ × ℝ)} (hM : IsClosed M) {f : (ℝ × ℝ) → UnitAddCircle}
    (hf : SmoothCircleOn f (G ∩ interior M)) :
    SmoothCircleOn (maskCircleMap M f) (G \ frontier M) := by
  apply smoothCircleOn_iff_local_lifts.mpr
  intro x hx
  by_cases hxM : x ∈ M
  · have hxi : x ∈ interior M := (mem_interior_iff_notMem_frontier hxM).mpr hx.2
    obtain ⟨u, hu, hproj⟩ := smoothCircleOn_iff_local_lifts.mp hf x ⟨hx.1, hxi⟩
    exact ⟨u, hu, hproj.trans (maskCircleMap_eventuallyEq_inside M f hxi).symm⟩
  · refine ⟨fun _ => 0, contDiffAt_const, ?_⟩
    simpa only [AddCircle.coe_zero] using (maskCircleMap_eventuallyEq_outside hM f hxM).symm
theorem circleWedges_maskCircleMap_eq
    {n : ℕ} (M : Fin n → Set (ℝ × ℝ)) (hM : ∀ i, IsClosed (M i))
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle) {z : ℝ × ℝ}
    (hz : ∀ i, z ∉ frontier (M i)) :
    circleWedges (fun i => maskCircleMap (M i) (f i)) z = maskedCircleWedges M f z := by
  rw [circleWedges, fieldWedges_eq_sum_upperPairs]
  apply Finset.sum_congr rfl
  intro p _
  rw [circleGradient_maskCircleMap (hM _) _ (hz _),
    circleGradient_maskCircleMap (hM _) _ (hz _)]
theorem smoothCircleOn_masks_off_boundaries
    {n : ℕ} {G : Set (ℝ × ℝ)} (M : Fin n → Set (ℝ × ℝ)) (hM : ∀ i, IsClosed (M i))
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hf : ∀ i, SmoothCircleOn (f i) (G ∩ interior (M i))) :
    ∀ i, SmoothCircleOn (maskCircleMap (M i) (f i)) (G \ ⋃ j, frontier (M j)) := by
  intro i x hx a ha
  exact smoothCircleOn_mask_off_frontier (hM i) (hf i) x
    ⟨hx.1, fun h => hx.2 (mem_iUnion.mpr ⟨i, h⟩)⟩ a ha
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedCofiniteMetric ===
section
open Set Filter MeasureTheory Finset
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_spherical_metric_for_masked_cofinite_circles
    {n : ℕ} {Ω Q K : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsClosed Q)
    (hK : IsClosed K) (hKc : IsCompact (closure Kᶜ))
    (htail : Q ∩ closure Kᶜ ⊆ Ω)
    (M : Fin n → Set (ℝ × ℝ)) (hM : ∀ i, IsClosed (M i))
    (hboundary : ∀ i, frontier (M i) ⊆ interior K)
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hf : ∀ i, SmoothCircleOn (f i) (Ω ∩ interior (M i)))
    {ε : ℝ} (hbudget : (∫ z in Q \ K, 2 * maskedCircleWedges M f z) < ε) :
    ∃ (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric), 0 < R ∧ ContDiff ℝ ∞ g ∧
      (∀ z, (g z).PosDef) ∧
      (∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) ∧
      (∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) ∧
      (∑ i : Fin n, ∫ z in (Q \ K) ∩ M i, fieldEnergy (circleGradient (f i)) g z) < ε := by
  have hC : IsCompact (Q ∩ closure Kᶜ) :=
    hKc.of_isClosed_subset (hQ.inter isClosed_closure) inter_subset_right
  have heq : (Q ∩ closure Kᶜ) \ K = Q \ K := by
    ext z
    constructor
    · exact fun hz => ⟨hz.1.1, hz.2⟩
    · exact fun hz => ⟨⟨hz.1, subset_closure hz.2⟩, hz.2⟩
  obtain ⟨R, g, hR, hg, hPD, hcore, hfar, henergy⟩ :=
    exists_spherical_metric_for_masked_circles hΩ hC htail hK M hM hboundary f hf
      (heq.symm ▸ hbudget)
  exact ⟨R, g, hR, hg, hPD, hcore, hfar, by simpa only [heq] using henergy⟩
theorem tail_avoids_mask_boundaries
    {n : ℕ} {Q K Ω : Set (ℝ × ℝ)}
    (hQΩ : Q ⊆ Ω) (M : Fin n → Set (ℝ × ℝ))
    (hboundary : ∀ i, frontier (M i) ⊆ interior K) :
    Q ∩ closure Kᶜ ⊆ Ω \ ⋃ i, frontier (M i) := by
  intro z hz
  refine ⟨hQΩ hz.1, ?_⟩
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  have hnot : z ∉ interior K := by
    simpa only [closure_compl, mem_compl_iff] using hz.2
  exact hnot (hboundary i hi)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CirclePatching ===
section
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem smoothCircleOn_patchOpenRegions
    {I : Type*} [Fintype I] (D : I → Set (ℝ × ℝ))
    (hD : ∀ i, IsOpen (D i)) (hdisj : Pairwise (Disjoint on D))
    {Ω : Set (ℝ × ℝ)}
    (f : (ℝ × ℝ) → UnitAddCircle) (hf : SmoothCircleOn f (Ω \ ⋃ i, D i))
    (g : I → (ℝ × ℝ) → ℝ) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hagree : ∀ i x, x ∈ Ω ∩ frontier (D i) →
      (fun y => (g i y : UnitAddCircle)) =ᶠ[𝓝 x] f) :
    SmoothCircleOn (patchOpenRegions D (fun i x => (g i x : UnitAddCircle)) f) Ω := by
  apply smoothCircleOn_iff_local_lifts.mpr
  intro x hx
  by_cases hm : ∃ i, x ∈ D i
  · obtain ⟨i, hi⟩ := hm
    exact ⟨g i, (hg i).contDiffAt,
      (patchOpenRegions_eventuallyEq_inside D (fun i x => (g i x : UnitAddCircle))
        f hD hdisj hi).symm⟩
  · have hpatch := patchOpenRegions_eventuallyEq_outside D
      (fun i x => (g i x : UnitAddCircle)) f hD (not_exists.mp hm)
      (fun i hi => hagree i x ⟨hx, hi⟩)
    obtain ⟨u, hu, hproj⟩ := smoothCircleOn_iff_local_lifts.mp hf x
      ⟨hx, fun hi => hm (mem_iUnion.mp hi)⟩
    exact ⟨u, hu, hproj.trans hpatch.symm⟩
theorem circleGradient_patchOpenRegions_inside
    {I : Type*} (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (hdisj : Pairwise (Disjoint on D))
    (f : (ℝ × ℝ) → UnitAddCircle)
    (g : I → (ℝ × ℝ) → ℝ) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    {i : I} {x : ℝ × ℝ} (hx : x ∈ D i) :
    circleGradient (patchOpenRegions D (fun i x => (g i x : UnitAddCircle)) f) x =
      planarGradient (g i) x := by
  have heq := patchOpenRegions_eventuallyEq_inside D
    (fun i x => (g i x : UnitAddCircle)) f hD hdisj hx
  have hc : ContinuousAt (patchOpenRegions D (fun i x => (g i x : UnitAddCircle)) f) x :=
    (((AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp
      (hg i).continuous.continuousAt).congr heq.symm)
  exact circleGradient_eq_lift hc (hg i).continuous.continuousAt heq.symm
theorem circleGradient_patchOpenRegions_outside
    {I : Type*} [Fintype I] (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (f : (ℝ × ℝ) → UnitAddCircle) (g : I → (ℝ × ℝ) → ℝ)
    {x : ℝ × ℝ} (hx : ∀ i, x ∉ D i)
    (hagree : ∀ i, x ∈ frontier (D i) →
      (fun y => (g i y : UnitAddCircle)) =ᶠ[𝓝 x] f) :
    circleGradient (patchOpenRegions D (fun i x => (g i x : UnitAddCircle)) f) x =
      circleGradient f x :=
  circleGradient_congr_of_eventuallyEq
    (patchOpenRegions_eventuallyEq_outside D (fun i x => (g i x : UnitAddCircle)) f hD hx hagree)
theorem circle_patch_wedges_eq_zero_inside
    {I L : Type*} (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (hdisj : Pairwise (Disjoint on D))
    (f : L → (ℝ × ℝ) → UnitAddCircle) (g : I → L → (ℝ × ℝ) → ℝ)
    (hg : ∀ i l, ContDiff ℝ ∞ (g i l))
    (hzero : ∀ i l m, l ≠ m → ∀ x ∈ D i,
      planarWedge (planarGradient (g i l) x) (planarGradient (g i m) x) = 0)
    {i : I} {x : ℝ × ℝ} (hx : x ∈ D i) (l m : L) (hlm : l ≠ m) :
    planarWedge
      (circleGradient (patchOpenRegions D (fun i x => (g i l x : UnitAddCircle)) (f l)) x)
      (circleGradient (patchOpenRegions D (fun i x => (g i m x : UnitAddCircle)) (f m)) x) = 0 := by
  rw [circleGradient_patchOpenRegions_inside D hD hdisj (f l) (fun i => g i l)
      (fun i => hg i l) hx,
    circleGradient_patchOpenRegions_inside D hD hdisj (f m) (fun i => g i m)
      (fun i => hg i m) hx]
  exact hzero i l m hlm x hx
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleFillings ===
section
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def IsFilledCircleFamily {I L : Type*}
    (D : I → Set (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (v F : L → (ℝ × ℝ) → UnitAddCircle) : Prop :=
  (∀ l, SmoothCircleOn (F l) Ω) ∧
  (∀ l x, (∀ i, x ∉ D i) → F l x = v l x) ∧
  (∀ i, ∀ᶠ x in 𝓝ˢ (frontier (D i)), ∀ l, F l x = v l x) ∧
  ∀ i l m, l ≠ m → ∀ x ∈ D i,
    planarWedge (circleGradient (F l) x) (circleGradient (F m) x) = 0
theorem eventually_exists_rank_one_collar_families
    {I L : Type*} [Fintype I] [Fintype L]
    (D : I → Set (ℝ × ℝ))
    (hfrontc : ∀ i, IsCompact (frontier (D i)))
    (hfrontconn : ∀ i, IsConnected (frontier (D i)))
    (O : I → Set (ℝ × ℝ)) (hO : ∀ i, IsOpen (O i))
    (hDO : ∀ i, frontier (D i) ⊆ O i)
    (u : I → L → (ℝ × ℝ) → ℝ)
    (hu : ∀ i l, ContDiffOn ℝ ∞ (u i l) (O i))
    (active : I → L) {h : ℝ} (hh : 0 < h) (θ : L → ℝ)
    (havoid : ∀ i l, l ≠ active i →
      Disjoint (u i l '' frontier (D i)) (shiftedLattice h (θ l))) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ g : I → L → (ℝ × ℝ) → ℝ,
      (∀ i l, ContDiff ℝ ∞ (g i l)) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (frontier (D i)), ∀ l,
        g i l x = shiftedStaircase h δ (θ l) (u i l x)) ∧
      ∀ i l m, l ≠ m → ∀ x,
        planarWedge (planarGradient (g i l) x) (planarGradient (g i m) x) = 0 := by
  classical
  choose C hCc hCconn hCfront hCO hCavoid using fun i =>
    exists_inactive_connected_collar (hfrontc i) (hfrontconn i) (hO i) (hDO i)
      (u i) (hu i) (active i) hh θ (havoid i)
  choose z hz using fun i => (hfrontconn i).nonempty
  have hzC (i : I) : z i ∈ C i := subset_of_mem_nhdsSet (hCfront i) (hz i)
  have hconst : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i l, l ≠ active i →
      ∀ x ∈ C i, shiftedStaircase h δ (θ l) (u i l x) =
        shiftedStaircase h δ (θ l) (u i l (z i)) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro l
    by_cases hl : l = active i
    · exact Filter.Eventually.of_forall (fun _ h => (h hl).elim)
    · exact (eventually_constant_staircase_on_collar (hCc i) (hCconn i).isPreconnected
        (u i l) ((hu i l).continuousOn.mono (hCO i)) hh (hCavoid i l hl)).mono
        (fun δ hδ _ x hx => hδ.2 x hx (z i) (hzC i))
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < h / 4 := by
    exact (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (by positivity : (0 : ℝ) < h / 4)).filter_mono nhdsWithin_le_nhds)
  filter_upwards [hconst, hsmall] with δ hδ hδsmall
  have hlocal (i : I) : ∃ g : L → (ℝ × ℝ) → ℝ,
      (∀ l, ContDiff ℝ ∞ (g l)) ∧
      (∀ᶠ x in 𝓝ˢ (frontier (D i)), ∀ l,
        g l x = shiftedStaircase h δ (θ l) (u i l x)) ∧
      ∀ l m, l ≠ m → ∀ x,
        planarWedge (planarGradient (g l) x) (planarGradient (g m) x) = 0 := by
    have hfrontInt : frontier (D i) ⊆ interior (C i) :=
      subset_interior_iff_mem_nhdsSet.mpr (hCfront i)
    let w : L → (ℝ × ℝ) → ℝ := fun l x => shiftedStaircase h δ (θ l) (u i l x)
    have hw : ContDiffOn ℝ ∞ (w (active i)) (interior (C i)) :=
      (contDiff_shiftedStaircase hh hδsmall.1 hδsmall.2 (θ (active i))).comp_contDiffOn
        ((hu i (active i)).mono (interior_subset.trans (hCO i)))
    obtain ⟨g, hg, hgw, _, hzero⟩ := exists_rank_one_collar_extension (active i)
      isOpen_interior isClosed_frontier hfrontInt w (fun l => w l (z i)) hw
      (fun l hl x hx => hδ i l hl x (interior_subset hx))
    exact ⟨g, hg, hgw, hzero⟩
  choose g hg hagree hzero using hlocal
  exact ⟨g, hg, hagree, hzero⟩
theorem eventually_exists_filled_circle_coordinates
    {I L : Type*} [Fintype I] [Fintype L]
    (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (hdisj : Pairwise (Disjoint on fun i => closure (D i)))
    (hfrontc : ∀ i, IsCompact (frontier (D i)))
    (hfrontconn : ∀ i, IsConnected (frontier (D i)))
    (O : I → Set (ℝ × ℝ)) (hO : ∀ i, IsOpen (O i))
    (hDO : ∀ i, frontier (D i) ⊆ O i)
    (u : I → L → (ℝ × ℝ) → ℝ)
    (hu : ∀ i l, ContDiffOn ℝ ∞ (u i l) (O i))
    (active : I → L) {h : ℝ} (hh : 0 < h) (θ : L → ℝ)
    (havoid : ∀ i l, l ≠ active i →
      Disjoint (u i l '' frontier (D i)) (shiftedLattice h (θ l)))
    (v : ℝ → L → (ℝ × ℝ) → UnitAddCircle) (Ω : Set (ℝ × ℝ))
    (hv : ∀ δ, 0 < δ → δ < h / 4 → ∀ l, SmoothCircleOn (v δ l) (Ω \ ⋃ i, D i))
    (hbranch : ∀ δ i l x, x ∈ O i →
      (shiftedStaircase h δ (θ l) (u i l x) : UnitAddCircle) = v δ l x) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ F : L → (ℝ × ℝ) → UnitAddCircle,
      IsFilledCircleFamily D Ω (v δ) F := by
  classical
  have hlocal := eventually_exists_rank_one_collar_families D hfrontc hfrontconn
    O hO hDO u hu active hh θ havoid
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < h / 4 := by
    exact (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (by positivity : (0 : ℝ) < h / 4)).filter_mono nhdsWithin_le_nhds)
  filter_upwards [hlocal, hsmall] with δ hδ hδsmall
  obtain ⟨g, hg, hagree, hzero⟩ := hδ
  have hpair : Pairwise (Disjoint on D) := fun i j hij =>
    (hdisj hij).mono subset_closure subset_closure
  have hproj (i : I) : ∀ᶠ x in 𝓝ˢ (frontier (D i)), ∀ l,
      (g i l x : UnitAddCircle) = v δ l x := by
    filter_upwards [hagree i, (hO i).mem_nhdsSet.mpr (hDO i)] with x hx hxO l
    exact (congrArg ((↑) : ℝ → UnitAddCircle) (hx l)).trans (hbranch δ i l x hxO)
  have hagreeAt (i : I) (x : ℝ × ℝ) (hx : x ∈ frontier (D i)) (l : L) :
      (fun y => (g i l y : UnitAddCircle)) =ᶠ[𝓝 x] v δ l :=
    ((hproj i).filter_mono (nhds_le_nhdsSet hx)).mono (fun _ hy => hy l)
  let F : L → (ℝ × ℝ) → UnitAddCircle := fun l =>
    patchOpenRegions D (fun i x => (g i l x : UnitAddCircle)) (v δ l)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro l
    exact smoothCircleOn_patchOpenRegions D hD hpair (v δ l) (hv δ hδsmall.1 hδsmall.2 l)
      (fun i => g i l) (fun i => hg i l) (fun i x hx => hagreeAt i x hx.2 l)
  · intro l x hx
    exact patchOpenRegions_eq_of_notMem D (fun i x => (g i l x : UnitAddCircle)) (v δ l) hx
  · intro i
    apply eventually_nhdsSet_iff_forall.mpr
    intro x hx
    have houtside : ∀ j, x ∉ D j := by
      intro j hxj
      by_cases hji : j = i
      · subst j
        rw [(hD i).frontier_eq] at hx
        exact hx.2 hxj
      · exact Set.disjoint_left.mp (hdisj hji) (subset_closure hxj) (frontier_subset_closure hx)
    apply eventually_all.mpr
    intro l
    exact patchOpenRegions_eventuallyEq_outside D (fun i x => (g i l x : UnitAddCircle))
      (v δ l) hD houtside (fun j hj => hagreeAt j x hj l)
  · intro i l m hlm x hx
    exact circle_patch_wedges_eq_zero_inside D hD hpair (v δ) g hg
      (fun i l m hlm x _ => hzero i l m hlm x) hx l m hlm
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CircleFilledEnergy ===
section
open Set Filter MeasureTheory Finset
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem IsFilledCircleFamily.eventuallyEq_outside
    {I L : Type*} [Fintype I] {D : I → Set (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    {v F : L → (ℝ × ℝ) → UnitAddCircle} (hF : IsFilledCircleFamily D Ω v F)
    (hD : ∀ i, IsOpen (D i)) {x : ℝ × ℝ} (hx : ∀ i, x ∉ D i) (l : L) :
    F l =ᶠ[𝓝 x] v l := by
  by_cases hb : ∃ i, x ∈ frontier (D i)
  · obtain ⟨i, hi⟩ := hb
    exact ((hF.2.2.1 i).filter_mono (nhds_le_nhdsSet hi)).mono (fun _ h => h l)
  · have hc (i : I) : x ∉ closure (D i) := by
      intro hi
      apply hb
      refine ⟨i, ?_⟩
      rw [(hD i).frontier_eq]
      exact ⟨hi, hx i⟩
    have hn : ∀ᶠ y in 𝓝 x, ∀ i, y ∉ closure (D i) :=
      eventually_all.mpr (fun i => isClosed_closure.isOpen_compl.mem_nhds (hc i))
    filter_upwards [hn] with y hy
    exact hF.2.1 l y (fun i hi => hy i (subset_closure hi))
theorem IsFilledCircleFamily.circleWedges_eq_zero
    {I : Type*} {n : ℕ} {D : I → Set (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    {v F : Fin n → (ℝ × ℝ) → UnitAddCircle} (hF : IsFilledCircleFamily D Ω v F)
    {i : I} {z : ℝ × ℝ} (hz : z ∈ D i) : circleWedges F z = 0 := by
  rw [circleWedges, fieldWedges_eq_sum_upperPairs]
  apply sum_eq_zero
  intro p _
  rw [hF.2.2.2 i _ _ (upperPair_ne p) z hz, abs_zero]
theorem IsFilledCircleFamily.circleWedges_eq_outside
    {I : Type*} [Fintype I] {n : ℕ} {D : I → Set (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    {v F : Fin n → (ℝ × ℝ) → UnitAddCircle} (hF : IsFilledCircleFamily D Ω v F)
    (hD : ∀ i, IsOpen (D i)) {z : ℝ × ℝ} (hz : ∀ i, z ∉ D i) :
    circleWedges F z = circleWedges v z := by
  have hgrad (l : Fin n) := circleGradient_congr_of_eventuallyEq (hF.eventuallyEq_outside hD hz l)
  rw [circleWedges, fieldWedges_eq_sum_upperPairs, circleWedges, fieldWedges_eq_sum_upperPairs]
  apply sum_congr rfl
  intro p _
  rw [hgrad, hgrad]
theorem circleWedges_nonneg {n : ℕ} (f : Fin n → (ℝ × ℝ) → UnitAddCircle) (z : ℝ × ℝ) :
    0 ≤ circleWedges f z := by
  rw [circleWedges, fieldWedges_eq_sum_upperPairs]
  exact sum_nonneg (fun _ _ => abs_nonneg _)
theorem continuousOn_circleWedges
    {n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle) (hf : ∀ i, SmoothCircleOn (f i) Ω) :
    ContinuousOn (circleWedges f) Ω := by
  have hv (i : Fin n) := (contDiffOn_circleGradient hΩ (hf i)).continuousOn
  have heq : circleWedges f = fun z => ∑ p : UpperPairs n,
      |planarWedge (circleGradient (f (upperPair p).1) z)
        (circleGradient (f (upperPair p).2) z)| := by
    funext z
    exact fieldWedges_eq_sum_upperPairs _ z
  rw [heq]
  apply continuousOn_finsetSum
  intro p _
  exact (((hv _).fst.mul (hv _).snd).sub ((hv _).snd.mul (hv _).fst)).abs
theorem IsFilledCircleFamily.integral_wedges_le_original
    {I : Type*} [Fintype I] {n : ℕ} {D : I → Set (ℝ × ℝ)}
    {Ω Q K G : Set (ℝ × ℝ)} {v F : Fin n → (ℝ × ℝ) → UnitAddCircle}
    (hF : IsFilledCircleFamily D Ω v F) (hD : ∀ i, IsOpen (D i))
    (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (hK : IsClosed K) (hG : MeasurableSet G) (hcover : Q ⊆ G ∪ ⋃ i, D i)
    (hv : IntegrableOn (fun z => 2 * circleWedges v z) (G \ K)) :
    (∫ z in Q \ K, 2 * circleWedges F z) ≤ ∫ z in G \ K, 2 * circleWedges v z := by
  let S := (Q \ K) ∩ G
  have hSt : S ⊆ Q \ K := inter_subset_left
  have hSG : S ⊆ G \ K := fun z hz => ⟨hz.2, hz.1.2⟩
  have hS : MeasurableSet S := (hQ.isClosed.measurableSet.diff hK.measurableSet).inter hG
  have hFi : IntegrableOn (fun z => 2 * circleWedges F z) (Q \ K) :=
    (((continuousOn_circleWedges hΩ F hF.1).const_mul 2).mono hQΩ
      |>.integrableOn_compact hQ).mono_set sdiff_subset
  have hle (z : ℝ × ℝ) : circleWedges F z ≤ circleWedges v z := by
    by_cases hm : ∃ i, z ∈ D i
    · obtain ⟨i, hi⟩ := hm
      rw [hF.circleWedges_eq_zero hi]
      exact circleWedges_nonneg v z
    · rw [hF.circleWedges_eq_outside hD (not_exists.mp hm)]
  have heq : (∫ z in Q \ K, 2 * circleWedges F z) = ∫ z in S, 2 * circleWedges F z := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (hQ.isClosed.measurableSet.diff hK.measurableSet) hSt
    intro z hz
    have hzG : z ∉ G := fun hzG => hz.2 ⟨hz.1, hzG⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp ((hcover hz.1.1).resolve_left hzG)
    rw [hF.circleWedges_eq_zero hi, mul_zero]
  calc
    _ = ∫ z in S, 2 * circleWedges F z := heq
    _ ≤ ∫ z in S, 2 * circleWedges v z :=
      setIntegral_mono_on (hFi.mono_set hSt) (hv.mono_set hSG) hS
        (fun z _ => mul_le_mul_of_nonneg_left (hle z) (by norm_num))
    _ ≤ _ := setIntegral_mono_set hv
      (Eventually.of_forall fun z => mul_nonneg (by norm_num) (circleWedges_nonneg v z))
      (Eventually.of_forall hSG)
theorem IsFilledCircleFamily.exists_spherical_metric_of_original_cost
    {I : Type*} [Fintype I] {n : ℕ} {D : I → Set (ℝ × ℝ)}
    {Ω Q K G : Set (ℝ × ℝ)} {v F : Fin n → (ℝ × ℝ) → UnitAddCircle}
    (hF : IsFilledCircleFamily D Ω v F) (hD : ∀ i, IsOpen (D i))
    (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (hK : IsClosed K) (hG : MeasurableSet G) (hcover : Q ⊆ G ∪ ⋃ i, D i)
    (hv : IntegrableOn (fun z => 2 * circleWedges v z) (G \ K))
    {ε : ℝ} (hε : (∫ z in G \ K, 2 * circleWedges v z) < ε) :
    ∃ (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric), 0 < R ∧ ContDiff ℝ ∞ g ∧
      (∀ z, (g z).PosDef) ∧
      (∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) ∧
      (∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) ∧
      (∑ i : Fin n, ∫ z in Q \ K, fieldEnergy (circleGradient (F i)) g z) < ε := by
  have hbudget := (hF.integral_wedges_le_original hD hΩ hQ hQΩ hK hG hcover hv).trans_lt hε
  have hm : ∀ i : Fin n, IsClosed (univ : Set (ℝ × ℝ)) := fun _ => isClosed_univ
  have hboundary : ∀ i : Fin n, frontier (univ : Set (ℝ × ℝ)) ⊆ interior K := by
    intro i
    simp
  have hmasked : (∫ z in Q \ K,
      2 * maskedCircleWedges (fun _ : Fin n => univ) F z) < ε := by
    simpa only [maskedCircleWedges, circleWedges, fieldWedges_eq_sum_upperPairs, indicator_univ] using hbudget
  obtain ⟨R, g, hR, hg, hPD, hcore, hfar, henergy⟩ :=
    exists_spherical_metric_for_masked_circles hΩ hQ hQΩ hK (fun _ => univ) hm hboundary F
      (fun i => by simpa only [interior_univ, inter_univ] using hF.1 i) hmasked
  exact ⟨R, g, hR, hg, hPD, hcore, hfar, by simpa only [inter_univ] using henergy⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedCircleEnergy ===
section
open Set Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem continuousOn_maskedCircleWedges_off_boundaries
    {n : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (M : Fin n → Set (ℝ × ℝ)) (hM : ∀ i, IsClosed (M i))
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hf : ∀ i, SmoothCircleOn (f i) (Ω ∩ interior (M i))) :
    ContinuousOn (maskedCircleWedges M f) (Ω \ ⋃ i, frontier (M i)) := by
  have hclosed : IsClosed (⋃ i, frontier (M i)) := isClosed_iUnion_of_finite (fun _ => isClosed_frontier)
  have hc := continuousOn_circleWedges (hΩ.sdiff hclosed)
    (fun i => maskCircleMap (M i) (f i)) (smoothCircleOn_masks_off_boundaries M hM f hf)
  apply hc.congr
  intro z hz
  exact (circleWedges_maskCircleMap_eq M hM f
    (fun i hi => hz.2 (mem_iUnion.mpr ⟨i, hi⟩))).symm
theorem integrableOn_masked_circle_energy_tail
    {Ω Q K M : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsClosed Q)
    (hKc : IsCompact (closure Kᶜ)) (htail : Q ∩ closure Kᶜ ⊆ Ω)
    (hM : IsClosed M) (hboundary : frontier M ⊆ interior K)
    {f : (ℝ × ℝ) → UnitAddCircle} (hf : SmoothCircleOn f (Ω ∩ interior M))
    {g : (ℝ × ℝ) → PlanarMetric} (hg : Continuous g) (hPD : ∀ z, (g z).PosDef) :
    IntegrableOn (fieldEnergy (circleGradient f) g) ((Q \ K) ∩ M) := by
  have hC : IsCompact ((Q ∩ closure Kᶜ) ∩ M) :=
    (hKc.of_isClosed_subset (hQ.inter isClosed_closure) inter_subset_right).inter_right hM
  have hCΩ : (Q ∩ closure Kᶜ) ∩ M ⊆ Ω ∩ interior M := by
    intro z hz
    refine ⟨htail hz.1, (mem_interior_iff_notMem_frontier hz.2).mpr ?_⟩
    intro hb
    have hn : z ∉ interior K := by
      simpa only [closure_compl, mem_compl_iff] using hz.1.2
    exact hn (hboundary hb)
  have hc := continuousOn_fieldEnergy
    (contDiffOn_circleGradient (hΩ.inter isOpen_interior) hf).continuousOn hg hPD
  exact ((hc.mono hCΩ).integrableOn_compact hC).mono_set
    (fun z hz => ⟨⟨hz.1.1, subset_closure hz.1.2⟩, hz.2⟩)
theorem integrableOn_masked_circle_energy
    {Ω Q G K M : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsClosed Q)
    (hK : IsClosed K) (hKc : IsCompact (closure Kᶜ))
    (htail : Q ∩ closure Kᶜ ⊆ Ω) (hKG : K ⊆ G)
    (hM : IsClosed M) (hboundary : frontier M ⊆ interior K)
    {f u : (ℝ × ℝ) → UnitAddCircle} (hf : SmoothCircleOn f (Ω ∩ interior M))
    (hu : MemLp (circleGradient u) 2 (volume.restrict (G ∩ M)))
    (hretain : f =ᶠ[𝓝ˢ K] u) {g : (ℝ × ℝ) → PlanarMetric}
    (hg : Continuous g) (hPD : ∀ z, (g z).PosDef)
    (hmetric : ∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) :
    IntegrableOn (fieldEnergy (circleGradient f) g) (Q ∩ M) := by
  have ht : IntegrableOn (fieldEnergy (circleGradient f) g) ((Q ∩ M) \ K) := by
    have heq : (Q ∩ M) \ K = (Q \ K) ∩ M := by ext z; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
    rw [heq]
    exact integrableOn_masked_circle_energy_tail hΩ hQ hKc htail hM hboundary hf hg hPD
  have hsource : IntegrableOn (fieldEnergy (circleGradient u)
      (fun z => sphericalMetricFactor z • 1)) (G ∩ M) :=
    integrable_fieldEnergy_spherical_of_memLp hu
  have hc : IntegrableOn (fieldEnergy (circleGradient f) g) ((Q ∩ M) ∩ K) := by
    apply (hsource.mono_set
      (fun z hz => ⟨hKG hz.2, hz.1.2⟩)).congr
    filter_upwards [ae_restrict_mem ((hQ.measurableSet.inter hM.measurableSet).inter hK.measurableSet)] with z hz
    have hgrad := circleGradient_congr_of_eventuallyEq
      (hretain.filter_mono (nhds_le_nhdsSet hz.2))
    simp only [fieldEnergy, hgrad, hmetric.self_of_nhdsSet z hz.2]
  simpa only [inter_union_sdiff] using hc.union ht
theorem localized_masked_circle_energy_lt
    {Ω Q G K M : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsClosed Q)
    (hG : MeasurableSet G) (hK : IsClosed K) (hKc : IsCompact (closure Kᶜ))
    (htail : Q ∩ closure Kᶜ ⊆ Ω) (hKG : K ⊆ G)
    (hM : IsClosed M) (hboundary : frontier M ⊆ interior K)
    {f u : (ℝ × ℝ) → UnitAddCircle} (hf : SmoothCircleOn f (Ω ∩ interior M))
    (hu : MemLp (circleGradient u) 2 (volume.restrict (G ∩ M)))
    (hretain : f =ᶠ[𝓝ˢ K] u) {g : (ℝ × ℝ) → PlanarMetric}
    (hg : Continuous g) (hPD : ∀ z, (g z).PosDef)
    (hmetric : ∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1)
    {ε : ℝ} (henergy : (∫ z in (Q \ K) ∩ M, fieldEnergy (circleGradient f) g z) < ε)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hEK : E ⊆ K) :
    (∫ z in (Q \ E) ∩ M, fieldEnergy (circleGradient f) g z) <
      (∫ z in (G \ E) ∩ M, fieldEnergy (circleGradient u)
        (fun z => sphericalMetricFactor z • 1) z) + ε := by
  have hswap (S A : Set (ℝ × ℝ)) : (S ∩ M) \ A = (S \ A) ∩ M := by
    ext z
    simp only [Set.mem_sdiff, mem_inter_iff]
    tauto
  have hi := integrableOn_masked_circle_energy hΩ hQ hK hKc htail hKG hM hboundary
    hf hu hretain hg hPD hmetric
  have hu' := integrable_fieldEnergy_spherical_of_memLp hu
  have ht := hi.mono_set (s := (Q ∩ M) \ K) Set.sdiff_subset
  have he : (∫ z in (Q ∩ M) \ K, fieldEnergy (circleGradient f) g z) < ε := by
    simpa only [hswap] using henergy
  have hresult := localized_energy_lt_source
    (hQ.measurableSet.inter hM.measurableSet) (hG.inter hM.measurableSet) hK.measurableSet hE hEK
    (fun z hz => ⟨hKG hz.2, hz.1.2⟩) hi hu' ht
    (fun z _ => covectorEnergy_nonneg _ (Matrix.PosDef.one.smul (sphericalMetricFactor_pos z)))
    (T := fieldEnergy (circleGradient f) g) ?_ (fun _ _ => le_rfl) he
  · simpa only [hswap] using hresult
  · intro z hz
    have hgrad := circleGradient_congr_of_eventuallyEq
      (hretain.filter_mono (nhds_le_nhdsSet hz.2))
    simp only [fieldEnergy, hgrad, hmetric.self_of_nhdsSet z hz.2]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedWedgeCost ===
section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def maskedStaircaseCost {X P : Type*} [MeasurableSpace X] [Fintype P]
    (μ : Measure X) {n : ℕ} (pairs : P → Fin n × Fin n) (M : Fin n → Set X)
    (u : Fin n → X → ℝ × ℝ) (c : X → ℝ × ℝ)
    (x : Fin n → X → ℝ) (χ : X → ℝ) (h δ : ℝ) (θ : Fin n → ℝ) : ℝ :=
  ∑ p, staircasePairCost (μ.restrict (M (pairs p).1 ∩ M (pairs p).2))
    u c x χ h δ (pairs p).1 (pairs p).2 θ
theorem abs_wedge_indicators {X : Type*} (A B : Set X) (u v : X → ℝ × ℝ) (z : X) :
    |planarWedge (A.indicator u z) (B.indicator v z)| =
      (A ∩ B).indicator (fun z => |planarWedge (u z) (v z)|) z := by
  by_cases ha : z ∈ A <;> by_cases hb : z ∈ B <;>
    simp [ha, hb, planarWedge]
theorem integral_abs_wedge_indicators {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (u v : X → ℝ × ℝ) :
    (∫ z, |planarWedge (A.indicator u z) (B.indicator v z)| ∂μ) =
      ∫ z in A ∩ B, |planarWedge (u z) (v z)| ∂μ := by
  simp_rw [abs_wedge_indicators]
  exact integral_indicator (hA.inter hB)
theorem maskedStaircaseCost_nonneg
    {X P : Type*} [MeasurableSpace X] [Fintype P] (μ : Measure X) {n : ℕ}
    (pairs : P → Fin n × Fin n) (M : Fin n → Set X)
    (u : Fin n → X → ℝ × ℝ) (c : X → ℝ × ℝ)
    (x : Fin n → X → ℝ) (χ : X → ℝ) (h δ : ℝ) (θ : Fin n → ℝ) :
    0 ≤ maskedStaircaseCost μ pairs M u c x χ h δ θ :=
  Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => abs_nonneg _))
theorem integrable_maskedStaircaseCost_and_mean_le
    {X P : Type*} [MeasurableSpace X] [Fintype P] {μ : Measure X} [SFinite μ] {n : ℕ}
    (pairs : P → Fin n × Fin n) (hpairs : ∀ p, (pairs p).1 ≠ (pairs p).2)
    (M : Fin n → Set X) (u : Fin n → X → ℝ × ℝ) (c : X → ℝ × ℝ)
    (x : Fin n → X → ℝ) (χ : X → ℝ)
    (hu : ∀ i, Measurable (u i)) (hc : Measurable c)
    (hx : ∀ i, Measurable (x i)) (hχ : Measurable χ)
    (hu2 : ∀ i, MemLp (u i) 2 (μ.restrict (M i))) (hc2 : MemLp c 2 μ)
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (hδh : δ < h / 4)
    (hχ0 : ∀ z, 0 ≤ χ z) (hχ1 : ∀ z, χ z ≤ 1) :
    Integrable (maskedStaircaseCost μ pairs M u c x χ h δ)
        (Measure.pi (fun _ : Fin n => shiftLaw h)) ∧
      (∫ θ, maskedStaircaseCost μ pairs M u c x χ h δ θ
        ∂Measure.pi (fun _ : Fin n => shiftLaw h)) ≤
        (∑ p, ∫ z in M (pairs p).1 ∩ M (pairs p).2,
          |planarWedge (u (pairs p).1 z) (u (pairs p).2 z)| ∂μ) +
          h * (∑ p, ∫ z in M (pairs p).1 ∩ M (pairs p).2,
            |planarWedge (u (pairs p).1 z) (c z)| +
              |planarWedge (c z) (u (pairs p).2 z)| ∂μ) := by
  let ν : P → Measure X := fun p => μ.restrict (M (pairs p).1 ∩ M (pairs p).2)
  have hui p : MemLp (u (pairs p).1) 2 (ν p) :=
    (hu2 _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have huj p : MemLp (u (pairs p).2) 2 (ν p) :=
    (hu2 _).mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  have hci p : MemLp c 2 (ν p) := hc2.mono_measure Measure.restrict_le_self
  have hbase p := integrable_abs_planarWedge_of_memLp (hui p) (huj p)
  have herr p := (integrable_abs_planarWedge_of_memLp (hui p) (hci p)).add
    (integrable_abs_planarWedge_of_memLp (hci p) (huj p))
  have hb p := (hbase p).add ((herr p).const_mul h)
  have hi p := integrable_staircasePairCost u c x χ hu hc hx hχ
    hh hδ hδh hχ0 hχ1 (hpairs p) (hb p)
  refine ⟨integrable_finsetSum _ (fun p _ => hi p), ?_⟩
  unfold maskedStaircaseCost
  rw [integral_finsetSum _ (fun p _ => hi p)]
  calc
    _ ≤ ∑ p, ∫ z, |planarWedge (u (pairs p).1 z) (u (pairs p).2 z)| +
        h * (|planarWedge (u (pairs p).1 z) (c z)| +
          |planarWedge (c z) (u (pairs p).2 z)|) ∂ν p := by
      apply Finset.sum_le_sum
      intro p _
      exact expected_integrated_grid_pair_wedge_le (hpairs p)
        (u (pairs p).1) (u (pairs p).2) c (x (pairs p).1) (x (pairs p).2) χ
        hh hδ hδh hχ0 hχ1
        (integrable_staircase_pair_density _ _ _ _ _ _
          (hu _) (hu _) hc (hx _) (hx _) hχ hh hδ hδh hχ0 hχ1 (hb p)) (hb p)
    _ = (∑ p, ((∫ z, |planarWedge (u (pairs p).1 z) (u (pairs p).2 z)| ∂ν p) +
        h * (∫ z, |planarWedge (u (pairs p).1 z) (c z)| +
          |planarWedge (c z) (u (pairs p).2 z)| ∂ν p))) := by
      apply Finset.sum_congr rfl
      intro p _
      exact (integral_add (hbase p) ((herr p).const_mul h)).trans
        (congrArg (fun t => (∫ z, |planarWedge (u (pairs p).1 z) (u (pairs p).2 z)| ∂ν p) + t)
          (integral_const_mul h _))
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleCutoffFillings ===
section
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem eventually_fill_actual_circle_cutoff
    {I L : Type*} [Fintype I] [Fintype L]
    (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (hdisj : Pairwise (Disjoint on fun i => closure (D i)))
    (hfrontc : ∀ i, IsCompact (frontier (D i)))
    (hfrontconn : ∀ i, IsConnected (frontier (D i)))
    {G : Set (ℝ × ℝ)}
    (f : L → (ℝ × ℝ) → UnitAddCircle) (hf : ∀ l, SmoothCircleOn (f l) G)
    (χ : (ℝ × ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (O : I → Set (ℝ × ℝ)) (hO : ∀ i, IsOpen (O i))
    (hDO : ∀ i, frontier (D i) ⊆ O i)
    (hχone : ∀ i x, x ∈ O i → χ x = 1)
    (u : I → L → (ℝ × ℝ) → ℝ) (hu : ∀ i l, ContDiffOn ℝ ∞ (u i l) (O i))
    (hproj : ∀ i l x, x ∈ O i → (u i l x : UnitAddCircle) = f l x)
    (N : ℕ) (active : I → L) (θ : L → ℝ)
    (havoid : ∀ i l, l ≠ active i →
      Disjoint (u i l '' frontier (D i)) (shiftedLattice (reciprocalGridStep N) (θ l))) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ F : L → (ℝ × ℝ) → UnitAddCircle,
      IsFilledCircleFamily D (G ∪ ⋃ i, D i)
        (fun l => circleCutoff (f l) χ (shiftedStaircase (reciprocalGridStep N) δ (θ l))) F := by
  apply eventually_exists_filled_circle_coordinates D hD hdisj hfrontc hfrontconn
    O hO hDO u hu active (reciprocalGridStep_pos N) θ havoid
  · intro δ hδ hδh l z hz a ha
    have hzG : z ∈ G := hz.1.resolve_right hz.2
    exact smoothCircleOn_reciprocal_cutoff (hf l) χ hχ N hδ hδh (θ l) z hzG a ha
  · intro δ i l x hx
    have hP (r : ℝ) : shiftedStaircase (reciprocalGridStep N) δ (θ l) (r + 1) =
        shiftedStaircase (reciprocalGridStep N) δ (θ l) r + 1 := by
      simpa only [reciprocalGridStep, Nat.cast_succ] using
        shiftedStaircase_add_one (Nat.succ_pos N) δ (θ l) r
    have heq := circleCutoff_eq_lift (f l) χ hP (hproj i l x hx)
    exact (congrArg ((↑) : ℝ → UnitAddCircle)
      (cutoffStaircase_of_one (u := u i l)
        (P := shiftedStaircase (reciprocalGridStep N) δ (θ l)) (hχone i x hx))).symm.trans heq.symm
theorem IsFilledCircleFamily.eventuallyEq_original_on_core
    {I L : Type*} [Fintype I] [Fintype L]
    {D : I → Set (ℝ × ℝ)} {Ω K : Set (ℝ × ℝ)}
    (hD : ∀ i, IsOpen (D i)) (hKD : ∀ x ∈ K, ∀ i, x ∉ D i)
    (f : L → (ℝ × ℝ) → UnitAddCircle) (χ : (ℝ × ℝ) → ℝ)
    (P : L → ℝ → ℝ) (hχzero : ∀ᶠ x in 𝓝ˢ K, χ x = 0)
    {F : L → (ℝ × ℝ) → UnitAddCircle}
    (hF : IsFilledCircleFamily D Ω (fun l => circleCutoff (f l) χ (P l)) F) :
    ∀ᶠ x in 𝓝ˢ K, ∀ l, F l x = f l x := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  have hzero := hχzero.filter_mono (nhds_le_nhdsSet hx)
  apply eventually_all.mpr
  intro l
  filter_upwards [hF.eventuallyEq_outside hD (hKD x hx) l, hzero] with y hy hχy
  exact hy.trans (circleCutoff_eq_of_zero (f l) χ (P l) hχy)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedCircleFillings ===
section
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def IsMaskedFilledCircleFamily {I : Type*} {n : ℕ}
    (D : I → Set (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (M : Fin n → Set (ℝ × ℝ))
    (v F : Fin n → (ℝ × ℝ) → UnitAddCircle) : Prop :=
  (∀ l, SmoothCircleOn (F l) (Ω ∩ interior (M l))) ∧
    IsFilledCircleFamily D ∅ v F
theorem eventually_exists_masked_filled_circle_coordinates
    {I : Type*} [Fintype I] {n : ℕ}
    (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (hdisj : Pairwise (Disjoint on fun i => closure (D i)))
    (hfrontc : ∀ i, IsCompact (frontier (D i)))
    (hfrontconn : ∀ i, IsConnected (frontier (D i)))
    (O : I → Set (ℝ × ℝ)) (hO : ∀ i, IsOpen (O i))
    (hDO : ∀ i, frontier (D i) ⊆ O i)
    (u : I → Fin n → (ℝ × ℝ) → ℝ)
    (hu : ∀ i l, ContDiffOn ℝ ∞ (u i l) (O i))
    (active : I → Fin n) {h : ℝ} (hh : 0 < h) (θ : Fin n → ℝ)
    (havoid : ∀ i l, l ≠ active i →
      Disjoint (u i l '' frontier (D i)) (shiftedLattice h (θ l)))
    (v : ℝ → Fin n → (ℝ × ℝ) → UnitAddCircle)
    (Ω : Set (ℝ × ℝ)) (M : Fin n → Set (ℝ × ℝ))
    (hv : ∀ δ, 0 < δ → δ < h / 4 → ∀ l,
      SmoothCircleOn (v δ l) ((Ω ∩ interior (M l)) \ ⋃ i, D i))
    (hbranch : ∀ δ i l x, x ∈ O i →
      (shiftedStaircase h δ (θ l) (u i l x) : UnitAddCircle) = v δ l x) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ F : Fin n → (ℝ × ℝ) → UnitAddCircle,
      IsMaskedFilledCircleFamily D Ω M (v δ) F := by
  classical
  have hlocal := eventually_exists_rank_one_collar_families D hfrontc hfrontconn
    O hO hDO u hu active hh θ havoid
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < h / 4 :=
    (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (by positivity : (0 : ℝ) < h / 4)).filter_mono nhdsWithin_le_nhds)
  filter_upwards [hlocal, hsmall] with δ hδ hδsmall
  obtain ⟨g, hg, hagree, hzero⟩ := hδ
  have hpair : Pairwise (Disjoint on D) := fun i j hij =>
    (hdisj hij).mono subset_closure subset_closure
  have hproj (i : I) : ∀ᶠ x in 𝓝ˢ (frontier (D i)), ∀ l,
      (g i l x : UnitAddCircle) = v δ l x := by
    filter_upwards [hagree i, (hO i).mem_nhdsSet.mpr (hDO i)] with x hx hxO l
    exact (congrArg ((↑) : ℝ → UnitAddCircle) (hx l)).trans (hbranch δ i l x hxO)
  have hagreeAt (i : I) (x : ℝ × ℝ) (hx : x ∈ frontier (D i)) (l : Fin n) :
      (fun y => (g i l y : UnitAddCircle)) =ᶠ[𝓝 x] v δ l :=
    ((hproj i).filter_mono (nhds_le_nhdsSet hx)).mono (fun _ hy => hy l)
  let F : Fin n → (ℝ × ℝ) → UnitAddCircle := fun l =>
    patchOpenRegions D (fun i x => (g i l x : UnitAddCircle)) (v δ l)
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact smoothCircleOn_patchOpenRegions D hD hpair (v δ l) (hv δ hδsmall.1 hδsmall.2 l)
      (fun i => g i l) (fun i => hg i l) (fun i x hx => hagreeAt i x hx.2 l)
  · intro l x hx
    exact False.elim hx
  · intro l x hx
    exact patchOpenRegions_eq_of_notMem D (fun i x => (g i l x : UnitAddCircle)) (v δ l) hx
  · intro i
    apply eventually_nhdsSet_iff_forall.mpr
    intro x hx
    have houtside : ∀ j, x ∉ D j := by
      intro j hxj
      by_cases hji : j = i
      · subst j
        rw [(hD i).frontier_eq] at hx
        exact hx.2 hxj
      · exact Set.disjoint_left.mp (hdisj hji) (subset_closure hxj) (frontier_subset_closure hx)
    apply eventually_all.mpr
    intro l
    exact patchOpenRegions_eventuallyEq_outside D (fun i x => (g i l x : UnitAddCircle))
      (v δ l) hD houtside (fun j hj => hagreeAt j x hj l)
  · intro i l m hlm x hx
    exact circle_patch_wedges_eq_zero_inside D hD hpair (v δ) g hg
      (fun i l m hlm x _ => hzero i l m hlm x) hx l m hlm
theorem eventually_fill_actual_masked_circle_cutoff
    {I : Type*} [Fintype I] {n : ℕ}
    (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    (hdisj : Pairwise (Disjoint on fun i => closure (D i)))
    (hfrontc : ∀ i, IsCompact (frontier (D i)))
    (hfrontconn : ∀ i, IsConnected (frontier (D i)))
    {G : Set (ℝ × ℝ)} (M : Fin n → Set (ℝ × ℝ))
    (f : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (hf : ∀ l, SmoothCircleOn (f l) (G ∩ interior (M l)))
    (χ : (ℝ × ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (O : I → Set (ℝ × ℝ)) (hO : ∀ i, IsOpen (O i))
    (hDO : ∀ i, frontier (D i) ⊆ O i)
    (hχone : ∀ i x, x ∈ O i → χ x = 1)
    (u : I → Fin n → (ℝ × ℝ) → ℝ) (hu : ∀ i l, ContDiffOn ℝ ∞ (u i l) (O i))
    (hproj : ∀ i l x, x ∈ O i → (u i l x : UnitAddCircle) = f l x)
    (N : ℕ) (active : I → Fin n) (θ : Fin n → ℝ)
    (havoid : ∀ i l, l ≠ active i →
      Disjoint (u i l '' frontier (D i)) (shiftedLattice (reciprocalGridStep N) (θ l))) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ F : Fin n → (ℝ × ℝ) → UnitAddCircle,
      IsMaskedFilledCircleFamily D (G ∪ ⋃ i, D i) M
        (fun l => circleCutoff (f l) χ (shiftedStaircase (reciprocalGridStep N) δ (θ l))) F := by
  apply eventually_exists_masked_filled_circle_coordinates D hD hdisj hfrontc hfrontconn
    O hO hDO u hu active (reciprocalGridStep_pos N) θ havoid
  · intro δ hδ hδh l z hz a ha
    have hzG : z ∈ G := hz.1.1.resolve_right hz.2
    exact smoothCircleOn_reciprocal_cutoff (hf l) χ hχ N hδ hδh (θ l) z ⟨hzG, hz.1.2⟩ a ha
  · intro δ i l x hx
    have hP (r : ℝ) : shiftedStaircase (reciprocalGridStep N) δ (θ l) (r + 1) =
        shiftedStaircase (reciprocalGridStep N) δ (θ l) r + 1 := by
      simpa only [reciprocalGridStep, Nat.cast_succ] using
        shiftedStaircase_add_one (Nat.succ_pos N) δ (θ l) r
    have heq := circleCutoff_eq_lift (f l) χ hP (hproj i l x hx)
    exact (congrArg ((↑) : ℝ → UnitAddCircle)
      (cutoffStaircase_of_one (u := u i l)
        (P := shiftedStaircase (reciprocalGridStep N) δ (θ l)) (hχone i x hx))).symm.trans heq.symm
theorem IsMaskedFilledCircleFamily.masked_wedges_eq_zero
    {I : Type*} {n : ℕ} {D : I → Set (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    {M : Fin n → Set (ℝ × ℝ)} {v F : Fin n → (ℝ × ℝ) → UnitAddCircle}
    (hF : IsMaskedFilledCircleFamily D Ω M v F) {i : I} {z : ℝ × ℝ} (hz : z ∈ D i) :
    maskedCircleWedges M F z = 0 := by
  unfold maskedCircleWedges
  apply Finset.sum_eq_zero
  intro p _
  rw [abs_wedge_indicators]
  by_cases hm : z ∈ M (upperPair p).1 ∩ M (upperPair p).2
  · rw [indicator_of_mem hm, hF.2.2.2.2 i _ _ (upperPair_ne p) z hz, abs_zero]
  · rw [indicator_of_notMem hm]
theorem IsMaskedFilledCircleFamily.masked_wedges_eq_outside
    {I : Type*} [Fintype I] {n : ℕ} {D : I → Set (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    {M : Fin n → Set (ℝ × ℝ)} {v F : Fin n → (ℝ × ℝ) → UnitAddCircle}
    (hF : IsMaskedFilledCircleFamily D Ω M v F) (hD : ∀ i, IsOpen (D i))
    {z : ℝ × ℝ} (hz : ∀ i, z ∉ D i) : maskedCircleWedges M F z = maskedCircleWedges M v z := by
  have hgrad (l : Fin n) := circleGradient_congr_of_eventuallyEq (hF.2.eventuallyEq_outside hD hz l)
  unfold maskedCircleWedges
  apply Finset.sum_congr rfl
  intro p _
  rw [abs_wedge_indicators, abs_wedge_indicators]
  by_cases hm : z ∈ M (upperPair p).1 ∩ M (upperPair p).2
  · simp only [indicator_of_mem hm, hgrad]
  · simp only [indicator_of_notMem hm]
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.TerminalOscillation ===
section
open Set
namespace CircleDomainRigidity.FiniteTransfer
theorem sqrt_sum_terminal_excess_sq_le {I : Type*} (S : Finset I)
    (A a : I → ℝ) {h : ℝ} (hh : 0 ≤ h)
    (hA : ∀ s ∈ S, A s ≤ a s + 4 * h) :
    Real.sqrt (∑ s ∈ S, max (A s - a s) 0 ^ 2) ≤
      4 * h * Real.sqrt (S.card : ℝ) := by
  have hsum : (∑ s ∈ S, max (A s - a s) 0 ^ 2) ≤ (S.card : ℝ) * (4 * h) ^ 2 := by
    calc
      _ ≤ ∑ _s ∈ S, (4 * h) ^ 2 := by
        apply Finset.sum_le_sum
        intro s hs
        have hb : max (A s - a s) 0 ≤ 4 * h :=
          max_le (by linarith [hA s hs]) (by positivity)
        exact pow_le_pow_left₀ (le_max_right _ _) hb 2
      _ = _ := by simp [nsmul_eq_mul]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  calc
    _ ≤ (S.card : ℝ) * (4 * h) ^ 2 := hsum
    _ = (4 * h * Real.sqrt (S.card : ℝ)) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg S.card)]
      ring
theorem sqrt_sum_terminal_excess_sq_lt {I : Type*} (S T : Finset I)
    (hST : S ⊆ T) (A a : I → ℝ) {h η : ℝ} (hh : 0 ≤ h)
    (hA : ∀ s ∈ S, A s ≤ a s + 4 * h)
    (hsmall : h * Real.sqrt (T.card : ℝ) < η) :
    Real.sqrt (∑ s ∈ S, max (A s - a s) 0 ^ 2) < 4 * η := by
  have hcard : (S.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card hST
  have hle := (sqrt_sum_terminal_excess_sq_le S A a hh hA).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcard) (by positivity))
  have hlt : 4 * h * Real.sqrt (T.card : ℝ) < 4 * η := by nlinarith [hsmall]
  exact hle.trans_lt hlt
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleTerminalBranches ===
section
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem IsFilledCircleFamily.eventuallyEq_near_set
    {I L : Type*} [Fintype I] [Fintype L] {D : I → Set (ℝ × ℝ)} {Ω A : Set (ℝ × ℝ)}
    {v F : L → (ℝ × ℝ) → UnitAddCircle} (hF : IsFilledCircleFamily D Ω v F)
    (hD : ∀ i, IsOpen (D i)) (hA : ∀ x ∈ A, ∀ i, x ∉ D i) :
    ∀ᶠ x in 𝓝ˢ A, ∀ l, F l x = v l x := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro x hx
  exact eventually_all.mpr (fun l => hF.eventuallyEq_outside hD (hA x hx) l)
theorem terminal_staircase_is_actual_branch
    {I : Type*} [Fintype I]
    {D : I → Set (ℝ × ℝ)} (hD : ∀ i, IsOpen (D i))
    {Ω A O : Set (ℝ × ℝ)} (hO : IsOpen O) (hAO : A ⊆ O)
    (hA : ∀ x ∈ A, ∀ i, x ∉ D i)
    (f F : (ℝ × ℝ) → UnitAddCircle) (u χ : (ℝ × ℝ) → ℝ)
    (hu : ContDiffOn ℝ ∞ u O)
    (hproj : ∀ x ∈ O, (u x : UnitAddCircle) = f x)
    (hχone : ∀ x ∈ O, χ x = 1)
    (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδh : δ < reciprocalGridStep N / 4) (θ : ℝ)
    (hF : IsFilledCircleFamily D Ω
      (fun _ : Unit => circleCutoff f χ (shiftedStaircase (reciprocalGridStep N) δ θ))
      (fun _ => F)) :
    ContDiffOn ℝ ∞ (fun x => shiftedStaircase (reciprocalGridStep N) δ θ (u x)) O ∧
      ∀ᶠ x in 𝓝ˢ A, (shiftedStaircase (reciprocalGridStep N) δ θ (u x) : UnitAddCircle) = F x := by
  have hP (r : ℝ) : shiftedStaircase (reciprocalGridStep N) δ θ (r + 1) =
      shiftedStaircase (reciprocalGridStep N) δ θ r + 1 := by
    simpa only [reciprocalGridStep, Nat.cast_succ] using
      shiftedStaircase_add_one (Nat.succ_pos N) δ θ r
  refine ⟨(contDiff_shiftedStaircase (reciprocalGridStep_pos N) hδ hδh θ).comp_contDiffOn hu, ?_⟩
  filter_upwards [hF.eventuallyEq_near_set hD hA, hO.mem_nhdsSet.mpr hAO] with x hx hxO
  have heq := circleCutoff_eq_lift f χ hP (hproj x hxO)
  have hc := cutoffStaircase_of_one (u := u)
    (P := shiftedStaircase (reciprocalGridStep N) δ θ) (hχone x hxO)
  exact (congrArg ((↑) : ℝ → UnitAddCircle) hc).symm.trans (heq.symm.trans (hx ()).symm)
theorem staircase_branch_diameter_le
    {A : Set (ℝ × ℝ)} (u : (ℝ × ℝ) → ℝ) (P : ℝ → ℝ) {a h : ℝ}
    (hbound : 0 ≤ a + 4 * h)
    (hosc : ∀ x ∈ A, ∀ y ∈ A, |P (u x) - P (u y)| ≤ a + 4 * h) :
    Metric.diam ((fun x => P (u x)) '' A) ≤ a + 4 * h := by
  apply Metric.diam_le_of_forall_dist_le hbound
  rintro x ⟨p, hp, rfl⟩ y ⟨q, hq, rfl⟩
  simpa only [Real.dist_eq] using hosc p hp q hq
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskedTerminalBranches ===
section
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem terminal_staircase_is_actual_masked_branch
    {J : Type*} [Fintype J] {n : ℕ}
    {D : J → Set (ℝ × ℝ)} (hD : ∀ j, IsOpen (D j))
    {Ω A O : Set (ℝ × ℝ)} (hO : IsOpen O) (hAO : A ⊆ O)
    (hA : ∀ x ∈ A, ∀ j, x ∉ D j)
    (M : Fin n → Set (ℝ × ℝ)) (f F : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (χ u : (ℝ × ℝ) → ℝ) (l : Fin n)
    (hu : ContDiffOn ℝ ∞ u O) (hproj : ∀ x ∈ O, (u x : UnitAddCircle) = f l x)
    (hχone : ∀ x ∈ O, χ x = 1)
    (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδh : δ < reciprocalGridStep N / 4) (θ : Fin n → ℝ)
    (hF : IsMaskedFilledCircleFamily D Ω M (circleCutoffFamily f χ N δ θ) F) :
    ContDiffOn ℝ ∞ (fun x => shiftedStaircase (reciprocalGridStep N) δ (θ l) (u x)) O ∧
      ∀ᶠ x in 𝓝ˢ A, (shiftedStaircase (reciprocalGridStep N) δ (θ l) (u x) : UnitAddCircle) = F l x := by
  have hP (r : ℝ) : shiftedStaircase (reciprocalGridStep N) δ (θ l) (r + 1) =
      shiftedStaircase (reciprocalGridStep N) δ (θ l) r + 1 := by
    simpa only [reciprocalGridStep, Nat.cast_succ] using
      shiftedStaircase_add_one (Nat.succ_pos N) δ (θ l) r
  refine ⟨(contDiff_shiftedStaircase (reciprocalGridStep_pos N) hδ hδh (θ l)).comp_contDiffOn hu, ?_⟩
  filter_upwards [hF.2.eventuallyEq_near_set hD hA, hO.mem_nhdsSet.mpr hAO] with x hx hxO
  have heq := circleCutoff_eq_lift (f l) χ hP (hproj x hxO)
  have hc := cutoffStaircase_of_one (u := u)
    (P := shiftedStaircase (reciprocalGridStep N) δ (θ l)) (hχone x hxO)
  exact (congrArg ((↑) : ℝ → UnitAddCircle) hc).symm.trans (heq.symm.trans (hx l).symm)
theorem actual_masked_terminal_branches_of_staircase_bound
    {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}
    {D : J → Set (ℝ × ℝ)} (hD : ∀ j, IsOpen (D j))
    {Ω : Set (ℝ × ℝ)} (A O : I → Set (ℝ × ℝ)) (hO : ∀ i, IsOpen (O i))
    (hAO : ∀ i, A i ⊆ O i) (hAD : ∀ i x, x ∈ A i → ∀ j, x ∉ D j)
    (M : Fin n → Set (ℝ × ℝ)) (f F : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (χ : (ℝ × ℝ) → ℝ) (u : I → Fin n → (ℝ × ℝ) → ℝ)
    (S : Fin n → Finset I) (a : I → Fin n → ℝ)
    (hu : ∀ l i, i ∈ S l → ContDiffOn ℝ ∞ (u i l) (O i))
    (hproj : ∀ l i, i ∈ S l → ∀ x ∈ O i, (u i l x : UnitAddCircle) = f l x)
    (hχone : ∀ i x, x ∈ O i → χ x = 1)
    (N : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hδh : δ < reciprocalGridStep N / 4) (θ : Fin n → ℝ)
    (hF : IsMaskedFilledCircleFamily D Ω M (circleCutoffFamily f χ N δ θ) F)
    (ha : ∀ l i, i ∈ S l → 0 ≤ a i l)
    (hbound : ∀ l i, i ∈ S l → ∀ x ∈ A i, ∀ y ∈ A i,
      |shiftedStaircase (reciprocalGridStep N) δ (θ l) (u i l x) -
        shiftedStaircase (reciprocalGridStep N) δ (θ l) (u i l y)| ≤
          a i l + 4 * reciprocalGridStep N)
    (hsmall : reciprocalGridStep N * Real.sqrt (Fintype.card I : ℝ) < η) :
    ∃ w : I → Fin n → (ℝ × ℝ) → ℝ,
      (∀ l i, i ∈ S l → ContDiffOn ℝ ∞ (w i l) (O i) ∧
        ∀ᶠ x in 𝓝ˢ (A i), (w i l x : UnitAddCircle) = F l x) ∧
      ∀ l, Real.sqrt (∑ i ∈ S l, max (Metric.diam (w i l '' A i) - a i l) 0 ^ 2) < 4 * η := by
  classical
  let w : I → Fin n → (ℝ × ℝ) → ℝ := fun i l x =>
    shiftedStaircase (reciprocalGridStep N) δ (θ l) (u i l x)
  refine ⟨w, ?_, ?_⟩
  · intro l i hi
    exact terminal_staircase_is_actual_masked_branch hD (hO i) (hAO i) (hAD i)
      M f F χ (u i l) l (hu l i hi) (hproj l i hi) (hχone i) N hδ hδh θ hF
  · intro l
    have hd (i : I) (hi : i ∈ S l) : Metric.diam (w i l '' A i) ≤ a i l + 4 * reciprocalGridStep N :=
      staircase_branch_diameter_le (u i l) (shiftedStaircase (reciprocalGridStep N) δ (θ l))
        (by positivity [ha l i hi, reciprocalGridStep_pos N]) (hbound l i hi)
    exact sqrt_sum_terminal_excess_sq_lt (S l) Finset.univ (Finset.subset_univ _)
      (fun i => Metric.diam (w i l '' A i)) (fun i => a i l)
      (le_of_lt (reciprocalGridStep_pos N)) hd
      (by simpa only [Finset.card_univ] using hsmall)
theorem actual_masked_terminal_branches_and_excess
    {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}
    {D : J → Set (ℝ × ℝ)} (hD : ∀ j, IsOpen (D j))
    {Ω : Set (ℝ × ℝ)} (A O : I → Set (ℝ × ℝ)) (hO : ∀ i, IsOpen (O i))
    (hAO : ∀ i, A i ⊆ O i) (hAD : ∀ i x, x ∈ A i → ∀ j, x ∉ D j)
    (M : Fin n → Set (ℝ × ℝ)) (f F : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (χ : (ℝ × ℝ) → ℝ) (u : I → Fin n → (ℝ × ℝ) → ℝ)
    (S : Fin n → Finset I) (a : I → Fin n → ℝ)
    (hu : ∀ l i, i ∈ S l → ContDiffOn ℝ ∞ (u i l) (O i))
    (hproj : ∀ l i, i ∈ S l → ∀ x ∈ O i, (u i l x : UnitAddCircle) = f l x)
    (hχone : ∀ i x, x ∈ O i → χ x = 1)
    (N : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hδh : δ < reciprocalGridStep N / 4) (θ : Fin n → ℝ)
    (hF : IsMaskedFilledCircleFamily D Ω M (circleCutoffFamily f χ N δ θ) F)
    (ha : ∀ l i, i ∈ S l → 0 ≤ a i l)
    (hbound : ∀ l i, i ∈ S l → ∀ x ∈ A i, ∀ y ∈ A i,
      |u i l x - u i l y| ≤ a i l + 2 * reciprocalGridStep N)
    (hsmall : reciprocalGridStep N * Real.sqrt (Fintype.card I : ℝ) < η) :
    ∃ w : I → Fin n → (ℝ × ℝ) → ℝ,
      (∀ l i, i ∈ S l → ContDiffOn ℝ ∞ (w i l) (O i) ∧
        ∀ᶠ x in 𝓝ˢ (A i), (w i l x : UnitAddCircle) = F l x) ∧
      ∀ l, Real.sqrt (∑ i ∈ S l, max (Metric.diam (w i l '' A i) - a i l) 0 ^ 2) < 4 * η := by
  classical
  let w : I → Fin n → (ℝ × ℝ) → ℝ := fun i l x =>
    shiftedStaircase (reciprocalGridStep N) δ (θ l) (u i l x)
  refine ⟨w, ?_, ?_⟩
  · intro l i hi
    exact terminal_staircase_is_actual_masked_branch hD (hO i) (hAO i) (hAD i)
      M f F χ (u i l) l (hu l i hi) (hproj l i hi) (hχone i) N hδ hδh θ hF
  · intro l
    have hd (i : I) (hi : i ∈ S l) : Metric.diam (w i l '' A i) ≤ a i l + 4 * reciprocalGridStep N := by
      apply staircase_branch_diameter_le (u i l)
        (shiftedStaircase (reciprocalGridStep N) δ (θ l))
        (by positivity [ha l i hi, reciprocalGridStep_pos N])
      intro x hx y hy
      have hpx := abs_le.mp (abs_shiftedStaircase_sub_le (reciprocalGridStep_pos N) δ (θ l) (u i l x))
      have hpy := abs_le.mp (abs_shiftedStaircase_sub_le (reciprocalGridStep_pos N) δ (θ l) (u i l y))
      have hxy := abs_le.mp (hbound l i hi x hx y hy)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact sqrt_sum_terminal_excess_sq_lt (S l) Finset.univ (Finset.subset_univ _)
      (fun i => Metric.diam (w i l '' A i)) (fun i => a i l)
      (le_of_lt (reciprocalGridStep_pos N)) hd
      (by simpa only [Finset.card_univ] using hsmall)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.FiniteTransferEnergy ===
section
open Set Filter MeasureTheory Finset
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_filled_spherical_transfer_at_good_width
    {I : Type*} [Fintype I] {n : ℕ}
    (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    {Ω Q G K : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsCompact Q) (hQΩ : Q ⊆ Ω)
    (hG : MeasurableSet G) (hK : IsClosed K) (hKG : K ⊆ G)
    (hcover : Q ⊆ G ∪ ⋃ i, D i) (hKD : ∀ x ∈ K, ∀ i, x ∉ D i)
    (v : ℝ → Fin n → (ℝ × ℝ) → ℝ) (u : Fin n → (ℝ × ℝ) → ℝ)
    (hu : ∀ i, MemLp (planarGradient (u i)) 2 (volume.restrict G))
    (hretain : ∀ δ, ∀ᶠ x in 𝓝ˢ K, ∀ i, v δ i x = u i x)
    {h : ℝ} (hh : 0 < h)
    (hfill : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ F : Fin n → (ℝ × ℝ) → ℝ,
      IsFilledCoordinateFamily D Ω (v δ) F)
    (hvi : ∀ k, IntegrableOn
      (fun z => 2 * coordinateWedges (natCoordinateFamily (v (staircaseWidth h k))) n z) (G \ K))
    {ε : ℝ} (hgood : ∃ᶠ k in atTop,
      (∫ z in G \ K, 2 * coordinateWedges (natCoordinateFamily (v (staircaseWidth h k))) n z) < ε)
    (k₀ : ℕ) :
    ∃ (k : ℕ) (F : Fin n → (ℝ × ℝ) → ℝ) (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric),
      k₀ ≤ k ∧ IsFilledCoordinateFamily D Ω (v (staircaseWidth h k)) F ∧
      (∀ᶠ z in 𝓝ˢ K, ∀ i, F i z = u i z) ∧
      0 < R ∧ ContDiff ℝ ∞ g ∧ (∀ z, (g z).PosDef) ∧
      (∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) ∧
      (∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) ∧
      (∑ i ∈ range n, ∫ z in Q \ K, gradientEnergy (natCoordinateFamily F i) g z) < ε ∧
      ∀ (i : ℕ), i < n → ∀ (E : Set (ℝ × ℝ)), MeasurableSet E → E ⊆ K →
        (∫ z in Q \ E, gradientEnergy (natCoordinateFamily F i) g z) <
          (∫ z in G \ E, gradientEnergy (natCoordinateFamily u i)
            (fun z => sphericalMetricFactor z • 1) z) + ε := by
  obtain ⟨k, F, hk, hcost, hF⟩ :=
    exists_good_width_filled_coordinates D Ω v hh hfill _ hgood k₀
  obtain ⟨R, g, hR, hg, hPD, hmetric, hfar, henergy⟩ :=
    hF.exists_spherical_metric_of_original_cost hD hΩ hQ hQΩ hK hG hcover (hvi k) hcost
  have hFcore : ∀ᶠ z in 𝓝ˢ K, ∀ i, F i z = u i z := by
    filter_upwards [hF.eventuallyEq_near_set hD hKD, hretain (staircaseWidth h k)] with z hz hvz i
    exact (hz i).trans (hvz i)
  have hFs := contDiffOn_natCoordinateFamily hF.1
  refine ⟨k, F, R, g, hk, hF, hFcore, hR, hg, hPD, hmetric, hfar, ?_, ?_⟩
  · rw [← integral_coordinateGram_eq_sum hΩ hQ hQΩ _ hFs n hg.continuous hPD]
    exact henergy
  · intro i hi E hE hEK
    apply localized_coordinate_energy_lt hΩ hQ hQΩ hG hK (fun _ hz => hKG hz.2)
      (natCoordinateFamily F) (natCoordinateFamily u) hFs ?_ ?_
      hg.continuous hPD hmetric henergy hi hE hEK
    · intro j hj
      simpa only [IntegrableOn, natCoordinateFamily, dif_pos hj] using
        integrable_gradientEnergy_spherical_of_memLp (hu ⟨j, hj⟩)
    · filter_upwards [hFcore] with z hz j hj
      simpa only [natCoordinateFamily, dif_pos hj] using hz ⟨j, hj⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.CofiniteTransfer ===
section
open Set Filter MeasureTheory Finset
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem gradientEnergy_eq_spherical_on_core
    {K : Set (ℝ × ℝ)} {f u : (ℝ × ℝ) → ℝ}
    (hretain : f =ᶠ[𝓝ˢ K] u) {g : (ℝ × ℝ) → PlanarMetric}
    (hmetric : ∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1)
    {z : ℝ × ℝ} (hz : z ∈ K) :
    gradientEnergy f g z = gradientEnergy u (fun z => sphericalMetricFactor z • 1) z := by
  have heq := (hretain.filter_mono (nhds_le_nhdsSet hz)).fderiv_eq (𝕜 := ℝ)
  simp only [gradientEnergy, planarGradient, heq, hmetric.self_of_nhdsSet z hz]
theorem integrableOn_gradientEnergy_with_cofinite_core
    {Ω Q G K : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsClosed Q) (hQΩ : Q ⊆ Ω)
    (hK : IsClosed K) (hKc : IsCompact (closure Kᶜ)) (hKG : K ⊆ G)
    {f u : (ℝ × ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (hu : IntegrableOn (gradientEnergy u (fun z => sphericalMetricFactor z • 1)) G)
    (hretain : f =ᶠ[𝓝ˢ K] u) {g : (ℝ × ℝ) → PlanarMetric}
    (hg : Continuous g) (hPD : ∀ z, (g z).PosDef)
    (hmetric : ∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) :
    IntegrableOn (gradientEnergy f g) Q := by
  obtain ⟨R, _, hQc, htail⟩ := exists_compact_tail_piece hQ hKc
  have ht : IntegrableOn (gradientEnergy f g) (Q \ K) := by
    rw [htail]
    exact (integrableOn_gradientEnergy hΩ hQc (fun z hz => hQΩ hz.1) hf hg hPD).mono_set sdiff_subset
  have hc : IntegrableOn (gradientEnergy f g) (Q ∩ K) := by
    apply (hu.mono_set (fun z hz => hKG hz.2)).congr
    filter_upwards [ae_restrict_mem (hQ.measurableSet.inter hK.measurableSet)] with z hz
    exact (gradientEnergy_eq_spherical_on_core hretain hmetric hz.2).symm
  simpa only [inter_union_sdiff] using hc.union ht
theorem localized_coordinate_energy_lt_with_cofinite_core
    {Ω Q G K : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsClosed Q) (hQΩ : Q ⊆ Ω)
    (hG : MeasurableSet G) (hK : IsClosed K) (hKc : IsCompact (closure Kᶜ)) (hKG : K ⊆ G)
    (f u : ℕ → (ℝ × ℝ) → ℝ) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) Ω)
    {n : ℕ} (hu : ∀ i < n, IntegrableOn
      (gradientEnergy (u i) (fun z => sphericalMetricFactor z • 1)) G)
    (hretain : ∀ᶠ z in 𝓝ˢ K, ∀ i < n, f i z = u i z)
    {g : (ℝ × ℝ) → PlanarMetric} (hg : Continuous g) (hPD : ∀ z, (g z).PosDef)
    (hmetric : ∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1)
    {ε : ℝ} (henergy : (∫ z in Q \ K, matrixEnergy (coordinateGram f n z) (g z)) < ε)
    {i : ℕ} (hi : i < n) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hEK : E ⊆ K) :
    (∫ z in Q \ E, gradientEnergy (f i) g z) <
      (∫ z in G \ E, gradientEnergy (u i) (fun z => sphericalMetricFactor z • 1) z) + ε := by
  have heq : f i =ᶠ[𝓝ˢ K] u i := hretain.mono (fun _ hz => hz i hi)
  obtain ⟨R, _, hQc, htail⟩ := exists_compact_tail_piece hQ hKc
  have hT : IntegrableOn (fun z => matrixEnergy (coordinateGram f n z) (g z)) (Q \ K) := by
    rw [htail]
    exact (integrableOn_coordinateGram_energy hΩ hQc (fun z hz => hQΩ hz.1) f hf n hg hPD).mono_set
      sdiff_subset
  apply localized_energy_lt_source hQ.measurableSet hG hK.measurableSet hE hEK
    (fun z hz => hKG hz.2)
    (integrableOn_gradientEnergy_with_cofinite_core hΩ hQ hQΩ hK hKc hKG (hf i) (hu i hi)
      heq hg hPD hmetric) (hu i hi) hT
    (fun z _ => gradientEnergy_nonneg _ (fun w => Matrix.PosDef.one.smul
      (sphericalMetricFactor_pos w)) z)
    (fun z hz => gradientEnergy_eq_spherical_on_core heq hmetric hz.2)
    (fun z _ => gradientEnergy_le_coordinateGram f hi hPD z) henergy
theorem exists_cofinite_transfer_at_good_width
    {I : Type*} [Fintype I] {n : ℕ}
    (D : I → Set (ℝ × ℝ)) (hD : ∀ i, IsOpen (D i))
    {Ω Q G K : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hQ : IsClosed Q) (hQΩ : Q ⊆ Ω)
    (hG : MeasurableSet G) (hK : IsClosed K) (hKc : IsCompact (closure Kᶜ)) (hKG : K ⊆ G)
    (hcover : Q ⊆ G ∪ ⋃ i, D i) (hKD : ∀ x ∈ K, ∀ i, x ∉ D i)
    (v : ℝ → Fin n → (ℝ × ℝ) → ℝ) (u : Fin n → (ℝ × ℝ) → ℝ)
    (hu : ∀ i, MemLp (planarGradient (u i)) 2 (volume.restrict G))
    (hretain : ∀ δ, ∀ᶠ x in 𝓝ˢ K, ∀ i, v δ i x = u i x)
    {h : ℝ} (hh : 0 < h)
    (hfill : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ F : Fin n → (ℝ × ℝ) → ℝ,
      IsFilledCoordinateFamily D Ω (v δ) F)
    (hvi : ∀ k, IntegrableOn
      (fun z => 2 * coordinateWedges (natCoordinateFamily (v (staircaseWidth h k))) n z) (G \ K))
    {ε : ℝ} (hgood : ∃ᶠ k in atTop,
      (∫ z in G \ K, 2 * coordinateWedges (natCoordinateFamily (v (staircaseWidth h k))) n z) < ε)
    (k₀ : ℕ) :
    ∃ (k : ℕ) (F : Fin n → (ℝ × ℝ) → ℝ) (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric),
      k₀ ≤ k ∧ IsFilledCoordinateFamily D Ω (v (staircaseWidth h k)) F ∧
      (∀ᶠ z in 𝓝ˢ K, ∀ i, F i z = u i z) ∧
      0 < R ∧ ContDiff ℝ ∞ g ∧ (∀ z, (g z).PosDef) ∧
      (∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) ∧
      (∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) ∧
      (∑ i ∈ range n, ∫ z in Q \ K, gradientEnergy (natCoordinateFamily F i) g z) < ε ∧
      ∀ i : ℕ, i < n → ∀ E : Set (ℝ × ℝ), MeasurableSet E → E ⊆ K →
        (∫ z in Q \ E, gradientEnergy (natCoordinateFamily F i) g z) <
          (∫ z in G \ E, gradientEnergy (natCoordinateFamily u i)
            (fun z => sphericalMetricFactor z • 1) z) + ε := by
  obtain ⟨R₀, _, hQc, htail⟩ := exists_compact_tail_piece hQ hKc
  obtain ⟨k, F, R, g, hk, hF, hcore, hR, hg, hPD, hmetric, hfar, hsum, _⟩ :=
    exists_filled_spherical_transfer_at_good_width D hD hΩ hQc (fun z hz => hQΩ hz.1)
      hG hK hKG (fun z hz => hcover hz.1) hKD v u hu hretain hh hfill hvi hgood k₀
  have hFs := contDiffOn_natCoordinateFamily hF.1
  have henergy : (∫ z in Q \ K, matrixEnergy (coordinateGram (natCoordinateFamily F) n z) (g z)) < ε := by
    rw [htail, integral_coordinateGram_eq_sum hΩ hQc (fun z hz => hQΩ hz.1) _ hFs n hg.continuous hPD]
    exact hsum
  refine ⟨k, F, R, g, hk, hF, hcore, hR, hg, hPD, hmetric, hfar, ?_, ?_⟩
  · simpa only [htail] using hsum
  · intro i hi E hE hEK
    apply localized_coordinate_energy_lt_with_cofinite_core hΩ hQ hQΩ hG hK hKc hKG
      (natCoordinateFamily F) (natCoordinateFamily u) hFs ?_ ?_
      hg.continuous hPD hmetric henergy hi hE hEK
    · intro j hj
      simpa only [IntegrableOn, natCoordinateFamily, dif_pos hj] using
        integrable_gradientEnergy_spherical_of_memLp (hu ⟨j, hj⟩)
    · filter_upwards [hcore] with z hz j hj
      simpa only [natCoordinateFamily, dif_pos hj] using hz ⟨j, hj⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.BoundaryGridAvoidance ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_reciprocal_level_of_mem_lattice
    {N : ℕ} {θ r : ℝ} (hr : r ∈ shiftedLattice (reciprocalGridStep N) θ) :
    ∃ j : Fin (N + 1), (r : UnitAddCircle) =
      ((θ + (j.val : ℝ) * reciprocalGridStep N : ℝ) : UnitAddCircle) := by
  obtain ⟨k, rfl⟩ := hr
  have hm0 : 0 ≤ k % (N + 1 : ℤ) := Int.emod_nonneg _ (by omega)
  have hmN : k % (N + 1 : ℤ) < N + 1 := Int.emod_lt_of_pos _ (by omega)
  let j : Fin (N + 1) := ⟨(k % (N + 1 : ℤ)).toNat, by omega⟩
  have hj : (j.val : ℤ) = k % (N + 1 : ℤ) := Int.toNat_of_nonneg hm0
  have hki : k = (j.val : ℤ) + (k / (N + 1 : ℤ)) * (N + 1 : ℤ) := by
    rw [hj]
    nlinarith [Int.emod_add_mul_ediv k (N + 1 : ℤ)]
  have hk : (k : ℝ) = (j.val : ℝ) + ((k / (N + 1 : ℤ) : ℤ) : ℝ) * ((N : ℝ) + 1) := by
    exact_mod_cast hki
  refine ⟨j, (addCircle_eq_iff_exists_int 1 _ _).mpr ⟨k / (N + 1 : ℤ), ?_⟩⟩
  calc
    θ + reciprocalGridStep N * (k : ℝ) = θ + (j.val : ℝ) * reciprocalGridStep N +
        ((k / (N + 1 : ℤ) : ℤ) : ℝ) * (reciprocalGridStep N * ((N : ℝ) + 1)) := by
      rw [hk]
      ring
    _ = _ := by rw [reciprocalGridStep_mul_denominator]
theorem mem_reciprocal_grid_of_lift_lattice
    {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    {f : X → ℝ} (hf : ContinuousOn f U) {x : X} (hx : x ∈ U)
    {N : ℕ} {θ r : ℝ} (hlift : (r : UnitAddCircle) = (f x : UnitAddCircle))
    (hr : r ∈ shiftedLattice (reciprocalGridStep N) θ) :
    x ∈ ⋃ j, reciprocalBandLevel U f θ N j := by
  obtain ⟨j, hj⟩ := exists_reciprocal_level_of_mem_lattice hr
  exact mem_iUnion.mpr ⟨j, (circleBandGraph_on_open hU hf hx).mpr (hlift.symm.trans hj)⟩
theorem branch_image_disjoint_lattice_of_boundary_grid_avoidance
    {X Y : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    {f : X → ℝ} (hf : ContinuousOn f U) (q : Y → X) (A : Set Y)
    (u : Y → ℝ) (hA : ∀ y ∈ A, q y ∈ U)
    (hlift : ∀ y ∈ A, (u y : UnitAddCircle) = (f (q y) : UnitAddCircle))
    {N : ℕ} {θ : ℝ}
    (havoid : Disjoint A (q ⁻¹' (⋃ j, reciprocalBandLevel U f θ N j))) :
    Disjoint (u '' A) (shiftedLattice (reciprocalGridStep N) θ) := by
  apply Set.disjoint_left.mpr
  rintro r ⟨y, hy, rfl⟩ hr
  exact Set.disjoint_left.mp havoid hy
    (mem_reciprocal_grid_of_lift_lattice hU hf (hA y hy) (hlift y hy) hr)
theorem exists_active_coordinate_of_single_exception
    {n : ℕ} (hn : 0 < n) (P : Fin n → Prop)
    (hP : ∃ k : ℕ, ∀ i : Fin n, i.val ≠ k → P i) :
    ∃ a : Fin n, ∀ i, i ≠ a → P i := by
  obtain ⟨k, hk⟩ := hP
  by_cases hkn : k < n
  · refine ⟨⟨k, hkn⟩, fun i hi => hk i ?_⟩
    exact fun heq => hi (Fin.ext heq)
  · exact ⟨⟨0, hn⟩, fun i _ => hk i (by omega)⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.GridCoordinateFilling ===
section
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem frontier_realJordanInterior (H : ℂ ≃ₜ ℂ) :
    frontier (realJordanInterior H) =
      Complex.equivRealProdCLM '' frontier (jordanInterior H) := by
  exact (Complex.equivRealProdCLM.toHomeomorph.image_frontier _).symm
theorem branch_avoids_lattice_on_real_boundary
    {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    {f : X → ℝ} (hf : ContinuousOn f U) (q : ℂ → X) (H : ℂ ≃ₜ ℂ)
    (u : (ℝ × ℝ) → ℝ)
    (hUq : ∀ z ∈ frontier (jordanInterior H), q z ∈ U)
    (hlift : ∀ z ∈ frontier (jordanInterior H),
      (u (Complex.equivRealProdCLM z) : UnitAddCircle) = (f (q z) : UnitAddCircle))
    {N : ℕ} {θ : ℝ}
    (havoid : Disjoint (frontier (jordanInterior H))
      (q ⁻¹' (⋃ j, reciprocalBandLevel U f θ N j))) :
    Disjoint (u '' frontier (realJordanInterior H)) (shiftedLattice (reciprocalGridStep N) θ) := by
  apply Set.disjoint_left.mpr
  rintro r ⟨x, hx, rfl⟩ hr
  rw [frontier_realJordanInterior] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  exact Set.disjoint_left.mp havoid hz
    (mem_reciprocal_grid_of_lift_lattice hU hf (hUq z hz) (hlift z hz) hr)
theorem eventually_filled_coordinates_from_boundary_grids
    {I : Type*} [Fintype I] {n N : ℕ} (hn : 0 < n)
    (H : I → ℂ ≃ₜ ℂ)
    (hH : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    {X : Type*} [TopologicalSpace X] (U : Set X) (hU : IsOpen U)
    (f : Fin n → X → ℝ) (hf : ∀ l, ContinuousOn (f l) U) (q : ℂ → X)
    (hUq : ∀ i z, z ∈ frontier (jordanInterior (H i)) → q z ∈ U)
    (θ : Fin n → ℝ)
    (hgrid : ∀ i, ∃ k : ℕ, ∀ l : Fin n, l.val ≠ k →
      Disjoint (frontier (jordanInterior (H i)))
        (q ⁻¹' (⋃ j, reciprocalBandLevel U (f l) (θ l) N j)))
    (O : I → Set (ℝ × ℝ)) (hO : ∀ i, IsOpen (O i))
    (hHO : ∀ i, frontier (realJordanInterior (H i)) ⊆ O i)
    (u : I → Fin n → (ℝ × ℝ) → ℝ) (hu : ∀ i l, ContDiffOn ℝ ∞ (u i l) (O i))
    (hlift : ∀ i l z, z ∈ frontier (jordanInterior (H i)) →
      (u i l (Complex.equivRealProdCLM z) : UnitAddCircle) = (f l (q z) : UnitAddCircle))
    (v : ℝ → Fin n → (ℝ × ℝ) → ℝ) (Ω : Set (ℝ × ℝ))
    (hv : ∀ δ, 0 < δ → δ < reciprocalGridStep N / 4 → ∀ l x, x ∈ Ω →
      (∀ i, x ∉ realJordanInterior (H i)) → ContDiffAt ℝ ∞ (v δ l) x)
    (hbranch : ∀ δ i l, EqOn (v δ l)
      (fun x => shiftedStaircase (reciprocalGridStep N) δ (θ l) (u i l x)) (O i)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ F : Fin n → (ℝ × ℝ) → ℝ,
      IsFilledCoordinateFamily (fun i => realJordanInterior (H i)) Ω (v δ) F := by
  have hactive (i : I) : ∃ a : Fin n, ∀ l, l ≠ a →
      Disjoint (u i l '' frontier (realJordanInterior (H i)))
        (shiftedLattice (reciprocalGridStep N) (θ l)) := by
    apply exists_active_coordinate_of_single_exception hn
    obtain ⟨k, hk⟩ := hgrid i
    refine ⟨k, fun l hl => ?_⟩
    exact branch_avoids_lattice_on_real_boundary hU (hf l) q (H i) (u i l)
      (hUq i) (hlift i l) (hk l hl)
  choose active hactive using hactive
  exact eventually_exists_filled_jordan_coordinates H hH O hO hHO u hu active
    (reciprocalGridStep_pos N) θ hactive v Ω hv hbranch
theorem eventually_fill_actual_cutoff_coordinates
    {I : Type*} [Fintype I] {n N : ℕ} (hn : 0 < n)
    (H : I → ℂ ≃ₜ ℂ)
    (hH : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    {G : Set (ℝ × ℝ)} (hG : IsOpen G)
    (u : Fin n → (ℝ × ℝ) → ℝ) (hu : ∀ l, ContDiffOn ℝ ∞ (u l) G)
    (χ : (ℝ × ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hboundary : ∀ i z, z ∈ frontier (jordanInterior (H i)) →
      Complex.equivRealProdCLM z ∈ G ∩ interior {x | χ x = 1})
    {X : Type*} [TopologicalSpace X] (U : Set X) (hU : IsOpen U)
    (f : Fin n → X → ℝ) (hf : ∀ l, ContinuousOn (f l) U) (q : ℂ → X)
    (hUq : ∀ i z, z ∈ frontier (jordanInterior (H i)) → q z ∈ U)
    (hlift : ∀ i l z, z ∈ frontier (jordanInterior (H i)) →
      (u l (Complex.equivRealProdCLM z) : UnitAddCircle) = (f l (q z) : UnitAddCircle))
    (θ : Fin n → ℝ)
    (hgrid : ∀ i, ∃ k : ℕ, ∀ l : Fin n, l.val ≠ k →
      Disjoint (frontier (jordanInterior (H i)))
        (q ⁻¹' (⋃ j, reciprocalBandLevel U (f l) (θ l) N j))) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ F : Fin n → (ℝ × ℝ) → ℝ,
      IsFilledCoordinateFamily (fun i => realJordanInterior (H i))
        (G ∪ ⋃ i, realJordanInterior (H i))
        (cutoffCoordinateFamily u χ (reciprocalGridStep N) δ θ) F := by
  let O : Set (ℝ × ℝ) := G ∩ interior {x | χ x = 1}
  have hO : IsOpen O := hG.inter isOpen_interior
  have hHO (i : I) : frontier (realJordanInterior (H i)) ⊆ O := by
    rw [frontier_realJordanInterior]
    rintro x ⟨z, hz, rfl⟩
    exact hboundary i z hz
  apply eventually_filled_coordinates_from_boundary_grids hn H hH U hU f hf q hUq θ hgrid
    (fun _ => O) (fun _ => hO) hHO (fun _ => u)
    (fun _ l => (hu l).mono inter_subset_left) hlift
    (fun δ => cutoffCoordinateFamily u χ (reciprocalGridStep N) δ θ)
    (G ∪ ⋃ i, realJordanInterior (H i))
  · intro δ hδ hδh l x hx hnot
    have hxG : x ∈ G := by
      rcases hx with hx | hx
      · exact hx
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact (hnot i hi).elim
    exact (contDiffOn_cutoff_shiftedStaircase (hu l) hχ.contDiffOn
      (reciprocalGridStep_pos N) hδ hδh (θ l)).contDiffAt (hG.mem_nhds hxG)
  · intro δ i l x hx
    exact cutoffStaircase_of_one
      ((interior_subset : interior {y | χ y = 1} ⊆ {y | χ y = 1}) hx.2)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RealGridTransfer ===
section
open Set Filter MeasureTheory Finset Function
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem real_coordinate_transfer_from_grid
    {I J : Type*} [Fintype J] {n N : ℕ} (hn : 0 < n)
    (T : I → ℂ ≃ₜ ℂ) (H : J → ℂ ≃ₜ ℂ)
    (hH : Pairwise (Disjoint on fun j => closure (jordanInterior (H j))))
    {G B : Set Sphere} (hG : IsOpen G) (π : Sphere → Sphere)
    (hbad : ∀ x ∈ Gᶜ, π x ∈ B)
    (hcover : π ⁻¹' B ⊆ sphericalDiskUnion T ∪ sphericalDiskUnion H)
    {K : Set (ℝ × ℝ)} (hK : IsClosed K) (hKc : IsCompact (closure Kᶜ))
    (hKG : K ⊆ realChartDomain G)
    (u : Fin n → (ℝ × ℝ) → ℝ) (hu : ∀ l, ContDiffOn ℝ ∞ (u l) (realChartDomain G))
    (hu2 : ∀ l, MemLp (planarGradient (u l)) 2 (volume.restrict (realChartDomain G)))
    (χ : (ℝ × ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχzero : ∀ᶠ z in 𝓝ˢ K, χ z = 0)
    (hHC : ∀ j, Disjoint (((↑) : ℂ → Sphere) '' closure (jordanInterior (H j))) (cutoffCore χ))
    (hboundary : ∀ j z, z ∈ frontier (jordanInterior (H j)) → (z : Sphere) ∈ G)
    {X : Type*} [TopologicalSpace X] (U : Set X) (hU : IsOpen U)
    (f : Fin n → X → ℝ) (hf : ∀ l, ContinuousOn (f l) U) (q : ℂ → X)
    (hUq : ∀ j z, z ∈ frontier (jordanInterior (H j)) → q z ∈ U)
    (hlift : ∀ j l z, z ∈ frontier (jordanInterior (H j)) →
      (u l (Complex.equivRealProdCLM z) : UnitAddCircle) = (f l (q z) : UnitAddCircle))
    (θ : Fin n → ℝ)
    (hgrid : ∀ j, ∃ k : ℕ, ∀ l : Fin n, l.val ≠ k →
      Disjoint (frontier (jordanInterior (H j)))
        (q ⁻¹' (⋃ r, reciprocalBandLevel U (f l) (θ l) N r)))
    (hvi : ∀ k, IntegrableOn (coordinateWedges (natCoordinateFamily
      (cutoffCoordinateFamily u χ (reciprocalGridStep N)
        (staircaseWidth (reciprocalGridStep N) k) θ)) n) (realChartDomain G \ K))
    {ε : ℝ} (hgood : ∃ᶠ k in atTop,
      (∫ z in realChartDomain G \ K, coordinateWedges (natCoordinateFamily
        (cutoffCoordinateFamily u χ (reciprocalGridStep N)
          (staircaseWidth (reciprocalGridStep N) k) θ)) n z) < ε / 2)
    (k₀ : ℕ) :
    ∃ (k : ℕ) (F : Fin n → (ℝ × ℝ) → ℝ) (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric),
      k₀ ≤ k ∧ IsFilledCoordinateFamily (fun j => realJordanInterior (H j))
        (realChartDomain G ∪ ⋃ j, realJordanInterior (H j))
        (cutoffCoordinateFamily u χ (reciprocalGridStep N)
          (staircaseWidth (reciprocalGridStep N) k) θ) F ∧
      (∀ᶠ z in 𝓝ˢ K, ∀ l, F l z = u l z) ∧
      0 < R ∧ ContDiff ℝ ∞ g ∧ (∀ z, (g z).PosDef) ∧
      (∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) ∧
      (∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) ∧
      (∑ l ∈ range n, ∫ z in realChartDomain (completedRegion T) \ K,
        gradientEnergy (natCoordinateFamily F l) g z) < ε ∧
      ∀ l : ℕ, l < n → ∀ E : Set (ℝ × ℝ), MeasurableSet E → E ⊆ K →
        (∫ z in realChartDomain (completedRegion T) \ E,
          gradientEnergy (natCoordinateFamily F l) g z) <
          (∫ z in realChartDomain G \ E, gradientEnergy (natCoordinateFamily u l)
            (fun z => sphericalMetricFactor z • 1) z) + ε := by
  have hGp := isOpen_realChartDomain hG
  have hΩ : IsOpen (realChartDomain G ∪ ⋃ j, realJordanInterior (H j)) :=
    hGp.union (isOpen_iUnion fun j => (realJordanInterior_geometry (H j)).1)
  have hQΩ := real_completedRegion_subset_extension T H G B π hbad hcover
  have hKD := real_core_avoids_filling H (sphericalCore_subset_cutoffCore χ hχzero) hHC
  have hfill := eventually_fill_actual_cutoff_coordinates hn H hH hGp u hu χ hχ
    (real_boundary_in_domain_and_plateau H χ hboundary hHC) U hU f hf q hUq hlift θ hgrid
  have hretain (δ : ℝ) : ∀ᶠ z in 𝓝ˢ K, ∀ l,
      cutoffCoordinateFamily u χ (reciprocalGridStep N) δ θ l z = u l z :=
    cutoffStaircase_eventuallyEq_original u
      (fun l => shiftedStaircase (reciprocalGridStep N) δ (θ l)) χ hχzero
  have hgood2 : ∃ᶠ k in atTop,
      (∫ z in realChartDomain G \ K, 2 * coordinateWedges (natCoordinateFamily
        (cutoffCoordinateFamily u χ (reciprocalGridStep N)
          (staircaseWidth (reciprocalGridStep N) k) θ)) n z) < ε := by
    apply hgood.mono
    intro k hk
    rw [integral_const_mul]
    linarith
  exact exists_cofinite_transfer_at_good_width (fun j => realJordanInterior (H j))
    (fun j => (realJordanInterior_geometry (H j)).1) hΩ (isClosed_real_completedRegion T) hQΩ
    hGp.measurableSet hK hKc hKG hQΩ hKD
    (fun δ => cutoffCoordinateFamily u χ (reciprocalGridStep N) δ θ) u hu2 hretain
    (reciprocalGridStep_pos N) hfill (fun k => (hvi k).const_mul 2) hgood2 k₀
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.PhysicalMaskedBranches ===
section
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem physical_masked_terminal_branches
    {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}
    (T : I → ℂ ≃ₜ ℂ) (H : J → ℂ ≃ₜ ℂ)
    (hTH : ∀ i j, Disjoint (closure (jordanInterior (T i))) (closure (jordanInterior (H j))))
    {Ω : Set (ℝ × ℝ)} (O : I → Set (ℝ × ℝ)) (hO : ∀ i, IsOpen (O i))
    (hTO : ∀ i, frontier (realJordanInterior (T i)) ⊆ O i)
    (M : Fin n → Set (ℝ × ℝ)) (f F : Fin n → (ℝ × ℝ) → UnitAddCircle)
    (χ : (ℝ × ℝ) → ℝ) (u : I → Fin n → (ℝ × ℝ) → ℝ)
    (S : Fin n → Finset I) (a : I → Fin n → ℝ)
    (hu : ∀ l i, i ∈ S l → ContDiffOn ℝ ∞ (u i l) (O i))
    (hproj : ∀ l i, i ∈ S l → ∀ x ∈ O i, (u i l x : UnitAddCircle) = f l x)
    (hχone : ∀ i x, x ∈ O i → χ x = 1)
    (N : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hδh : δ < reciprocalGridStep N / 4) (θ : Fin n → ℝ)
    (hF : IsMaskedFilledCircleFamily (fun j => realJordanInterior (H j)) Ω M
      (circleCutoffFamily f χ N δ θ) F)
    (ha : ∀ l i, i ∈ S l → 0 ≤ a i l)
    (hbound : ∀ l i, i ∈ S l → ∀ x ∈ frontier (jordanInterior (T i)),
      ∀ y ∈ frontier (jordanInterior (T i)),
      |shiftedStaircase (reciprocalGridStep N) δ (θ l) (u i l (Complex.equivRealProdCLM x)) -
        shiftedStaircase (reciprocalGridStep N) δ (θ l) (u i l (Complex.equivRealProdCLM y))| ≤
          a i l + 4 * reciprocalGridStep N)
    (hsmall : reciprocalGridStep N * Real.sqrt (Fintype.card I : ℝ) < η) :
    ∃ w : I → Fin n → (ℝ × ℝ) → ℝ,
      (∀ l i, i ∈ S l → ContDiffOn ℝ ∞ (w i l) (O i) ∧
        ∀ᶠ x in 𝓝ˢ (frontier (realJordanInterior (T i))), (w i l x : UnitAddCircle) = F l x) ∧
      ∀ l, Real.sqrt (∑ i ∈ S l,
        max (Metric.diam (w i l '' frontier (realJordanInterior (T i))) - a i l) 0 ^ 2) < 4 * η := by
  apply actual_masked_terminal_branches_of_staircase_bound
    (fun j => (realJordanInterior_geometry (H j)).1)
    (fun i => frontier (realJordanInterior (T i))) O hO hTO ?_
    M f F χ u S a hu hproj hχone N hδ hδh θ hF ha ?_ hsmall
  · intro i x hx j hj
    rw [frontier_realJordanInterior] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨y, hy, hyz⟩ := hj
    have heq : y = z := Complex.equivRealProdCLM.injective hyz
    exact Set.disjoint_left.mp (hTH i j) (frontier_subset_closure hz)
      (heq ▸ subset_closure hy)
  · intro l i hi x hx y hy
    rw [frontier_realJordanInterior] at hx hy
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    exact hbound l i hi z hz w hw
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JordanFillLimits ===
section
open Set Filter Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def dilatedJordan (H : ℂ ≃ₜ ℂ) (r : ℝ) (hr : 0 < r) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ (r : ℂ) (by exact_mod_cast hr.ne')).trans H
theorem jordanInterior_dilated (H : ℂ ≃ₜ ℂ) {r : ℝ} (hr : 0 < r) :
    jordanInterior (dilatedJordan H r hr) = H '' ball (0 : ℂ) r := by
  change (fun z : ℂ => H ((r : ℂ) * z)) '' ball 0 1 = H '' ball 0 r
  rw [← image_image]
  congr 1
  change (fun z : ℂ => r • z) '' ball 0 1 = ball 0 r
  exact smul_unitBall_of_pos (E := ℂ) hr
theorem eventually_jordan_fill_subset_open
    (H : ℂ ≃ₜ ℂ) (J : ℕ → ℂ ≃ₜ ℂ)
    (γ : Circle → ℂ) (γn : ℕ → Circle → ℂ)
    (hγ : Continuous γ) (hfront : range γ = frontier (jordanInterior H))
    (hfrontn : ∀ᶠ n in atTop, range (γn n) = frontier (jordanInterior (J n)))
    (hlim : TendstoUniformly γn γ atTop)
    {O : Set ℂ} (hO : IsOpen O) (hHO : closure (jordanInterior H) ⊆ O) :
    ∀ᶠ n in atTop, closure (jordanInterior (J n)) ⊆ O := by
  obtain ⟨r, hr, hrO, _⟩ := exists_disjoint_jordan_enlargements
    (fun _ : Unit => H) (by intro i j hij; exact (hij (Subsingleton.elim _ _)).elim)
    (fun _ => O) (fun _ => hO) (fun _ => hHO)
  let K := dilatedJordan H (r Unit.unit) (by linarith [hr Unit.unit])
  have hK : jordanInterior K = H '' ball (0 : ℂ) (r Unit.unit) :=
    jordanInterior_dilated H _
  have hγK : range γ ⊆ jordanInterior K := by
    rw [hfront, frontier_jordanInterior, hK]
    apply image_mono
    intro z hz
    simpa only [mem_ball, mem_sphere, dist_zero_right] using
      (show ‖z‖ < r Unit.unit by
        have hz' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
        linarith [hr Unit.unit])
  obtain ⟨δ, hδ, hδK⟩ := (isCompact_range hγ).exists_thickening_subset_open
    (jordanInterior_isOpen K) hγK
  have hclose := Metric.tendstoUniformly_iff.mp hlim δ hδ
  filter_upwards [hclose, hfrontn] with n hn hnfront
  apply (closed_jordanInterior_subset_of_frontier_subset (J n) K ?_).trans
    (show jordanInterior K ⊆ O by
      rw [hK]
      exact (image_mono ball_subset_closedBall).trans (hrO Unit.unit))
  rw [← hnfront]
  rintro _ ⟨t, rfl⟩
  apply hδK
  apply mem_thickening_iff.mpr
  exact ⟨γ t, mem_range_self t, by simpa only [dist_comm] using hn t⟩
theorem mem_jordan_fill_of_tendsto
    (H : ℂ ≃ₜ ℂ) (J : ℕ → ℂ ≃ₜ ℂ)
    (γ : Circle → ℂ) (γn : ℕ → Circle → ℂ)
    (hγ : Continuous γ) (hfront : range γ = frontier (jordanInterior H))
    (hfrontn : ∀ᶠ n in atTop, range (γn n) = frontier (jordanInterior (J n)))
    (hlim : TendstoUniformly γn γ atTop)
    {z : ℂ} {zn : ℕ → ℂ} (hz : Tendsto zn atTop (𝓝 z))
    (hzn : ∀ᶠ n in atTop, zn n ∈ closure (jordanInterior (J n))) :
    z ∈ closure (jordanInterior H) := by
  by_contra hnot
  have hnorm : 1 < ‖H.symm z‖ := by
    have hn : H.symm z ∉ closedBall (0 : ℂ) 1 := by
      intro h
      apply hnot
      rw [closure_jordanInterior]
      exact ⟨H.symm z, h, H.apply_symm_apply z⟩
    simpa only [mem_closedBall, dist_zero_right, not_le] using hn
  obtain ⟨r, hr, hrz⟩ := exists_between hnorm
  let K := dilatedJordan H r (by linarith)
  have hK : jordanInterior K = H '' ball (0 : ℂ) r := jordanInterior_dilated H _
  have hHK : closure (jordanInterior H) ⊆ jordanInterior K := by
    rw [closure_jordanInterior, hK]
    exact image_mono (closedBall_subset_ball hr)
  have hevent := eventually_jordan_fill_subset_open H J γ γn hγ hfront hfrontn hlim
    (jordanInterior_isOpen K) hHK
  have hzK : z ∈ closure (jordanInterior K) :=
    isClosed_closure.mem_of_tendsto hz (by
      filter_upwards [hevent, hzn] with n hn hnz
      exact subset_closure (hn hnz))
  rw [hK, ← H.image_closure, closure_ball 0 (by linarith : r ≠ 0)] at hzK
  obtain ⟨w, hw, hwz⟩ := hzK
  have hw' : w = H.symm z := H.injective (hwz.trans (H.apply_symm_apply z).symm)
  have hwle : ‖H.symm z‖ ≤ r := by simpa only [hw', mem_closedBall, dist_zero_right] using hw
  exact (not_le_of_gt hrz) hwle
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MarkedEndTrapping ===
section
open Set Filter Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem limit_disk_subset_jordan_fill
    (H : ℂ ≃ₜ ℂ) (J : ℕ → ℂ ≃ₜ ℂ)
    (γ : Circle → ℂ) (γn : ℕ → Circle → ℂ)
    (hγ : Continuous γ) (hfront : range γ = frontier (jordanInterior H))
    (hfrontn : ∀ᶠ n in atTop, range (γn n) = frontier (jordanInterior (J n)))
    (hlim : TendstoUniformly γn γ atTop)
    {c : ℕ → ℂ} {r : ℕ → ℝ} {c₀ : ℂ} {r₀ : ℝ}
    (hr : ∀ n, 0 ≤ r n) (hr₀ : 0 ≤ r₀)
    (hc : Tendsto c atTop (𝓝 c₀)) (hrlim : Tendsto r atTop (𝓝 r₀))
    (htrap : ∀ᶠ n in atTop, closedBall (c n) (r n) ⊆ closure (jordanInterior (J n))) :
    closedBall c₀ r₀ ⊆ closure (jordanInterior H) := by
  intro z hz
  rw [closedBall_eq_affine_image hr₀ c₀] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  apply mem_jordan_fill_of_tendsto H J γ γn hγ hfront hfrontn hlim
    (hc.add (hrlim.smul_const u))
  filter_upwards [htrap] with n hn
  apply hn
  rw [closedBall_eq_affine_image (hr n) (c n)]
  exact mem_image_of_mem _ hu
theorem limit_disk_subset_prescribed_end
    (H : ℕ → ℂ ≃ₜ ℂ) (J : ℕ → ℕ → ℂ ≃ₜ ℂ)
    (γ : ℕ → Circle → ℂ) (γn : ℕ → ℕ → Circle → ℂ)
    (hγ : ∀ j, Continuous (γ j))
    (hfront : ∀ j, range (γ j) = frontier (jordanInterior (H j)))
    (hfrontn : ∀ j, ∀ᶠ n in atTop, range (γn j n) = frontier (jordanInterior (J j n)))
    (hlim : ∀ j, TendstoUniformly (γn j) (γ j) atTop)
    {c : ℕ → ℂ} {r : ℕ → ℝ} {c₀ : ℂ} {r₀ : ℝ}
    (hr : ∀ n, 0 ≤ r n) (hr₀ : 0 ≤ r₀)
    (hc : Tendsto c atTop (𝓝 c₀)) (hrlim : Tendsto r atTop (𝓝 r₀))
    (htrap : ∀ j, ∀ᶠ n in atTop,
      closedBall (c n) (r n) ⊆ closure (jordanInterior (J j n))) :
    ((↑) : ℂ → Sphere) '' closedBall c₀ r₀ ⊆ ⋂ j, closedTerminalCap (H j) := by
  rintro _ ⟨z, hz, rfl⟩
  apply mem_iInter.mpr
  intro j
  exact ⟨z, limit_disk_subset_jordan_fill (H j) (J j) (γ j) (γn j)
    (hγ j) (hfront j) (hfrontn j) (hlim j) hr hr₀ hc hrlim (htrap j) hz, rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MatchedComponentSides ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem SmoothJordanCore.omitted_point_mem_side
    {G : Set Sphere} (A : SmoothJordanCore G) {q : Sphere} (hq : q ∈ Gᶜ)
    {j : Fin A.count} (hqj : q ∈ closedTerminalCap (A.disk j)) :
    q ∈ ((↑) : ℂ → Sphere) '' jordanInterior (A.disk j) := by
  have hnot : q ∉ A.carrier := fun h => hq (A.subset h)
  have hqunion : q ∈ ⋃ k, ((↑) : ℂ → Sphere) '' jordanInterior (A.disk k) :=
    not_not.mp hnot
  obtain ⟨k, z, hz, he⟩ := mem_iUnion.mp hqunion
  by_cases hkj : k = j
  · exact hkj ▸ ⟨z, hz, he⟩
  · exact (Set.disjoint_left.mp (disjoint_closedTerminalCaps A.disk A.disjoint hkj)
      ⟨z, subset_closure hz, he⟩ hqj).elim
theorem matched_component_subset_retained_side
    {G : Set Sphere} {f : Sphere → Sphere}
    (C : ℕ → SmoothJordanCore G) (J : (n : ℕ) → Fin (C n).count → ℂ ≃ₜ ℂ)
    (b : (n : ℕ) → Fin (C n).count)
    (hsourceNest : Antitone (fun n => closedTerminalCap ((C n).disk (b n))))
    (hboundary : ∀ n i, f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior ((C n).disk i))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior (J n i)))
    {S E : Set Sphere}
    (hsource : S = ⋂ n, closedTerminalCap ((C n).disk (b n)))
    (htarget : E = ⋂ n, closedTerminalCap (J n (b n)))
    (H L : ℂ ≃ₜ ℂ)
    (hside : f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior H)) =
      f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior L))
    (hS : S ⊆ ((↑) : ℂ → Sphere) '' jordanInterior H) :
    E ⊆ ((↑) : ℂ → Sphere) '' jordanInterior L := by
  obtain ⟨n, hn⟩ := nested_sphere_sets_eventually_subset
    (fun n => (isCompact_closedTerminalCap ((C n).disk (b n))).isClosed)
    hsourceNest (OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen H)) (hsource ▸ hS)
  have hfrontG : ((↑) : ℂ → Sphere) '' frontier (jordanInterior ((C n).disk (b n))) ⊆ G := by
    intro x hx
    apply (C n).subset
    have hxf : x ∈ frontier (C n).carrier := by
      rw [SmoothJordanCore.carrier, frontier_closedJordanCore (C n).disk (C n).disjoint]
      exact mem_iUnion.mpr ⟨b n, hx⟩
    simpa only [(C n).isCompact.isClosed.closure_eq] using frontier_subset_closure hxf
  have hfront : frontier (jordanInterior (J n (b n))) ⊆ jordanInterior L := by
    intro z hz
    have hzimage : (z : Sphere) ∈
        f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior ((C n).disk (b n)))) := by
      rw [hboundary n (b n)]
      exact mem_image_of_mem _ hz
    obtain ⟨x, hx, hxe⟩ := hzimage
    have hxcap : x ∈ closedTerminalCap ((C n).disk (b n)) := by
      obtain ⟨w, hw, rfl⟩ := hx
      exact ⟨w, frontier_subset_closure hw, rfl⟩
    have hzside : (z : Sphere) ∈ ((↑) : ℂ → Sphere) '' jordanInterior L := by
      have hmem : (z : Sphere) ∈ f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior H)) :=
        ⟨x, ⟨hfrontG hx, hn hxcap⟩, hxe⟩
      rw [hside] at hmem
      exact hmem.2
    exact OnePoint.coe_injective.mem_set_image.mp hzside
  rw [htarget]
  exact (iInter_subset _ n).trans
    (image_mono (closed_jordanInterior_subset_of_frontier_subset (J n (b n)) L hfront))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.EndCluster ===
section
open Set Function Filter
open scoped Topology
namespace CircleDomainRigidity
open FiniteTransfer
theorem cluster_mem_matched_end
    {G : Set Sphere} {f : Sphere → Sphere}
    (H J : ℕ → ℂ ≃ₜ ℂ)
    (hside : ∀ j, f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (H j))) =
      f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (J j)))
    {q p : Sphere} (hq : ∀ j, q ∈ ((↑) : ℂ → Sphere) '' jordanInterior (H j))
    {x : ℕ → Sphere} (hx : Tendsto x atTop (𝓝 q)) (hxG : ∀ᶠ n in atTop, x n ∈ G)
    (hy : Tendsto (f ∘ x) atTop (𝓝 p)) :
    p ∈ ⋂ j, closedTerminalCap (J j) := by
  apply mem_iInter.mpr
  intro j
  have hevent : ∀ᶠ n in atTop, x n ∈ ((↑) : ℂ → Sphere) '' jordanInterior (H j) :=
    hx.eventually ((OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen (H j))).mem_nhds (hq j))
  apply (isCompact_closedTerminalCap (J j)).isClosed.mem_of_tendsto hy
  filter_upwards [hevent, hxG] with n hn hnG
  have hfn : f (x n) ∈ f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (J j)) := by
    rw [← hside j]
    exact mem_image_of_mem _ ⟨hnG, hn⟩
  obtain ⟨z, hz, he⟩ := hfn.2
  exact ⟨z, subset_closure hz, he⟩
theorem cluster_mem_corresponding_component
    {G : Set Sphere} {f : Sphere → Sphere}
    (H J : ℕ → ℂ ≃ₜ ℂ)
    (hside : ∀ j, f '' (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (H j))) =
      f '' G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (J j)))
    {q p p₀ : Sphere} (hq : ∀ j, q ∈ ((↑) : ℂ → Sphere) '' jordanInterior (H j))
    (hcomponent : connectedComponentIn (f '' G)ᶜ p₀ = ⋂ j, closedTerminalCap (J j))
    {x : ℕ → Sphere} (hx : Tendsto x atTop (𝓝 q)) (hxG : ∀ᶠ n in atTop, x n ∈ G)
    (hy : Tendsto (f ∘ x) atTop (𝓝 p)) :
    p ∈ connectedComponentIn (f '' G)ᶜ p₀ := by
  rw [hcomponent]
  exact cluster_mem_matched_end H J hside hq hx hxG hy
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.FiniteModelEnds ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem SmoothJordanCore.boundary_subset_domain
    {G : Set Sphere} (C : SmoothJordanCore G) (i : Fin C.count) :
    ((↑) : ℂ → Sphere) '' frontier (jordanInterior (C.disk i)) ⊆ G := by
  intro x hx
  apply C.subset
  have hxf : x ∈ frontier C.carrier := by
    rw [SmoothJordanCore.carrier, frontier_closedJordanCore C.disk C.disjoint]
    exact mem_iUnion.mpr ⟨i, hx⟩
  simpa only [C.isCompact.isClosed.closure_eq] using frontier_subset_closure hxf
theorem jordan_address_eq_of_common_point
    {I : ℕ → Type*} (C : (n : ℕ) → I n → ℂ ≃ₜ ℂ)
    (hd : ∀ n, Pairwise (Disjoint on fun i => closure (jordanInterior (C n i))))
    {b d : (n : ℕ) → I n} {x : Sphere}
    (hb : x ∈ ⋂ n, closedTerminalCap (C n (b n)))
    (hd' : x ∈ ⋂ n, closedTerminalCap (C n (d n))) : b = d := by
  funext n
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_closedTerminalCaps (C n) (hd n) hne)
    (mem_iInter.mp hb n) (mem_iInter.mp hd' n)
theorem exists_finite_model_terminal_assignment
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {I : Type*} [Finite I] (T : I → ℂ ≃ₜ ℂ)
    (hTd : Pairwise (Disjoint on fun i => closure (jordanInterior (T i))))
    {f fi : Sphere → Sphere} {V : Set Sphere}
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (hV : IsOpen V) (hfix : f OnePoint.infty = OnePoint.infty) :
    ∃ p : I → Sphere,
      (∀ i, p i ∈ Vᶜ) ∧
      Pairwise (Disjoint on fun i => connectedComponentIn Vᶜ (p i)) ∧
      (∀ y ∈ Vᶜ, ∃ i, connectedComponentIn Vᶜ y = connectedComponentIn Vᶜ (p i)) ∧
      (∀ i q, q ∈ closedTerminalCap (T i) → ∀ x : ℕ → Sphere,
        Tendsto x Filter.atTop (𝓝 q) → (∀ᶠ n in Filter.atTop, x n ∈ openCompletedRegion T) →
        ∀ y, Tendsto (f ∘ x) Filter.atTop (𝓝 y) → y ∈ connectedComponentIn Vᶜ (p i)) ∧
      ∀ A : SmoothJordanCore (openCompletedRegion T),
        ∃ L : Fin A.count → ℂ ≃ₜ ℂ,
          (∀ j, f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (A.disk j))) =
            ((↑) : ℂ → Sphere) '' frontier (jordanInterior (L j))) ∧
          ∀ i j, closedTerminalCap (T i) ⊆
            ((↑) : ℂ → Sphere) '' jordanInterior (A.disk j) →
            connectedComponentIn Vᶜ (p i) ⊆ ((↑) : ℂ → Sphere) '' jordanInterior (L j) := by
  classical
  let Q := openCompletedRegion T
  have hQ : IsOpen Q := isOpen_openCompletedRegion T
  have hQc : IsConnected Q := isConnected_openCompletedRegion T hTd
  have hQcomp : Qᶜ = ⋃ j, closedTerminalCap (T j) := compl_compl _
  have hinf : OnePoint.infty ∈ Q := by
    intro h
    obtain ⟨i, z, _, hz⟩ := mem_iUnion.mp h
    exact OnePoint.coe_ne_infty z hz
  have hcont : ContinuousOn f Q := fun x hx => (hf.smooth x hx).1.continuousWithinAt
  have hopen : ∀ S, IsOpen S → S ⊆ Q → IsOpen (f '' S) :=
    fun _ hS hSQ => hf.isOpen_image hV hS hSQ
  have hi : InjOn f Q := hf.bijOn.injOn
  have himage : f '' Q = V := hf.bijOn.image_eq
  have hcomponent {i : I} {q : Sphere} (hq : q ∈ closedTerminalCap (T i)) :
      connectedComponentIn Qᶜ q = closedTerminalCap (T i) := by
    rw [hQcomp]
    exact connectedComponentIn_finite_disjoint_closed _
      (fun j => (isCompact_closedTerminalCap (T j)).isClosed)
      (fun j => isPreconnected_closedTerminalCap (T j)) (disjoint_closedTerminalCaps T hTd) hq
  obtain ⟨C, J, hs, hc, hd, he, hb, hside⟩ :=
    exists_matched_jordan_exhaustion_of_continuous_open hsard hschoenflies
      hQ hQc hinf hcont hopen hi hfix
  have hex (i : I) : ∃ (b : (n : ℕ) → Fin (C n).count) (p : Sphere),
      p ∈ Vᶜ ∧ closedTerminalCap (T i) = ⋂ n, closedTerminalCap ((C n).disk (b n)) ∧
      connectedComponentIn Vᶜ p = ⋂ n, closedTerminalCap (J n (b n)) ∧
      Antitone (fun n => closedTerminalCap ((C n).disk (b n))) := by
    obtain ⟨q, hq⟩ := (nontrivial_closedTerminalCap (T i)).nonempty
    have hqQ : q ∈ Qᶜ := by
      rw [hQcomp]
      exact mem_iUnion.mpr ⟨i, hq⟩
    obtain ⟨b, p, hp, hsrc, htgt, hnest⟩ :=
      corresponding_target_end_of_source_of_continuous_open hQ hcont hopen hi
        C J hs hc hd he hb hside hqQ
    rw [hcomponent hq] at hsrc
    rw [himage] at hp htgt
    refine ⟨b, p, hp, hsrc, htgt, ?_⟩
    apply antitone_nat_of_succ_le
    intro n x hx
    have hn := (matched_jordan_disk_subset_iff hi
      ((C n).disk (b n)) ((C (n + 1)).disk (b (n + 1)))
      (J n (b n)) (J (n + 1) (b (n + 1)))
      ((C (n + 1)).boundary_subset_domain _) (hb _ _) (hside _ _)).mpr (hnest n)
    obtain ⟨z, hz, hez⟩ := hn hx
    exact ⟨z, subset_closure hz, hez⟩
  choose b p hp hsrc htgt hanti using hex
  refine ⟨p, hp, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    change x ∈ connectedComponentIn Vᶜ (p i) at hxi
    change x ∈ connectedComponentIn Vᶜ (p j) at hxj
    have hbij : b i = b j := jordan_address_eq_of_common_point J hd
      (htgt i ▸ hxi) (htgt j ▸ hxj)
    have hcaps : closedTerminalCap (T i) = closedTerminalCap (T j) := by
      rw [hsrc i, hsrc j, hbij]
    obtain ⟨z, hz⟩ := (nontrivial_closedTerminalCap (T i)).nonempty
    have hzj : z ∈ closedTerminalCap (T j) := by rwa [← hcaps]
    exact Set.disjoint_left.mp (disjoint_closedTerminalCaps T hTd hij) hz hzj
  · intro y hy
    have hy' : y ∈ (f '' Q)ᶜ := himage.symm ▸ hy
    obtain ⟨d, q, hq, hqsrc, hytgt, _⟩ :=
      corresponding_source_end_of_target_of_continuous_open hQ hcont hopen hi
        C J hs hc hd he hb hside hy'
    rw [hQcomp] at hq
    obtain ⟨i, hqi⟩ := mem_iUnion.mp hq
    rw [hcomponent hqi] at hqsrc
    have hbd : b i = d := jordan_address_eq_of_common_point
      (fun n => (C n).disk) (fun n => (C n).disjoint)
      (hsrc i ▸ hqi) (hqsrc ▸ hqi)
    refine ⟨i, ?_⟩
    rw [← himage, hytgt, himage, htgt i, hbd]
  · intro i q hqi x hx hxQ y hy
    have hqQ : q ∈ Qᶜ := by
      rw [hQcomp]
      exact mem_iUnion.mpr ⟨i, hqi⟩
    have hqside (n : ℕ) : q ∈ ((↑) : ℂ → Sphere) '' jordanInterior ((C n).disk (b i n)) :=
      (C n).omitted_point_mem_side hqQ (mem_iInter.mp (hsrc i ▸ hqi) n)
    have htgt' : connectedComponentIn (f '' Q)ᶜ (p i) = ⋂ n, closedTerminalCap (J n (b i n)) := by
      simpa only [himage] using htgt i
    simpa only [himage] using cluster_mem_corresponding_component
      (fun n => (C n).disk (b i n)) (fun n => J n (b i n))
      (fun n => hside n (b i n)) hqside htgt' hx hxQ hy
  · intro A
    obtain ⟨L, _, _, hboundary, hsideA⟩ :=
      exists_matched_image_core_of_continuous_open hschoenflies hQ hQc hinf
        hcont hopen hi hfix A
    refine ⟨L, hboundary, ?_⟩
    intro i j hij
    exact matched_component_subset_retained_side C J (b i) (hanti i) hb
      (hsrc i) (htgt i) (A.disk j) (L j) (hsideA j) hij
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FiniteMarkedTrapping ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public structure TerminalComponentAssignment {I : Type*} (T : I → ℂ ≃ₜ ℂ)
    (f : Sphere → Sphere) (V : Set Sphere) where
  point : I → Sphere
  outside : ∀ i, point i ∈ Vᶜ
  disjoint : Pairwise (Disjoint on fun i => connectedComponentIn Vᶜ (point i))
  covers : ∀ y ∈ Vᶜ, ∃ i, connectedComponentIn Vᶜ y = connectedComponentIn Vᶜ (point i)
  cluster : ∀ i q, q ∈ closedTerminalCap (T i) → ∀ x : ℕ → Sphere,
    Tendsto x atTop (𝓝 q) → (∀ᶠ n in atTop, x n ∈ openCompletedRegion T) →
    ∀ y, Tendsto (f ∘ x) atTop (𝓝 y) → y ∈ connectedComponentIn Vᶜ (point i)
  retained : ∀ A : SmoothJordanCore (openCompletedRegion T),
    ∃ L : Fin A.count → ℂ ≃ₜ ℂ,
      (∀ j, f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (A.disk j))) =
        ((↑) : ℂ → Sphere) '' frontier (jordanInterior (L j))) ∧
      ∀ i j, closedTerminalCap (T i) ⊆ ((↑) : ℂ → Sphere) '' jordanInterior (A.disk j) →
        connectedComponentIn Vᶜ (point i) ⊆ ((↑) : ℂ → Sphere) '' jordanInterior (L j)
theorem exists_terminal_component_assignment
    (hsard : SmoothPlanarSard) (hschoenflies : PlanarSchoenflies)
    {I : Type*} [Finite I] (T : I → ℂ ≃ₜ ℂ)
    (hTd : Pairwise (Disjoint on fun i => closure (jordanInterior (T i))))
    {f fi : Sphere → Sphere} {V : Set Sphere}
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (hV : IsOpen V) (hfix : f OnePoint.infty = OnePoint.infty) :
    Nonempty (TerminalComponentAssignment T f V) := by
  obtain ⟨p, hp, hd, hc, hcl, hr⟩ := exists_finite_model_terminal_assignment
    hsard hschoenflies T hTd hf hV hfix
  exact ⟨⟨p, hp, hd, hc, hcl, hr⟩⟩
public def SmoothJordanCore.inDomain {G Q : Set Sphere} (A : SmoothJordanCore G)
    (h : A.carrier ⊆ Q) : SmoothJordanCore Q where
  count := A.count
  disk := A.disk
  curve := A.curve
  disjoint := A.disjoint
  subset_domain := h
  smooth := A.smooth
  embedding := A.embedding
  boundary := A.boundary
theorem range_finite_image_boundary
    {f : Sphere → Sphere} {γ : Circle → ℂ} {H L : ℂ ≃ₜ ℂ}
    (hγ : frontier (jordanInterior H) = range γ)
    (hb : f '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior L))
    (hfinite : ∀ t, f ((γ t : ℂ) : Sphere) ≠ OnePoint.infty) :
    range (fun t => finiteCoord (f ((γ t : ℂ) : Sphere))) = frontier (jordanInterior L) := by
  apply OnePoint.coe_injective.image_injective
  rw [← hb, hγ, image_image, ← range_comp, ← range_comp]
  congr 1
  funext t
  exact coe_finiteCoord (hfinite t)
theorem marked_limit_subset_retained_fill
    {I : ℕ → Type*} (T : (n : ℕ) → I n → ℂ ≃ₜ ℂ)
    (f fi : ℕ → Sphere → Sphere) (V : ℕ → Set Sphere)
    (ha : ∀ n, TerminalComponentAssignment (T n) (f n) (V n))
    (heq : ∀ n, IsSmoothSphereEquivalence (f n) (fi n) (openCompletedRegion (T n)) (V n))
    (hfix : ∀ n, f n OnePoint.infty = OnePoint.infty)
    {G : Set Sphere} (A : SmoothJordanCore G) (j : Fin A.count)
    (hret : ∀ᶠ n in atTop, A.carrier ⊆ openCompletedRegion (T n))
    (t : (n : ℕ) → I n)
    (hphysical : ∀ᶠ n in atTop, closedTerminalCap (T n (t n)) ⊆
      ((↑) : ℂ → Sphere) '' jordanInterior (A.disk j))
    (F : ℂ → ℂ) (H : ℂ ≃ₜ ℂ)
    (hF : Continuous (F ∘ A.curve j))
    (hH : range (F ∘ A.curve j) = frontier (jordanInterior H))
    (hlim : TendstoUniformly (fun n s => finiteCoord (f n ((A.curve j s : ℂ) : Sphere)))
      (F ∘ A.curve j) atTop)
    {c : ℕ → ℂ} {r : ℕ → ℝ} {c₀ : ℂ} {r₀ : ℝ}
    (hr : ∀ n, 0 ≤ r n) (hr₀ : 0 ≤ r₀)
    (hc : Tendsto c atTop (𝓝 c₀)) (hrlim : Tendsto r atTop (𝓝 r₀))
    (hdisks : ∀ᶠ n in atTop,
      connectedComponentIn (V n)ᶜ ((ha n).point (t n)) =
        ((↑) : ℂ → Sphere) '' closedBall (c n) (r n)) :
    closedBall c₀ r₀ ⊆ closure (jordanInterior H) := by
  classical
  have hex (n : ℕ) : ∃ L : Fin A.count → ℂ ≃ₜ ℂ,
      A.carrier ⊆ openCompletedRegion (T n) →
        (∀ k, f n '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (A.disk k))) =
          ((↑) : ℂ → Sphere) '' frontier (jordanInterior (L k))) ∧
        ∀ i k, closedTerminalCap (T n i) ⊆
          ((↑) : ℂ → Sphere) '' jordanInterior (A.disk k) →
          connectedComponentIn (V n)ᶜ ((ha n).point i) ⊆
            ((↑) : ℂ → Sphere) '' jordanInterior (L k) := by
    by_cases hn : A.carrier ⊆ openCompletedRegion (T n)
    · obtain ⟨L, hL⟩ := (ha n).retained (A.inDomain hn)
      exact ⟨L, fun _ => hL⟩
    · exact ⟨fun _ => H, fun h => (hn h).elim⟩
  choose L hL using hex
  have hfront : ∀ᶠ n in atTop,
      range (fun s => finiteCoord (f n ((A.curve j s : ℂ) : Sphere))) =
        frontier (jordanInterior (L n j)) := by
    filter_upwards [hret] with n hn
    apply range_finite_image_boundary (A.boundary j) ((hL n hn).1 j)
    intro s
    apply finite_image_of_fixes_infty (heq n).bijOn.injOn
      ((A.inDomain hn).subset (interior_subset A.infty_interior)) (hfix n)
    apply (A.inDomain hn).boundary_subset_domain j
    refine ⟨A.curve j s, ?_, rfl⟩
    dsimp only [SmoothJordanCore.inDomain]
    rw [A.boundary j]
    exact mem_range_self s
  have htrap : ∀ᶠ n in atTop, closedBall (c n) (r n) ⊆ closure (jordanInterior (L n j)) := by
    filter_upwards [hret, hphysical, hdisks] with n hn hpn hdn
    intro z hz
    have hzcomp : (z : Sphere) ∈ connectedComponentIn (V n)ᶜ ((ha n).point (t n)) := by
      rw [hdn]
      exact mem_image_of_mem _ hz
    have hzside := (hL n hn).2 (t n) j hpn hzcomp
    exact subset_closure (OnePoint.coe_injective.mem_set_image.mp hzside)
  exact limit_disk_subset_jordan_fill H (fun n => L n j) _ _ hF hH hfront hlim
    hr hr₀ hc hrlim htrap
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.TerminalBoundaryLimits ===
section
open Set Function Filter
open scoped Topology
namespace CircleDomainRigidity
open FiniteTransfer
public instance sphereFirstCountableTopology : FirstCountableTopology Sphere :=
  (onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp)).isEmbedding.firstCountableTopology
theorem TerminalComponentAssignment.source_cluster_mem_boundary
    {I : Type*} {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    {i : I} {q y : Sphere} (hy : y ∈ connectedComponentIn Vᶜ (a.point i))
    {x : ℕ → Sphere} (hx : Tendsto x atTop (𝓝 q))
    (hxQ : ∀ᶠ n in atTop, x n ∈ openCompletedRegion T)
    (hfx : Tendsto (f ∘ x) atTop (𝓝 y)) :
    q ∈ ((↑) : ℂ → Sphere) '' frontier (jordanInterior (T i)) := by
  have hyout : y ∈ Vᶜ := connectedComponentIn_subset _ _ hy
  have hqout : q ∉ openCompletedRegion T := by
    intro hq
    have hflim := ((hf.smooth q hq).1.tendsto).comp hx
    have heq : y = f q := tendsto_nhds_unique hfx hflim
    exact hyout (heq.symm ▸ hf.mapsTo hq)
  have hqunion : q ∈ ⋃ j, closedTerminalCap (T j) := not_not.mp hqout
  obtain ⟨j, hqj⟩ := mem_iUnion.mp hqunion
  have hyj := a.cluster j q hqj x hx hxQ y hfx
  have hji : j = i := by
    by_contra hne
    exact Set.disjoint_left.mp (a.disjoint hne) hyj hy
  subst j
  have hQavoid : openCompletedRegion T ⊆ (closedTerminalCap (T i))ᶜ := by
    intro z hz hzi
    exact hz (mem_iUnion.mpr ⟨i, hzi⟩)
  have hqclosure : q ∈ closure (openCompletedRegion T) := mem_closure_of_tendsto hx hxQ
  have hqnot : q ∉ interior (closedTerminalCap (T i)) := by
    change q ∈ (interior (closedTerminalCap (T i)))ᶜ
    simpa only [closure_compl] using closure_mono hQavoid hqclosure
  obtain ⟨z, hz, rfl⟩ := hqj
  refine ⟨z, ?_, rfl⟩
  rw [(jordanInterior_isOpen (T i)).frontier_eq]
  refine ⟨hz, ?_⟩
  intro hzi
  apply hqnot
  rw [interior_closedTerminalCap]
  exact mem_image_of_mem _ hzi
theorem TerminalComponentAssignment.inverse_eventually_near_boundary
    {I : Type*} {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    {i : I} {y : Sphere} (hy : y ∈ connectedComponentIn Vᶜ (a.point i))
    {yn : ℕ → Sphere} (hyn : Tendsto yn atTop (𝓝 y))
    (hynV : ∀ᶠ n in atTop, yn n ∈ V)
    {O : Set Sphere} (hO : IsOpen O)
    (hboundary : ((↑) : ℂ → Sphere) '' frontier (jordanInterior (T i)) ⊆ O) :
    ∀ᶠ n in atTop, fi (yn n) ∈ O := by
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, fi (yn n) ∈ Oᶜ := not_eventually.mp hnot
  obtain ⟨q, hq, s, hs, hqs⟩ := hO.isClosed_compl.isCompact.tendsto_subseq' hfreq
  have hxQ : ∀ᶠ n in atTop, fi (yn (s n)) ∈ openCompletedRegion T := by
    filter_upwards [hs.tendsto_atTop hynV] with n hn
    exact hf.mapsTo_inv hn
  have hfn : (fun n => f (fi (yn (s n)))) =ᶠ[atTop] (yn ∘ s) := by
    filter_upwards [hs.tendsto_atTop hynV] with n hn
    exact hf.right_inv _ hn
  have hfqs : Tendsto (fun n => f (fi (yn (s n)))) atTop (𝓝 y) :=
    (hyn.comp hs.tendsto_atTop).congr' hfn.symm
  exact hq (hboundary (a.source_cluster_mem_boundary hf hy hqs hxQ hfqs))
theorem TerminalComponentAssignment.inverse_tendsto_boundary
    {I : Type*} {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    {i : I} {y : Sphere} (hy : y ∈ connectedComponentIn Vᶜ (a.point i))
    {yn : ℕ → Sphere} (hyn : Tendsto yn atTop (𝓝 y))
    (hynV : ∀ᶠ n in atTop, yn n ∈ V) :
    Tendsto (fi ∘ yn) atTop
      (𝓝ˢ (((↑) : ℂ → Sphere) '' frontier (jordanInterior (T i)))) := by
  rw [tendsto_def]
  intro s hs
  obtain ⟨O, hO, hAO, hOs⟩ := mem_nhdsSet_iff_exists.mp hs
  exact (a.inverse_eventually_near_boundary hf hy hyn hynV hO hAO).mono
    (fun _ hn => hOs hn)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.TransportedTerminalBranches ===
section
open Set Function Filter
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def componentClusterValues (V : Set Sphere) (p : Sphere) (v : Sphere → ℝ) : Set ℝ :=
  {t | ∃ y ∈ connectedComponentIn Vᶜ p, ∃ yn : ℕ → Sphere,
    Tendsto yn atTop (𝓝 y) ∧ (∀ᶠ n in atTop, yn n ∈ V) ∧
      Tendsto (v ∘ yn) atTop (𝓝 t)}
theorem TerminalComponentAssignment.cluster_values_subset_boundary
    {I : Type*} {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (i : I) (w : Sphere → ℝ)
    (hw : ∀ q ∈ ((↑) : ℂ → Sphere) '' frontier (jordanInterior (T i)),
      ContinuousAt w q) :
    componentClusterValues V (a.point i) (w ∘ fi) ⊆
      w '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (T i))) := by
  rintro t ⟨y, hy, yn, hyn, hynV, ht⟩
  obtain ⟨q, _, s, hs, hqs⟩ := isCompact_univ.tendsto_subseq
    (fun n => mem_univ (fi (yn n)))
  have hxQ : ∀ᶠ n in atTop, fi (yn (s n)) ∈ openCompletedRegion T := by
    filter_upwards [hs.tendsto_atTop hynV] with n hn
    exact hf.mapsTo_inv hn
  have hfy : Tendsto (fun n => f (fi (yn (s n)))) atTop (𝓝 y) := by
    apply (hyn.comp hs.tendsto_atTop).congr'
    filter_upwards [hs.tendsto_atTop hynV] with n hn
    exact (hf.right_inv _ hn).symm
  have hq := a.source_cluster_mem_boundary hf hy hqs hxQ hfy
  refine ⟨q, hq, ?_⟩
  exact tendsto_nhds_unique ((hw q hq).tendsto.comp hqs) (ht.comp hs.tendsto_atTop)
public def sphereRealFunction {Y : Type*} (w : (ℝ × ℝ) → Y) (p : Sphere) : Y :=
  w (Complex.equivRealProdCLM (finiteCoord p))
theorem continuousAt_sphereRealFunction {Y : Type*} [TopologicalSpace Y]
    {w : (ℝ × ℝ) → Y} {z : ℂ}
    (hw : ContinuousAt w (Complex.equivRealProdCLM z)) :
    ContinuousAt (sphereRealFunction w) (z : Sphere) := by
  apply OnePoint.continuousAt_coe.mpr
  have heq : sphereRealFunction w ∘ ((↑) : ℂ → Sphere) =
      w ∘ Complex.equivRealProdCLM := by
    funext x
    simp only [sphereRealFunction, comp_apply, finiteCoord_coe]
  rw [heq]
  exact hw.comp Complex.equivRealProdCLM.continuous.continuousAt
theorem sphere_branch_of_real_branch {T : ℂ ≃ₜ ℂ}
    {w : (ℝ × ℝ) → ℝ} {F : (ℝ × ℝ) → UnitAddCircle}
    (hbranch : ∀ᶠ x in 𝓝ˢ (frontier (realJordanInterior T)),
      (w x : UnitAddCircle) = F x) :
    ∀ᶠ q in 𝓝ˢ (((↑) : ℂ → Sphere) '' frontier (jordanInterior T)),
      ((sphereRealFunction w q : ℝ) : UnitAddCircle) = sphereRealFunction F q := by
  apply eventually_nhdsSet_iff_forall.mpr
  rintro q ⟨z, hz, rfl⟩
  have hreal : Complex.equivRealProdCLM z ∈ frontier (realJordanInterior T) := by
    rw [frontier_realJordanInterior]
    exact mem_image_of_mem _ hz
  have hp := eventually_nhdsSet_iff_forall.mp hbranch _ hreal
  have hc := continuousAt_sphereRealFunction (w := id) (z := z) continuousAt_id
  exact hc.tendsto hp
theorem TerminalComponentAssignment.real_cluster_diameter_le
    {I : Type*} {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (i : I) (w : (ℝ × ℝ) → ℝ)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hAO : frontier (realJordanInterior (T i)) ⊆ O)
    (hw : ContinuousOn w O) :
    Metric.diam (componentClusterValues V (a.point i) (sphereRealFunction w ∘ fi)) ≤
      Metric.diam (w '' frontier (realJordanInterior (T i))) := by
  have hfront := frontier_realJordanInterior (T i)
  have hsub := a.cluster_values_subset_boundary hf i (sphereRealFunction w) (by
    rintro q ⟨z, hz, rfl⟩
    apply continuousAt_sphereRealFunction
    apply hw.continuousAt (hO.mem_nhds (hAO ?_))
    rw [hfront]
    exact mem_image_of_mem _ hz)
  have himage : sphereRealFunction w '' (((↑) : ℂ → Sphere) ''
      frontier (jordanInterior (T i))) = w '' frontier (realJordanInterior (T i)) := by
    rw [hfront, image_image, image_image]
    rfl
  rw [himage] at hsub
  apply Metric.diam_mono hsub
  exact ((realJordanInterior_geometry (T i)).2.1.image_of_continuousOn
    (hw.mono hAO)).isBounded
theorem TerminalComponentAssignment.transported_branch_eventually
    {I : Type*} {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    {i : I} {y : Sphere} (hy : y ∈ connectedComponentIn Vᶜ (a.point i))
    {yn : ℕ → Sphere} (hyn : Tendsto yn atTop (𝓝 y))
    (hynV : ∀ᶠ n in atTop, yn n ∈ V)
    {w : Sphere → ℝ} {F : Sphere → UnitAddCircle}
    (hbranch : ∀ᶠ q in 𝓝ˢ (((↑) : ℂ → Sphere) '' frontier (jordanInterior (T i))),
      (w q : UnitAddCircle) = F q) :
    ∀ᶠ n in atTop, (w (fi (yn n)) : UnitAddCircle) = F (fi (yn n)) :=
  a.inverse_tendsto_boundary hf hy hyn hynV hbranch
theorem TerminalComponentAssignment.real_cluster_excess_le
    {I : Type*} [Fintype I] {T : I → ℂ ≃ₜ ℂ}
    {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (S : Finset I) (w : I → (ℝ × ℝ) → ℝ) (c : I → ℝ)
    (O : I → Set (ℝ × ℝ)) (hO : ∀ i, IsOpen (O i))
    (hAO : ∀ i, frontier (realJordanInterior (T i)) ⊆ O i)
    (hw : ∀ i ∈ S, ContinuousOn (w i) (O i)) :
    Real.sqrt (∑ i ∈ S, max (Metric.diam
      (componentClusterValues V (a.point i) (sphereRealFunction (w i) ∘ fi)) - c i) 0 ^ 2) ≤
    Real.sqrt (∑ i ∈ S, max (Metric.diam
      (w i '' frontier (realJordanInterior (T i))) - c i) 0 ^ 2) := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i hi
  apply pow_le_pow_left₀ (le_max_right _ _)
  exact max_le_max (sub_le_sub_right
    (a.real_cluster_diameter_le hf i (w i) (hO i) (hAO i) (hw i hi)) _) le_rfl
theorem TerminalComponentAssignment.real_transported_branch_eventually
    {I : Type*} {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    {i : I} {y : Sphere} (hy : y ∈ connectedComponentIn Vᶜ (a.point i))
    {yn : ℕ → Sphere} (hyn : Tendsto yn atTop (𝓝 y))
    (hynV : ∀ᶠ n in atTop, yn n ∈ V)
    {w : (ℝ × ℝ) → ℝ} {F : (ℝ × ℝ) → UnitAddCircle}
    (hbranch : ∀ᶠ x in 𝓝ˢ (frontier (realJordanInterior (T i))),
      (w x : UnitAddCircle) = F x) :
    ∀ᶠ n in atTop, ((sphereRealFunction w (fi (yn n)) : ℝ) : UnitAddCircle) =
      sphereRealFunction F (fi (yn n)) :=
  a.transported_branch_eventually hf hy hyn hynV (sphere_branch_of_real_branch hbranch)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SphereClusterBridge ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem planar_mapClusterPt_mem_componentClusterValues
    {V : Set Sphere} {p : Sphere} {q : ℂ} {w : Sphere → ℝ} {t : ℝ}
    (hq : (q : Sphere) ∈ connectedComponentIn Vᶜ p)
    (ht : MapClusterPt t (𝓝[((↑) : ℂ → Sphere) ⁻¹' V] q)
      (w ∘ ((↑) : ℂ → Sphere))) :
    t ∈ componentClusterValues V p w := by
  obtain ⟨x, hwx, hx⟩ := ht.exists_seq_tendsto
  have hx' := tendsto_nhdsWithin_iff.mp hx
  refine ⟨(q : Sphere), hq, (fun n => (x n : Sphere)), ?_, ?_, hwx⟩
  · exact OnePoint.continuous_coe.continuousAt.tendsto.comp hx'.1
  · exact hx'.2
theorem TerminalComponentAssignment.planar_cluster_gap_le
    {I : Type*} {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (i : I) (w : Sphere → ℝ)
    (hw : ∀ q ∈ ((↑) : ℂ → Sphere) '' frontier (jordanInterior (T i)), ContinuousAt w q)
    (hbounded : Bornology.IsBounded
      (w '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (T i)))))
    {p q : ℂ} {u v : ℝ}
    (hp : (p : Sphere) ∈ connectedComponentIn Vᶜ (a.point i))
    (hq : (q : Sphere) ∈ connectedComponentIn Vᶜ (a.point i))
    (hu : MapClusterPt u (𝓝[((↑) : ℂ → Sphere) ⁻¹' V] p)
      ((w ∘ fi) ∘ ((↑) : ℂ → Sphere)))
    (hv : MapClusterPt v (𝓝[((↑) : ℂ → Sphere) ⁻¹' V] q)
      ((w ∘ fi) ∘ ((↑) : ℂ → Sphere))) :
    |v - u| ≤ Metric.diam
      (w '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (T i)))) := by
  have hsub := a.cluster_values_subset_boundary hf i w hw
  have hu' := hsub (planar_mapClusterPt_mem_componentClusterValues hp hu)
  have hv' := hsub (planar_mapClusterPt_mem_componentClusterValues hq hv)
  simpa only [Real.dist_eq] using Metric.dist_le_diam_of_mem hbounded hv' hu'
theorem TerminalComponentAssignment.real_planar_cluster_gap_le
    {I : Type*} {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (i : I) (w : (ℝ × ℝ) → ℝ)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hAO : frontier (realJordanInterior (T i)) ⊆ O) (hw : ContinuousOn w O)
    {p q : ℂ} {u v : ℝ}
    (hp : (p : Sphere) ∈ connectedComponentIn Vᶜ (a.point i))
    (hq : (q : Sphere) ∈ connectedComponentIn Vᶜ (a.point i))
    (hu : MapClusterPt u (𝓝[((↑) : ℂ → Sphere) ⁻¹' V] p)
      ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere)))
    (hv : MapClusterPt v (𝓝[((↑) : ℂ → Sphere) ⁻¹' V] q)
      ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere))) :
    |v - u| ≤ Metric.diam (w '' frontier (realJordanInterior (T i))) := by
  have hfront := frontier_realJordanInterior (T i)
  have himage : sphereRealFunction w '' (((↑) : ℂ → Sphere) ''
      frontier (jordanInterior (T i))) = w '' frontier (realJordanInterior (T i)) := by
    rw [hfront, image_image, image_image]
    rfl
  have hbounded : Bornology.IsBounded (w '' frontier (realJordanInterior (T i))) :=
    ((realJordanInterior_geometry (T i)).2.1.image_of_continuousOn (hw.mono hAO)).isBounded
  rw [← himage]
  apply a.planar_cluster_gap_le hf i (sphereRealFunction w) _ (himage.symm ▸ hbounded) hp hq hu hv
  rintro q ⟨z, hz, rfl⟩
  apply continuousAt_sphereRealFunction
  apply hw.continuousAt (hO.mem_nhds (hAO ?_))
  rw [hfront]
  exact mem_image_of_mem _ hz
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteTerminalDisks ===
section
open Set Function Metric
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem TerminalComponentAssignment.exists_disk_coordinates
    {I : Type*} {T : I → ℂ ≃ₜ ℂ} {f : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V) (hV : IsCircleDomain V)
    (hinf : OnePoint.infty ∈ V) :
    ∃ (c : I → ℂ) (r : I → ℝ), (∀ i, 0 ≤ r i) ∧
      (∀ i, connectedComponentIn Vᶜ (a.point i) =
        ((↑) : ℂ → Sphere) '' closedBall (c i) (r i)) ∧
      Pairwise (Disjoint on fun i => closedBall (c i) (r i)) ∧
      ((↑) : ℂ → Sphere) ⁻¹' V = (⋃ i, closedBall (c i) (r i))ᶜ := by
  choose c r hr he using fun i => circleDomain_component_eq_closedBall hV hinf (a.outside i)
  refine ⟨c, r, hr, he, ?_, ?_⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro z hzi hzj
    have hi : (z : Sphere) ∈ connectedComponentIn Vᶜ (a.point i) := by
      rw [he i]
      exact mem_image_of_mem _ hzi
    have hj : (z : Sphere) ∈ connectedComponentIn Vᶜ (a.point j) := by
      rw [he j]
      exact mem_image_of_mem _ hzj
    exact disjoint_left.mp (a.disjoint hij) hi hj
  · ext z
    change (z : Sphere) ∈ V ↔ z ∉ ⋃ i, closedBall (c i) (r i)
    constructor
    · intro hz hball
      obtain ⟨i, hi⟩ := mem_iUnion.mp hball
      have hc : (z : Sphere) ∈ connectedComponentIn Vᶜ (a.point i) := by
        rw [he i]
        exact mem_image_of_mem _ hi
      exact (connectedComponentIn_subset Vᶜ _ hc) hz
    · intro hz
      by_contra hnot
      obtain ⟨i, hi⟩ := a.covers (z : Sphere) hnot
      have hc := mem_connectedComponentIn (show (z : Sphere) ∈ Vᶜ from hnot)
      rw [hi, he i] at hc
      have hball : z ∈ closedBall (c i) (r i) := OnePoint.coe_injective.mem_set_image.mp hc
      exact hz (mem_iUnion.mpr ⟨i, hball⟩)
theorem terminal_disk_subset_bound
    {V : Set Sphere} {p : Sphere} {c : ℂ} {r L : ℝ}
    (he : connectedComponentIn Vᶜ p = ((↑) : ℂ → Sphere) '' closedBall c r)
    (hbound : Vᶜ ⊆ ((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) L) :
    closedBall c r ⊆ closedBall (0 : ℂ) L := by
  intro z hz
  have hzc : (z : Sphere) ∈ connectedComponentIn Vᶜ p := by
    rw [he]
    exact mem_image_of_mem _ hz
  exact OnePoint.coe_injective.mem_set_image.mp (hbound (connectedComponentIn_subset _ _ hzc))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.TerminalLinePayment ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem TerminalComponentAssignment.parallel_line_payment
    {I : Type*} [Fintype I] {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (hV : IsCircleDomain V) (hinf : OnePoint.infty ∈ V)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : Vᶜ ⊆ ((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) L)
    (w : (ℝ × ℝ) → ℝ) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hTO : ∀ i, frontier (realJordanInterior (T i)) ⊆ O) (hw : ContinuousOn w O)
    (hv : ContDiffOn ℝ 1 ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere))
      (((↑) : ℂ → Sphere) ⁻¹' V))
    (henergy : IntegrableOn
      (euclideanGradientEnergy ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere)))
      ((((↑) : ℂ → Sphere) ⁻¹' V) ∩ closedBall 0 L))
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ y ∈ J, ∃ s t : ℝ, s < t ∧
      (horizontalLine y s : Sphere) ∈ V ∧ (horizontalLine y t : Sphere) ∈ V ∧
      horizontalLine y s ∈ closedBall 0 L ∧ horizontalLine y t ∈ closedBall 0 L ∧
      sphereRealFunction w (fi (horizontalLine y s)) = 0 ∧
      sphereRealFunction w (fi (horizontalLine y t)) = 1) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
      (∫ z in (((↑) : ℂ → Sphere) ⁻¹' V) ∩ closedBall 0 L,
        euclideanGradientEnergy ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere)) z) +
      2 * L * Real.sqrt (∑ i, Metric.diam (w '' frontier (realJordanInterior (T i))) ^ 2) := by
  obtain ⟨c, r, hr, he, hd, hU⟩ := a.exists_disk_coordinates hV hinf
  let A : I → ℝ := fun i => Metric.diam (w '' frontier (realJordanInterior (T i)))
  have hsub : ∀ i, closedBall (c i) (r i) ⊆ closedBall (0 : ℂ) L :=
    fun i => terminal_disk_subset_bound (he i) hbound
  have hcl : ∀ i p q u v, p ∈ closedBall (c i) (r i) → q ∈ closedBall (c i) (r i) →
      MapClusterPt u (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] p)
        ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere)) →
      MapClusterPt v (𝓝[(⋃ j, closedBall (c j) (r j))ᶜ] q)
        ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere)) → |v - u| ≤ A i := by
    intro i p q u v hp hq hu hv
    apply a.real_planar_cluster_gap_le hf i w hO (hTO i) hw
    · rw [he i]
      exact mem_image_of_mem _ hp
    · rw [he i]
      exact mem_image_of_mem _ hq
    · simpa only [hU] using hu
    · simpa only [hU] using hv
  have hv' : ContDiffOn ℝ 1 ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere))
      (⋃ j, closedBall (c j) (r j))ᶜ := by simpa only [hU] using hv
  have he' : IntegrableOn
      (euclideanGradientEnergy ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere)))
      ((⋃ j, closedBall (c j) (r j))ᶜ ∩ closedBall 0 L) := by simpa only [hU] using henergy
  rw [hU]
  apply parallel_line_payment_on_finite_disk_complement_square_norm c r A hr
    (fun _ => Metric.diam_nonneg) hL hd hsub hv' he' hcl hJ
  intro y hy
  obtain ⟨s, t, hst, hsV, htV, hsB, htB, hs0, ht1⟩ := hcross y hy
  refine ⟨s, t, hst, ?_, ?_, hsB, htB, hs0, ht1⟩
  · change horizontalLine y s ∈ (⋃ j, closedBall (c j) (r j))ᶜ
    rw [← hU]
    exact hsV
  · change horizontalLine y t ∈ (⋃ j, closedBall (c j) (r j))ᶜ
    rw [← hU]
    exact htV
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ComplexRealEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem euclideanGradientEnergy_eq_real_gradientEnergy
    {F : (ℝ × ℝ) → ℝ} {z : ℂ}
    (hF : DifferentiableAt ℝ F (Complex.equivRealProdCLM z)) :
    euclideanGradientEnergy (F ∘ Complex.equivRealProdCLM) z =
      gradientEnergy F (fun _ => 1) (Complex.equivRealProdCLM z) := by
  have hd := (hF.hasFDerivAt.comp z Complex.equivRealProdCLM.hasFDerivAt).fderiv
  unfold euclideanGradientEnergy gradientEnergy
  rw [hd, covectorEnergy_identity]
  rfl
theorem real_gradient_energy_in_complex_coordinates
    {O S : Set (ℝ × ℝ)} (hO : IsOpen O) (hS : MeasurableSet S) (hSO : S ⊆ O)
    {F : (ℝ × ℝ) → ℝ} (hF : ContDiffOn ℝ 1 F O)
    (hi : IntegrableOn (gradientEnergy F (fun _ => 1)) S) :
    IntegrableOn (euclideanGradientEnergy (F ∘ Complex.equivRealProdCLM))
      (Complex.equivRealProdCLM ⁻¹' S) ∧
      (∫ z in Complex.equivRealProdCLM ⁻¹' S,
        euclideanGradientEnergy (F ∘ Complex.equivRealProdCLM) z) =
        ∫ x in S, gradientEnergy F (fun _ => 1) x := by
  have hmp := Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding S
  have hcomp : IntegrableOn (fun z : ℂ => gradientEnergy F (fun _ => 1)
      (Complex.equivRealProdCLM z)) (Complex.equivRealProdCLM ⁻¹' S) :=
    (hmp.integrable_comp hi.aestronglyMeasurable).mpr hi
  have heq : euclideanGradientEnergy (F ∘ Complex.equivRealProdCLM) =ᵐ[
      volume.restrict (Complex.equivRealProdCLM ⁻¹' S)]
      (fun z => gradientEnergy F (fun _ => 1) (Complex.equivRealProdCLM z)) := by
    filter_upwards [ae_restrict_mem (hS.preimage Complex.equivRealProdCLM.continuous.measurable)] with z hz
    exact euclideanGradientEnergy_eq_real_gradientEnergy
      ((hF.contDiffAt (hO.mem_nhds (hSO hz))).differentiableAt (by norm_num))
  refine ⟨hcomp.congr heq.symm, ?_⟩
  calc
    _ = ∫ z in Complex.equivRealProdCLM ⁻¹' S,
        gradientEnergy F (fun _ => 1) (Complex.equivRealProdCLM z) := integral_congr_ae heq
    _ = _ := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding _ S
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.TransportedCircleCoordinates ===
section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem smoothCircleOn_comp
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {u : H → UnitAddCircle} {U : Set H} (hu : SmoothCircleOn u U)
    {f : E → H} {V : Set E} (hf : ∀ x ∈ V, ContDiffAt ℝ ∞ f x)
    (hmap : MapsTo f V U) : SmoothCircleOn (u ∘ f) V := by
  intro x hx a hcut
  exact (hu (f x) (hmap hx) a hcut).comp x (hf x hx)
theorem transported_circle_coordinate
    {f fi : Sphere → Sphere} {U V : Set Sphere}
    (hequiv : IsSmoothSphereEquivalence f fi U V) (hV : IsOpen V)
    (hUinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOU : O ⊆ realChartDomain U)
    (F : (ℝ × ℝ) → UnitAddCircle) (hF : SmoothCircleOn F O) :
    let W := sphereRealMap f '' O
    let v := F ∘ sphereRealMap fi
    IsOpen W ∧ SmoothCircleOn v W ∧
      (∀ x ∈ O, (v ∘ sphereRealMap f) =ᶠ[𝓝 x] F) := by
  dsimp only
  refine ⟨hequiv.isOpen_real_image hUinf hfix hV hO hOU, ?_, ?_⟩
  · apply smoothCircleOn_comp hF
    · rintro y ⟨x, hx, rfl⟩
      exact hequiv.real_smooth_inv hUinf hfix ((hequiv.real_bijOn hUinf hfix).mapsTo (hOU hx))
    · rintro y ⟨x, hx, rfl⟩
      rwa [hequiv.real_left_inv hUinf hfix (hOU hx)]
  · intro x hx
    filter_upwards [hO.mem_nhds hx] with y hy
    change F (sphereRealMap fi (sphereRealMap f y)) = F y
    rw [hequiv.real_left_inv hUinf hfix (hOU hy)]
theorem integral_transported_circle_coordinate
    {f fi : Sphere → Sphere} {U V : Set Sphere}
    (hequiv : IsSmoothSphereEquivalence f fi U V) (hV : IsOpen V)
    (hUinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOU : O ⊆ realChartDomain U)
    (F : (ℝ × ℝ) → UnitAddCircle) (hF : SmoothCircleOn F O)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hsO : s ⊆ O)
    {g : (ℝ × ℝ) → PlanarMetric}
    (hf : ∀ p ∈ U, IsMetricConformalAt g f p) (hg : ∀ x ∈ s, (g x).PosDef) :
    (∫ y in sphereRealMap f '' s,
      fieldEnergy (circleGradient (F ∘ sphereRealMap fi)) (fun _ => 1) y) =
      ∫ x in s, fieldEnergy (circleGradient F) g x := by
  obtain ⟨hW, hv, hpull⟩ := transported_circle_coordinate hequiv hV hUinf hfix hO hOU F hF
  exact integral_filled_circleEnergy_normalized_sphere_map hs hW hequiv.bijOn.injOn
    hUinf hfix (fun x hx => hOU (hsO hx)) hf hg
    (fun x hx => mem_image_of_mem _ (hsO hx)) (F ∘ sphereRealMap fi) F hv
    (fun x hx => hpull x (hsO hx))
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.TransportedRealCoordinates ===
section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem transported_real_coordinate
    {f fi : Sphere → Sphere} {U V : Set Sphere}
    (heq : IsSmoothSphereEquivalence f fi U V) (hV : IsOpen V)
    (hUinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOU : O ⊆ realChartDomain U)
    (F : (ℝ × ℝ) → ℝ) (hF : ContDiffOn ℝ ∞ F O) :
    IsOpen (sphereRealMap f '' O) ∧
      ContDiffOn ℝ ∞ (F ∘ sphereRealMap fi) (sphereRealMap f '' O) ∧
      ∀ x ∈ O, ((F ∘ sphereRealMap fi) ∘ sphereRealMap f) =ᶠ[𝓝 x] F := by
  refine ⟨heq.isOpen_real_image hUinf hfix hV hO hOU, ?_, ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    have hix : sphereRealMap fi (sphereRealMap f x) ∈ O := by
      rwa [heq.real_left_inv hUinf hfix (hOU hx)]
    exact ((hF.contDiffAt (hO.mem_nhds hix)).comp _
      (heq.real_smooth_inv hUinf hfix ((heq.real_bijOn hUinf hfix).mapsTo (hOU hx)))).contDiffWithinAt
  · intro x hx
    filter_upwards [hO.mem_nhds hx] with y hy
    change F (sphereRealMap fi (sphereRealMap f y)) = F y
    rw [heq.real_left_inv hUinf hfix (hOU hy)]
theorem circleGradient_coe_eq_planarGradient
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) {F : (ℝ × ℝ) → ℝ}
    (hF : ContDiffOn ℝ ∞ F O) {x : ℝ × ℝ} (hx : x ∈ O) :
    circleGradient (fun y => (F y : UnitAddCircle)) x = planarGradient F x := by
  exact (circleGradient_eventuallyEq_lift hO
    ((AddCircle.continuous_mk' (1 : ℝ)).comp_continuousOn hF.continuousOn) hF
    (fun _ _ => rfl) hx).self_of_nhds
theorem integral_transported_real_coordinate
    {f fi : Sphere → Sphere} {U V : Set Sphere}
    (heq : IsSmoothSphereEquivalence f fi U V) (hV : IsOpen V)
    (hUinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOU : O ⊆ realChartDomain U)
    (F : (ℝ × ℝ) → ℝ) (hF : ContDiffOn ℝ ∞ F O)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hsO : s ⊆ O)
    {g : (ℝ × ℝ) → PlanarMetric}
    (hf : ∀ p ∈ U, IsMetricConformalAt g f p) (hg : ∀ x ∈ s, (g x).PosDef) :
    (∫ y in sphereRealMap f '' s, gradientEnergy (F ∘ sphereRealMap fi) (fun _ => 1) y) =
      ∫ x in s, gradientEnergy F g x := by
  obtain ⟨hW, hv, _⟩ := transported_real_coordinate heq hV hUinf hfix hO hOU F hF
  have himage : MeasurableSet (sphereRealMap f '' s) :=
    hs.image_of_continuousOn_injOn
      (fun x hx => (heq.real_smooth hUinf hfix (hOU (hsO hx))).continuousAt.continuousWithinAt)
      ((heq.real_bijOn hUinf hfix).injOn.mono (hsO.trans hOU))
  have henergy := integral_transported_circle_coordinate heq hV hUinf hfix hO hOU
    (fun x => (F x : UnitAddCircle)) (smoothCircleOn_coe hO hF) hs hsO hf hg
  calc
    _ = ∫ y in sphereRealMap f '' s,
        fieldEnergy (circleGradient ((fun x => (F x : UnitAddCircle)) ∘ sphereRealMap fi))
          (fun _ => 1) y := by
      apply setIntegral_congr_fun himage
      intro y hy
      have hyW : y ∈ sphereRealMap f '' O := image_mono hsO hy
      have hd := circleGradient_coe_eq_planarGradient hW hv hyW
      change covectorEnergy _ _ = covectorEnergy _ _
      rw [show circleGradient ((fun x => (F x : UnitAddCircle)) ∘ sphereRealMap fi) y =
        planarGradient (F ∘ sphereRealMap fi) y from hd]
    _ = ∫ x in s, fieldEnergy (circleGradient (fun y => (F y : UnitAddCircle))) g x := henergy
    _ = _ := by
      apply setIntegral_congr_fun hs
      intro x hx
      change covectorEnergy _ _ = covectorEnergy _ _
      rw [circleGradient_coe_eq_planarGradient hO hF (hsO hx)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.EnergyTransportIntegrability ===
section
open Set Function Filter Matrix MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace FiniteTransfer
theorem integrable_covectorEnergy_change_variables_iff
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (f : (ℝ × ℝ) → (ℝ × ℝ)) (A : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (A x) s x) (hinj : InjOn f s)
    (hdet : ∀ x ∈ s, (A x).det ≠ 0)
    (v : (ℝ × ℝ) → Fin 2 → ℝ) (g : (ℝ × ℝ) → PlanarMetric)
    (hPD : ∀ x ∈ s, (g (f x)).PosDef)
    (c : (ℝ × ℝ) → ℝ) (hc : ∀ x ∈ s, 0 < c x) :
    IntegrableOn (fun y => covectorEnergy (v y) (g y)) (f '' s) ↔
      IntegrableOn (fun x => covectorEnergy ((planeDerivativeMatrix (A x))ᵀ *ᵥ v (f x))
        (c x • ((planeDerivativeMatrix (A x))ᵀ * g (f x) * planeDerivativeMatrix (A x)))) s := by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hf hinj]
  apply integrableOn_congr_fun _ hs
  intro x hx
  simp only [smul_eq_mul]
  have hB : (planeDerivativeMatrix (A x)).det ≠ 0 := by
    simpa only [det_planeDerivativeMatrix] using hdet x hx
  simpa only [det_planeDerivativeMatrix] using
    (covectorEnergy_conformal_pullback (v (f x)) (hPD x hx) hB (hc x hx)).symm
theorem integrable_circleEnergy_change_variables_iff
    {s U : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hU : IsOpen U)
    (f : (ℝ × ℝ) → (ℝ × ℝ)) (A : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))
    (hf : ∀ x ∈ s, HasFDerivAt f (A x) x) (hinj : InjOn f s)
    (hdet : ∀ x ∈ s, (A x).det ≠ 0) (hmap : MapsTo f s U)
    (u : (ℝ × ℝ) → UnitAddCircle) (hu : SmoothCircleOn u U)
    (g : (ℝ × ℝ) → PlanarMetric) (c : (ℝ × ℝ) → ℝ)
    (hc : ∀ x ∈ s, 0 < c x)
    (hg : ∀ x ∈ s, g x = c x • ((planeDerivativeMatrix (A x))ᵀ * planeDerivativeMatrix (A x))) :
    IntegrableOn (fieldEnergy (circleGradient u) (fun _ => 1)) (f '' s) ↔
      IntegrableOn (fieldEnergy (circleGradient (u ∘ f)) g) s := by
  have heq := integrable_covectorEnergy_change_variables_iff hs f A
    (fun x hx => (hf x hx).hasFDerivWithinAt) hinj hdet
    (fun y => ![(circleGradient u y).1, (circleGradient u y).2]) (fun _ => 1)
    (fun _ _ => Matrix.PosDef.one) c hc
  refine heq.trans (integrableOn_congr_fun ?_ hs)
  intro x hx
  have hvec := circleGradient_comp_vector hU hu (hf x hx).differentiableAt (hmap hx)
  rw [(hf x hx).fderiv] at hvec
  simp only [mul_one]
  rw [← hg x hx, ← hvec]
  rfl
end FiniteTransfer
theorem integrable_filled_circleEnergy_metric_sphere_map_iff
    {s W : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hW : IsOpen W)
    {U : Set Sphere} {f : Sphere → Sphere} (hinj : InjOn f U)
    (hsU : ∀ x ∈ s, ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ∈ U)
    {g : (ℝ × ℝ) → PlanarMetric}
    (hf : ∀ p ∈ U, IsMetricConformalAt g f p) (hg : ∀ x ∈ s, (g x).PosDef)
    (hfinite : ∀ x ∈ s, f ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ≠ OnePoint.infty)
    (hmap : MapsTo (sphereRealMap f) s W)
    (u F : (ℝ × ℝ) → UnitAddCircle) (hu : SmoothCircleOn u W)
    (hcoordinate : ∀ x ∈ s, (u ∘ sphereRealMap f) =ᶠ[𝓝 x] F) :
    IntegrableOn (fieldEnergy (circleGradient u) (fun _ => 1)) (sphereRealMap f '' s) ↔
      IntegrableOn (fieldEnergy (circleGradient F) g) s := by
  classical
  have hdata (x : ℝ × ℝ) (hx : x ∈ s) :=
    metric_conformal_real_chart (hf _ (hsU x hx)) (hg x hx) (hfinite x hx)
  let c (x : ℝ × ℝ) : ℝ := if hx : x ∈ s then (hdata x hx).2.2.choose else 1
  have heq := integrable_circleEnergy_change_variables_iff hs hW (sphereRealMap f)
    (fun x => fderiv ℝ (sphereRealMap f) x)
    (fun x hx => (hdata x hx).1.hasFDerivAt)
    (sphereRealMap_injOn hinj hsU hfinite)
    (fun x hx => (hdata x hx).2.1.ne') hmap u hu g c
    (fun x hx => by simpa only [c, dif_pos hx] using (hdata x hx).2.2.choose_spec.1)
    (fun x hx => by simpa only [c, dif_pos hx] using (hdata x hx).2.2.choose_spec.2)
  refine heq.trans (integrableOn_congr_fun ?_ hs)
  intro x hx
  simp only [fieldEnergy, circleGradient_congr_of_eventuallyEq (hcoordinate x hx)]
theorem integrable_transported_real_coordinate_iff
    {f fi : Sphere → Sphere} {U V : Set Sphere}
    (heq : IsSmoothSphereEquivalence f fi U V) (hV : IsOpen V)
    (hUinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOU : O ⊆ realChartDomain U)
    (F : (ℝ × ℝ) → ℝ) (hF : ContDiffOn ℝ ∞ F O)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hsO : s ⊆ O)
    {g : (ℝ × ℝ) → PlanarMetric}
    (hf : ∀ p ∈ U, IsMetricConformalAt g f p) (hg : ∀ x ∈ s, (g x).PosDef) :
    IntegrableOn (gradientEnergy (F ∘ sphereRealMap fi) (fun _ => 1))
      (sphereRealMap f '' s) ↔ IntegrableOn (gradientEnergy F g) s := by
  obtain ⟨hW, hv, hpull⟩ := transported_real_coordinate heq hV hUinf hfix hO hOU F hF
  have himage : MeasurableSet (sphereRealMap f '' s) :=
    hs.image_of_continuousOn_injOn
      (fun x hx => (heq.real_smooth hUinf hfix (hOU (hsO hx))).continuousAt.continuousWithinAt)
      ((heq.real_bijOn hUinf hfix).injOn.mono (hsO.trans hOU))
  have henergy := integrable_filled_circleEnergy_metric_sphere_map_iff hs hW
    heq.bijOn.injOn (fun x hx => hOU (hsO hx)) hf hg
    (fun x hx => finite_image_of_fixes_infty heq.bijOn.injOn hUinf hfix (hOU (hsO hx)))
    (fun x hx => mem_image_of_mem _ (hsO hx))
    (fun x => ((F ∘ sphereRealMap fi) x : UnitAddCircle))
    (fun x => (F x : UnitAddCircle)) (smoothCircleOn_coe hW hv)
    (fun x hx => (hpull x (hsO hx)).fun_comp (fun t : ℝ => (t : UnitAddCircle)))
  calc
    _ ↔ IntegrableOn (fieldEnergy
        (circleGradient (fun x => ((F ∘ sphereRealMap fi) x : UnitAddCircle)))
        (fun _ => 1)) (sphereRealMap f '' s) := by
      apply integrableOn_congr_fun _ himage
      intro y hy
      change covectorEnergy _ _ = covectorEnergy _ _
      rw [circleGradient_coe_eq_planarGradient hW hv (image_mono hsO hy)]
    _ ↔ IntegrableOn (fieldEnergy (circleGradient (fun x => (F x : UnitAddCircle))) g) s :=
      henergy
    _ ↔ _ := by
      apply integrableOn_congr_fun _ hs
      intro x hx
      change covectorEnergy _ _ = covectorEnergy _ _
      rw [circleGradient_coe_eq_planarGradient hO hF (hsO hx)]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.TransportedRealEnergy ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem transported_sphereRealFunction_eq
    (w : (ℝ × ℝ) → ℝ) (fi : Sphere → Sphere) :
    (sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere) =
      (w ∘ sphereRealMap fi) ∘ Complex.equivRealProdCLM := by
  funext z
  simp only [sphereRealFunction, sphereRealMap, comp_apply,
    ContinuousLinearEquiv.symm_apply_apply]
theorem transported_real_energy
    {f fi : Sphere → Sphere} {U V : Set Sphere}
    (heq : IsSmoothSphereEquivalence f fi U V) (hU : IsOpen U) (hV : IsOpen V)
    (hUinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty)
    (w : (ℝ × ℝ) → ℝ) (hw : ContDiffOn ℝ ∞ w (realChartDomain U))
    {g : (ℝ × ℝ) → PlanarMetric}
    (hf : ∀ p ∈ U, IsMetricConformalAt g f p)
    (hg : ∀ x ∈ realChartDomain U, (g x).PosDef)
    (hi : IntegrableOn (gradientEnergy w g) (realChartDomain U)) :
    ContDiffOn ℝ 1 ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere))
        (((↑) : ℂ → Sphere) ⁻¹' V) ∧
      IntegrableOn (euclideanGradientEnergy ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere)))
        (((↑) : ℂ → Sphere) ⁻¹' V) ∧
      (∫ z in (((↑) : ℂ → Sphere) ⁻¹' V),
        euclideanGradientEnergy ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere)) z) =
        ∫ x in realChartDomain U, gradientEnergy w g x := by
  have hO := isOpen_realChartDomain hU
  have hW := isOpen_realChartDomain hV
  have himage := (heq.real_bijOn hUinf hfix).image_eq
  obtain ⟨_, hsmooth, _⟩ := transported_real_coordinate heq hV hUinf hfix hO
    (Subset.refl _) w hw
  rw [himage] at hsmooth
  have hi' := (integrable_transported_real_coordinate_iff heq hV hUinf hfix
    hO (Subset.refl _) w hw hO.measurableSet (Subset.refl _) hf hg).mpr hi
  rw [himage] at hi'
  have hdomain : Complex.equivRealProdCLM ⁻¹' realChartDomain V =
      ((↑) : ℂ → Sphere) ⁻¹' V := by
    ext z
    simp only [mem_preimage, realChartDomain, ContinuousLinearEquiv.symm_apply_apply]
  have hsmooth1 : ContDiffOn ℝ 1 (w ∘ sphereRealMap fi) (realChartDomain V) :=
    hsmooth.of_le (by norm_num)
  obtain ⟨hci, hce⟩ := real_gradient_energy_in_complex_coordinates hW hW.measurableSet
    (Subset.refl _) hsmooth1 hi'
  rw [hdomain, ← transported_sphereRealFunction_eq] at hci hce
  refine ⟨?_, hci, hce.trans ?_⟩
  · rw [transported_sphereRealFunction_eq, ← hdomain]
    exact hsmooth1.comp Complex.equivRealProdCLM.contDiff.contDiffOn (fun _ hz => hz)
  · have hid := integral_transported_real_coordinate heq hV hUinf hfix hO
      (Subset.refl _) w hw hO.measurableSet (Subset.refl _) hf hg
    rwa [himage] at hid
theorem transported_real_energy_on_disk_le
    {f fi : Sphere → Sphere} {U V : Set Sphere}
    (heq : IsSmoothSphereEquivalence f fi U V) (hU : IsOpen U) (hV : IsOpen V)
    (hUinf : OnePoint.infty ∈ U) (hfix : f OnePoint.infty = OnePoint.infty)
    (w : (ℝ × ℝ) → ℝ) (hw : ContDiffOn ℝ ∞ w (realChartDomain U))
    {g : (ℝ × ℝ) → PlanarMetric}
    (hf : ∀ p ∈ U, IsMetricConformalAt g f p)
    (hg : ∀ x ∈ realChartDomain U, (g x).PosDef)
    (hi : IntegrableOn (gradientEnergy w g) (realChartDomain U)) (L : ℝ) :
    IntegrableOn (euclideanGradientEnergy ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere)))
        ((((↑) : ℂ → Sphere) ⁻¹' V) ∩ Metric.closedBall 0 L) ∧
      (∫ z in (((↑) : ℂ → Sphere) ⁻¹' V) ∩ Metric.closedBall 0 L,
        euclideanGradientEnergy ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere)) z) ≤
        ∫ x in realChartDomain U, gradientEnergy w g x := by
  obtain ⟨_, hfull, he⟩ := transported_real_energy heq hU hV hUinf hfix w hw hf hg hi
  refine ⟨hfull.mono_set inter_subset_left, ?_⟩
  rw [← he]
  exact setIntegral_mono_set hfull
    (ae_of_all _ (fun z => euclideanGradientEnergy_nonneg _ z))
    (Eventually.of_forall fun _ hz => hz.1)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.TerminalSourcePayment ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem TerminalComponentAssignment.parallel_line_payment_source_energy
    {I : Type*} [Fintype I] {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V)
    (heq : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (hV : IsCircleDomain V) (hinf : OnePoint.infty ∈ openCompletedRegion T)
    (hfix : f OnePoint.infty = OnePoint.infty)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : Vᶜ ⊆ ((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) L)
    (w : (ℝ × ℝ) → ℝ)
    (hw : ContDiffOn ℝ ∞ w (realChartDomain (openCompletedRegion T)))
    {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hTO : ∀ i, frontier (realJordanInterior (T i)) ⊆ O) (hwO : ContinuousOn w O)
    {g : (ℝ × ℝ) → PlanarMetric}
    (hmetric : ∀ p ∈ openCompletedRegion T, IsMetricConformalAt g f p)
    (hg : ∀ x ∈ realChartDomain (openCompletedRegion T), (g x).PosDef)
    (hi : IntegrableOn (gradientEnergy w g) (realChartDomain (openCompletedRegion T)))
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ y ∈ J, ∃ s t : ℝ, s < t ∧
      (horizontalLine y s : Sphere) ∈ V ∧ (horizontalLine y t : Sphere) ∈ V ∧
      horizontalLine y s ∈ closedBall 0 L ∧ horizontalLine y t ∈ closedBall 0 L ∧
      sphereRealFunction w (fi (horizontalLine y s)) = 0 ∧
      sphereRealFunction w (fi (horizontalLine y t)) = 1) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
      (∫ x in realChartDomain (openCompletedRegion T), gradientEnergy w g x) +
      2 * L * Real.sqrt (∑ i, Metric.diam (w '' frontier (realJordanInterior (T i))) ^ 2) := by
  have hU := isOpen_openCompletedRegion T
  obtain ⟨hv, _, _⟩ := transported_real_energy heq hU hV.1 hinf hfix w hw hmetric hg hi
  obtain ⟨hlocal, hle⟩ := transported_real_energy_on_disk_le heq hU hV.1 hinf hfix
    w hw hmetric hg hi L
  have hp := a.parallel_line_payment heq hV (heq.infty_mem_target hinf hfix)
    hL hbound w hO hTO hwO hv hlocal hJ hcross
  exact hp.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle)
      (mul_nonneg (Real.sqrt_nonneg _) hL)) le_rfl)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.TerminalLimitPayment ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem limiting_terminal_line_payment
    {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (T : (n : ℕ) → I n → ℂ ≃ₜ ℂ) (f fi : ℕ → Sphere → Sphere) (V : ℕ → Set Sphere)
    (a : ∀ n, TerminalComponentAssignment (T n) (f n) (V n))
    (heq : ∀ n, IsSmoothSphereEquivalence (f n) (fi n) (openCompletedRegion (T n)) (V n))
    (hV : ∀ n, IsCircleDomain (V n))
    (hinf : ∀ n, OnePoint.infty ∈ openCompletedRegion (T n))
    (hfix : ∀ n, f n OnePoint.infty = OnePoint.infty)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ n, (V n)ᶜ ⊆ ((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) L)
    (w : ℕ → (ℝ × ℝ) → ℝ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (realChartDomain (openCompletedRegion (T n))))
    (O : ℕ → Set (ℝ × ℝ)) (hO : ∀ n, IsOpen (O n))
    (hTO : ∀ n i, frontier (realJordanInterior (T n i)) ⊆ O n)
    (hwO : ∀ n, ContinuousOn (w n) (O n))
    (g : ℕ → (ℝ × ℝ) → PlanarMetric)
    (hmetric : ∀ n p, p ∈ openCompletedRegion (T n) → IsMetricConformalAt (g n) (f n) p)
    (hg : ∀ n x, x ∈ realChartDomain (openCompletedRegion (T n)) → (g n x).PosDef)
    (hi : ∀ n, IntegrableOn (gradientEnergy (w n) (g n))
      (realChartDomain (openCompletedRegion (T n))))
    (band : (n : ℕ) → I n → ℝ) (hband : ∀ n i, 0 ≤ band n i)
    {E B : ℝ} (hE : 0 ≤ E)
    (hbandnorm : ∀ n, Real.sqrt (∑ i, band n i ^ 2) ≤ B)
    (e δ : ℕ → ℝ) (he : Tendsto e atTop (𝓝 (E ^ 2))) (hδ : Tendsto δ atTop (𝓝 0))
    (henergy : ∀ᶠ n in atTop,
      (∫ x in realChartDomain (openCompletedRegion (T n)), gradientEnergy (w n) (g n) x) ≤ e n)
    (hexcess : ∀ᶠ n in atTop, Real.sqrt (∑ i,
      max (diam (w n '' frontier (realJordanInterior (T n i))) - band n i) 0 ^ 2) ≤ δ n)
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ᶠ n in atTop, ∀ y ∈ J, ∃ s t : ℝ, s < t ∧
      (horizontalLine y s : Sphere) ∈ V n ∧ (horizontalLine y t : Sphere) ∈ V n ∧
      horizontalLine y s ∈ closedBall 0 L ∧ horizontalLine y t ∈ closedBall 0 L ∧
      sphereRealFunction (w n) (fi n (horizontalLine y s)) = 0 ∧
      sphereRealFunction (w n) (fi n (horizontalLine y t)) = 1) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * E + 2 * L * B := by
  have hpay : ∀ᶠ n in atTop, (volume J).toReal ≤
      Real.sqrt Real.pi * L * Real.sqrt (e n) + 2 * L * (B + δ n) := by
    filter_upwards [hcross, henergy, hexcess] with n hn hnE hnA
    have hp := (a n).parallel_line_payment_source_energy (heq n) (hV n)
      (hinf n) (hfix n) hL (hbound n) (w n) (hw n) (hO n) (hTO n) (hwO n)
      (hmetric n) (hg n) (hi n) hJ hn
    have hcost := sqrt_sum_sq_le_of_excess_budget
      (fun i => diam (w n '' frontier (realJordanInterior (T n i)))) (band n)
      (fun _ => diam_nonneg) (hband n) (hbandnorm n) hnA
    exact hp.trans (add_le_add
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnE)
        (mul_nonneg (Real.sqrt_nonneg _) hL))
      (mul_le_mul_of_nonneg_left hcost (mul_nonneg (by norm_num) hL)))
  have hs : Tendsto (fun n => Real.sqrt (e n)) atTop (𝓝 E) := by
    simpa only [Function.comp_def, Real.sqrt_sq hE] using
      Real.continuous_sqrt.continuousAt.tendsto.comp he
  have ht : Tendsto (fun n => Real.sqrt Real.pi * L * Real.sqrt (e n) +
      2 * L * (B + δ n)) atTop (𝓝 (Real.sqrt Real.pi * L * E + 2 * L * B)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.mul hs).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.add hδ))
  exact ge_of_tendsto ht hpay
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.FiniteJordanModelInput ===
section
namespace CircleDomainRigidity
open Set Function
open FiniteTransfer
public def FiniteJordanModelUniformization : Prop :=
  ∀ (n : ℕ) (H : Fin n → ℂ ≃ₜ ℂ),
    Pairwise (Disjoint on fun i => closure (jordanInterior (H i))) →
    ∀ e : Sphere ≃ₜ Sphere, ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ IsConformalEquivalence f (e '' openCompletedRegion H) V
lemma finiteCircleUniformization_jordanModels (hfinite : FiniteCircleUniformization) :
    FiniteJordanModelUniformization := by
  intro n H hd e
  obtain ⟨V,f,hV,_hb,_hc,hf⟩ :=
    uniformize_finite_completion_after_homeomorphism hfinite H hd (W := ∅) e
      (empty_subset _) (fun _ h => h.elim)
  exact ⟨V,f ∘ e.symm,hV,hf⟩
namespace FiniteTransfer
lemma uniformize_finite_completion_of_jordan_models
    (hmodels : FiniteJordanModelUniformization)
    {I : Type*} [Finite I] (H : I → ℂ ≃ₜ ℂ)
    (hd : Pairwise (Disjoint on fun i => closure (jordanInterior (H i))))
    {W : Set Sphere} (e : Sphere ≃ₜ Sphere)
    (hW : W ⊆ openCompletedRegion H) (he : IsConformalOn e W) :
    ∃ (V : Set Sphere) (f : Sphere → Sphere),
      IsCircleDomain V ∧ BijOn f (openCompletedRegion H) V ∧ IsConformalOn f W ∧
        IsConformalEquivalence (f ∘ e.symm) (e '' openCompletedRegion H) V := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let a : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let H' : Fin (Fintype.card I) → ℂ ≃ₜ ℂ := fun i => H (a.symm i)
  have hd' : Pairwise (Disjoint on fun i => closure (jordanInterior (H' i))) :=
    fun _ _ hij => hd (a.symm.injective.ne hij)
  have hreg : openCompletedRegion H'=openCompletedRegion H := by
    apply congrArg compl
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨a.symm i,hi⟩
    · intro hp
      obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      apply mem_iUnion.mpr
      refine ⟨a i,?_⟩
      simpa only [H',a.symm_apply_apply] using hi
  obtain ⟨V,g,hV,hg⟩ := hmodels (Fintype.card I) H' hd' e
  rw [hreg] at hg
  refine ⟨V,g ∘ e,hV,hg.bijOn.comp e.injective.bijOn_image,
    hg.1.comp he (fun p hp => ⟨p,hW hp,rfl⟩),?_⟩
  have heq : (g ∘ e) ∘ e.symm=g := by funext p; simp only [comp_apply,e.apply_symm_apply]
  simpa only [heq] using hg
end FiniteTransfer
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.SmoothMetricUniformization ===
section
open Set Filter Function
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public def SmoothCompactMetricSphereUniformization : Prop :=
  ∀ (g : (ℝ × ℝ) → PlanarMetric), ContDiff ℝ ∞ g → (∀ z, (g z).PosDef) →
    (∃ R : ℝ, 0 < R ∧ ∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) →
    ∃ e : Sphere ≃ₜ Sphere, (∀ p, IsMetricConformalAt g e p) ∧
      (∀ p, IsSmoothSphereAt e p) ∧ (∀ p, IsSmoothSphereAt e.symm p)
theorem SmoothCompactMetricSphereUniformization.toMetric
    (h : SmoothCompactMetricSphereUniformization) : CompactMetricSphereUniformization := by
  intro g hg hpd hfar
  obtain ⟨e, he, _, _⟩ := h g hg hpd hfar
  exact ⟨e, he⟩
namespace FiniteTransfer
theorem smooth_finite_metric_circle_model
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    {I : Type*} [Finite I] (T : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (T i))))
    {K : Set (ℝ × ℝ)} (hKQ : sphericalCore K ⊆ openCompletedRegion T)
    (g : (ℝ × ℝ) → PlanarMetric) (hg : ContDiff ℝ ∞ g) (hPD : ∀ z, (g z).PosDef)
    (hfar : ∃ R : ℝ, 0 < R ∧ ∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1)
    (hcore : ∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) :
    ∃ (V : Set Sphere) (f fi : Sphere → Sphere), IsCircleDomain V ∧
      IsSmoothSphereEquivalence f fi (openCompletedRegion T) V ∧
      IsConformalOn f (sphericalCore K) ∧
      (∀ p ∈ openCompletedRegion T, IsMetricConformalAt g f p) := by
  obtain ⟨e, he, hes, heis⟩ := hcompact g hg hPD hfar
  have hecore : IsConformalOn e (sphericalCore K) := by
    apply metric_conformal_on_spherical_background (fun p _ => he p)
    intro z hz
    exact hcore.self_of_nhdsSet _ ((coe_mem_sphericalCore K z).mp hz)
  obtain ⟨V, f, hV, _, hfcore, hfconf⟩ :=
    uniformize_finite_completion_of_jordan_models hfinite T hdisj e hKQ hecore
  obtain ⟨ki, hki⟩ := hfconf.exists_smooth_inverse
    (e.isOpenMap _ (isOpen_openCompletedRegion T)) hV.1
  have hequiv : IsSmoothSphereEquivalence e e.symm (openCompletedRegion T)
      (e '' openCompletedRegion T) := by
    refine ⟨fun p _ => hes p, mapsTo_image _ _, fun p _ => heis p, ?_,
      fun p _ => e.symm_apply_apply p, fun p _ => e.apply_symm_apply p⟩
    rintro _ ⟨p, hp, rfl⟩
    simpa only [e.symm_apply_apply] using hp
  have heq : (f ∘ e.symm) ∘ e = f := by
    funext p
    simp only [Function.comp_apply, e.symm_apply_apply]
  refine ⟨V, f, e.symm ∘ ki, hV, ?_, hfcore, ?_⟩
  · simpa only [heq] using hequiv.trans hki
  · intro p hp
    simpa only [heq] using (he p).comp_conformal (hfconf.1 _ ⟨p, hp, rfl⟩)
theorem smooth_finite_metric_circle_model_fixing_infty
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    {I : Type*} [Finite I] (T : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (T i))))
    {K : Set (ℝ × ℝ)} (hKQ : sphericalCore K ⊆ openCompletedRegion T)
    (g : (ℝ × ℝ) → PlanarMetric) (hg : ContDiff ℝ ∞ g) (hPD : ∀ z, (g z).PosDef)
    (hfar : ∃ R : ℝ, 0 < R ∧ ∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1)
    (hcore : ∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) :
    ∃ (V : Set Sphere) (f fi : Sphere → Sphere), IsCircleDomain V ∧
      IsSmoothSphereEquivalence f fi (openCompletedRegion T) V ∧
      IsConformalOn f (sphericalCore K) ∧
      (∀ p ∈ openCompletedRegion T, IsMetricConformalAt g f p) ∧
      f OnePoint.infty = OnePoint.infty := by
  obtain ⟨V, f, fi, hV, hequiv, hfcore, hfmetric⟩ :=
    smooth_finite_metric_circle_model hcompact hfinite T hdisj hKQ g hg hPD hfar hcore
  let e := pointToInfinity (f OnePoint.infty)
  refine ⟨e '' V, e ∘ f, fi ∘ e.symm, pointToInfinity_preserves_circleDomain _ hV,
    hequiv.trans (smoothSphereEquivalence_pointToInfinity _ V), ?_, ?_, ?_⟩
  · exact (show IsConformalOn e univ from fun p _ =>
      isConformalAt_pointToInfinity _ p).comp hfcore (mapsTo_univ _ _)
  · intro p hp
    exact (hfmetric p hp).comp_conformal (isConformalAt_pointToInfinity _ _)
  · exact pointToInfinity_apply_self _
end FiniteTransfer
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.PrincipalFiniteModel ===
section
open Set Filter Function
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem conformal_neighborhood_of_infty
    {f : Sphere → Sphere} {U : Set Sphere} (hU : IsOpen U) (hinf : OnePoint.infty ∈ U)
    {g : (ℝ × ℝ) → PlanarMetric} (hf : ∀ p ∈ U, IsMetricConformalAt g f p)
    {R : ℝ} (hfar : ∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) :
    ∃ W : Set Sphere, IsOpen W ∧ OnePoint.infty ∈ W ∧ W ⊆ U ∧ IsConformalOn f W := by
  let C : Set ℂ := Complex.equivRealProdCLM.symm '' Metric.closedBall 0 R
  have hC : IsCompact C := (isCompact_closedBall (0 : ℝ × ℝ) R).image Complex.equivRealProdCLM.symm.continuous
  let W : Set Sphere := U \ ((↑) : ℂ → Sphere) '' C
  have hW : IsOpen W := hU.sdiff (hC.image OnePoint.continuous_coe).isClosed
  have hi : OnePoint.infty ∈ W := by
    refine ⟨hinf, ?_⟩
    rintro ⟨z, _, hz⟩
    exact OnePoint.coe_ne_infty z hz
  refine ⟨W, hW, hi, sdiff_subset, ?_⟩
  apply metric_conformal_on_spherical_background (fun p hp => hf p hp.1)
  intro z hz
  apply hfar
  intro hzball
  exact hz.2 ⟨z, ⟨Complex.equivRealProdCLM z, hzball,
    Complex.equivRealProdCLM.symm_apply_apply z⟩, rfl⟩
theorem smoothSphereEquivalence_affine (a b : ℂ) (ha : a ≠ 0) (U : Set Sphere) :
    IsSmoothSphereEquivalence (affineSphere a b ha) (affineSphere a b ha).symm U
      (affineSphere a b ha '' U) := by
  refine ⟨fun p _ => (show IsConformalOn (affineSphere a b ha) univ from
    fun q _ => isConformalAt_affineSphere a b ha q).isSmoothSphereAt isOpen_univ (mem_univ p),
    mapsTo_image _ _, fun p _ => ?_, ?_,
    fun p _ => (affineSphere a b ha).symm_apply_apply p,
    fun p _ => (affineSphere a b ha).apply_symm_apply p⟩
  · exact (show IsConformalOn (affineSphere a b ha).symm univ from
      fun q _ => isConformalAt_affineSphere_symm a b ha q).isSmoothSphereAt isOpen_univ (mem_univ p)
  · rintro _ ⟨p, hp, rfl⟩
    simpa only [(affineSphere a b ha).symm_apply_apply] using hp
namespace FiniteTransfer
theorem principal_finite_metric_circle_model
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    {I : Type*} [Finite I] (T : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (T i))))
    {K : Set (ℝ × ℝ)} (hKQ : sphericalCore K ⊆ openCompletedRegion T)
    (g : (ℝ × ℝ) → PlanarMetric) (hg : ContDiff ℝ ∞ g) (hPD : ∀ z, (g z).PosDef)
    (hfar : ∃ R : ℝ, 0 < R ∧ ∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1)
    (hcore : ∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) :
    ∃ (V : Set Sphere) (f fi : Sphere → Sphere), IsCircleDomain V ∧
      IsSmoothSphereEquivalence f fi (openCompletedRegion T) V ∧
      IsConformalOn f (sphericalCore K) ∧
      (∀ p ∈ openCompletedRegion T, IsMetricConformalAt g f p) ∧ IsPrincipalNormalized f := by
  obtain ⟨V, f, fi, hV, heq, hc, hm, hfix⟩ :=
    smooth_finite_metric_circle_model_fixing_infty hcompact hfinite T hdisj hKQ g hg hPD hfar hcore
  obtain ⟨R, _, hR⟩ := hfar
  obtain ⟨W, hW, hiW, hWU, hfW⟩ := conformal_neighborhood_of_infty
    (isOpen_openCompletedRegion T) (hKQ (infty_mem_sphericalCore K)) hm hR
  obtain ⟨a, b, ha, hnorm⟩ := principal_normalize_at_infty hW hfW
    (heq.bijOn.injOn.mono hWU) hiW hfix
  let e := affineSphere a b ha
  refine ⟨e '' V, e ∘ f, fi ∘ e.symm,
    isCircleDomain_image_mobius hV (affineMobius a b ha) e (affineSphere_eq_smul a b ha),
    heq.trans (smoothSphereEquivalence_affine a b ha V), ?_, ?_, hnorm⟩
  · exact (show IsConformalOn e univ from fun p _ =>
      isConformalAt_affineSphere a b ha p).comp hc (mapsTo_univ _ _)
  · intro p hp
    exact (hm p hp).comp_conformal (isConformalAt_affineSphere a b ha _)
end FiniteTransfer
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.FiniteModelCoordinates ===
section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem openCompletedRegion_subset_completedRegion {I : Type*} (T : I → ℂ ≃ₜ ℂ) :
    openCompletedRegion T ⊆ completedRegion T := by
  intro p hp hbad
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hbad
  exact hp (mem_iUnion.mpr ⟨i, z, subset_closure hz, rfl⟩)
theorem finite_metric_model_with_coordinates
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    {I : Type*} [Finite I] (T : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (T i))))
    {K : Set (ℝ × ℝ)} (hKQ : sphericalCore K ⊆ openCompletedRegion T)
    (g : (ℝ × ℝ) → PlanarMetric) (hg : ContDiff ℝ ∞ g) (hPD : ∀ z, (g z).PosDef)
    (hfar : ∃ R : ℝ, 0 < R ∧ ∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1)
    (hcore : ∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1)
    {n : ℕ} (O : Fin n → Set (ℝ × ℝ)) (hO : ∀ l, IsOpen (O l))
    (hOU : ∀ l, O l ⊆ realChartDomain (openCompletedRegion T))
    (F : Fin n → (ℝ × ℝ) → UnitAddCircle) (hF : ∀ l, SmoothCircleOn (F l) (O l)) :
    ∃ (V : Set Sphere) (f fi : Sphere → Sphere), IsCircleDomain V ∧
      IsSmoothSphereEquivalence f fi (openCompletedRegion T) V ∧
      IsConformalOn f (sphericalCore K) ∧ IsPrincipalNormalized f ∧
      (∀ l, IsOpen (sphereRealMap f '' O l) ∧
        SmoothCircleOn (F l ∘ sphereRealMap fi) (sphereRealMap f '' O l) ∧
        (∀ x ∈ O l, ((F l ∘ sphereRealMap fi) ∘ sphereRealMap f) =ᶠ[𝓝 x] F l)) ∧
      (∀ l (s : Set (ℝ × ℝ)), MeasurableSet s → s ⊆ O l →
        (∫ y in sphereRealMap f '' s,
          fieldEnergy (circleGradient (F l ∘ sphereRealMap fi)) (fun _ => 1) y) =
        ∫ x in s, fieldEnergy (circleGradient (F l)) g x) := by
  obtain ⟨V, f, fi, hV, hequiv, hconf, hmetric, hnorm⟩ :=
    principal_finite_metric_circle_model hcompact hfinite T hdisj hKQ
      g hg hPD hfar hcore
  have hinf := hKQ (infty_mem_sphericalCore K)
  have hfix := hnorm.1
  refine ⟨V, f, fi, hV, hequiv, hconf, hnorm, ?_, ?_⟩
  · intro l
    exact transported_circle_coordinate hequiv hV.1 hinf hfix (hO l) (hOU l) (F l) (hF l)
  · intro l s hs hsO
    exact integral_transported_circle_coordinate hequiv hV.1 hinf hfix
      (hO l) (hOU l) (F l) (hF l) hs hsO hmetric (fun x _ => hPD x)
theorem finite_metric_model_with_masked_fillings
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    {I : Type*} [Finite I] (T : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (T i))))
    {K Ω : Set (ℝ × ℝ)} (hKQ : sphericalCore K ⊆ openCompletedRegion T)
    (hQΩ : realChartDomain (completedRegion T) ⊆ Ω)
    (g : (ℝ × ℝ) → PlanarMetric) (hg : ContDiff ℝ ∞ g) (hPD : ∀ z, (g z).PosDef)
    (hfar : ∃ R : ℝ, 0 < R ∧ ∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1)
    (hcore : ∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1)
    {J : Type*} {n : ℕ} {D : J → Set (ℝ × ℝ)} {M : Fin n → Set (ℝ × ℝ)}
    {v F : Fin n → (ℝ × ℝ) → UnitAddCircle}
    (hF : IsMaskedFilledCircleFamily D Ω M v F) :
    ∃ (V : Set Sphere) (f fi : Sphere → Sphere), IsCircleDomain V ∧
      IsSmoothSphereEquivalence f fi (openCompletedRegion T) V ∧
      IsConformalOn f (sphericalCore K) ∧ IsPrincipalNormalized f ∧
      (∀ l, IsOpen (sphereRealMap f '' (realChartDomain (openCompletedRegion T) ∩ interior (M l))) ∧
        SmoothCircleOn (F l ∘ sphereRealMap fi)
          (sphereRealMap f '' (realChartDomain (openCompletedRegion T) ∩ interior (M l))) ∧
        (∀ x ∈ realChartDomain (openCompletedRegion T) ∩ interior (M l),
          ((F l ∘ sphereRealMap fi) ∘ sphereRealMap f) =ᶠ[𝓝 x] F l)) ∧
      (∀ l (s : Set (ℝ × ℝ)), MeasurableSet s →
        s ⊆ realChartDomain (openCompletedRegion T) ∩ interior (M l) →
        (∫ y in sphereRealMap f '' s,
          fieldEnergy (circleGradient (F l ∘ sphereRealMap fi)) (fun _ => 1) y) =
        ∫ x in s, fieldEnergy (circleGradient (F l)) g x) := by
  apply finite_metric_model_with_coordinates hcompact hfinite T hdisj hKQ g hg hPD hfar hcore
    (fun l => realChartDomain (openCompletedRegion T) ∩ interior (M l))
    (fun _ => (isOpen_realChartDomain (isOpen_openCompletedRegion T)).inter isOpen_interior)
    (fun _ => inter_subset_left) F
  intro l x hx
  exact hF.1 l x ⟨hQΩ (openCompletedRegion_subset_completedRegion T hx.1), hx.2⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.RealFiniteModel ===
section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem finite_metric_model_with_real_fillings
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    {I : Type*} [Finite I] (T : I → ℂ ≃ₜ ℂ)
    (hdisj : Pairwise (Disjoint on fun i => closure (jordanInterior (T i))))
    {K Ω : Set (ℝ × ℝ)} (hKQ : sphericalCore K ⊆ openCompletedRegion T)
    (hQΩ : realChartDomain (completedRegion T) ⊆ Ω)
    (g : (ℝ × ℝ) → PlanarMetric) (hg : ContDiff ℝ ∞ g) (hPD : ∀ z, (g z).PosDef)
    (hfar : ∃ R : ℝ, 0 < R ∧ ∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1)
    (hcore : ∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1)
    {J : Type*} {n : ℕ} {D : J → Set (ℝ × ℝ)}
    {v F : Fin n → (ℝ × ℝ) → ℝ}
    (hF : IsFilledCoordinateFamily D Ω v F) :
    ∃ (V : Set Sphere) (f fi : Sphere → Sphere), IsCircleDomain V ∧
      IsSmoothSphereEquivalence f fi (openCompletedRegion T) V ∧
      IsConformalOn f (sphericalCore K) ∧ IsPrincipalNormalized f ∧
      (∀ l, ContDiffOn ℝ ∞ (F l ∘ sphereRealMap fi) (realChartDomain V) ∧
        ∀ x ∈ realChartDomain (openCompletedRegion T),
          ((F l ∘ sphereRealMap fi) ∘ sphereRealMap f) =ᶠ[𝓝 x] F l) ∧
      (∀ l (s : Set (ℝ × ℝ)), MeasurableSet s → s ⊆ realChartDomain (openCompletedRegion T) →
        (∫ y in sphereRealMap f '' s,
          gradientEnergy (F l ∘ sphereRealMap fi) (fun _ => 1) y) =
          ∫ x in s, gradientEnergy (F l) g x) ∧
      (∀ p ∈ openCompletedRegion T, IsMetricConformalAt g f p) := by
  obtain ⟨V, f, fi, hV, heq, hconf, hmetric, hnorm⟩ :=
    principal_finite_metric_circle_model hcompact hfinite T hdisj hKQ g hg hPD hfar hcore
  have hinf := hKQ (infty_mem_sphericalCore K)
  have hO : IsOpen (realChartDomain (openCompletedRegion T)) :=
    isOpen_realChartDomain (isOpen_openCompletedRegion T)
  have hFO (l : Fin n) : ContDiffOn ℝ ∞ (F l) (realChartDomain (openCompletedRegion T)) :=
    (hF.1 l).mono (fun _ hx => hQΩ (openCompletedRegion_subset_completedRegion T hx))
  have himage : sphereRealMap f '' realChartDomain (openCompletedRegion T) =
      realChartDomain V := (heq.real_bijOn hinf hnorm.1).image_eq
  refine ⟨V, f, fi, hV, heq, hconf, hnorm, ?_, ?_, hmetric⟩
  · intro l
    obtain ⟨_, hsmooth, hpull⟩ := transported_real_coordinate heq hV.1 hinf hnorm.1
      hO (Subset.refl _) (F l) (hFO l)
    exact ⟨himage ▸ hsmooth, hpull⟩
  · intro l s hs hsO
    exact integral_transported_real_coordinate heq hV.1 hinf hnorm.1 hO (Subset.refl _)
      (F l) (hFO l) hs hsO hmetric (fun x _ => hPD x)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.PrincipalRealTransfer ===
section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem principal_real_coordinate_transfer_from_grid
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    {I J : Type*} [Finite I] [Fintype J] {n N : ℕ} (hn : 0 < n)
    (T : I → ℂ ≃ₜ ℂ) (H : J → ℂ ≃ₜ ℂ)
    (hT : Pairwise (Disjoint on fun i => closure (jordanInterior (T i))))
    (hH : Pairwise (Disjoint on fun j => closure (jordanInterior (H j))))
    {G B : Set Sphere} (hG : IsOpen G) (π : Sphere → Sphere)
    (hbad : ∀ x ∈ Gᶜ, π x ∈ B)
    (hcover : π ⁻¹' B ⊆ sphericalDiskUnion T ∪ sphericalDiskUnion H)
    {K : Set (ℝ × ℝ)} (hK : IsClosed K) (hKc : IsCompact (closure Kᶜ))
    (hKG : K ⊆ realChartDomain G) (hKQ : sphericalCore K ⊆ openCompletedRegion T)
    (u : Fin n → (ℝ × ℝ) → ℝ) (hu : ∀ l, ContDiffOn ℝ ∞ (u l) (realChartDomain G))
    (hu2 : ∀ l, MemLp (planarGradient (u l)) 2 (volume.restrict (realChartDomain G)))
    (χ : (ℝ × ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχzero : ∀ᶠ z in 𝓝ˢ K, χ z = 0)
    (hHC : ∀ j, Disjoint (closedTerminalCap (H j)) (cutoffCore χ))
    (hboundary : ∀ j z, z ∈ frontier (jordanInterior (H j)) → (z : Sphere) ∈ G)
    {X : Type*} [TopologicalSpace X] (U : Set X) (hU : IsOpen U)
    (f : Fin n → X → ℝ) (hf : ∀ l, ContinuousOn (f l) U) (q : ℂ → X)
    (hUq : ∀ j z, z ∈ frontier (jordanInterior (H j)) → q z ∈ U)
    (hlift : ∀ j l z, z ∈ frontier (jordanInterior (H j)) →
      (u l (Complex.equivRealProdCLM z) : UnitAddCircle) = (f l (q z) : UnitAddCircle))
    (θ : Fin n → ℝ)
    (hgrid : ∀ j, ∃ k : ℕ, ∀ l : Fin n, l.val ≠ k →
      Disjoint (frontier (jordanInterior (H j)))
        (q ⁻¹' (⋃ r, reciprocalBandLevel U (f l) (θ l) N r)))
    (hvi : ∀ k, IntegrableOn (coordinateWedges (natCoordinateFamily
      (cutoffCoordinateFamily u χ (reciprocalGridStep N)
        (staircaseWidth (reciprocalGridStep N) k) θ)) n) (realChartDomain G \ K))
    {ε : ℝ} (hgood : ∃ᶠ k in atTop,
      (∫ z in realChartDomain G \ K, coordinateWedges (natCoordinateFamily
        (cutoffCoordinateFamily u χ (reciprocalGridStep N)
          (staircaseWidth (reciprocalGridStep N) k) θ)) n z) < ε / 2)
    (k₀ : ℕ) :
    ∃ (k : ℕ) (F : Fin n → (ℝ × ℝ) → ℝ) (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric)
      (V : Set Sphere) (φ φi : Sphere → Sphere),
      k₀ ≤ k ∧ IsFilledCoordinateFamily (fun j => realJordanInterior (H j))
        (realChartDomain G ∪ ⋃ j, realJordanInterior (H j))
        (cutoffCoordinateFamily u χ (reciprocalGridStep N)
          (staircaseWidth (reciprocalGridStep N) k) θ) F ∧
      (∀ᶠ z in 𝓝ˢ K, ∀ l, F l z = u l z) ∧
      0 < R ∧ ContDiff ℝ ∞ g ∧ (∀ z, (g z).PosDef) ∧
      (∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) ∧
      (∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) ∧
      (∑ l ∈ Finset.range n, ∫ z in realChartDomain (completedRegion T) \ K,
        gradientEnergy (natCoordinateFamily F l) g z) < ε ∧
      (∀ l : ℕ, l < n → ∀ E : Set (ℝ × ℝ), MeasurableSet E → E ⊆ K →
        (∫ z in realChartDomain (completedRegion T) \ E,
          gradientEnergy (natCoordinateFamily F l) g z) <
          (∫ z in realChartDomain G \ E, gradientEnergy (natCoordinateFamily u l)
            (fun z => sphericalMetricFactor z • 1) z) + ε) ∧
      IsCircleDomain V ∧ IsSmoothSphereEquivalence φ φi (openCompletedRegion T) V ∧
      IsConformalOn φ (sphericalCore K) ∧ IsPrincipalNormalized φ ∧
      (∀ l, ContDiffOn ℝ ∞ (F l ∘ sphereRealMap φi) (realChartDomain V) ∧
        ∀ x ∈ realChartDomain (openCompletedRegion T),
          ((F l ∘ sphereRealMap φi) ∘ sphereRealMap φ) =ᶠ[𝓝 x] F l) ∧
      (∀ l (s : Set (ℝ × ℝ)), MeasurableSet s → s ⊆ realChartDomain (openCompletedRegion T) →
        (∫ y in sphereRealMap φ '' s,
          gradientEnergy (F l ∘ sphereRealMap φi) (fun _ => 1) y) =
          ∫ x in s, gradientEnergy (F l) g x) ∧
      (∀ p ∈ openCompletedRegion T, IsMetricConformalAt g φ p) ∧
      (∀ l, IntegrableOn (gradientEnergy (F l) g) (realChartDomain (completedRegion T))) := by
  obtain ⟨k, F, R, g, hk, hF, hretain, hR, hg, hPD, hcore, hfar, htotal, hlocal⟩ :=
    real_coordinate_transfer_from_grid hn T H hH hG π hbad hcover hK hKc hKG
      u hu hu2 χ hχ hχzero hHC hboundary U hU f hf q hUq hlift θ hgrid hvi hgood k₀
  have hQΩ := real_completedRegion_subset_extension T H G B π hbad hcover
  obtain ⟨V, φ, φi, hV, heq, hconf, hnorm, hsmooth, henergy, hmetric⟩ :=
    finite_metric_model_with_real_fillings hcompact hfinite T hT hKQ hQΩ
      g hg hPD ⟨R, hR, hfar⟩ hcore hF
  refine ⟨k, F, R, g, V, φ, φi, hk, hF, hretain, hR, hg, hPD, hcore, hfar,
    htotal, hlocal, hV, heq, hconf, hnorm, hsmooth, henergy, hmetric, ?_⟩
  intro l
  apply integrableOn_gradientEnergy_with_cofinite_core
    ((isOpen_realChartDomain hG).union (isOpen_iUnion fun j =>
      (realJordanInterior_geometry (H j)).1))
    (isClosed_real_completedRegion T) hQΩ hK hKc hKG (hF.1 l)
    (integrable_gradientEnergy_spherical_of_memLp (hu2 l))
    (hretain.mono fun _ hz => hz l) hg.continuous hPD hcore
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RetainedTerminalGeometry ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem PhysicalTerminalDisks.core_subset_openCompletedRegion
    {I : Type*} {G B C : Set Sphere} {π : Sphere → Sphere}
    {p : I → Sphere} {O : I → Set Sphere} (D : PhysicalTerminalDisks G π B p O)
    (havoid : ∀ i, Disjoint (closedTerminalCap (D.H i)) C) :
    C ⊆ openCompletedRegion D.H := by
  intro x hx hbad
  obtain ⟨i, hi⟩ := mem_iUnion.mp hbad
  exact Set.disjoint_left.mp (havoid i) hi hx
theorem exists_retained_physical_terminals_with_staircase_bound
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    {I L : Type*} [Fintype I] [Fintype L]
    {G C : Set Sphere} (hG : IsOpen G) (hC : IsCompact C) (hCG : C ⊆ G)
    (hinfty : OnePoint.infty ∈ C)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π)
    (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ))
    (p : I → Sphere) (hp : Injective p) (hpB : ∀ i, p i ∈ π '' Gᶜ)
    (O : I → Set Sphere) (hO : ∀ i, O i ∈ 𝓝 (p i))
    (U : I → Set Sphere) (u : I → L → Sphere → ℝ) (M : I → L → ℝ)
    (hM : ∀ i l x, x ∈ U i → |u i l x| ≤ M i l)
    (hphysical : ∀ i (z : ℂ), (z : Sphere) ∈ G → π (z : Sphere) ∈ O i →
      π (z : Sphere) ∈ U i)
    (active : I → L → Prop) (c : I → L → ℝ)
    (hbudget : ∀ i l, active i l →
      limsup (u i l) (𝓝[U i] (p i)) - liminf (u i l) (𝓝[U i] (p i)) ≤ c i l)
    {h : ℝ} (hh : 0 < h) :
    ∃ D : PhysicalTerminalDisks G π (π '' Gᶜ) p O,
      (∀ i, Disjoint (closedTerminalCap (D.H i)) C) ∧
      C ⊆ openCompletedRegion D.H ∧
      ∀ i l, active i l → ∀ δ θ : ℝ,
        ∀ x ∈ frontier (jordanInterior (D.H i)),
        ∀ y ∈ frontier (jordanInterior (D.H i)),
        |shiftedStaircase h δ θ (u i l (π (x : Sphere))) -
          shiftedStaircase h δ θ (u i l (π (y : Sphere)))| ≤ c i l + 4 * h := by
  have hsafe := quotient_core_safe_open π hπ hC hCG hr
  let O' : I → Set Sphere := fun i => O i ∩ (π '' C)ᶜ
  have hO' (i : I) : O' i ∈ 𝓝 (p i) :=
    inter_mem (hO i) (hsafe.1.mem_nhds (hsafe.2.1 (hpB i)))
  have hpinfty (i : I) : p i ≠ π OnePoint.infty := by
    intro heq
    exact hsafe.2.1 (hpB i) (heq ▸ mem_image_of_mem π hinfty)
  obtain ⟨D, hosc⟩ := exists_physical_terminals_with_uniform_staircase_oscillation
    hsard hsch G π hπ hclosed hsurj hr
      (hG.isClosed_compl.isCompact.image hπ).isClosed hTD
      (fun x hx => mem_image_of_mem π hx) p hp hpB hpinfty O' hO' U u M hM
      (fun i z hz hzi => hphysical i z hz hzi.1) active c hbudget hh
  let D' : PhysicalTerminalDisks G π (π '' Gᶜ) p O :=
    { D with closure_subset := fun i z hz => (D.closure_subset i hz).1 }
  have havoid (i : I) : Disjoint (closedTerminalCap (D'.H i)) C :=
    D.closure_disjoint_core (fun _ _ hz => hz.2) i
  exact ⟨D', havoid, D'.core_subset_openCompletedRegion havoid, hosc⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.GeometricGridAssembly ===
section
open Set Function Filter
open scoped Topology Manifold ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
theorem boundary_oscillation_le_of_band
    {U : Set Sphere} {f : Sphere → ℝ} {M a b : ℝ} {p : Sphere}
    (hM : ∀ x ∈ U, |f x| ≤ M) (hp : p ∈ closure U)
    (hband : {t : ℝ | (p, t) ∈ intervalFiberHull (clusterGraph U f)} = Icc a b) :
    limsup f (𝓝[U] p) - liminf f (𝓝[U] p) ≤ b - a := by
  let : NeBot (𝓝[U] p) := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hb : ∀ᶠ x in 𝓝[U] p, -M ≤ f x ∧ f x ≤ M := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact abs_le.mp (hM x hx)
  have hlo := isBoundedUnder_of_eventually_ge (hb.mono (fun _ hx => hx.1))
  have hhi := isBoundedUnder_of_eventually_le (hb.mono (fun _ hx => hx.2))
  have hle := liminf_le_limsup hhi hlo
  have heq := intervalFiberHull_clusterGraph_eq_boundary_band hM hp
  have ha : liminf f (𝓝[U] p) ∈ Icc a b := by
    rw [← hband, heq]
    exact ⟨le_rfl, hle⟩
  have hb' : limsup f (𝓝[U] p) ∈ Icc a b := by
    rw [← hband, heq]
    exact ⟨hle, le_rfl⟩
  linarith [ha.1, hb'.2]
theorem exists_geometric_grid_assembly
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (G : Set Sphere) (hG : IsOpen G) (π : Sphere → Sphere)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ))
    (C : Set Sphere) (hC : IsCompact C) (hCG : C ⊆ G) (hinfty : OnePoint.infty ∈ C)
    {n N : ℕ} {S : Type*}
    (U : Set Sphere) (f : Fin n → Sphere → ℝ) (M : Fin n → ℝ)
    (hbounded : ∀ l x, x ∈ U → |f l x| ≤ M l)
    (hphysical : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ U)
    (σ : S → Sphere) (hσ : Injective σ) (hσB : ∀ s, σ s ∈ π '' Gᶜ)
    (hσU : ∀ s, σ s ∈ closure U)
    (a b : Fin n → S → ℝ) (θ : Fin n → ℝ) (F : Set S)
    (hband : ∀ l s, {t : ℝ | (σ s, t) ∈ intervalFiberHull (clusterGraph U (f l))} =
      Icc (a l s) (b l s))
    (hfin : (gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ).Finite)
    (O : (gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ) → Set Sphere)
    (hO : ∀ s : gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ,
      O s ∈ 𝓝 (σ s))
    (hfree : ∀ x ∈ π '' Gᶜ, x ∉ range σ → ∀ l,
      ∃ v : ℝ, {t : ℝ | (x, t) ∈ intervalFiberHull (clusterGraph U (f l))} = {v})
    (hcompat : OrderedBandGridCompatibility U f θ N (π '' Gᶜ) σ) :
    ∃ (D : PhysicalTerminalDisks G π (π '' Gᶜ)
        (fun s : gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ => σ s) O)
      (m : ℕ) (H : Fin m → ℂ ≃ₜ ℂ) (γ : Fin m → Circle → ℂ),
      (∀ s, Disjoint (closedTerminalCap (D.H s)) C) ∧
      C ⊆ openCompletedRegion D.H ∧
      (∀ s l, ∀ δ η : ℝ, ∀ x ∈ frontier (jordanInterior (D.H s)),
        ∀ y ∈ frontier (jordanInterior (D.H s)),
        |shiftedStaircase (reciprocalGridStep N) δ η (f l (π (x : Sphere))) -
          shiftedStaircase (reciprocalGridStep N) δ η (f l (π (y : Sphere)))| ≤
            (b l s - a l s) + 4 * reciprocalGridStep N) ∧
      Pairwise (Disjoint on fun j => closure (jordanInterior (H j))) ∧
      (∀ s j, Disjoint (closure (jordanInterior (D.H s))) (closure (jordanInterior (H j)))) ∧
      (∀ j, Disjoint (closedTerminalCap (H j)) C) ∧
      π ⁻¹' (π '' Gᶜ) ⊆ sphericalDiskUnion D.H ∪ sphericalDiskUnion H ∧
      C ⊆ completionCore D.H H ∧ completionCore D.H H ⊆ G ∧
      (∀ j, ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (γ j) ∧ Topology.IsEmbedding (γ j) ∧
        frontier (jordanInterior (H j)) = range (γ j) ∧
        (∀ z ∈ frontier (jordanInterior (H j)), (z : Sphere) ∈ G ∧ π (z : Sphere) ∉ π '' Gᶜ) ∧
        ∃ k : ℕ, ∀ l : Fin n, l.val ≠ k →
          Disjoint (frontier (jordanInterior (H j)))
            ((fun z : ℂ => π (z : Sphere)) ⁻¹' (⋃ r, reciprocalBandLevel U (f l) (θ l) N r))) := by
  let : Fintype (gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ) := hfin.fintype
  obtain ⟨D, hD, hCQ, hosc⟩ := exists_retained_physical_terminals_with_staircase_bound
    hsard hsch hG hC hCG hinfty π hπ hclosed hsurj hr hTD
    (fun s : gridTerminalIndices F (reciprocalGridStep N) upperPair a b θ => σ s)
    (hσ.comp Subtype.val_injective) (fun s => hσB s) O hO
    (fun _ => U) (fun _ l => f l) (fun _ l => M l) (fun _ => hbounded)
    (fun _ z hz _ => hphysical z hz) (fun _ _ => True) (fun s l => b l s - a l s)
    (fun s l _ => boundary_oscillation_le_of_band (hbounded l) (hσU s) (hband l s))
    (reciprocalGridStep_pos N)
  obtain ⟨m, H, γ, hHd, hDH, hHC, hcover, hCC, hCG', hcurves⟩ :=
    exists_geometric_completion_for_grid hsard hsch G π hπ hclosed hsurj hr
      (hG.isClosed_compl.isCompact.image hπ).isClosed rfl hTD hC hCG hinfty
      U f M hbounded σ hσB a b θ F hband hfin O D hD
      (fun x hx => hfree x hx.1) (fun x hx => hcompat x hx.1)
  exact ⟨D, m, H, γ, hD, hCQ, fun s l => hosc s l trivial,
    hHd, hDH, hHC, hcover, hCC, hCG', hcurves⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.GridCompatibility ===
section
open Set MeasureTheory Function ProbabilityTheory
namespace CircleDomainRigidity.FiniteTransfer
theorem absolutelyContinuous_pi_fin {T : Type*} [MeasurableSpace T] :
    ∀ (n : ℕ) (μ ν : Fin n → Measure T) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)],
      (∀ i, μ i ≪ ν i) → Measure.pi μ ≪ Measure.pi ν := by
  intro n
  induction n with
  | zero =>
      intro μ ν _ _ _
      rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | succ n ih =>
      intro μ ν _ _ h
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => T) 0
      have hμ := measurePreserving_piFinSuccAbove μ (0 : Fin (n + 1))
      have hν := measurePreserving_piFinSuccAbove ν (0 : Fin (n + 1))
      have htail := ih (fun i => μ ((0 : Fin (n + 1)).succAbove i))
        (fun i => ν ((0 : Fin (n + 1)).succAbove i))
        (fun i => h ((0 : Fin (n + 1)).succAbove i))
      have hprod := (h 0).prod htail
      have hback := hprod.map e.symm.measurable
      rw [← hμ.map_eq, ← hν.map_eq] at hback
      change ((Measure.pi μ).map e).map e.symm ≪ ((Measure.pi ν).map e).map e.symm at hback
      have heid : e.symm ∘ e = id := by funext x; exact e.symm_apply_apply x
      simpa only [Measure.map_map e.symm.measurable e.measurable, heid, Measure.map_id] using hback
theorem quasiMeasurePreserving_translated_grid_level {h : ℝ}
    (_hh : 0 < h) (hsmall : h ≤ 1) (c : ℝ) :
    Measure.QuasiMeasurePreserving (fun θ : ℝ => ((θ + c : ℝ) : UnitAddCircle))
      (shiftLaw h) volume := by
  have hle : volume.restrict (Icc (0 : ℝ) h) ≤ volume.restrict (Icc (0 : ℝ) 1) :=
    Measure.restrict_mono (Icc_subset_Icc_right hsmall) le_rfl
  have hac : shiftLaw h ≪ volume.restrict (Ioc (0 : ℝ) (0 + 1)) := by
    rw [shiftLaw_eq, zero_add, restrict_Ioc_eq_restrict_Icc]
    exact (Measure.absolutelyContinuous_of_le hle).smul_left _
  have hquot := (AddCircle.measurePreserving_mk (T := (1 : ℝ)) 0).quasiMeasurePreserving.mono_left hac
  have htranslate := (measurePreserving_add_right (volume : Measure UnitAddCircle)
    (c : UnitAddCircle)).quasiMeasurePreserving
  have heq : (fun θ : ℝ => ((θ + c : ℝ) : UnitAddCircle)) =
      (fun x : UnitAddCircle => x + (c : UnitAddCircle)) ∘ QuotientAddGroup.mk := by
    funext θ; exact AddCircle.coe_add (1 : ℝ) θ c
  rw [heq]; exact htranslate.comp hquot
theorem quasiMeasurePreserving_grid_levels {n : ℕ} {h : ℝ}
    (hh : 0 < h) (hsmall : h ≤ 1) (c : Fin n → ℝ) :
    Measure.QuasiMeasurePreserving
      (fun θ : Fin n → ℝ => fun i => ((θ i + c i : ℝ) : UnitAddCircle))
      (Measure.pi (fun _ : Fin n => shiftLaw h))
      (Measure.pi (fun _ : Fin n => volume)) := by
  let := shiftLaw_isProbabilityMeasure hh
  have hf i := quasiMeasurePreserving_translated_grid_level hh hsmall (c i)
  refine ⟨measurable_pi_iff.mpr (fun i => (hf i).measurable.comp (measurable_pi_apply i)), ?_⟩
  rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable)]
  exact absolutelyContinuous_pi_fin n _ _ (fun i => (hf i).absolutelyContinuous)
theorem measurePreserving_distinct_grid_labels {m n : ℕ} {h : ℝ}
    (hh : 0 < h) (labels : Fin n → Fin m) (hinj : Injective labels) :
    MeasurePreserving (fun θ : Fin m → ℝ => fun j => θ (labels j))
      (Measure.pi (fun _ : Fin m => shiftLaw h))
      (Measure.pi (fun _ : Fin n => shiftLaw h)) := by
  let := shiftLaw_isProbabilityMeasure hh
  have hind := (iIndepFun_pi (μ := fun _ : Fin m => shiftLaw h)
    (X := fun _ => id) (fun _ => aemeasurable_id)).precomp hinj
  refine ⟨measurable_pi_iff.mpr (fun j => measurable_pi_apply (labels j)), ?_⟩
  have hmap := hind.map_fun_eq_pi_map (fun j => (measurable_pi_apply (labels j)).aemeasurable)
  simpa only [(measurePreserving_eval (fun _ : Fin m => shiftLaw h) _).map_eq] using hmap
theorem ae_grid_tuple_avoids_null_event {m d : ℕ} {h : ℝ}
    (hh : 0 < h) (hsmall : h ≤ 1) (labels : Fin (d + 1) → Fin m)
    (hinj : Injective labels) (c : Fin (d + 1) → ℝ)
    (E : Set (UnitAddCircle × (Fin d → UnitAddCircle)))
    (hE : (volume.prod (Measure.pi (fun _ : Fin d => volume))) E = 0) :
    ∀ᵐ θ ∂Measure.pi (fun _ : Fin m => shiftLaw h),
      (((θ (labels 0) + c 0 : ℝ) : UnitAddCircle),
        fun i : Fin d => ((θ (labels i.succ) + c i.succ : ℝ) : UnitAddCircle)) ∉ E := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => UnitAddCircle) 0
  have he := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (d + 1) => (volume : Measure UnitAddCircle)) 0).quasiMeasurePreserving
  have hq := he.comp ((quasiMeasurePreserving_grid_levels hh hsmall c).comp
    (measurePreserving_distinct_grid_labels hh labels hinj).quasiMeasurePreserving)
  have hn := hq.preimage_null hE
  change (Measure.pi (fun _ : Fin m => shiftLaw h))
    {θ | (((θ (labels 0) + c 0 : ℝ) : UnitAddCircle),
      fun i : Fin d => ((θ (labels ((0 : Fin (d + 1)).succAbove i)) +
        c ((0 : Fin (d + 1)).succAbove i) : ℝ) : UnitAddCircle)) ∈ E} = 0 at hn
  apply ae_iff.mpr
  simpa only [not_not, ofPred_mem_eq, Fin.succAbove_zero] using hn
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.GridFamilies ===
section
open Set MeasureTheory Function
namespace CircleDomainRigidity.FiniteTransfer
theorem ae_all_grid_tuples_avoid_null_events {m : ℕ} {h : ℝ}
    (hh : 0 < h) (hsmall : h ≤ 1)
    (E : (d : ℕ) → (Fin (d + 1) → Fin m) →
      Set (UnitAddCircle × (Fin d → UnitAddCircle)))
    (hE : ∀ d labels, Injective labels →
      (volume.prod (Measure.pi (fun _ : Fin d => volume))) (E d labels) = 0) :
    ∀ᵐ θ ∂Measure.pi (fun _ : Fin m => shiftLaw h),
      ∀ (d : ℕ) (labels : Fin (d + 1) → Fin m), Injective labels →
      ∀ k : Fin (d + 1) → ℤ,
        (((θ (labels 0) + (k 0 : ℝ) * h : ℝ) : UnitAddCircle),
          fun i : Fin d =>
            ((θ (labels i.succ) + (k i.succ : ℝ) * h : ℝ) : UnitAddCircle)) ∉
          E d labels := by
  apply ae_all_iff.mpr
  intro d
  apply ae_all_iff.mpr
  intro labels
  by_cases hi : Injective labels
  · have hall := ae_all_iff.mpr (fun k : Fin (d + 1) → ℤ =>
      ae_grid_tuple_avoids_null_event hh hsmall labels hi
        (fun i => (k i : ℝ) * h) (E d labels) (hE d labels hi))
    exact hall.mono (fun _ hθ _ => hθ)
  · exact Filter.Eventually.of_forall (fun _ h => False.elim (hi h))
theorem ae_reciprocal_grid_tuples_avoid_null_events {m : ℕ} (N : ℕ)
    (E : (d : ℕ) → (Fin (d + 1) → Fin m) →
      Set (UnitAddCircle × (Fin d → UnitAddCircle)))
    (hE : ∀ d labels, Injective labels →
      (volume.prod (Measure.pi (fun _ : Fin d => volume))) (E d labels) = 0) :
    ∀ᵐ θ ∂reciprocalGridLaw m N,
      ∀ (d : ℕ) (labels : Fin (d + 1) → Fin m), Injective labels →
      ∀ k : Fin (d + 1) → ℤ,
        (((θ (labels 0) + (k 0 : ℝ) * reciprocalGridStep N : ℝ) : UnitAddCircle),
          fun i : Fin d => ((θ (labels i.succ) +
            (k i.succ : ℝ) * reciprocalGridStep N : ℝ) : UnitAddCircle)) ∉ E d labels :=
  ae_all_grid_tuples_avoid_null_events (reciprocalGridStep_pos N)
    (reciprocalGridStep_le_one N) E hE
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.OrderedGridCompatibility ===
section
open Set Function Filter MeasureTheory
namespace CircleDomainRigidity.FiniteTransfer
theorem ae_ordered_band_grid_compatibility
    {X S : Type*} [TopologicalSpace X] {n : ℕ}
    (U : Set X) (f : Fin n → X → ℝ) (B : Set X) (σ : S → X)
    (hnull : ∀ (j : Fin n) (d : ℕ) (labels : Fin d → Fin n),
      (∀ i, (labels i).val < j.val) →
      (volume.prod (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (B \ range σ) (circleBandGraph U (f j))
          (fun i => circleBandGraph U (f i)) labels) = 0)
    (N : ℕ) :
    ∀ᵐ θ ∂reciprocalGridLaw n N, OrderedBandGridCompatibility U f θ N B σ := by
  classical
  let E (d : ℕ) (labels : Fin (d + 1) → Fin n) :
      Set (UnitAddCircle × (Fin d → UnitAddCircle)) :=
    if h : ∀ i : Fin d, (labels i.succ).val < (labels 0).val then
      freeComponentFailure (B \ range σ) (circleBandGraph U (f (labels 0)))
        (fun i => circleBandGraph U (f i)) (fun i => labels i.succ)
    else ∅
  have hE (d : ℕ) (labels : Fin (d + 1) → Fin n) (_ : Injective labels) :
      (volume.prod (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))))
        (E d labels) = 0 := by
    dsimp only [E]
    split_ifs with h
    · exact hnull _ _ _ h
    · exact measure_empty
  filter_upwards [ae_reciprocal_grid_tuples_avoid_null_events N E hE] with θ hθ
  intro x hxB hxσ j hxj I hIj k hnon
  obtain ⟨kj, hxj⟩ := mem_iUnion.mp hxj
  let e := I.orderEmbOfFin rfl
  have hmem (i : Fin I.card) : e i ∈ I := I.orderEmbOfFin_mem rfl i
  have honto (l : Fin n) (hl : l ∈ I) : ∃ i : Fin I.card, e i = l := by
    let l' : I := ⟨l, hl⟩
    exact ⟨(I.orderIsoOfFin rfl).symm l',
      congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply l')⟩
  let labels : Fin (I.card + 1) → Fin n := Fin.cons j e
  have hjnot : j ∉ range e := by
    rintro ⟨i, hi⟩
    have hh := hIj (e i) (hmem i)
    rw [hi] at hh
    exact (lt_irrefl _ hh)
  have hlabels : Injective labels := Fin.cons_injective_of_injective hjnot e.injective
  let offsets : Fin (I.card + 1) → ℤ := Fin.cons (kj.val : ℤ) (fun i => (k (e i)).val)
  let t : UnitAddCircle := ((θ j + (kj.val : ℝ) * reciprocalGridStep N : ℝ) : UnitAddCircle)
  let τ : Fin I.card → UnitAddCircle := fun i =>
    ((θ (e i) + ((k (e i)).val : ℝ) * reciprocalGridStep N : ℝ) : UnitAddCircle)
  have hlt : ∀ i : Fin I.card, (labels i.succ).val < (labels 0).val := by
    intro i
    simpa only [labels, Fin.cons_succ, Fin.cons_zero] using hIj (e i) (hmem i)
  have hav := hθ I.card labels hlabels offsets
  have hnot : (t, τ) ∉ freeComponentFailure (B \ range σ) (circleBandGraph U (f j))
      (fun i => circleBandGraph U (f i)) e := by
    simpa only [E, dif_pos hlt, labels, offsets, Fin.cons_zero, Fin.cons_succ,
      Int.cast_natCast, t, τ] using hav
  apply hnot
  refine ⟨(x, t, τ), ⟨⟨hxB, hxσ⟩, hxj, ?_⟩, rfl⟩
  change (connectedComponentIn
    {z | (z, τ) ∈ finiteLevelUnionGraph (fun i => circleBandGraph U (f i)) e} x).Nontrivial
  have hset : {z | (z, τ) ∈ finiteLevelUnionGraph (fun i => circleBandGraph U (f i)) e} =
      ⋃ i ∈ I, reciprocalBandLevel U (f i) (θ i) N (k i) := by
    ext z
    simp only [finiteLevelUnionGraph, mem_iUnion, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e i, hmem i, hi⟩
    · rintro ⟨l, hl, hz⟩
      obtain ⟨i, rfl⟩ := honto l hl
      exact ⟨i, hz⟩
  rwa [hset]
end CircleDomainRigidity.FiniteTransfer
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.TerminalTransfer ===
section
open Set Filter Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def terminalOscillation (T : ℂ ≃ₜ ℂ) (f : (ℝ × ℝ) → ℝ) : ℝ :=
  Metric.diam (f '' frontier (realJordanInterior T))
theorem filled_eq_staircase_on_terminal
    {I J : Type*} {n : ℕ} (T : I → ℂ ≃ₜ ℂ) (H : J → ℂ ≃ₜ ℂ)
    (hTH : ∀ i j, Disjoint (closure (jordanInterior (T i))) (closure (jordanInterior (H j))))
    {Ω : Set (ℝ × ℝ)} (u : Fin n → (ℝ × ℝ) → ℝ) (χ : (ℝ × ℝ) → ℝ)
    {h δ : ℝ} (θ : Fin n → ℝ) {F : Fin n → (ℝ × ℝ) → ℝ}
    (hF : IsFilledCoordinateFamily (fun j => realJordanInterior (H j)) Ω
      (cutoffCoordinateFamily u χ h δ θ) F)
    (hTC : ∀ i, Disjoint (((↑) : ℂ → Sphere) '' closure (jordanInterior (T i))) (cutoffCore χ))
    (i : I) (l : Fin n) {z : ℂ} (hz : z ∈ frontier (jordanInterior (T i))) :
    F l (Complex.equivRealProdCLM z) = shiftedStaircase h δ (θ l) (u l (Complex.equivRealProdCLM z)) := by
  have hnot (j : J) : Complex.equivRealProdCLM z ∉ realJordanInterior (H j) := by
    rintro ⟨w, hw, heq⟩
    have hwz : w = z := Complex.equivRealProdCLM.injective heq
    exact Set.disjoint_left.mp (hTH i j) (frontier_subset_closure hz)
      (hwz ▸ subset_closure hw)
  have hχ : χ (Complex.equivRealProdCLM z) = 1 :=
    (interior_subset : interior {x | χ x = 1} ⊆ {x | χ x = 1})
      (boundary_in_one_plateau_of_disjoint_cutoffCore (T i) χ (hTC i) z hz)
  exact (hF.2.1 l _ hnot).trans (cutoffStaircase_of_one hχ)
theorem terminalOscillation_le_of_staircase_bound
    {I J : Type*} {n : ℕ} (T : I → ℂ ≃ₜ ℂ) (H : J → ℂ ≃ₜ ℂ)
    (hTH : ∀ i j, Disjoint (closure (jordanInterior (T i))) (closure (jordanInterior (H j))))
    {Ω : Set (ℝ × ℝ)} (u : Fin n → (ℝ × ℝ) → ℝ) (χ : (ℝ × ℝ) → ℝ)
    {h δ : ℝ} (hh : 0 ≤ h) (θ : Fin n → ℝ) {F : Fin n → (ℝ × ℝ) → ℝ}
    (hF : IsFilledCoordinateFamily (fun j => realJordanInterior (H j)) Ω
      (cutoffCoordinateFamily u χ h δ θ) F)
    (hTC : ∀ i, Disjoint (((↑) : ℂ → Sphere) '' closure (jordanInterior (T i))) (cutoffCore χ))
    (a : I → Fin n → ℝ) (ha : ∀ i l, 0 ≤ a i l)
    (hbound : ∀ i l x, x ∈ frontier (jordanInterior (T i)) →
      ∀ y ∈ frontier (jordanInterior (T i)),
        |shiftedStaircase h δ (θ l) (u l (Complex.equivRealProdCLM x)) -
          shiftedStaircase h δ (θ l) (u l (Complex.equivRealProdCLM y))| ≤ a i l + 4 * h) :
    ∀ i l, terminalOscillation (T i) (F l) ≤ a i l + 4 * h := by
  intro i l
  apply Metric.diam_le_of_forall_dist_le (by linarith [ha i l])
  rintro x ⟨p, hp, rfl⟩ y ⟨q, hq, rfl⟩
  rw [frontier_realJordanInterior] at hp hq
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨w, hw, rfl⟩ := hq
  rw [filled_eq_staircase_on_terminal T H hTH u χ θ hF hTC i l hz,
    filled_eq_staircase_on_terminal T H hTH u χ θ hF hTC i l hw]
  simpa only [Real.dist_eq] using hbound i l z hz w hw
theorem transferred_terminal_oscillation_bound
    {I J : Type*} [Fintype I] {n : ℕ} (T : I → ℂ ≃ₜ ℂ) (H : J → ℂ ≃ₜ ℂ)
    (hTH : ∀ i j, Disjoint (closure (jordanInterior (T i))) (closure (jordanInterior (H j))))
    {Ω : Set (ℝ × ℝ)} (u : Fin n → (ℝ × ℝ) → ℝ) (χ : (ℝ × ℝ) → ℝ)
    {h δ η : ℝ} (hh : 0 ≤ h) (θ : Fin n → ℝ) {F : Fin n → (ℝ × ℝ) → ℝ}
    (hF : IsFilledCoordinateFamily (fun j => realJordanInterior (H j)) Ω
      (cutoffCoordinateFamily u χ h δ θ) F)
    (hTC : ∀ i, Disjoint (((↑) : ℂ → Sphere) '' closure (jordanInterior (T i))) (cutoffCore χ))
    (a : I → Fin n → ℝ) (ha : ∀ i l, 0 ≤ a i l)
    (hbound : ∀ i l x, x ∈ frontier (jordanInterior (T i)) →
      ∀ y ∈ frontier (jordanInterior (T i)),
        |shiftedStaircase h δ (θ l) (u l (Complex.equivRealProdCLM x)) -
          shiftedStaircase h δ (θ l) (u l (Complex.equivRealProdCLM y))| ≤ a i l + 4 * h)
    (hsmall : h * Real.sqrt (Fintype.card I : ℝ) < η) :
    ∀ l, Real.sqrt (∑ i : I, max (terminalOscillation (T i) (F l) - a i l) 0 ^ 2) < 4 * η := by
  intro l
  have hosc := terminalOscillation_le_of_staircase_bound T H hTH u χ hh θ hF hTC a ha hbound
  simpa only [Finset.card_univ] using
    sqrt_sum_terminal_excess_sq_lt Finset.univ Finset.univ (Subset.refl _)
      (fun i => terminalOscillation (T i) (F l)) (fun i => a i l) hh
      (fun i _ => hosc i l) (by simpa only [Finset.card_univ] using hsmall)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.AssembledRealTransfer ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
theorem exists_assembled_real_transfer
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    {G : Set Sphere} (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ))
    {K₀ : Set (ℝ × ℝ)} (hK₀ : IsClosed K₀) (hK₀G : K₀ ⊆ realChartDomain G)
    {n : ℕ} (hn : 0 < n) (u : Fin n → (ℝ × ℝ) → ℝ)
    (huM : ∀ l, Measurable (u l))
    (hu : ∀ l, ContDiffOn ℝ ∞ (u l) (realChartDomain G))
    (hu2 : ∀ l, MemLp (planarGradient (u l)) 2 (volume.restrict (realChartDomain G)))
    {S : Type*} [Countable S] (σ : S → Sphere) (hσ : Injective σ)
    (hσB : ∀ s, σ s ∈ π '' Gᶜ)
    (U : Set Sphere) (hU : IsOpen U) (f : Fin n → Sphere → ℝ)
    (hf : ∀ l, ContinuousOn (f l) U) (M : Fin n → ℝ)
    (hbounded : ∀ l x, x ∈ U → |f l x| ≤ M l)
    (hphysical : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ U)
    (hpull : ∀ l (z : ℂ), (z : Sphere) ∈ G → u l (Complex.equivRealProdCLM z) = f l (π z))
    (hσU : ∀ s, σ s ∈ closure U)
    (a b : Fin n → S → ℝ) (hwidth : ∀ l s, 0 ≤ b l s - a l s)
    (hwidth2 : ∀ l, Summable (fun s => (b l s - a l s) ^ 2))
    (hband : ∀ l s, {t : ℝ | (σ s, t) ∈ intervalFiberHull (clusterGraph U (f l))} =
      Icc (a l s) (b l s))
    (Flag : Set S) (hFlag : Flag.Finite)
    (hfree : ∀ x ∈ π '' Gᶜ, x ∉ range σ → ∀ l,
      ∃ v : ℝ, {t : ℝ | (x, t) ∈ intervalFiberHull (clusterGraph U (f l))} = {v})
    (hcompat : ∀ (j : Fin n) (d : ℕ) (labels : Fin d → Fin n),
      (∀ i, (labels i).val < j.val) →
      (volume.prod (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))))
        (freeComponentFailure ((π '' Gᶜ) \ range σ) (circleBandGraph U (f j))
          (fun i => circleBandGraph U (f i)) labels) = 0)
    (O : S → Set Sphere) (hO : ∀ s, O s ∈ 𝓝 (σ s))
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (k₀ : ℕ) :
    ∃ (N : ℕ) (θ : Fin n → ℝ),
      let A := gridTerminalIndices Flag (reciprocalGridStep N) upperPair a b θ
      A.Finite ∧ ∃ (K : Set (ℝ × ℝ)) (χ : (ℝ × ℝ) → ℝ)
        (D : PhysicalTerminalDisks G π (π '' Gᶜ) (fun s : A => σ s) (fun s => O s))
        (m : ℕ) (H : Fin m → ℂ ≃ₜ ℂ) (k : ℕ) (F : Fin n → (ℝ × ℝ) → ℝ)
        (R : ℝ) (g : (ℝ × ℝ) → PlanarMetric)
        (V : Set Sphere) (φ φi : Sphere → Sphere),
        reciprocalGridStep N < ρ ∧ k₀ ≤ k ∧ IsClosed K ∧ K₀ ⊆ interior K ∧
        K ⊆ realChartDomain G ∧ IsCompact (closure Kᶜ) ∧
        sphericalCore K ⊆ openCompletedRegion D.H ∧
        IsFilledCoordinateFamily (fun j => realJordanInterior (H j))
          (realChartDomain G ∪ ⋃ j, realJordanInterior (H j))
          (cutoffCoordinateFamily u χ (reciprocalGridStep N)
            (staircaseWidth (reciprocalGridStep N) k) θ) F ∧
        (∀ᶠ z in 𝓝ˢ K, ∀ l, F l z = u l z) ∧
        0 < R ∧ ContDiff ℝ ∞ g ∧ (∀ z, (g z).PosDef) ∧
        (∀ᶠ z in 𝓝ˢ K, g z = sphericalMetricFactor z • 1) ∧
        (∀ z ∉ Metric.closedBall 0 R, g z = sphericalMetricFactor z • 1) ∧
        (∀ l (E : Set (ℝ × ℝ)), MeasurableSet E → E ⊆ K →
          (∫ z in realChartDomain (completedRegion D.H) \ E, gradientEnergy (F l) g z) <
            (∫ z in realChartDomain G \ E,
              gradientEnergy (u l) (fun z => sphericalMetricFactor z • 1) z) + ε) ∧
        (∀ l, Real.sqrt (∑' s : A,
          max (terminalOscillation (D.H s) (F l) - (b l s - a l s)) 0 ^ 2) < ε) ∧
        (∀ l, Real.sqrt (∑' s : A, terminalOscillation (D.H s) (F l) ^ 2) <
          Real.sqrt (∑' s : S, (b l s - a l s) ^ 2) + ε) ∧
        IsCircleDomain V ∧ IsSmoothSphereEquivalence φ φi (openCompletedRegion D.H) V ∧
        IsConformalOn φ (sphericalCore K) ∧ IsPrincipalNormalized φ ∧
        (∀ p ∈ openCompletedRegion D.H, IsMetricConformalAt g φ p) ∧
        (∀ l, IntegrableOn (gradientEnergy (F l) g) (realChartDomain (completedRegion D.H))) ∧
        (∀ l, ContDiffOn ℝ ∞ (F l ∘ sphereRealMap φi) (realChartDomain V)) ∧
        realChartDomain (completedRegion D.H) ⊆ realChartDomain G ∪ ⋃ j, realJordanInterior (H j) := by
  classical
  let P (N : ℕ) (θ : Fin n → ℝ) : Prop :=
    OrderedBandGridCompatibility U f θ N (π '' Gᶜ) σ
  obtain ⟨K, ψ, χ, t, N, θ, _, _, _, _, _, hK, hK₀K, hKG, hKc,
      hχ, _, _, hχzero, hχone, hN, hP, hfin, hcard, hvi, hgood⟩ :=
    exists_regular_core_cutoff_and_grid hsard (isOpen_realChartDomain hG)
      (isCompact_compl_realChartDomain hG hinf) hK₀ hK₀G u huM hu hu2
      Flag hFlag a b hwidth hwidth2 P
      (fun N => ae_ordered_band_grid_compatibility U f (π '' Gᶜ) σ hcompat N)
      (div_pos hε (by norm_num : (0 : ℝ) < 8)) hρ
  let A := gridTerminalIndices Flag (reciprocalGridStep N) upperPair a b θ
  let : Fintype A := hfin.fintype
  have hCsub := cutoffCore_subset_domain hinf χ hχone
  obtain ⟨D, m, H, _, hDavoid, hCQ, hDosc, hHd, hDH, hHC, hcover, _, _, hcurves⟩ :=
    exists_geometric_grid_assembly hsard hsch G hG π hπ hclosed hsurj hr hTD
      (cutoffCore χ) (isCompact_cutoffCore χ) hCsub (infty_mem_cutoffCore χ)
      U f M hbounded hphysical σ hσ hσB hσU a b θ Flag hband hfin
      (fun s => O s) (fun s => hO s) hfree hP
  have hKQ : sphericalCore K ⊆ openCompletedRegion D.H :=
    (sphericalCore_subset_cutoffCore χ hχzero).trans hCQ
  have hbad : ∀ x ∈ Gᶜ, π x ∈ π '' Gᶜ := fun x hx => mem_image_of_mem _ hx
  have hgood' : ∃ᶠ k in atTop, (∫ z in realChartDomain G \ K,
      coordinateWedges (natCoordinateFamily (cutoffCoordinateFamily u χ (reciprocalGridStep N)
        (staircaseWidth (reciprocalGridStep N) k) θ)) n z) < ε / 2 :=
    hgood.mono (fun _ hk => hk.trans (by linarith))
  obtain ⟨k, F, R, g, V, φ, φi, hk, hF, hretain, hR, hg, hPD, hcore, hfar,
      _, hlocal, hV, heq, hconf, hnorm, hsmooth, _, hmetric, hint⟩ :=
    principal_real_coordinate_transfer_from_grid hcompact hfinite hn D.H H D.disjoint_closures hHd
      hG π hbad hcover hK hKc hKG hKQ u hu hu2 χ hχ hχzero hHC
      (fun j z hz => ((hcurves j).2.2.2.1 z hz).1)
      U hU f hf (fun z : ℂ => π z)
      (fun j z hz => hphysical z ((hcurves j).2.2.2.1 z hz).1)
      (fun j l z hz => congrArg (fun r : ℝ => (r : UnitAddCircle))
        (hpull l z ((hcurves j).2.2.2.1 z hz).1))
      θ (fun j => (hcurves j).2.2.2.2) hvi hgood' k₀
  have hosc : ∀ l, Real.sqrt (∑ s : A,
      max (terminalOscillation (D.H s) (F l) - (b l s - a l s)) 0 ^ 2) < ε := by
    have hs := transferred_terminal_oscillation_bound (η := ε / 8) D.H H hDH u χ
      (reciprocalGridStep_pos N).le θ hF hDavoid (fun s l => b l s - a l s)
      (fun s l => hwidth l s) ?_ ?_
    · intro l
      exact (hs l).trans (by linarith)
    · intro s l x hx y hy
      rw [hpull l x (D.frontier_good s x hx).1, hpull l y (D.frontier_good s y hy).1]
      exact hDosc s l _ _ x hx y hy
    · simpa only [A, Set.fintypeCard_eq_ncard] using hcard
  refine ⟨N, θ, hfin, K, χ, D, m, H, k, F, R, g, V, φ, φi,
    hN, hk, hK, hK₀K, hKG, hKc, hKQ, hF, hretain, hR, hg, hPD, hcore, hfar,
    ?_, ?_, ?_, hV, heq, hconf, hnorm, hmetric, hint, (fun l => (hsmooth l).1),
    real_completedRegion_subset_extension D.H H G (π '' Gᶜ) π hbad hcover⟩
  · intro l E hE hEK
    simpa only [natCoordinateFamily, dif_pos l.isLt] using hlocal l.val l.isLt E hE hEK
  · intro l
    simpa only [tsum_fintype] using hosc l
  · intro l
    rw [tsum_fintype]
    exact (CircleDomainRigidity.sqrt_sum_sq_le_band_add_excess
      (fun s : A => terminalOscillation (D.H s) (F l)) (fun s : A => b l s - a l s)
      (fun _ => Metric.diam_nonneg) (fun s => hwidth l s)).trans_lt
      (add_lt_add_of_le_of_lt (CircleDomainRigidity.finite_label_band_norm_le
        (fun s : A => (s : S)) Subtype.val_injective (fun s => b l s - a l s) (hwidth2 l))
        (hosc l))
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.RealTransferStage ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public structure RealTransferStage {S : Type*} {n : ℕ}
    (G : Set Sphere) (π : Sphere → Sphere) (σ : S → Sphere)
    (u : Fin n → (ℝ × ℝ) → ℝ) (a b : Fin n → S → ℝ)
    (Flag : Set S) (O : S → Set Sphere) (K₀ : Set (ℝ × ℝ)) (ε : ℝ) where
  indices : Set S
  finite_indices : indices.Finite
  flags : Flag ⊆ indices
  terminals : PhysicalTerminalDisks G π (π '' Gᶜ) (fun s : indices => σ s) (fun s => O s)
  core : Set (ℝ × ℝ)
  core_closed : IsClosed core
  core_contains : K₀ ⊆ interior core
  core_source : core ⊆ realChartDomain G
  core_cocompact : IsCompact (closure coreᶜ)
  core_model : sphericalCore core ⊆ openCompletedRegion terminals.H
  functions : Fin n → (ℝ × ℝ) → ℝ
  extension : Set (ℝ × ℝ)
  extension_open : IsOpen extension
  extension_contains : realChartDomain (completedRegion terminals.H) ⊆ extension
  functions_smooth : ∀ l, ContDiffOn ℝ ∞ (functions l) extension
  retained : ∀ᶠ z in 𝓝ˢ core, ∀ l, functions l z = u l z
  radius : ℝ
  radius_pos : 0 < radius
  metric : (ℝ × ℝ) → PlanarMetric
  metric_smooth : ContDiff ℝ ∞ metric
  metric_pos : ∀ z, (metric z).PosDef
  metric_core : ∀ᶠ z in 𝓝ˢ core, metric z = sphericalMetricFactor z • 1
  metric_far : ∀ z ∉ Metric.closedBall 0 radius, metric z = sphericalMetricFactor z • 1
  source_energy : ∀ l (E : Set (ℝ × ℝ)), MeasurableSet E → E ⊆ core →
    (∫ z in realChartDomain (completedRegion terminals.H) \ E, gradientEnergy (functions l) metric z) <
      (∫ z in realChartDomain G \ E,
        gradientEnergy (u l) (fun z => sphericalMetricFactor z • 1) z) + ε
  excess : ∀ l, Real.sqrt (∑' s : indices,
    max (terminalOscillation (terminals.H s) (functions l) - (b l s - a l s)) 0 ^ 2) < ε
  oscillation : ∀ l, Real.sqrt (∑' s : indices, terminalOscillation (terminals.H s) (functions l) ^ 2) <
    Real.sqrt (∑' s : S, (b l s - a l s) ^ 2) + ε
  domain : Set Sphere
  forward : Sphere → Sphere
  inverse : Sphere → Sphere
  circle_domain : IsCircleDomain domain
  equivalence : IsSmoothSphereEquivalence forward inverse (openCompletedRegion terminals.H) domain
  conformal_core : IsConformalOn forward (sphericalCore core)
  principal : IsPrincipalNormalized forward
  metric_conformal : ∀ p ∈ openCompletedRegion terminals.H, IsMetricConformalAt metric forward p
  integrable : ∀ l, IntegrableOn (gradientEnergy (functions l) metric)
    (realChartDomain (completedRegion terminals.H))
  transported_smooth : ∀ l, ContDiffOn ℝ ∞ (functions l ∘ sphereRealMap inverse) (realChartDomain domain)
theorem exists_real_transfer_stage
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    {G : Set Sphere} (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ))
    {K₀ : Set (ℝ × ℝ)} (hK₀ : IsClosed K₀) (hK₀G : K₀ ⊆ realChartDomain G)
    {n : ℕ} (hn : 0 < n) (u : Fin n → (ℝ × ℝ) → ℝ)
    (huM : ∀ l, Measurable (u l))
    (hu : ∀ l, ContDiffOn ℝ ∞ (u l) (realChartDomain G))
    (hu2 : ∀ l, MemLp (planarGradient (u l)) 2 (volume.restrict (realChartDomain G)))
    {S : Type*} [Countable S] (σ : S → Sphere) (hσ : Injective σ)
    (hσB : ∀ s, σ s ∈ π '' Gᶜ)
    (U : Set Sphere) (hU : IsOpen U) (f : Fin n → Sphere → ℝ)
    (hf : ∀ l, ContinuousOn (f l) U) (M : Fin n → ℝ)
    (hbounded : ∀ l x, x ∈ U → |f l x| ≤ M l)
    (hphysical : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ U)
    (hpull : ∀ l (z : ℂ), (z : Sphere) ∈ G → u l (Complex.equivRealProdCLM z) = f l (π z))
    (hσU : ∀ s, σ s ∈ closure U)
    (a b : Fin n → S → ℝ) (hwidth : ∀ l s, 0 ≤ b l s - a l s)
    (hwidth2 : ∀ l, Summable (fun s => (b l s - a l s) ^ 2))
    (hband : ∀ l s, {t : ℝ | (σ s, t) ∈ intervalFiberHull (clusterGraph U (f l))} =
      Icc (a l s) (b l s))
    (Flag : Set S) (hFlag : Flag.Finite)
    (hfree : ∀ x ∈ π '' Gᶜ, x ∉ range σ → ∀ l,
      ∃ v : ℝ, {t : ℝ | (x, t) ∈ intervalFiberHull (clusterGraph U (f l))} = {v})
    (hcompat : ∀ (j : Fin n) (d : ℕ) (labels : Fin d → Fin n),
      (∀ i, (labels i).val < j.val) →
      (volume.prod (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle))))
        (freeComponentFailure ((π '' Gᶜ) \ range σ) (circleBandGraph U (f j))
          (fun i => circleBandGraph U (f i)) labels) = 0)
    (O : S → Set Sphere) (hO : ∀ s, O s ∈ 𝓝 (σ s))
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (k₀ : ℕ) :
    Nonempty (RealTransferStage G π σ u a b Flag O K₀ ε) := by
  obtain ⟨N, θ, hA, K, χ, D, m, H, k, F, R, g, V, φ, φi,
      _, _, hK, hK₀K, hKG, hKc, hKQ, hF, hretain, hR, hg, hPD, hcore, hfar,
      henergy, hexcess, hosc, hV, heq, hconf, hnorm, hmetric, hint, htarget, hQΩ⟩ :=
    exists_assembled_real_transfer hsard hsch hcompact hfinite hG hinf π hπ hclosed hsurj
      hr hTD hK₀ hK₀G hn u huM hu hu2 σ hσ hσB U hU f hf M hbounded hphysical hpull
      hσU a b hwidth hwidth2 hband Flag hFlag hfree hcompat O hO hε hρ k₀
  exact ⟨{
    indices := gridTerminalIndices Flag (reciprocalGridStep N) upperPair a b θ
    finite_indices := hA
    flags := fun _ hs => Or.inl hs
    terminals := D
    core := K
    core_closed := hK
    core_contains := hK₀K
    core_source := hKG
    core_cocompact := hKc
    core_model := hKQ
    functions := F
    extension := realChartDomain G ∪ ⋃ j, realJordanInterior (H j)
    extension_open := (isOpen_realChartDomain hG).union
      (isOpen_iUnion fun j => (realJordanInterior_geometry (H j)).1)
    extension_contains := hQΩ
    functions_smooth := hF.1
    retained := hretain
    radius := R
    radius_pos := hR
    metric := g
    metric_smooth := hg
    metric_pos := hPD
    metric_core := hcore
    metric_far := hfar
    source_energy := henergy
    excess := hexcess
    oscillation := hosc
    domain := V
    forward := φ
    inverse := φi
    circle_domain := hV
    equivalence := heq
    conformal_core := hconf
    principal := hnorm
    metric_conformal := hmetric
    integrable := hint
    transported_smooth := htarget }⟩
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RealStageEstimates ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
variable {S : Type*} {n : ℕ} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {u : Fin n → (ℝ × ℝ) → ℝ} {a b : Fin n → S → ℝ}
  {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε : ℝ}
namespace RealTransferStage
variable (M : RealTransferStage G π σ u a b Flag O K₀ ε)
theorem source_infty : OnePoint.infty ∈ openCompletedRegion M.terminals.H :=
  M.core_model (infty_mem_sphericalCore M.core)
theorem prescribed_core_model : sphericalCore K₀ ⊆ openCompletedRegion M.terminals.H :=
  (sphericalCore_mono (M.core_contains.trans interior_subset)).trans M.core_model
theorem prescribed_core_conformal : IsConformalOn M.forward (sphericalCore K₀) :=
  M.conformal_core.mono (sphericalCore_mono (M.core_contains.trans interior_subset))
theorem functions_smooth_source (l : Fin n) :
    ContDiffOn ℝ ∞ (M.functions l) (realChartDomain (openCompletedRegion M.terminals.H)) :=
  (M.functions_smooth l).mono
    ((preimage_mono (openCompletedRegion_subset_completedRegion M.terminals.H)).trans
      M.extension_contains)
theorem functions_integrable_source (l : Fin n) :
    IntegrableOn (gradientEnergy (M.functions l) M.metric)
      (realChartDomain (openCompletedRegion M.terminals.H)) :=
  (M.integrable l).mono_set
    (preimage_mono (openCompletedRegion_subset_completedRegion M.terminals.H))
theorem source_energy_lt (l : Fin n) :
    (∫ x in realChartDomain (openCompletedRegion M.terminals.H),
      gradientEnergy (M.functions l) M.metric x) <
    (∫ x in realChartDomain G,
      gradientEnergy (u l) (fun z => sphericalMetricFactor z • 1) x) + ε := by
  have h := M.source_energy l ∅ MeasurableSet.empty (empty_subset _)
  simp only [sdiff_empty] at h
  apply lt_of_le_of_lt _ h
  exact setIntegral_mono_set (M.integrable l)
    (ae_of_all _ (fun x => gradientEnergy_nonneg _ M.metric_pos x))
    (Eventually.of_forall fun x hx => openCompletedRegion_subset_completedRegion M.terminals.H hx)
theorem retained_on_core (l : Fin n) : EqOn (M.functions l) (u l) M.core := by
  intro x hx
  exact (M.retained.self_of_nhdsSet x hx) l
theorem terminal_frontier_extension (i : M.indices) :
    frontier (realJordanInterior (M.terminals.H i)) ⊆ M.extension := by
  rw [frontier_realJordanInterior]
  rintro x ⟨z, hz, rfl⟩
  apply M.extension_contains
  change (z : Sphere) ∈ completedRegion M.terminals.H
  intro hbad
  obtain ⟨j, w, hw, heq⟩ := mem_iUnion.mp hbad
  have hwz : w = z := OnePoint.coe_injective heq
  subst w
  by_cases hij : i = j
  · subst j
    exact Set.disjoint_left.mp
      (disjoint_frontier_iff_isOpen.mpr (jordanInterior_isOpen (M.terminals.H i))) hz hw
  · exact Set.disjoint_left.mp (M.terminals.disjoint_closures hij)
      (frontier_subset_closure hz) (subset_closure hw)
end RealTransferStage
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CountableMarks ===
section
open Set Function Filter
namespace CircleDomainRigidity
theorem exists_increasing_finite_marks (S : Type*) [Countable S] :
    ∃ F : ℕ → Set S, (∀ n, (F n).Finite) ∧ Monotone F ∧
      ∀ s, ∀ᶠ n in atTop, s ∈ F n := by
  obtain ⟨e, he⟩ := exists_injective_nat S
  refine ⟨fun n => {s | e s < n + 1}, ?_, ?_, ?_⟩
  · intro n
    exact (Set.finite_lt_nat (n + 1)).preimage he.injOn
  · intro n m hnm s hs
    dsimp only [mem_ofPred_eq] at hs ⊢
    omega
  · intro s
    filter_upwards [eventually_ge_atTop (e s)] with n hn
    omega
theorem exists_increasing_finite_marks_inhabited (S : Type*) [Countable S] :
    ∃ F : ℕ → Set S, (∀ n, (F n).Finite) ∧ Monotone F ∧
      (∀ n, Nonempty S → (F n).Nonempty) ∧
      ∀ s, ∀ᶠ n in atTop, s ∈ F n := by
  classical
  obtain ⟨F, hF, hmono, hcover⟩ := exists_increasing_finite_marks S
  by_cases h : Nonempty S
  · let s := Classical.choice h
    refine ⟨fun n => F n ∪ {s}, fun n => (hF n).union (finite_singleton s), ?_, ?_, ?_⟩
    · exact fun n m hnm => union_subset_union_left _ (hmono hnm)
    · exact fun _ _ => ⟨s, Or.inr rfl⟩
    · exact fun x => (hcover x).mono (fun _ hx => Or.inl hx)
  · exact ⟨F, hF, hmono, fun _ hn => (h hn).elim, hcover⟩
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Transfer.CountableRealTransfer ===
section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public structure CountableRealCoordinates {S : Type*}
    (G : Set Sphere) (π : Sphere → Sphere) (σ : S → Sphere) where
  source : Set Sphere
  source_open : IsOpen source
  coordinate : ℕ → Sphere → ℝ
  coordinate_continuous : ∀ l, ContinuousOn (coordinate l) source
  bound : ℕ → ℝ
  coordinate_bounded : ∀ l x, x ∈ source → |coordinate l x| ≤ bound l
  physical : ℕ → (ℝ × ℝ) → ℝ
  physical_measurable : ∀ l, Measurable (physical l)
  physical_smooth : ∀ l, ContDiffOn ℝ ∞ (physical l) (realChartDomain G)
  physical_energy : ∀ l, MemLp (planarGradient (physical l)) 2 (volume.restrict (realChartDomain G))
  source_map : ∀ z : ℂ, (z : Sphere) ∈ G → π z ∈ source
  pullback : ∀ l (z : ℂ), (z : Sphere) ∈ G → physical l (Complex.equivRealProdCLM z) = coordinate l (π z)
  labels_injective : Injective σ
  labels_dust : ∀ s, σ s ∈ π '' Gᶜ
  labels_closure : ∀ s, σ s ∈ closure source
  lower : ℕ → S → ℝ
  upper : ℕ → S → ℝ
  width_nonneg : ∀ l s, 0 ≤ upper l s - lower l s
  width_summable : ∀ l, Summable (fun s => (upper l s - lower l s) ^ 2)
  band : ∀ l s, {t : ℝ | (σ s, t) ∈ intervalFiberHull (clusterGraph source (coordinate l))} =
    Icc (lower l s) (upper l s)
  free_trace : ∀ x ∈ π '' Gᶜ, x ∉ range σ → ∀ l,
    ∃ v : ℝ, {t : ℝ | (x, t) ∈ intervalFiberHull (clusterGraph source (coordinate l))} = {v}
public def CountableRealCoordinates.NaturalCompatibility {S : Type*}
    {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    (d : CountableRealCoordinates G π σ) : Prop :=
  ∀ (j n : ℕ) (labels : Fin n → ℕ), (∀ i, labels i < j) →
    (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
      (freeComponentFailure ((π '' Gᶜ) \ range σ) (circleBandGraph d.source (d.coordinate j))
        (fun k => circleBandGraph d.source (d.coordinate k)) labels) = 0
public abbrev CountableRealCoordinates.Stage {S : Type*} {G : Set Sphere} {π : Sphere → Sphere}
    {σ : S → Sphere} (d : CountableRealCoordinates G π σ) (n : ℕ)
    (Flag : Set S) (O : S → Set Sphere) (K₀ : Set (ℝ × ℝ)) (ε : ℝ) :=
  RealTransferStage G π σ (fun l : Fin (n + 1) => d.physical l)
    (fun l => d.lower l) (fun l => d.upper l) Flag O K₀ ε
theorem CountableRealCoordinates.nonempty_stage
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    {G : Set Sphere} (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    {π : Sphere → Sphere} (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ))
    {S : Type*} [Countable S] {σ : S → Sphere} (d : CountableRealCoordinates G π σ)
    (hcompat : d.NaturalCompatibility)
    (n : ℕ) (Flag : Set S) (hFlag : Flag.Finite)
    (O : S → Set Sphere) (hO : ∀ s, O s ∈ 𝓝 (σ s))
    {K₀ : Set (ℝ × ℝ)} (hK₀ : IsClosed K₀) (hK₀G : K₀ ⊆ realChartDomain G)
    {ε : ℝ} (hε : 0 < ε) : Nonempty (d.Stage n Flag O K₀ ε) := by
  apply exists_real_transfer_stage hsard hsch hcompact hfinite hG hinf
    π hπ hclosed hsurj hr hTD hK₀ hK₀G (Nat.succ_pos n)
    (fun l : Fin (n + 1) => d.physical l) (fun l => d.physical_measurable l)
    (fun l => d.physical_smooth l) (fun l => d.physical_energy l)
    σ d.labels_injective d.labels_dust d.source d.source_open
    (fun l => d.coordinate l) (fun l => d.coordinate_continuous l) (fun l => d.bound l)
    (fun l => d.coordinate_bounded l) d.source_map (fun l => d.pullback l)
    d.labels_closure (fun l => d.lower l) (fun l => d.upper l)
    (fun l => d.width_nonneg l) (fun l => d.width_summable l) (fun l => d.band l)
    Flag hFlag (fun x hx hfree l => d.free_trace x hx hfree l) ?_ O hO hε zero_lt_one 0
  intro j m labels hlabels
  exact hcompat j m (fun i => labels i) hlabels
theorem exists_countable_real_transfer
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    {G : Set Sphere} (hG : IsOpen G) (hinf : OnePoint.infty ∈ G)
    {π : Sphere → Sphere} (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ))
    {S : Type*} [Countable S] {σ : S → Sphere} (d : CountableRealCoordinates G π σ)
    (hcompat : d.NaturalCompatibility)
    (K₀ : ℕ → Set (ℝ × ℝ)) (hK₀ : ∀ n, IsClosed (K₀ n))
    (hK₀G : ∀ n, K₀ n ⊆ realChartDomain G)
    (O : ℕ → S → Set Sphere) (hO : ∀ n s, O n s ∈ 𝓝 (σ s))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ Flag : ℕ → Set S, (∀ n, (Flag n).Finite) ∧ Monotone Flag ∧
      (∀ n, Nonempty S → (Flag n).Nonempty) ∧
      ∃ M : ∀ n, d.Stage n (Flag n) (O n) (K₀ n) (ε n),
        ∀ s, ∀ᶠ n in atTop, s ∈ (M n).indices := by
  classical
  obtain ⟨Flag, hfin, hmono, hne, hcover⟩ := exists_increasing_finite_marks_inhabited S
  let M (n : ℕ) : d.Stage n (Flag n) (O n) (K₀ n) (ε n) :=
    Classical.choice (d.nonempty_stage hsard hsch hcompact hfinite hG hinf hπ hclosed
      hsurj hr hTD hcompat n (Flag n) (hfin n) (O n) (hO n) (hK₀ n) (hK₀G n) (hε n))
  refine ⟨Flag, hfin, hmono, hne, M, ?_⟩
  intro s
  exact (hcover s).mono (fun n hn => (M n).flags hn)
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RealModelExhaustion ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public structure RealModelExhaustion {S : Type*} {G : Set Sphere} {π : Sphere → Sphere}
    {σ : S → Sphere} (d : CountableRealCoordinates G π σ)
    (O : ℕ → S → Set Sphere) (ε : ℕ → ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  plane : ℕ → Set ℂ
  plane_open : ∀ n, IsOpen (plane n)
  plane_connected : ∀ n, IsConnected (plane n)
  plane_monotone : Monotone plane
  cores : ℕ → Set Sphere
  core_compact : ∀ n, IsCompact (cores n)
  core_source : ∀ n, cores n ⊆ G
  plane_core : ∀ n, ((↑) : ℂ → Sphere) '' plane n ∪ {OnePoint.infty} ⊆ cores n
  exhausts : ((↑) : ℂ → Sphere) '' (⋃ n, plane n) ∪ {OnePoint.infty} = G
  exterior_core : ∀ n, ((((↑) : ℂ → Sphere) '' ball 0 radius)ᶜ) ⊆ cores n
  exterior_plane : {z : ℂ | 2 * radius ≤ ‖z‖} ⊆ plane 0
  flags : ℕ → Set S
  flags_finite : ∀ n, (flags n).Finite
  flags_monotone : Monotone flags
  stages : ∀ n, d.Stage n (flags n) (O n) (realChartDomain (cores n)) (ε n)
  indices_nonempty : ∀ n, Nonempty S → (stages n).indices.Nonempty
  marks : ∀ s, ∀ᶠ n in atTop, s ∈ (stages n).indices
theorem exists_real_model_exhaustion
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (hcompact : SmoothCompactMetricSphereUniformization) (hfinite : FiniteJordanModelUniformization)
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G) (hinf : OnePoint.infty ∈ G)
    {π : Sphere → Sphere} (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hTD : IsTotallyDisconnected (π '' Gᶜ))
    {S : Type*} [Countable S] {σ : S → Sphere} (d : CountableRealCoordinates G π σ)
    (hcompat : d.NaturalCompatibility)
    (O : ℕ → S → Set Sphere) (hO : ∀ n s, O n s ∈ 𝓝 (σ s))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) : Nonempty (RealModelExhaustion d O ε) := by
  obtain ⟨R, D, K, hR, hDo, hDc, hDm, hKdef, hK, hDK, hcover, hext, _⟩ :=
    exists_sphere_connected_core_exhaustion hG hconn hinf
  obtain ⟨Flag, hfin, hmono, hne, M, hmarks⟩ := exists_countable_real_transfer
    hsard hsch hcompact hfinite hG hinf hπ hclosed hsurj hr hTD d hcompat
    (fun n => realChartDomain (K n))
    (fun n => isClosed_realChartDomain (hK n).1.isClosed)
    (fun n => preimage_mono (hK n).2) O hO ε hε
  have hplane (n : ℕ) : ((↑) : ℂ → Sphere) '' D n ∪ {OnePoint.infty} ⊆ K n :=
    (hDK n).trans interior_subset
  refine ⟨{
    radius := 2 * R
    radius_pos := mul_pos (by norm_num) hR
    plane := D
    plane_open := hDo
    plane_connected := hDc
    plane_monotone := hDm
    cores := K
    core_compact := fun n => (hK n).1
    core_source := fun n => (hK n).2
    plane_core := hplane
    exhausts := ?_
    exterior_core := ?_
    exterior_plane := ?_
    flags := Flag
    flags_finite := hfin
    flags_monotone := hmono
    stages := M
    indices_nonempty := fun n h => (hne n h).mono (M n).flags
    marks := hmarks }⟩
  · simpa only [image_iUnion, iUnion_union, iUnion_const] using hcover
  · intro n p hp
    apply hplane n
    cases p using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe z =>
      refine Or.inl ⟨z, hDm (Nat.zero_le n) (hext ?_), rfl⟩
      change 2 * R ≤ ‖z‖
      simpa only [mem_compl_iff, OnePoint.coe_injective.mem_set_image,
        mem_ball, dist_zero_right, not_lt] using hp
  · intro z hz
    apply hext
    dsimp only [mem_ofPred_eq] at hz ⊢
    linarith
namespace RealModelExhaustion
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  (M : RealModelExhaustion d O ε)
theorem core_model (n : ℕ) : M.cores n ⊆ openCompletedRegion (M.stages n).terminals.H := by
  intro p hp
  apply (M.stages n).prescribed_core_model
  cases p using OnePoint.rec with
  | infty => exact infty_mem_sphericalCore _
  | coe z => simpa only [coe_mem_sphericalCore, realChartDomain, mem_preimage,
      ContinuousLinearEquiv.symm_apply_apply] using hp
theorem core_conformal (n : ℕ) : IsConformalOn (M.stages n).forward (M.cores n) := by
  apply (M.stages n).prescribed_core_conformal.mono
  intro p hp
  cases p using OnePoint.rec with
  | infty => exact infty_mem_sphericalCore _
  | coe z => simpa only [coe_mem_sphericalCore, realChartDomain, mem_preimage,
      ContinuousLinearEquiv.symm_apply_apply] using hp
theorem exists_conformal_limit
    (harea : ExteriorCoefficientAreaTheorem) (hmontel : MontelExhaustion)
    (hhurwitz : HurwitzUnivalentLimit) (hzero : HurwitzZeroFreeLimit) :
    ∃ (s : ℕ → ℕ) (F : ℂ → ℂ), StrictMono s ∧
      TendstoLocallyUniformlyOn (fun n (z : ℂ) =>
        finiteCoord ((M.stages (s n)).forward (z : Sphere))) F
        atTop (((↑) : ℂ → Sphere) ⁻¹' G) ∧
      IsPrincipalNormalized (extendAtInfinity F) ∧
      IsConformalEquivalence (extendAtInfinity F) G (extendAtInfinity F '' G) := by
  obtain ⟨s, F, hs, hlim, hn, he⟩ := exists_conformal_limit_of_sphere_models
    harea hmontel hhurwitz hzero (fun n => (M.stages n).forward)
    (fun n => (M.stages n).inverse) (fun n => openCompletedRegion (M.stages n).terminals.H)
    (fun n => (M.stages n).domain) (fun n => (M.stages n).equivalence)
    (fun n => (M.stages n).circle_domain.1) M.plane_open M.plane_connected M.plane_monotone
    (fun n z hz => M.core_model n (M.plane_core n (Or.inl ⟨z, hz, rfl⟩)))
    (fun n => (M.core_conformal n).mono (fun _ hp => M.plane_core n (Or.inl hp)))
    M.radius_pos (fun n => (M.exterior_core n).trans (M.core_model n))
    (fun n => (M.core_conformal n).mono
      ((compl_subset_compl.mpr (image_mono ball_subset_closedBall)).trans (M.exterior_core n)))
    (fun n => (M.stages n).principal) M.exterior_plane
  rw [M.exhausts] at he
  have hchart : ((↑) : ℂ → Sphere) ⁻¹' G = ⋃ n, M.plane n := by
    conv_lhs => rw [← M.exhausts]
    ext z
    simp
  exact ⟨s, F, hs, hchart ▸ hlim, hn, he⟩
end RealModelExhaustion
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.RealSequencePayment ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
public def prefixIndex (l n : ℕ) : Fin (n + 1) :=
  ⟨min l n, Nat.lt_succ_of_le (Nat.min_le_right l n)⟩
theorem prefixIndex_eq (l : ℕ) : ∀ᶠ n in atTop, (prefixIndex l n).val = l := by
  filter_upwards [eventually_ge_atTop l] with n hn
  exact Nat.min_eq_left hn
namespace RealModelExhaustion
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  (M : RealModelExhaustion d O ε)
theorem limiting_line_payment
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    (hε : Tendsto ε atTop (𝓝 0)) (r : ℕ → ℕ) (hr : Tendsto r atTop atTop) (l : ℕ)
    {L : ℝ} (hL : 3 * M.radius ≤ L)
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ᶠ n in atTop, ∀ y ∈ J, ∃ s t : ℝ, s < t ∧
      (horizontalLine y s : Sphere) ∈ (M.stages (r n)).domain ∧
      (horizontalLine y t : Sphere) ∈ (M.stages (r n)).domain ∧
      horizontalLine y s ∈ closedBall 0 L ∧
      horizontalLine y t ∈ closedBall 0 L ∧
      sphereRealFunction ((M.stages (r n)).functions (prefixIndex l (r n)))
        ((M.stages (r n)).inverse (horizontalLine y s)) = 0 ∧
      sphereRealFunction ((M.stages (r n)).functions (prefixIndex l (r n)))
        ((M.stages (r n)).inverse (horizontalLine y t)) = 1) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
        (∫ x in realChartDomain G,
          gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x) +
      2 * L * Real.sqrt (∑' s, (d.upper l s - d.lower l s) ^ 2) := by
  classical
  let _ : ∀ n, Fintype (M.stages (r n)).indices := fun n => (M.stages (r n)).finite_indices.fintype
  let T (n : ℕ) := (M.stages (r n)).terminals.H
  let f (n : ℕ) := (M.stages (r n)).forward
  let fi (n : ℕ) := (M.stages (r n)).inverse
  let V (n : ℕ) := (M.stages (r n)).domain
  let w (n : ℕ) := (M.stages (r n)).functions (prefixIndex l (r n))
  let E := ∫ x in realChartDomain G,
    gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x
  have hE : 0 ≤ E := integral_nonneg (fun x => by
    rw [gradientEnergy_spherical]
    positivity)
  have hbound (n : ℕ) : (V n)ᶜ ⊆ ((↑) : ℂ → Sphere) '' closedBall 0 L := by
    have h := (normalized_model_uniform_bound harea (M.stages (r n)).equivalence
      (M.stages (r n)).circle_domain.1 M.radius_pos
      ((M.exterior_core (r n)).trans (M.core_model (r n)))
      ((M.core_conformal (r n)).mono
        ((compl_subset_compl.mpr (image_mono ball_subset_closedBall)).trans (M.exterior_core (r n))))
      (M.stages (r n)).principal).1
    exact fun p hp => image_mono (closedBall_subset_closedBall hL) (h p hp)
  have ha (n : ℕ) : Nonempty (TerminalComponentAssignment (T n) (f n) (V n)) :=
    exists_terminal_component_assignment hsard hsch (T n)
      (M.stages (r n)).terminals.disjoint_closures (M.stages (r n)).equivalence
      (M.stages (r n)).circle_domain.1 (M.stages (r n)).principal.1
  let a (n : ℕ) := Classical.choice (ha n)
  apply limiting_terminal_line_payment T f fi V a
    (fun n => (M.stages (r n)).equivalence) (fun n => (M.stages (r n)).circle_domain)
    (fun n => (M.stages (r n)).source_infty) (fun n => (M.stages (r n)).principal.1)
    ((mul_nonneg (by norm_num) M.radius_pos.le).trans hL) hbound w
    (fun n => (M.stages (r n)).functions_smooth_source (prefixIndex l (r n)))
    (fun n => (M.stages (r n)).extension) (fun n => (M.stages (r n)).extension_open)
    (fun n => (M.stages (r n)).terminal_frontier_extension)
    (fun n => ((M.stages (r n)).functions_smooth (prefixIndex l (r n))).continuousOn)
    (fun n => (M.stages (r n)).metric) (fun n => (M.stages (r n)).metric_conformal)
    (fun n x _ => (M.stages (r n)).metric_pos x)
    (fun n => (M.stages (r n)).functions_integrable_source (prefixIndex l (r n)))
    (fun n s => d.upper l s - d.lower l s) (fun _ s => d.width_nonneg l s)
    (Real.sqrt_nonneg E) (fun n =>
      finite_label_band_norm_le (fun s : (M.stages (r n)).indices => (s : S))
        Subtype.val_injective (fun s => d.upper l s - d.lower l s) (d.width_summable l))
    (fun n => E + ε (r n)) (fun n => ε (r n)) ?_ (hε.comp hr) ?_ ?_ hJ hcross
  · simpa only [Real.sq_sqrt hE, add_zero, Function.comp_def] using
      tendsto_const_nhds.add (hε.comp hr)
  · filter_upwards [hr (prefixIndex_eq l)] with n hn
    change (prefixIndex l (r n)).val = l at hn
    have h := (M.stages (r n)).source_energy_lt (prefixIndex l (r n))
    simpa only [CountableRealCoordinates.Stage, hn] using h.le
  · filter_upwards [hr (prefixIndex_eq l)] with n hn
    change (prefixIndex l (r n)).val = l at hn
    have h := (M.stages (r n)).excess (prefixIndex l (r n))
    simpa only [terminalOscillation, hn, tsum_fintype] using h.le
end RealModelExhaustion
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MarkedComponentLimits ===
section
open Set Filter Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_marked_component_limits
    {B : Type*} [Countable B] (V : ℕ → Set Sphere)
    (hV : ∀ n, IsCircleDomain (V n)) (hinf : ∀ n, OnePoint.infty ∈ V n)
    {L : ℝ} (hbound : ∀ n, (V n)ᶜ ⊆ ((↑) : ℂ → Sphere) '' closedBall 0 L)
    (p : ℕ → B → Sphere) (hp : ∀ n b, p n b ∈ (V n)ᶜ)
    {D : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hlim : TendstoLocallyUniformlyOn F f atTop D) :
    ∃ (s : ℕ → ℕ) (c₀ : B → ℂ) (r₀ : B → ℝ), StrictMono s ∧
      TendstoLocallyUniformlyOn (fun n => F (s n)) f atTop D ∧
      (∀ b, ‖c₀ b‖ ≤ L ∧ r₀ b ∈ Icc 0 L) ∧
      ∀ b, Tendsto (fun n => hausdorffDist
        (finiteCoord '' connectedComponentIn (V (s n))ᶜ (p (s n) b))
        (closedBall (c₀ b) (r₀ b))) atTop (𝓝 0) := by
  have hex : ∀ n b, ∃ (c : ℂ) (r : ℝ), ‖c‖ ≤ L ∧ r ∈ Icc 0 L ∧
      connectedComponentIn (V n)ᶜ (p n b) = ((↑) : ℂ → Sphere) '' closedBall c r := by
    intro n b
    exact bounded_circleDomain_component_parameters (hV n) (hinf n) (hbound n) (hp n b)
  choose c r hc hr he using hex
  obtain ⟨s, c₀, r₀, hs, hb, hdisks⟩ := exists_marked_disk_hausdorff_limits c r hc hr
  refine ⟨s, c₀, r₀, hs, locally_uniform_subsequence hlim hs, hb, ?_⟩
  intro b
  have hcoords (n : ℕ) : finiteCoord '' connectedComponentIn (V n)ᶜ (p n b) =
      closedBall (c n b) (r n b) := by
    rw [he n b, image_image]
    simp only [finiteCoord_coe, image_id']
  simpa only [hcoords] using hdisks b
theorem exists_eventual_marked_component_limits
    {B : Type*} [Countable B] (V : ℕ → Set Sphere)
    (hV : ∀ n, IsCircleDomain (V n)) (hinf : ∀ n, OnePoint.infty ∈ V n)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ n, (V n)ᶜ ⊆ ((↑) : ℂ → Sphere) '' closedBall 0 L)
    (p : ℕ → B → Sphere) (hp : ∀ b, ∀ᶠ n in atTop, p n b ∈ (V n)ᶜ)
    {D : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hlim : TendstoLocallyUniformlyOn F f atTop D) :
    ∃ (s : ℕ → ℕ) (c : ℕ → B → ℂ) (r : ℕ → B → ℝ)
      (c₀ : B → ℂ) (r₀ : B → ℝ),
      StrictMono s ∧ TendstoLocallyUniformlyOn (fun n => F (s n)) f atTop D ∧
      (∀ n b, ‖c n b‖ ≤ L ∧ r n b ∈ Icc 0 L) ∧
      (∀ b, ‖c₀ b‖ ≤ L ∧ r₀ b ∈ Icc 0 L) ∧
      (∀ b, ∀ᶠ n in atTop,
        connectedComponentIn (V (s n))ᶜ (p (s n) b) =
          ((↑) : ℂ → Sphere) '' closedBall (c n b) (r n b)) ∧
      (∀ b, Tendsto (fun n => c n b) atTop (𝓝 (c₀ b))) ∧
      (∀ b, Tendsto (fun n => r n b) atTop (𝓝 (r₀ b))) := by
  classical
  have hex : ∀ n b, ∃ (c : ℂ) (r : ℝ), ‖c‖ ≤ L ∧ r ∈ Icc 0 L ∧
      (p n b ∈ (V n)ᶜ → connectedComponentIn (V n)ᶜ (p n b) =
        ((↑) : ℂ → Sphere) '' closedBall c r) := by
    intro n b
    by_cases hb : p n b ∈ (V n)ᶜ
    · obtain ⟨c, r, hc, hr, he⟩ :=
        bounded_circleDomain_component_parameters (hV n) (hinf n) (hbound n) hb
      exact ⟨c, r, hc, hr, fun _ => he⟩
    · exact ⟨0, 0, by simpa using hL, ⟨le_rfl, hL⟩, fun h => (hb h).elim⟩
  choose c r hc hr he using hex
  obtain ⟨s, c₀, r₀, hs, hb, hclim, hrlim⟩ :=
    exists_marked_disk_parameter_limits c r hc hr
  refine ⟨s, (fun n => c (s n)), (fun n => r (s n)), c₀, r₀, hs,
    locally_uniform_subsequence hlim hs, (fun n b => ⟨hc (s n) b, hr (s n) b⟩),
    hb, ?_, hclim, hrlim⟩
  intro b
  filter_upwards [hs.tendsto_atTop (hp b)] with n hn
  exact he (s n) b hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.OmittedLimits ===
section
open Set Filter Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem omitted_point_limit
    (hhurwitz : HurwitzZeroFreeLimit)
    {D : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {w : ℕ → ℂ} {w₀ : ℂ}
    (hD : IsOpen D) (hconn : IsConnected D)
    (hF : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) D ∧ ∀ z ∈ D, F n z ≠ w n)
    (hlim : TendstoLocallyUniformlyOn F f atTop D)
    (hw : Tendsto w atTop (𝓝 w₀))
    (hnonconst : ¬ ∃ c : ℂ, ∀ z ∈ D, f z = c) :
    ∀ z ∈ D, f z ≠ w₀ := by
  have hconst : TendstoLocallyUniformlyOn (fun n (_ : ℂ) => w n)
      (fun _ => w₀) atTop D := (hw.tendstoUniformlyOn_const D).tendstoLocallyUniformlyOn
  have hsub : TendstoLocallyUniformlyOn (fun n z => F n z - w n)
      (fun z => f z - w₀) atTop D := by
    exact uniformContinuous_sub.comp_tendstoLocallyUniformlyOn (hlim.prodMk hconst)
  have hsubF : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (fun z => F n z - w n) D ∧ ∀ z ∈ D, F n z - w n ≠ 0 := by
    filter_upwards [hF] with n hn
    exact ⟨hn.1.sub_const _, fun z hz => sub_ne_zero.mpr (hn.2 z hz)⟩
  rcases hhurwitz D (fun n z => F n z - w n) (fun z => f z - w₀)
      hD hconn hsubF hsub with hz | hn
  · exact (hnonconst ⟨w₀, fun z hzD => sub_eq_zero.mp (hz z hzD)⟩).elim
  · exact fun z hz => sub_ne_zero.mp (hn z hz)
theorem omitted_closedBall_limit
    (hhurwitz : HurwitzZeroFreeLimit)
    {D : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    {c : ℕ → ℂ} {r : ℕ → ℝ} {c₀ : ℂ} {r₀ : ℝ}
    (hD : IsOpen D) (hconn : IsConnected D)
    (hF : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) D ∧
      ∀ z ∈ D, F n z ∉ Metric.closedBall (c n) (r n))
    (hr : ∀ n, 0 ≤ r n) (hr₀ : 0 ≤ r₀)
    (hlim : TendstoLocallyUniformlyOn F f atTop D)
    (hc : Tendsto c atTop (𝓝 c₀)) (hrlim : Tendsto r atTop (𝓝 r₀))
    (hnonconst : ¬ ∃ a : ℂ, ∀ z ∈ D, f z = a) :
    Metric.closedBall c₀ r₀ ⊆ (f '' D)ᶜ := by
  intro w hw
  rw [closedBall_eq_affine_image hr₀ c₀] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  let v : ℕ → ℂ := fun n => c n + r n • u
  have hv (n : ℕ) : v n ∈ Metric.closedBall (c n) (r n) := by
    rw [closedBall_eq_affine_image (hr n) (c n)]
    exact mem_image_of_mem _ hu
  have hvlim : Tendsto v atTop (𝓝 (c₀ + r₀ • u)) :=
    hc.add (hrlim.smul tendsto_const_nhds)
  have hzero : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) D ∧
      ∀ z ∈ D, F n z ≠ v n := by
    filter_upwards [hF] with n hn
    exact ⟨hn.1, fun z hz he => hn.2 z hz (he ▸ hv n)⟩
  rintro ⟨z, hz, he⟩
  exact omitted_point_limit hhurwitz hD hconn hzero hlim hvlim hnonconst z hz he
theorem omitted_closedBall_limit_on_eventual_cores
    (hhurwitz : HurwitzZeroFreeLimit)
    {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    {c : ℕ → ℂ} {r : ℕ → ℝ} {c₀ : ℂ} {r₀ : ℝ}
    (hD : ∀ m, IsOpen (D m)) (hconn : ∀ m, IsConnected (D m))
    (hF : ∀ m, ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) (D m) ∧
      ∀ z ∈ D m, F n z ∉ Metric.closedBall (c n) (r n))
    (hr : ∀ n, 0 ≤ r n) (hr₀ : 0 ≤ r₀)
    (hlim : TendstoLocallyUniformlyOn F f atTop (⋃ m, D m))
    (hc : Tendsto c atTop (𝓝 c₀)) (hrlim : Tendsto r atTop (𝓝 r₀))
    (hnonconst : ∀ m, ¬ ∃ a : ℂ, ∀ z ∈ D m, f z = a) :
    Metric.closedBall c₀ r₀ ⊆ (f '' (⋃ m, D m))ᶜ := by
  rintro w hw ⟨z, hz, he⟩
  obtain ⟨m, hm⟩ := mem_iUnion.mp hz
  exact omitted_closedBall_limit hhurwitz (hD m) (hconn m) (hF m) hr hr₀
    (hlim.mono (subset_iUnion D m)) hc hrlim (hnonconst m) hw ⟨z, hm, he⟩
theorem omitted_point_limit_on_exhaustion
    (hhurwitz : HurwitzZeroFreeLimit)
    {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {w : ℕ → ℂ} {w₀ : ℂ}
    (hD : ∀ n, IsOpen (D n)) (hconn : ∀ n, IsConnected (D n)) (hmono : Monotone D)
    (hF : ∀ n, DifferentiableOn ℂ (F n) (D n))
    (hmiss : ∀ n z, z ∈ D n → F n z ≠ w n)
    (hlim : TendstoLocallyUniformlyOn F f atTop (⋃ n, D n))
    (hw : Tendsto w atTop (𝓝 w₀))
    (hnonconst : ∀ n, ¬ ∃ c : ℂ, ∀ z ∈ D n, f z = c) :
    w₀ ∉ f '' (⋃ n, D n) := by
  rintro ⟨z, hz, heq⟩
  obtain ⟨m, hm⟩ := mem_iUnion.mp hz
  have he := omitted_point_limit hhurwitz (hD m) (hconn m) ?_
    (hlim.mono (subset_iUnion D m)) hw (hnonconst m) z hm
  · exact he heq
  · filter_upwards [eventually_ge_atTop m] with n hn
    exact ⟨(hF n).mono (hmono hn), fun x hx => hmiss n x (hmono hn hx)⟩
theorem omitted_closedBall_limit_on_exhaustion
    (hhurwitz : HurwitzZeroFreeLimit)
    {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    {c : ℕ → ℂ} {r : ℕ → ℝ} {c₀ : ℂ} {r₀ : ℝ}
    (hD : ∀ n, IsOpen (D n)) (hconn : ∀ n, IsConnected (D n)) (hmono : Monotone D)
    (hF : ∀ n, DifferentiableOn ℂ (F n) (D n))
    (hr : ∀ n, 0 ≤ r n) (hr₀ : 0 ≤ r₀)
    (hmiss : ∀ n z, z ∈ D n → F n z ∉ Metric.closedBall (c n) (r n))
    (hlim : TendstoLocallyUniformlyOn F f atTop (⋃ n, D n))
    (hc : Tendsto c atTop (𝓝 c₀)) (hrlim : Tendsto r atTop (𝓝 r₀))
    (hnonconst : ∀ n, ¬ ∃ a : ℂ, ∀ z ∈ D n, f z = a) :
    Metric.closedBall c₀ r₀ ⊆ (f '' (⋃ n, D n))ᶜ := by
  intro w hw
  rw [closedBall_eq_affine_image hr₀ c₀] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  let v : ℕ → ℂ := fun n => c n + r n • u
  have hv (n : ℕ) : v n ∈ Metric.closedBall (c n) (r n) := by
    rw [closedBall_eq_affine_image (hr n) (c n)]
    exact mem_image_of_mem _ hu
  have hvlim : Tendsto v atTop (𝓝 (c₀ + r₀ • u)) :=
    hc.add (hrlim.smul tendsto_const_nhds)
  apply omitted_point_limit_on_exhaustion hhurwitz hD hconn hmono hF ?_ hlim hvlim hnonconst
  intro n z hz heq
  exact hmiss n z hz (heq ▸ hv n)
theorem sphere_disk_omitted_of_plane_disk
    {D : Set ℂ} {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (h : Metric.closedBall c r ⊆ (f '' D)ᶜ) :
    ((↑) : ℂ → Sphere) '' Metric.closedBall c r ⊆
      (extendAtInfinity f '' (((↑) : ℂ → Sphere) '' D ∪ {OnePoint.infty}))ᶜ := by
  rintro _ ⟨w, hw, rfl⟩ ⟨p, hp, he⟩
  rcases hp with ⟨z, hz, rfl⟩ | hp
  · exact h hw ⟨z, hz, OnePoint.coe_injective he⟩
  · rw [mem_singleton_iff] at hp
    subst p
    exact OnePoint.coe_ne_infty w he.symm
theorem marked_component_limit_omitted
    (hhurwitz : HurwitzZeroFreeLimit)
    {D : ℕ → Set ℂ} {V : ℕ → Set Sphere} {p : ℕ → Sphere}
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    {c : ℕ → ℂ} {r : ℕ → ℝ} {c₀ : ℂ} {r₀ : ℝ}
    (hD : ∀ m, IsOpen (D m)) (hconn : ∀ m, IsConnected (D m))
    (hF : ∀ m, ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) (D m) ∧
      ∀ z ∈ D m, (F n z : Sphere) ∈ V n)
    (he : ∀ᶠ n in atTop, connectedComponentIn (V n)ᶜ (p n) =
      ((↑) : ℂ → Sphere) '' Metric.closedBall (c n) (r n))
    (hr : ∀ n, 0 ≤ r n) (hr₀ : 0 ≤ r₀)
    (hlim : TendstoLocallyUniformlyOn F f atTop (⋃ m, D m))
    (hc : Tendsto c atTop (𝓝 c₀)) (hrlim : Tendsto r atTop (𝓝 r₀))
    (hnonconst : ∀ m, ¬ ∃ a : ℂ, ∀ z ∈ D m, f z = a) :
    ((↑) : ℂ → Sphere) '' Metric.closedBall c₀ r₀ ⊆
      (extendAtInfinity f '' (((↑) : ℂ → Sphere) '' (⋃ m, D m) ∪ {OnePoint.infty}))ᶜ := by
  apply sphere_disk_omitted_of_plane_disk
  apply omitted_closedBall_limit_on_eventual_cores hhurwitz hD hconn ?_
    hr hr₀ hlim hc hrlim hnonconst
  intro m
  filter_upwards [hF m, he] with n hn hen
  refine ⟨hn.1, ?_⟩
  intro z hz hball
  have hcomp : (F n z : Sphere) ∈ connectedComponentIn (V n)ᶜ (p n) := by
    rw [hen]
    exact mem_image_of_mem _ hball
  exact connectedComponentIn_subset (V n)ᶜ (p n) hcomp (hn.2 z hz)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NormalizedMarkedModels ===
section
open Set Filter Function Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem not_constant_on_open_of_conformal_extension
    {D : Set ℂ} {F : ℂ → ℂ} (hD : IsOpen D) (hne : D.Nonempty)
    (hconf : IsConformalOn (extendAtInfinity F) (((↑) : ℂ → Sphere) '' D)) :
    ¬ ∃ c : ℂ, ∀ z ∈ D, F z = c := by
  rintro ⟨c, hc⟩
  obtain ⟨z, hz⟩ := hne
  have hd := finite_part_deriv_ne_zero (hconf _ (mem_image_of_mem _ hz))
    (OnePoint.coe_ne_infty (F z))
  have he : F =ᶠ[𝓝 z] (fun _ => c) := by
    filter_upwards [hD.mem_nhds hz] with w hw
    exact hc w hw
  apply hd
  simpa only [extendAtInfinity_coe, finiteCoord_coe, deriv_const] using he.deriv_eq
theorem exists_normalized_marked_sphere_limit_with_parameters
    (harea : ExteriorCoefficientAreaTheorem)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit)
    (hzero : HurwitzZeroFreeLimit)
    (f fi : ℕ → Sphere → Sphere) (Q V : ℕ → Set Sphere)
    (heq : ∀ n, IsSmoothSphereEquivalence (f n) (fi n) (Q n) (V n))
    (hV : ∀ n, IsCircleDomain (V n))
    {D : ℕ → Set ℂ} (hD : ∀ n, IsOpen (D n))
    (hconn : ∀ n, IsConnected (D n)) (hmono : Monotone D)
    (hDQ : ∀ n z, z ∈ D n → (z : Sphere) ∈ Q n)
    (hcore : ∀ n, IsConformalOn (f n) (((↑) : ℂ → Sphere) '' D n))
    {R : ℝ} (hR : 0 < R)
    (hsource : ∀ n, ((((↑) : ℂ → Sphere) '' ball 0 R)ᶜ) ⊆ Q n)
    (hconf : ∀ n, IsConformalOn (f n)
      ((((↑) : ℂ → Sphere) '' closedBall 0 R)ᶜ))
    (hnorm : ∀ n, IsPrincipalNormalized (f n))
    (hext : {z : ℂ | 2 * R ≤ ‖z‖} ⊆ D 0)
    {B : Type*} [Countable B] (p : ℕ → B → Sphere)
    (hp : ∀ b, ∀ᶠ n in atTop, p n b ∈ (V n)ᶜ) :
    ∃ (s : ℕ → ℕ) (F : ℂ → ℂ) (c : B → ℂ) (r : B → ℝ),
      StrictMono s ∧
      TendstoLocallyUniformlyOn (fun n (z : ℂ) => finiteCoord (f (s n) (z : Sphere))) F
        atTop (⋃ n, D n) ∧
      IsPrincipalNormalized (extendAtInfinity F) ∧
      IsConformalEquivalence (extendAtInfinity F)
        (((↑) : ℂ → Sphere) '' (⋃ n, D n) ∪ {OnePoint.infty})
        (extendAtInfinity F '' (((↑) : ℂ → Sphere) '' (⋃ n, D n) ∪ {OnePoint.infty})) ∧
      (∀ b, ‖c b‖ ≤ 3 * R ∧ r b ∈ Icc 0 (3 * R)) ∧
      (∀ b, Tendsto (fun n => hausdorffDist
        (finiteCoord '' connectedComponentIn (V (s n))ᶜ (p (s n) b))
        (closedBall (c b) (r b))) atTop (𝓝 0)) ∧
      (∀ b, ((↑) : ℂ → Sphere) '' closedBall (c b) (r b) ⊆
        (extendAtInfinity F '' (((↑) : ℂ → Sphere) '' (⋃ n, D n) ∪ {OnePoint.infty}))ᶜ) ∧
      ∃ (cn : ℕ → B → ℂ) (rn : ℕ → B → ℝ),
        (∀ n b, ‖cn n b‖ ≤ 3 * R ∧ rn n b ∈ Icc 0 (3 * R)) ∧
        (∀ b, ∀ᶠ n in atTop,
          connectedComponentIn (V (s n))ᶜ (p (s n) b) =
            ((↑) : ℂ → Sphere) '' closedBall (cn n b) (rn n b)) ∧
        (∀ b, Tendsto (fun n => cn n b) atTop (𝓝 (c b))) ∧
        (∀ b, Tendsto (fun n => rn n b) atTop (𝓝 (r b))) := by
  have hinfQ (n : ℕ) : OnePoint.infty ∈ Q n := hsource n (by simp)
  have hinfV (n : ℕ) : OnePoint.infty ∈ V n := by
    simpa only [(hnorm n).1] using (heq n).mapsTo (hinfQ n)
  have hbound (n : ℕ) : (V n)ᶜ ⊆ ((↑) : ℂ → Sphere) '' closedBall 0 (3 * R) :=
    (normalized_model_uniform_bound harea (heq n) (hV n).1 hR
      (hsource n) (hconf n) (hnorm n)).1
  obtain ⟨s, F, hs, hlim, hFnorm, hFeq⟩ :=
    exists_conformal_limit_of_sphere_models harea hmontel hhurwitz hzero f fi Q V heq
      (fun n => (hV n).1) hD hconn hmono hDQ hcore hR hsource hconf hnorm hext
  obtain ⟨t, c, r, c₀, r₀, ht, hlim', hb, hb₀, he, hc, hr⟩ :=
    exists_eventual_marked_component_limits (fun n => V (s n)) (fun n => hV (s n))
      (fun n => hinfV (s n)) (by positivity : 0 ≤ 3 * R) (fun n => hbound (s n))
      (fun n b => p (s n) b) (fun b => hs.tendsto_atTop (hp b)) hlim
  have hnonconst (m : ℕ) : ¬ ∃ a : ℂ, ∀ z ∈ D m, F z = a :=
    not_constant_on_open_of_conformal_extension (hD m) (hconn m).nonempty
      (hFeq.1.mono ((image_mono (subset_iUnion D m)).trans subset_union_left))
  have hmaps (m : ℕ) : ∀ᶠ n in atTop,
      DifferentiableOn ℂ (fun z : ℂ => finiteCoord (f (s (t n)) (z : Sphere))) (D m) ∧
      ∀ z ∈ D m, (finiteCoord (f (s (t n)) (z : Sphere)) : Sphere) ∈ V (s (t n)) := by
    filter_upwards [(hs.comp ht).tendsto_atTop.eventually_ge_atTop m] with n hn
    refine ⟨(finite_part_differentiableOn (heq (s (t n))) (hinfQ (s (t n)))
      (hnorm (s (t n))).1 (hD (s (t n))) (hDQ (s (t n)))
      (hcore (s (t n)))).mono (hmono hn), ?_⟩
    intro z hz
    have hzQ := hDQ (s (t n)) z (hmono hn hz)
    rw [coe_finiteCoord ((heq (s (t n))).finite_forward
      (hinfQ (s (t n))) (hnorm (s (t n))).1 hzQ)]
    exact (heq (s (t n))).mapsTo hzQ
  refine ⟨s ∘ t, F, c₀, r₀, hs.comp ht, hlim', hFnorm, hFeq, hb₀, ?_, ?_, c, r, hb, he, hc, hr⟩
  · intro b
    have hball := tendsto_hausdorffDist_closedBall (fun n => (hb n b).2.1)
      (hb₀ b).2.1 (hc b) (hr b)
    apply hball.congr'
    filter_upwards [he b] with n hn
    simp only [Function.comp_apply, hn, image_image, finiteCoord_coe, image_id']
  · intro b
    exact marked_component_limit_omitted hzero hD hconn hmaps (he b)
      (fun n => (hb n b).2.1) (hb₀ b).2.1 hlim' (hc b) (hr b) hnonconst
theorem exists_normalized_marked_sphere_limit
    (harea : ExteriorCoefficientAreaTheorem)
    (hmontel : MontelExhaustion) (hhurwitz : HurwitzUnivalentLimit)
    (hzero : HurwitzZeroFreeLimit)
    (f fi : ℕ → Sphere → Sphere) (Q V : ℕ → Set Sphere)
    (heq : ∀ n, IsSmoothSphereEquivalence (f n) (fi n) (Q n) (V n))
    (hV : ∀ n, IsCircleDomain (V n))
    {D : ℕ → Set ℂ} (hD : ∀ n, IsOpen (D n))
    (hconn : ∀ n, IsConnected (D n)) (hmono : Monotone D)
    (hDQ : ∀ n z, z ∈ D n → (z : Sphere) ∈ Q n)
    (hcore : ∀ n, IsConformalOn (f n) (((↑) : ℂ → Sphere) '' D n))
    {R : ℝ} (hR : 0 < R)
    (hsource : ∀ n, ((((↑) : ℂ → Sphere) '' ball 0 R)ᶜ) ⊆ Q n)
    (hconf : ∀ n, IsConformalOn (f n)
      ((((↑) : ℂ → Sphere) '' closedBall 0 R)ᶜ))
    (hnorm : ∀ n, IsPrincipalNormalized (f n))
    (hext : {z : ℂ | 2 * R ≤ ‖z‖} ⊆ D 0)
    {B : Type*} [Countable B] (p : ℕ → B → Sphere)
    (hp : ∀ b, ∀ᶠ n in atTop, p n b ∈ (V n)ᶜ) :
    ∃ (s : ℕ → ℕ) (F : ℂ → ℂ) (c : B → ℂ) (r : B → ℝ),
      StrictMono s ∧
      TendstoLocallyUniformlyOn (fun n (z : ℂ) => finiteCoord (f (s n) (z : Sphere))) F
        atTop (⋃ n, D n) ∧
      IsPrincipalNormalized (extendAtInfinity F) ∧
      IsConformalEquivalence (extendAtInfinity F)
        (((↑) : ℂ → Sphere) '' (⋃ n, D n) ∪ {OnePoint.infty})
        (extendAtInfinity F '' (((↑) : ℂ → Sphere) '' (⋃ n, D n) ∪ {OnePoint.infty})) ∧
      (∀ b, ‖c b‖ ≤ 3 * R ∧ r b ∈ Icc 0 (3 * R)) ∧
      (∀ b, Tendsto (fun n => hausdorffDist
        (finiteCoord '' connectedComponentIn (V (s n))ᶜ (p (s n) b))
        (closedBall (c b) (r b))) atTop (𝓝 0)) ∧
      ∀ b, ((↑) : ℂ → Sphere) '' closedBall (c b) (r b) ⊆
        (extendAtInfinity F '' (((↑) : ℂ → Sphere) '' (⋃ n, D n) ∪ {OnePoint.infty}))ᶜ := by
  obtain ⟨s, F, c, r, hs, hl, hn, he, hb, hh, ho, _⟩ :=
    exists_normalized_marked_sphere_limit_with_parameters harea hmontel hhurwitz hzero
      f fi Q V heq hV hD hconn hmono hDQ hcore hR hsource hconf hnorm hext p hp
  exact ⟨s, F, c, r, hs, hl, hn, he, hb, hh, ho⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactCoreRetention ===
section
open Set Function Filter Metric
open scoped Topology
namespace CircleDomainRigidity
theorem eventually_compact_subset_model
    {D : ℕ → Set ℂ} (hD : ∀ n, IsOpen (D n)) (hmono : Monotone D)
    {Q : ℕ → Set Sphere} (hDQ : ∀ n z, z ∈ D n → (z : Sphere) ∈ Q n)
    {R : ℝ} (hsource : ∀ n, ((((↑) : ℂ → Sphere) '' ball 0 R)ᶜ) ⊆ Q n)
    {K : Set Sphere} (hK : IsCompact K)
    (hKG : K ⊆ ((↑) : ℂ → Sphere) '' (⋃ n, D n) ∪ {OnePoint.infty}) :
    ∀ᶠ n in atTop, K ⊆ Q n := by
  let S : Set ℂ := (((↑) : ℂ → Sphere) ⁻¹' K) ∩ closedBall 0 R
  have hS : IsCompact S := (isCompact_closedBall (0 : ℂ) R).inter_left
    (hK.isClosed.preimage OnePoint.continuous_coe)
  have hSD : S ⊆ ⋃ n, D n := by
    intro z hz
    rcases hKG hz.1 with hzD | hzi
    · exact OnePoint.coe_injective.mem_set_image.mp hzD
    · exact (OnePoint.coe_ne_infty z hzi).elim
  obtain ⟨m, hm⟩ := hS.elim_directed_cover D hD hSD hmono.directed_le
  filter_upwards [eventually_ge_atTop m] with n hn
  intro x hx
  cases x using OnePoint.rec with
  | infty => exact hsource n (by simp)
  | coe z =>
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · exact hDQ n z (hmono hn (hm ⟨hx, hz⟩))
    · apply hsource n
      rintro ⟨w, hw, he⟩
      have hwz : w = z := OnePoint.coe_injective he
      exact hz (hwz ▸ ball_subset_closedBall hw)
end CircleDomainRigidity
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.TerminalContainment ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem terminal_subset_retained_side
    {I : Type*} (T : I → ℂ ≃ₜ ℂ) {G : Set Sphere} (A : SmoothJordanCore G)
    (hret : A.carrier ⊆ openCompletedRegion T)
    {i : I} {q : Sphere} (hq : q ∈ closedTerminalCap (T i))
    {j : Fin A.count} (hqside : q ∈ ((↑) : ℂ → Sphere) '' jordanInterior (A.disk j)) :
    closedTerminalCap (T i) ⊆ ((↑) : ℂ → Sphere) '' jordanInterior (A.disk j) := by
  have hopenCover : closedTerminalCap (T i) ⊆
      ⋃ k, ((↑) : ℂ → Sphere) '' jordanInterior (A.disk k) := by
    intro x hx
    have hnot : x ∉ A.carrier := by
      intro hxa
      exact hret hxa (mem_iUnion.mpr ⟨i, hx⟩)
    exact not_not.mp hnot
  have hclosedCover : closedTerminalCap (T i) ⊆ ⋃ k, closedTerminalCap (A.disk k) := by
    intro x hx
    obtain ⟨k, z, hz, he⟩ := mem_iUnion.mp (hopenCover hx)
    exact mem_iUnion.mpr ⟨k, z, subset_closure hz, he⟩
  have hqcap : q ∈ closedTerminalCap (A.disk j) := by
    obtain ⟨z, hz, he⟩ := hqside
    exact ⟨z, subset_closure hz, he⟩
  have hpiece := connectedComponentIn_subset_finite_closed_piece
    (fun k => closedTerminalCap (A.disk k))
    (fun k => (isCompact_closedTerminalCap (A.disk k)).isClosed)
    (disjoint_closedTerminalCaps A.disk A.disjoint) hclosedCover hq hqcap
  have hTi := (isPreconnected_closedTerminalCap (T i)).subset_connectedComponentIn hq (Subset.refl _)
  intro x hx
  have hxj := hpiece (hTi hx)
  obtain ⟨k, z, hz, he⟩ := mem_iUnion.mp (hopenCover hx)
  by_cases hkj : k = j
  · exact hkj ▸ ⟨z, hz, he⟩
  · exact (Set.disjoint_left.mp (disjoint_closedTerminalCaps A.disk A.disjoint hkj)
      ⟨z, subset_closure hz, he⟩ hxj).elim
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PrescribedMarkedEnds ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem marked_limit_subset_corresponding_component
    {I : ℕ → Type*} (T : (n : ℕ) → I n → ℂ ≃ₜ ℂ)
    (f fi : ℕ → Sphere → Sphere) (V : ℕ → Set Sphere)
    (ha : ∀ n, TerminalComponentAssignment (T n) (f n) (V n))
    (heq : ∀ n, IsSmoothSphereEquivalence (f n) (fi n) (openCompletedRegion (T n)) (V n))
    (hfix : ∀ n, f n OnePoint.infty = OnePoint.infty)
    {G : Set Sphere} (C : ℕ → SmoothJordanCore G)
    (b : (j : ℕ) → Fin (C j).count) (H : ℕ → ℂ ≃ₜ ℂ)
    (hret : ∀ j, ∀ᶠ n in atTop, (C j).carrier ⊆ openCompletedRegion (T n))
    (t : (n : ℕ) → I n)
    {q : Sphere} (hq : ∀ j, q ∈ ((↑) : ℂ → Sphere) '' jordanInterior ((C j).disk (b j)))
    (hmark : ∀ᶠ n in atTop, q ∈ closedTerminalCap (T n (t n)))
    (F : ℂ → ℂ) (hF : ContinuousOn F (((↑) : ℂ → Sphere) ⁻¹' G))
    (hlim : TendstoLocallyUniformlyOn (fun n (z : ℂ) => finiteCoord (f n (z : Sphere)))
      F atTop (((↑) : ℂ → Sphere) ⁻¹' G))
    (hboundary : ∀ j, extendAtInfinity F ''
      (((↑) : ℂ → Sphere) '' frontier (jordanInterior ((C j).disk (b j)))) =
      ((↑) : ℂ → Sphere) '' frontier (jordanInterior (H j)))
    {p : Sphere}
    (hcomponent : connectedComponentIn (extendAtInfinity F '' G)ᶜ p =
      ⋂ j, closedTerminalCap (H j))
    {c : ℕ → ℂ} {r : ℕ → ℝ} {c₀ : ℂ} {r₀ : ℝ}
    (hr : ∀ n, 0 ≤ r n) (hr₀ : 0 ≤ r₀)
    (hc : Tendsto c atTop (𝓝 c₀)) (hrlim : Tendsto r atTop (𝓝 r₀))
    (hdisks : ∀ᶠ n in atTop,
      connectedComponentIn (V n)ᶜ ((ha n).point (t n)) =
        ((↑) : ℂ → Sphere) '' closedBall (c n) (r n)) :
    ((↑) : ℂ → Sphere) '' closedBall c₀ r₀ ⊆
      connectedComponentIn (extendAtInfinity F '' G)ᶜ p := by
  have hphysical (j : ℕ) : ∀ᶠ n in atTop, closedTerminalCap (T n (t n)) ⊆
      ((↑) : ℂ → Sphere) '' jordanInterior ((C j).disk (b j)) := by
    filter_upwards [hret j, hmark] with n hn hqn
    exact terminal_subset_retained_side (T n) (C j) hn hqn (hq j)
  have hcurveG (j : ℕ) (s : Circle) : ((C j).curve (b j) s : Sphere) ∈ G := by
    apply (C j).boundary_subset_domain (b j)
    refine ⟨(C j).curve (b j) s, ?_, rfl⟩
    rw [(C j).boundary (b j)]
    exact mem_range_self s
  have hcontain (j : ℕ) : closedBall c₀ r₀ ⊆ closure (jordanInterior (H j)) := by
    have hγ : Continuous ((C j).curve (b j)) := ((C j).embedding (b j)).continuous
    have hFγ : Continuous (F ∘ (C j).curve (b j)) :=
      hF.comp_continuous hγ (hcurveG j)
    have hγlim : TendstoUniformly
        (fun n s => finiteCoord (f n (((C j).curve (b j) s : ℂ) : Sphere)))
        (F ∘ (C j).curve (b j)) atTop := by
      apply tendstoUniformlyOn_univ.mp
      apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_univ).mp
      exact hlim.comp ((C j).curve (b j)) (fun s _ => hcurveG j s) hγ.continuousOn
    have hfront : range (F ∘ (C j).curve (b j)) = frontier (jordanInterior (H j)) := by
      simpa only [extendAtInfinity_coe, finiteCoord_coe, Function.comp_def] using
        range_finite_image_boundary ((C j).boundary (b j)) (hboundary j)
          (fun s => by simp only [extendAtInfinity_coe]; exact OnePoint.coe_ne_infty _)
    exact marked_limit_subset_retained_fill T f fi V ha heq hfix (C j) (b j)
      (hret j) t (hphysical j) F (H j) hFγ hfront hγlim hr hr₀ hc hrlim hdisks
  rw [hcomponent]
  rintro _ ⟨z, hz, rfl⟩
  exact mem_iInter.mpr fun j => ⟨z, hcontain j hz, rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.HorizontalFrontierCrossings ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem exists_leftmost_horizontal_frontier
    {U : Set ℂ} (hU : IsOpen U) (hcompact : IsCompact (closure U))
    {y : ℝ} (hne : ∃ z ∈ closure U, z.im = y) :
    ∃ x : ℝ, horizontalLine y x ∈ frontier U ∧
      ∀ z ∈ closure U, z.im = y → x ≤ z.re := by
  let K := closure U ∩ {z : ℂ | z.im = y}
  have hK : IsCompact K := hcompact.inter_right (isClosed_eq Complex.continuous_im continuous_const)
  have hKne : K.Nonempty := by
    obtain ⟨z, hz, hy⟩ := hne
    exact ⟨z, hz, hy⟩
  obtain ⟨x, hx⟩ := (hK.image Complex.continuous_re).exists_isLeast (hKne.image Complex.re)
  obtain ⟨p, hp, hpx⟩ := hx.1
  have hpeq : p = horizontalLine y x := by
    apply Complex.ext
    · exact hpx
    · exact hp.2
  have hxclosure : horizontalLine y x ∈ closure U := hpeq ▸ hp.1
  have hmin : ∀ z ∈ closure U, z.im = y → x ≤ z.re := by
    intro z hz hy
    exact hx.2 (mem_image_of_mem _ ⟨hz, hy⟩)
  have hxnot : horizontalLine y x ∉ U := by
    intro hxU
    have hpre : (horizontalLine y) ⁻¹' U ∈ 𝓝 x :=
      (hU.preimage (continuous_horizontalLine y)).mem_nhds hxU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    have hnear : x - ε / 2 ∈ ball x ε := by
      rw [mem_ball, Real.dist_eq]
      rw [show x - ε / 2 - x = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have hback : horizontalLine y (x - ε / 2) ∈ U := hball hnear
    have hbound := hmin (horizontalLine y (x - ε / 2)) (subset_closure hback) rfl
    change x ≤ x - ε / 2 at hbound
    linarith
  refine ⟨x, ?_, hmin⟩
  rw [frontier, hU.interior_eq]
  exact ⟨hxclosure, hxnot⟩
theorem exists_horizontal_frontier_crossing
    {W U : Set ℂ} (hW : IsOpen W) (hU : IsOpen U)
    (hWcompact : IsCompact (closure W)) (hUcompact : IsCompact (closure U))
    (hWU : closure W ⊆ U) {y : ℝ} (hne : ∃ z ∈ closure W, z.im = y) :
    ∃ a b : ℝ, a < b ∧ horizontalLine y a ∈ frontier U ∧
      horizontalLine y b ∈ frontier W := by
  obtain ⟨b, hb, hminb⟩ := exists_leftmost_horizontal_frontier hW hWcompact hne
  have hbU : horizontalLine y b ∈ U := hWU (frontier_subset_closure hb)
  obtain ⟨a, ha, hmina⟩ := exists_leftmost_horizontal_frontier hU hUcompact
    ⟨horizontalLine y b, subset_closure hbU, rfl⟩
  refine ⟨a, b, ?_, ha, hb⟩
  have hab : a ≤ b := hmina _ (subset_closure hbU) rfl
  apply lt_of_le_of_ne hab
  intro he
  have haU : horizontalLine y a ∈ U := he.symm ▸ hbU
  have hnot : horizontalLine y a ∉ U := by
    simpa only [horizontalLine, hU.interior_eq] using ha.2
  exact hnot haU
theorem horizontal_frontier_crossings_give_values
    {W U D : Set ℂ} (hW : IsOpen W) (hU : IsOpen U)
    (hWcompact : IsCompact (closure W)) (hUcompact : IsCompact (closure U))
    (hWU : closure W ⊆ U) {L : ℝ} (hUL : closure U ⊆ closedBall 0 L)
    (hUD : frontier U ⊆ D) (hWD : frontier W ⊆ D)
    {v : ℂ → ℝ} (hzero : ∀ z ∈ frontier U, v z = 0)
    (hone : ∀ z ∈ frontier W, v z = 1) {J : Set ℝ}
    (hJ : J ⊆ Complex.im '' closure W) :
    ∀ y ∈ J, ∃ a b : ℝ, a < b ∧ horizontalLine y a ∈ D ∧
      horizontalLine y b ∈ D ∧ horizontalLine y a ∈ closedBall 0 L ∧
      horizontalLine y b ∈ closedBall 0 L ∧ v (horizontalLine y a) = 0 ∧
      v (horizontalLine y b) = 1 := by
  intro y hy
  obtain ⟨z, hz, hzy⟩ := hJ hy
  obtain ⟨a, b, hab, ha, hb⟩ := exists_horizontal_frontier_crossing hW hU hWcompact hUcompact
    hWU ⟨z, hz, hzy⟩
  exact ⟨a, b, hab, hUD ha, hWD hb, hUL (frontier_subset_closure ha),
    hUL (subset_closure (hWU (frontier_subset_closure hb))), hzero _ ha, hone _ hb⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.AnchoredJordanLimits ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem eventually_compact_subset_jordanInterior_of_anchor
    (H : ℂ ≃ₜ ℂ) (J : ℕ → ℂ ≃ₜ ℂ)
    (γ : Circle → ℂ) (γn : ℕ → Circle → ℂ)
    (hγ : Continuous γ) (hfront : range γ = frontier (jordanInterior H))
    (hfrontn : ∀ᶠ n in atTop, range (γn n) = frontier (jordanInterior (J n)))
    (hlim : TendstoUniformly γn γ atTop)
    {z : ℂ} {zn : ℕ → ℂ} (hz : z ∈ jordanInterior H)
    (hzn : Tendsto zn atTop (𝓝 z))
    (hanchor : ∀ᶠ n in atTop, zn n ∈ jordanInterior (J n))
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ jordanInterior H) :
    ∀ᶠ n in atTop, K ⊆ jordanInterior (J n) := by
  let S := H.symm '' (K ∪ {z})
  have hS : IsCompact S := (hK.union isCompact_singleton).image H.symm.continuous
  have hSball : S ⊆ ball (0 : ℂ) 1 := by
    rintro x ⟨w, hw, rfl⟩
    have hwH : w ∈ jordanInterior H := hw.elim (fun h => hKH h) (fun h => mem_singleton_iff.mp h ▸ hz)
    obtain ⟨t, ht, rfl⟩ := hwH
    simpa only [H.symm_apply_apply] using ht
  obtain ⟨r, ⟨hr, hr1⟩, hSr⟩ := exists_pos_lt_subset_ball zero_lt_one hS.isClosed hSball
  let D := dilatedJordan H r hr
  let C := closure (jordanInterior D)
  have hD : jordanInterior D = H '' ball (0 : ℂ) r := jordanInterior_dilated H hr
  have hC : C = H '' closedBall (0 : ℂ) r := by
    dsimp only [C]
    rw [hD, ← H.image_closure, closure_ball 0 hr.ne']
  have hKC : K ⊆ C := by
    intro x hx
    apply subset_closure
    rw [hD]
    exact ⟨H.symm x, hSr ⟨x, Or.inl hx, rfl⟩, H.apply_symm_apply x⟩
  have hzD : z ∈ jordanInterior D := by
    rw [hD]
    exact ⟨H.symm z, hSr ⟨z, Or.inr rfl, rfl⟩, H.apply_symm_apply z⟩
  have hCH : C ⊆ jordanInterior H := by
    rw [hC]
    apply image_mono
    exact closedBall_subset_ball hr1
  have hCcompact : IsCompact C := isCompact_closure_jordanInterior D
  have hCconn : IsPreconnected C := (isConnected_jordanInterior D).isPreconnected.closure
  have hγC : range γ ⊆ Cᶜ := by
    rw [hfront]
    intro x hx hxC
    have hxH := hCH hxC
    have hnot : x ∉ jordanInterior H := by
      simpa only [(jordanInterior_isOpen H).interior_eq] using hx.2
    exact hnot hxH
  obtain ⟨δ, hδ, hδC⟩ := (isCompact_range hγ).exists_thickening_subset_open
    hCcompact.isClosed.isOpen_compl hγC
  have hclose := Metric.tendstoUniformly_iff.mp hlim δ hδ
  have hznD : ∀ᶠ n in atTop, zn n ∈ jordanInterior D :=
    hzn ((jordanInterior_isOpen D).mem_nhds hzD)
  filter_upwards [hclose, hfrontn, hznD, hanchor] with n hn hnfront hnD hnanchor
  have hnC : frontier (jordanInterior (J n)) ⊆ Cᶜ := by
    rw [← hnfront]
    rintro x ⟨t, rfl⟩
    apply hδC
    exact mem_thickening_iff.mpr ⟨γ t, mem_range_self t, by simpa only [dist_comm] using hn t⟩
  have hCJ : C ⊆ jordanInterior (J n) := by
    apply hCconn.subset_of_closure_inter_subset (jordanInterior_isOpen (J n))
      ⟨zn n, subset_closure hnD, hnanchor⟩
    rintro x ⟨hxcl, hxC⟩
    by_contra hxJ
    have hxf : x ∈ frontier (jordanInterior (J n)) := by
      rw [frontier, (jordanInterior_isOpen (J n)).interior_eq]
      exact ⟨hxcl, hxJ⟩
    exact hnC hxf hxC
  exact hKC.trans hCJ
end CircleDomainRigidity
end
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m9 : Prop := ∀ (y : ℝ), ContDiff ℝ 1 (OAI.CircleDomainRigidity.horizontalLine y)
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m9
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 => h a0 a1 a2 a3 a4 a5 a6 a7 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
