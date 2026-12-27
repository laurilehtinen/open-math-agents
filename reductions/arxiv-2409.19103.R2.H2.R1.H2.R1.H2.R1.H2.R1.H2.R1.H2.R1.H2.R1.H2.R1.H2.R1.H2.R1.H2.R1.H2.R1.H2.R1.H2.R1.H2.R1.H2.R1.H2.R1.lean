import OMAReductions.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07), schoenflies-lean (05a43d29), mo-510489 (d463e05d), and Mathlib RiemannMapping.lean; see arxiv-2409.19103.R2. -/
namespace OAI
-- === MOD: OAI.Analysis.CircleDomains.Modulus.RotatedRealPayment ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
theorem TerminalComponentAssignment.rotated_line_payment_in_region
    {I : Type*} [Fintype I] {T : I → ℂ ≃ₜ ℂ} {f fi : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T f V) (rot : Circle)
    (hf : IsSmoothSphereEquivalence f fi (openCompletedRegion T) V)
    (hV : IsCircleDomain V) (hinf : OnePoint.infty ∈ V)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : Vᶜ ⊆ ((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) L)
    (w : (ℝ × ℝ) → ℝ) {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hTO : ∀ i, frontier (realJordanInterior (T i)) ⊆ O) (hw : ContinuousOn w O)
    (hv : ContDiffOn ℝ 1 ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere))
      (((↑) : ℂ → Sphere) ⁻¹' V))
    {W : Set ℂ} (hW : MeasurableSet W) (hWD : W ⊆ ((↑) : ℂ → Sphere) ⁻¹' V) (hWB : W ⊆ closedBall 0 L)
    (henergy : IntegrableOn
      (euclideanGradientEnergy ((sphereRealFunction w ∘ fi) ∘ ((↑) : ℂ → Sphere))) W)
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ y ∈ J, ∃ s t : ℝ, s ≠ t ∧
      (rotatedLine rot y s : Sphere) ∈ V ∧ (rotatedLine rot y t : Sphere) ∈ V ∧
      rotatedLine rot y s ∈ closedBall 0 L ∧ rotatedLine rot y t ∈ closedBall 0 L ∧
      sphereRealFunction w (fi (rotatedLine rot y s)) = 0 ∧
      sphereRealFunction w (fi (rotatedLine rot y t)) = 1 ∧
      ∀ x ∈ uIcc s t, (rotatedLine rot y x : Sphere) ∈ V → rotatedLine rot y x ∈ W) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
      (∫ z in W,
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
  apply CircleDomainRigidity.rotated_line_payment_in_region rot c r A hr
    (fun _ => Metric.diam_nonneg) hL hd hsub hv' hW (by simpa only [hU] using hWD) hWB henergy hcl hJ
  intro y hy
  obtain ⟨s, t, hst, hsV, htV, hsB, htB, hs0, ht1, hsegment⟩ := hcross y hy
  refine ⟨s, t, hst, ?_, ?_, hsB, htB, hs0, ht1, ?_⟩
  · rw [← hU]
    exact hsV
  · rw [← hU]
    exact htV
  · intro x hx hxd
    apply hsegment x hx
    change rotatedLine rot y x ∈ ((↑) : ℂ → Sphere) ⁻¹' V
    rwa [hU]
end CircleDomainRigidity
namespace CircleDomainRigidity.FiniteTransfer.RealTransferStage
variable {S : Type*} {n : ℕ} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {u : Fin n → (ℝ × ℝ) → ℝ} {a b : Fin n → S → ℝ}
  {Flag : Set S} {O : S → Set Sphere} {K₀ : Set (ℝ × ℝ)} {ε : ℝ}
  (M : RealTransferStage G π σ u a b Flag O K₀ ε)
theorem rotated_localized_line_payment
    (T : TerminalComponentAssignment M.terminals.H M.forward M.domain)
    (rot : Circle) (l : Fin n) {L : ℝ} (hL : 0 ≤ L)
    (hbound : M.domainᶜ ⊆ ((↑) : ℂ → Sphere) '' closedBall (0 : ℂ) L)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hEc : E ⊆ M.core)
    {W : Set ℂ} (hW : MeasurableSet W) (hWD : W ⊆ ((↑) : ℂ → Sphere) ⁻¹' M.domain) (hWB : W ⊆ closedBall 0 L)
    (hWsrc : W ⊆ Complex.equivRealProdCLM ⁻¹'
      (sphereRealMap M.forward '' (realChartDomain (openCompletedRegion M.terminals.H) \ E)))
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ y ∈ J, ∃ s t : ℝ, s ≠ t ∧
      (rotatedLine rot y s : Sphere) ∈ M.domain ∧ (rotatedLine rot y t : Sphere) ∈ M.domain ∧
      rotatedLine rot y s ∈ closedBall 0 L ∧ rotatedLine rot y t ∈ closedBall 0 L ∧
      sphereRealFunction (M.functions l) (M.inverse (rotatedLine rot y s)) = 0 ∧
      sphereRealFunction (M.functions l) (M.inverse (rotatedLine rot y t)) = 1 ∧
      ∀ x ∈ uIcc s t, (rotatedLine rot y x : Sphere) ∈ M.domain → rotatedLine rot y x ∈ W) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
      ((∫ x in realChartDomain G \ E,
        gradientEnergy (u l) (fun z => sphericalMetricFactor z • 1) x) + ε) +
      2 * L * (Real.sqrt (∑' s, (b l s - a l s) ^ 2) + ε) := by
  let _ : Fintype M.indices := M.finite_indices.fintype
  obtain ⟨hv, _, _⟩ := transported_real_energy M.equivalence
    (isOpen_openCompletedRegion M.terminals.H) M.circle_domain.1 M.source_infty M.principal.1
    (M.functions l) (M.functions_smooth_source l) M.metric_conformal
    (fun x _ => M.metric_pos x) (M.functions_integrable_source l)
  obtain ⟨hi, henergy⟩ := M.transported_energy_away_lt l hE hEc hWsrc
  have hp := T.rotated_line_payment_in_region rot M.equivalence M.circle_domain
    (M.equivalence.infty_mem_target M.source_infty M.principal.1) hL hbound
    (M.functions l) M.extension_open M.terminal_frontier_extension
    (M.functions_smooth l).continuousOn hv hW hWD hWB hi hJ hcross
  have hosc : Real.sqrt (∑ i : M.indices,
      diam (M.functions l '' frontier (realJordanInterior (M.terminals.H i))) ^ 2) ≤
      Real.sqrt (∑' s, (b l s - a l s) ^ 2) + ε := by
    simpa only [terminalOscillation, tsum_fintype] using (M.oscillation l).le
  exact hp.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt henergy.le)
      (mul_nonneg (Real.sqrt_nonneg _) hL))
    (mul_le_mul_of_nonneg_left hosc (mul_nonneg (by norm_num) hL)))
end CircleDomainRigidity.FiniteTransfer.RealTransferStage
namespace CircleDomainRigidity.FiniteTransfer.AssignedRealModelLimit
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} (A : AssignedRealModelLimit M)
theorem rotated_localized_line_payment
    (harea : ExteriorCoefficientAreaTheorem) (hε : Tendsto ε atTop (𝓝 0))
    (rot : Circle) (l : ℕ) {L : ℝ} (hL : 3 * M.radius ≤ L)
    {K : Set Sphere} (hK : IsCompact K) (hKG : K ⊆ G)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hEK : E ⊆ realChartDomain K)
    (W : ℕ → Set ℂ) (hW : ∀ n, MeasurableSet (W n))
    (hWD : ∀ n, W n ⊆ ((↑) : ℂ → Sphere) ⁻¹' (M.stages (A.subsequence n)).domain)
    (hWB : ∀ n, W n ⊆ closedBall 0 L)
    (hWsrc : ∀ᶠ n in atTop, W n ⊆ Complex.equivRealProdCLM ⁻¹'
      (sphereRealMap (M.stages (A.subsequence n)).forward ''
        (realChartDomain (openCompletedRegion (M.stages (A.subsequence n)).terminals.H) \ E)))
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ᶠ n in atTop, ∀ y ∈ J, ∃ s t : ℝ, s ≠ t ∧
      (rotatedLine rot y s : Sphere) ∈ (M.stages (A.subsequence n)).domain ∧
      (rotatedLine rot y t : Sphere) ∈ (M.stages (A.subsequence n)).domain ∧
      rotatedLine rot y s ∈ closedBall 0 L ∧ rotatedLine rot y t ∈ closedBall 0 L ∧
      sphereRealFunction ((M.stages (A.subsequence n)).functions (prefixIndex l (A.subsequence n)))
        ((M.stages (A.subsequence n)).inverse (rotatedLine rot y s)) = 0 ∧
      sphereRealFunction ((M.stages (A.subsequence n)).functions (prefixIndex l (A.subsequence n)))
        ((M.stages (A.subsequence n)).inverse (rotatedLine rot y t)) = 1 ∧
      ∀ x ∈ uIcc s t, (rotatedLine rot y x : Sphere) ∈ (M.stages (A.subsequence n)).domain →
        rotatedLine rot y x ∈ W n) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
      (∫ x in realChartDomain G \ E,
        gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x) +
      2 * L * Real.sqrt (∑' s, (d.upper l s - d.lower l s) ^ 2) := by
  let E₀ := ∫ x in realChartDomain G \ E,
    gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x
  let B := Real.sqrt (∑' s, (d.upper l s - d.lower l s) ^ 2)
  have hL0 : 0 ≤ L := (mul_nonneg (by norm_num) M.radius_pos.le).trans hL
  have hbound (n : ℕ) : (M.stages (A.subsequence n)).domainᶜ ⊆
      ((↑) : ℂ → Sphere) '' closedBall 0 L := by
    have h := (normalized_model_uniform_bound harea (M.stages (A.subsequence n)).equivalence
      (M.stages (A.subsequence n)).circle_domain.1 M.radius_pos
      ((M.exterior_core (A.subsequence n)).trans (M.core_model (A.subsequence n)))
      ((M.core_conformal (A.subsequence n)).mono
        ((compl_subset_compl.mpr (image_mono ball_subset_closedBall)).trans
          (M.exterior_core (A.subsequence n))))
      (M.stages (A.subsequence n)).principal).1
    exact fun p hp => image_mono (closedBall_subset_closedBall hL) (h p hp)
  have hpay : ∀ᶠ n in atTop, (volume J).toReal ≤
      Real.sqrt Real.pi * L * Real.sqrt (E₀ + ε (A.subsequence n)) +
      2 * L * (B + ε (A.subsequence n)) := by
    filter_upwards [A.strict.tendsto_atTop (M.eventually_core_contains hK hKG),
      A.strict.tendsto_atTop (prefixIndex_eq l), hWsrc, hcross] with n hn hl hsrc hcr
    have hec : E ⊆ (M.stages (A.subsequence n)).core := by
      intro x hx
      apply interior_subset ((M.stages (A.subsequence n)).core_contains ?_)
      exact preimage_mono hn (hEK hx)
    have hp := (M.stages (A.subsequence n)).rotated_localized_line_payment
      (A.assignment (A.subsequence n)) rot (prefixIndex l (A.subsequence n)) hL0 (hbound n)
      hE hec (hW n) (hWD n) (hWB n) hsrc hJ hcr
    change (prefixIndex l (A.subsequence n)).val = l at hl
    simpa only [E₀, B, hl] using hp
  have ht₀ : Tendsto (fun n => E₀ + ε (A.subsequence n)) atTop (𝓝 E₀) := by
    simpa only [add_zero, Function.comp_def] using tendsto_const_nhds.add (hε.comp A.strict.tendsto_atTop)
  have hs : Tendsto (fun n => Real.sqrt (E₀ + ε (A.subsequence n))) atTop (𝓝 (Real.sqrt E₀)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp ht₀
  have ht : Tendsto (fun n => Real.sqrt Real.pi * L * Real.sqrt (E₀ + ε (A.subsequence n)) +
      2 * L * (B + ε (A.subsequence n))) atTop
      (𝓝 (Real.sqrt Real.pi * L * Real.sqrt E₀ + 2 * L * B)) := by
    simpa only [add_zero, Function.comp_def] using (hs.const_mul (Real.sqrt Real.pi * L)).add
      ((tendsto_const_nhds.add (hε.comp A.strict.tendsto_atTop)).const_mul (2 * L))
  exact ge_of_tendsto ht hpay
theorem rotated_line_payment_away_from_compact
    (harea : ExteriorCoefficientAreaTheorem) (hε : Tendsto ε atTop (𝓝 0))
    (rot : Circle) (l : ℕ) {L : ℝ} (hL : 3 * M.radius ≤ L)
    {K W : Set ℂ} (hK : IsCompact K) (hKG : K ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    (hW : IsClosed W) (hWB : W ⊆ closedBall 0 L)
    (hd : Disjoint (A.function '' K) W)
    {J : Set ℝ} (hJ : MeasurableSet J)
    (hcross : ∀ᶠ n in atTop, ∀ y ∈ J, ∃ s t : ℝ, s ≠ t ∧
      (rotatedLine rot y s : Sphere) ∈ (M.stages (A.subsequence n)).domain ∧
      (rotatedLine rot y t : Sphere) ∈ (M.stages (A.subsequence n)).domain ∧
      rotatedLine rot y s ∈ closedBall 0 L ∧ rotatedLine rot y t ∈ closedBall 0 L ∧
      sphereRealFunction ((M.stages (A.subsequence n)).functions (prefixIndex l (A.subsequence n)))
        ((M.stages (A.subsequence n)).inverse (rotatedLine rot y s)) = 0 ∧
      sphereRealFunction ((M.stages (A.subsequence n)).functions (prefixIndex l (A.subsequence n)))
        ((M.stages (A.subsequence n)).inverse (rotatedLine rot y t)) = 1 ∧
      ∀ x ∈ uIcc s t, (rotatedLine rot y x : Sphere) ∈ (M.stages (A.subsequence n)).domain →
        rotatedLine rot y x ∈ W) :
    (volume J).toReal ≤ Real.sqrt Real.pi * L * Real.sqrt
      (∫ x in realChartDomain G \ (Complex.equivRealProdCLM '' K),
        gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x) +
      2 * L * Real.sqrt (∑' s, (d.upper l s - d.lower l s) ^ 2) := by
  let V (n : ℕ) : Set ℂ :=
    (((↑) : ℂ → Sphere) ⁻¹' (M.stages (A.subsequence n)).domain) ∩ W
  have hEK : Complex.equivRealProdCLM '' K ⊆ realChartDomain (((↑) : ℂ → Sphere) '' K) := by
    rintro x ⟨z, hz, rfl⟩
    change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z) : ℂ) : Sphere) ∈ ((↑) : ℂ → Sphere) '' K
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact mem_image_of_mem _ hz
  apply A.rotated_localized_line_payment harea hε rot l hL (hK.image OnePoint.continuous_coe)
    (by rintro _ ⟨z, hz, rfl⟩; exact hKG hz)
    (hK.image Complex.equivRealProdCLM.continuous).measurableSet hEK V
    (fun n => (((M.stages (A.subsequence n)).circle_domain.1.preimage
      OnePoint.continuous_coe).measurableSet.inter hW.measurableSet))
    (fun _ => inter_subset_left)
    (fun _ => inter_subset_right.trans hWB)
    (A.eventually_region_over_source_complement hK hKG hW hd) hJ
  filter_upwards [hcross] with n hn
  intro y hy
  obtain ⟨s, t, hst, hsD, htD, hsB, htB, hs0, ht1, hsegment⟩ := hn y hy
  refine ⟨s, t, hst, hsD, htD, hsB, htB, hs0, ht1, ?_⟩
  intro x hx hxd
  exact ⟨hxd, hsegment x hx hxd⟩
end CircleDomainRigidity.FiniteTransfer.AssignedRealModelLimit
end
end
-- === MOD: OAI.Analysis.CircleDomains.Selection.LocalCrossingGeometry ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
theorem continuous_rotatedLine (a : Circle) (y : ℝ) : Continuous (rotatedLine a y) :=
  (rotation a).continuous.comp (continuous_horizontalLine y)
theorem convex_rotatedLine_preimage (a : Circle) (y : ℝ)
    {W : Set ℂ} (hW : Convex ℝ W) : Convex ℝ (rotatedLine a y ⁻¹' W) := by
  intro p hp q hq α β hα hβ hsum
  have he : horizontalLine y (α * p + β * q) =
      α • horizontalLine y p + β • horizontalLine y q := by
    apply Complex.ext
    · simp [horizontalLine]
    · simp only [horizontalLine, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      calc
        y = (α + β) * y := by rw [hsum, one_mul]
        _ = α * y + β * y := by ring
  change rotation a (horizontalLine y (α * p + β * q)) ∈ W
  rw [he, map_add, map_smul, map_smul]
  exact hW hp hq hα hβ hsum
theorem middle_chord_dist (a : Circle) (y : ℝ) (c : ℂ) :
    dist (rotatedLine a y ((rotation a).symm c).re) c = |y - ((rotation a).symm c).im| := by
  let d := (rotation a).symm c
  have he : horizontalLine y d.re - d = ((y - d.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [horizontalLine]
  calc
    dist (rotatedLine a y d.re) c = dist (horizontalLine y d.re) d := by
      conv_lhs => rhs; rw [← (rotation a).apply_symm_apply c]
      exact (rotation a).dist_map _ _
    _ = |y - d.im| := by
      rw [dist_eq_norm, he, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs]
theorem exists_rotated_frontier_parameter (a : Circle) (y : ℝ)
    {U : Set ℂ} (hU : IsOpen U) {s t : ℝ}
    (hs : rotatedLine a y s ∉ closure U) (ht : rotatedLine a y t ∈ U) :
    ∃ b ∈ uIcc s t, b ≠ s ∧ rotatedLine a y b ∈ frontier U := by
  let C := rotatedLine a y '' uIcc s t
  have hC : IsPreconnected C :=
    isPreconnected_uIcc.image _ (continuous_rotatedLine a y).continuousOn
  have hsC : rotatedLine a y s ∈ C := mem_image_of_mem _ left_mem_uIcc
  have htC : rotatedLine a y t ∈ C := mem_image_of_mem _ right_mem_uIcc
  have hinter : (C ∩ frontier U).Nonempty := by
    by_contra h
    have havoid : ∀ z ∈ C, z ∉ frontier U := by
      intro z hz hzF
      exact h ⟨z, hz, hzF⟩
    have hcover : C ⊆ U ∪ (closure U)ᶜ := by
      intro z hz
      by_cases hzU : z ∈ U
      · exact Or.inl hzU
      · right
        intro hzcl
        exact havoid z hz ⟨hzcl, by simpa only [hU.interior_eq] using hzU⟩
    have hd : Disjoint U (closure U)ᶜ := disjoint_left.mpr
      (fun z hz hzc => hzc (subset_closure hz))
    rcases hC.subset_or_subset hU isClosed_closure.isOpen_compl hd hcover with h | h
    · exact hs (subset_closure (h hsC))
    · exact h htC (subset_closure ht)
  obtain ⟨z, ⟨b, hb, rfl⟩, hbf⟩ := hinter
  refine ⟨b, hb, ?_, hbf⟩
  intro he
  subst b
  exact hs hbf.1
theorem localized_frontier_crossings (a : Circle)
    {U Q W : Set ℂ} (hU : IsOpen U) (hQU : Q ⊆ U) (hQW : Q ⊆ W)
    (hW : Convex ℝ W) {c : ℂ} {δ : ℝ}
    (hball : ball c δ ⊆ (closure U)ᶜ ∩ W) {J : Set ℝ}
    (hJ : J ⊆ (fun z => ((rotation a).symm z).im) '' Q ∩
      Ioo (((rotation a).symm c).im - δ) (((rotation a).symm c).im + δ)) :
    ∀ y ∈ J, ∃ s t : ℝ, s ≠ t ∧
      rotatedLine a y s ∈ ball c δ ∧ rotatedLine a y t ∈ frontier U ∧
      ∀ x ∈ uIcc s t, rotatedLine a y x ∈ W := by
  intro y hy
  obtain ⟨⟨q, hq, hqy⟩, hyl, hyr⟩ := hJ hy
  let s := ((rotation a).symm c).re
  let t := ((rotation a).symm q).re
  have hsball : rotatedLine a y s ∈ ball c δ := by
    rw [mem_ball, middle_chord_dist]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hqt : rotatedLine a y t = q := by
    change rotation a (horizontalLine y ((rotation a).symm q).re) = q
    rw [show horizontalLine y ((rotation a).symm q).re = (rotation a).symm q by
      apply Complex.ext
      · rfl
      · exact hqy.symm]
    exact (rotation a).apply_symm_apply q
  obtain ⟨b, hb, hbs, hbf⟩ := exists_rotated_frontier_parameter a y hU
    (hball hsball).1 (hqt ▸ hQU hq)
  have hsegment : uIcc s t ⊆ rotatedLine a y ⁻¹' W :=
    (convex_rotatedLine_preimage a y hW).ordConnected.uIcc_subset
      (hball hsball).2 (by change rotatedLine a y t ∈ W; simpa only [hqt] using hQW hq)
  exact ⟨s, b, hbs.symm, hsball, hbf, (uIcc_subset_uIcc_left hb).trans hsegment⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LocalRetainedBarrier ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer.RealTargetEnd
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} {A : AssignedRealModelLimit M} {q : Sphere}
  (E : RealTargetEnd A q)
theorem local_barrier_payment
    (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen G) (hε : Tendsto ε atTop (𝓝 0))
    (k l : ℕ)
    (hone : ∀ z ∈ frontier (jordanInterior ((A.cores k).disk (E.address k))),
      d.physical l (Complex.equivRealProdCLM z) = 1)
    (H : ℂ ≃ₜ ℂ) (hHG : closure (jordanInterior H) ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    (hzero : ∀ z ∈ closure (jordanInterior H), d.physical l (Complex.equivRealProdCLM z) = 0)
    (c : ℂ) (δ : ℝ) (hanchor : closedBall c δ ⊆ A.function '' jordanInterior H)
    (hd : Disjoint (closedBall c δ) (closure (jordanInterior (A.contours k (E.address k)))))
    {Q : Set ℂ} (hQ : IsCompact Q) (hQinner : Q ⊆ jordanInterior (A.contours k (E.address k)))
    {W : Set ℂ} (hW : IsClosed W) (hWconvex : Convex ℝ W)
    (hQW : Q ⊆ W) (hBW : closedBall c δ ⊆ W)
    {P : Set ℂ} (hP : IsCompact P) (hPG : P ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    (hPW : Disjoint (A.function '' P) W)
    (rot : Circle) {J : Set ℝ} (hJ : MeasurableSet J)
    (hprojection : J ⊆ (fun z => ((rotation rot).symm z).im) '' Q ∩
      Ioo (((rotation rot).symm c).im - δ) (((rotation rot).symm c).im + δ))
    {R : ℝ} (hR : 3 * M.radius ≤ R) (hWR : W ⊆ closedBall 0 R) :
    (volume J).toReal ≤ Real.sqrt Real.pi * R * Real.sqrt
      (∫ x in realChartDomain G \ (Complex.equivRealProdCLM '' P),
        gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x) +
      2 * R * Real.sqrt (∑' s, (d.upper l s - d.lower l s) ^ 2) := by
  let _ : ∀ n, Fintype (M.stages (A.subsequence n)).indices :=
    fun n => (M.stages (A.subsequence n)).finite_indices.fintype
  have hF : ContinuousOn A.function (((↑) : ℂ → Sphere) ⁻¹' G) := by
    intro z hz
    have h := continuousAt_finite_part_of_conformalAt (A.conformal.1 _ hz)
      (by simp only [extendAtInfinity_coe]; exact OnePoint.coe_ne_infty _)
    simpa only [extendAtInfinity_coe, finiteCoord_coe] using h.continuousWithinAt
  have hret := A.strict.tendsto_atTop
    (M.eventually_model_contains (A.cores k).isCompact (A.cores k).subset)
  obtain ⟨B, p, _, _, hp, hγ, hfront, hγlim, hplim, hpa, hboundary, hBfront⟩ :=
    exists_anchored_retained_jordan_models hsch
      (fun n => (M.stages (A.subsequence n)).terminals.H)
      (fun n => (M.stages (A.subsequence n)).terminals.disjoint_closures)
      (fun n => (M.stages (A.subsequence n)).forward)
      (fun n => (M.stages (A.subsequence n)).inverse)
      (fun n => (M.stages (A.subsequence n)).domain)
      (fun n => (M.stages (A.subsequence n)).equivalence)
      (fun n => (M.stages (A.subsequence n)).circle_domain.1)
      (fun n => (M.stages (A.subsequence n)).principal.1)
      hG (A.cores k) (E.address k) hret
      (fun z hz => A.strict.tendsto_atTop
        ((M.eventually_model_contains isCompact_singleton (singleton_subset_iff.mpr hz)).mono
          (fun _ hn => hn (mem_singleton z))))
      A.function hF A.converges (A.contours k (E.address k))
      (A.boundary k (E.address k)) (A.side k (E.address k))
  have hQin := eventually_compact_subset_jordanInterior_of_anchor
    (A.contours k (E.address k)) B _ _ hγ hfront hBfront hγlim hp hplim hpa
    hQ hQinner
  have hBin := eventually_jordan_fill_subset_open (A.contours k (E.address k)) B _ _
    hγ hfront hBfront hγlim isClosed_closedBall.isOpen_compl
    (fun z hz hzb => Set.disjoint_left.mp hd hzb hz)
  have hzeron := A.eventually_zero_on_anchor_image hsch hG H hHG l hzero (isCompact_closedBall c δ) hanchor
  have honen : ∀ᶠ n in atTop,
      frontier (jordanInterior (B n)) ⊆ ((↑) : ℂ → Sphere) ⁻¹' (M.stages (A.subsequence n)).domain ∧
      ∀ z ∈ frontier (jordanInterior (B n)),
        sphereRealFunction ((M.stages (A.subsequence n)).functions (prefixIndex l (A.subsequence n)))
          ((M.stages (A.subsequence n)).inverse z) = 1 := by
    filter_upwards [hret, hboundary, A.strict.tendsto_atTop
      (M.eventually_test_eq (A.cores k).isCompact (A.cores k).subset l)] with n hn hb hv
    apply values_on_image_jordan_boundary (M.stages (A.subsequence n)).equivalence
      (((A.cores k).inDomain hn).boundary_subset_domain (E.address k)) hb
    intro z hz
    change (M.stages (A.subsequence n)).functions (prefixIndex l (A.subsequence n))
      (Complex.equivRealProdCLM z) = 1
    exact (hv z (((A.cores k).inDomain (Subset.refl _)).boundary_subset_domain (E.address k) ⟨z, hz, rfl⟩)).trans (hone z hz)
  apply A.rotated_line_payment_away_from_compact harea hε rot l hR hP hPG hW hWR hPW hJ
  filter_upwards [hQin, hBin, hzeron, honen] with n hnQ hnB hnZ hnOne
  have hc := localized_frontier_crossings rot (jordanInterior_isOpen (B n)) hnQ hQW hWconvex
    (fun z hz => ⟨fun hzcl => hnB hzcl (ball_subset_closedBall hz),
      hBW (ball_subset_closedBall hz)⟩) hprojection
  intro y hy
  obtain ⟨s, t, hst, hs, ht, hsegment⟩ := hc y hy
  have hsZ := hnZ _ (ball_subset_closedBall hs)
  exact ⟨s, t, hst, hsZ.1, hnOne.1 ht,
    hWR (hsegment _ left_mem_uIcc), hWR (hsegment _ right_mem_uIcc),
    hsZ.2, hnOne.2 _ ht, fun x hx _ => hsegment x hx⟩
end CircleDomainRigidity.FiniteTransfer.RealTargetEnd
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LocalPlateauContour ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer.RealTargetEnd
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} {A : AssignedRealModelLimit M} {q : Sphere}
  (E : RealTargetEnd A q)
theorem exists_plateau_contour_avoiding_anchor
    (hπ : Continuous π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hq : q ∈ Gᶜ) (l : ℕ) {U : Set Sphere} (hU : IsOpen U) (hqU : π q ∈ U)
    (hone : ∀ x ∈ U ∩ d.source, d.coordinate l x = 1)
    {K : Set ℂ} (hK : IsCompact K) (hKA : ((↑) : ℂ → Sphere) '' K ⊆ extendAtInfinity A.function '' G) :
    ∃ k : ℕ,
      (∀ z ∈ frontier (jordanInterior ((A.cores k).disk (E.address k))),
        d.physical l (Complex.equivRealProdCLM z) = 1) ∧
      Disjoint K (closure (jordanInterior (A.contours k (E.address k)))) := by
  obtain ⟨n, _, hsource⟩ := E.exists_positive_level_in_neighborhood hπ hr hq hU hqU
  have htarget : (⋂ n, closedTerminalCap (A.contours n (E.address n))) ⊆
      (((↑) : ℂ → Sphere) '' K)ᶜ := by
    rw [← E.target]
    intro p hp hpK
    exact connectedComponentIn_subset _ _ hp (hKA hpK)
  obtain ⟨m, htargetm⟩ := nested_sphere_sets_eventually_subset
    (fun n => (isCompact_closedTerminalCap _).isClosed) E.cap_antitone
    (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl htarget
  let k := max n m
  have hsourcek := (E.source_cap_antitone (le_max_left n m)).trans hsource
  have htargetk := (E.cap_antitone (le_max_right n m)).trans htargetm
  refine ⟨k, ?_, ?_⟩
  · intro z hz
    have hzG := (A.cores k).boundary_subset_domain (E.address k) ⟨z, hz, rfl⟩
    rw [d.pullback l z hzG]
    exact hone (π z) ⟨hsourcek ⟨z, frontier_subset_closure hz, rfl⟩, d.source_map z hzG⟩
  · apply Set.disjoint_left.mpr
    intro z hzK hzcap
    exact htargetk ⟨z, hzcap, rfl⟩ (mem_image_of_mem _ hzK)
end CircleDomainRigidity.FiniteTransfer.RealTargetEnd
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LocalPlateauPayment ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer.RealTargetEnd
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} {A : AssignedRealModelLimit M} {q : Sphere}
  (E : RealTargetEnd A q)
theorem local_plateau_norm_bound
    (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen G) (hε : Tendsto ε atTop (𝓝 0))
    (hπ : Continuous π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hq : q ∈ Gᶜ) (l : ℕ) {U : Set Sphere} (hU : IsOpen U) (hqU : π q ∈ U)
    (hone : ∀ x ∈ U ∩ d.source, d.coordinate l x = 1)
    (H : ℂ ≃ₜ ℂ) (hHG : closure (jordanInterior H) ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    (hzero : ∀ z ∈ closure (jordanInterior H), d.physical l (Complex.equivRealProdCLM z) = 0)
    (c : ℂ) (δ : ℝ) (hanchor : closedBall c δ ⊆ A.function '' jordanInterior H)
    {Q : Set ℂ} (hQ : IsCompact Q) (hQE : Q ⊆ E.plane)
    {W : Set ℂ} (hW : IsClosed W) (hWconvex : Convex ℝ W)
    (hQW : Q ⊆ W) (hBW : closedBall c δ ⊆ W)
    {P : Set ℂ} (hP : IsCompact P) (hPG : P ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    (hPW : Disjoint (A.function '' P) W)
    (rot : Circle) {J : Set ℝ} (hJ : MeasurableSet J)
    (hprojection : J ⊆ (fun z => ((rotation rot).symm z).im) '' Q ∩
      Ioo (((rotation rot).symm c).im - δ) (((rotation rot).symm c).im + δ))
    {R : ℝ} (hR : 3 * M.radius ≤ R) (hWR : W ⊆ closedBall 0 R) :
    (volume J).toReal ≤ ((Real.sqrt Real.pi + 2) * R) *
      (Real.sqrt (∫ x in realChartDomain G \ (Complex.equivRealProdCLM '' P),
        gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x) +
       Real.sqrt (∑' s, (d.upper l s - d.lower l s) ^ 2)) := by
  have hKA : ((↑) : ℂ → Sphere) '' closedBall c δ ⊆ extendAtInfinity A.function '' G := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, hp, he⟩ := hanchor hz
    exact ⟨p, hHG (subset_closure hp), by simp only [extendAtInfinity_coe, he]⟩
  obtain ⟨k, hOne, hd⟩ := E.exists_plateau_contour_avoiding_anchor hπ hr hq l hU hqU hone
    (isCompact_closedBall c δ) hKA
  have hpay := E.local_barrier_payment hsch harea hG hε k l hOne H hHG hzero c δ hanchor hd
    hQ (hQE.trans (E.plane_inside k)) hW hWconvex hQW hBW hP hPG hPW rot hJ hprojection hR hWR
  apply hpay.trans
  have hR0 : 0 ≤ R := (mul_nonneg (by norm_num) M.radius_pos.le).trans hR
  have ha := Real.sqrt_nonneg (∫ x in realChartDomain G \ (Complex.equivRealProdCLM '' P),
    gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x)
  have hb := Real.sqrt_nonneg (∑' s, (d.upper l s - d.lower l s) ^ 2)
  have hp := Real.sqrt_nonneg Real.pi
  nlinarith [mul_nonneg hR0 ha, mul_nonneg hR0 hb, mul_nonneg hp (mul_nonneg hR0 hb)]
end CircleDomainRigidity.FiniteTransfer.RealTargetEnd
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ProtrusionBarrierObstruction ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer.LocalEndTestGeometry
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} {A : AssignedRealModelLimit M} {q : Sphere}
  {E : RealTargetEnd A q} (T : LocalEndTestGeometry E)
theorem width_le_local_barrier_norm
    (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen G) (hε : Tendsto ε atTop (𝓝 0)) (hπ : Continuous π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hq : q ∈ Gᶜ) (l : ℕ) {U : Set Sphere} (hU : IsOpen U) (hqU : π q ∈ U)
    (hone : ∀ x ∈ U ∩ d.source, d.coordinate l x = 1)
    (hzero : ∀ z ∈ closure (jordanInterior T.sourceAnchor),
      d.physical l (Complex.equivRealProdCLM z) = 0)
    {P : Set ℂ} (hP : IsCompact P) (hPG : P ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    (hPW : Disjoint (A.function '' P) (closedBall T.center T.radius)) :
    T.upper - T.lower ≤ ((Real.sqrt Real.pi + 2) * T.boundRadius) *
      (Real.sqrt (∫ x in realChartDomain G \ (Complex.equivRealProdCLM '' P),
        gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x) +
       Real.sqrt (∑' s, (d.upper l s - d.lower l s) ^ 2)) := by
  have hp := E.local_plateau_norm_bound hsch harea hG hε hπ hr hq l hU hqU hone
    T.sourceAnchor T.source_inside hzero T.anchorCenter T.anchorRadius T.anchor_image
    T.compact T.in_component isClosed_closedBall (convex_closedBall T.center T.radius)
    T.in_region T.anchor_region hP hPG hPW T.direction measurableSet_Icc
    T.projection T.model_bound T.region_bound
  simpa only [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr T.width_pos.le)] using hp
public def barrierThreshold : ℝ := (T.upper - T.lower) / ((Real.sqrt Real.pi + 2) * T.boundRadius)
theorem barrierThreshold_pos : 0 < T.barrierThreshold := by
  have hR : 0 < T.boundRadius := lt_of_lt_of_le (mul_pos (by norm_num) M.radius_pos) T.model_bound
  exact div_pos (sub_pos.mpr T.width_pos)
    (mul_pos (by positivity) hR)
theorem barrierThreshold_le_norm
    (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen G) (hε : Tendsto ε atTop (𝓝 0)) (hπ : Continuous π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hq : q ∈ Gᶜ) (l : ℕ) {U : Set Sphere} (hU : IsOpen U) (hqU : π q ∈ U)
    (hone : ∀ x ∈ U ∩ d.source, d.coordinate l x = 1)
    (hzero : ∀ z ∈ closure (jordanInterior T.sourceAnchor),
      d.physical l (Complex.equivRealProdCLM z) = 0)
    {P : Set ℂ} (hP : IsCompact P) (hPG : P ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    (hPW : Disjoint (A.function '' P) (closedBall T.center T.radius)) :
    T.barrierThreshold ≤
      Real.sqrt (∫ x in realChartDomain G \ (Complex.equivRealProdCLM '' P),
        gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x) +
      Real.sqrt (∑' s, (d.upper l s - d.lower l s) ^ 2) := by
  have hR : 0 < T.boundRadius := lt_of_lt_of_le (mul_pos (by norm_num) M.radius_pos) T.model_bound
  apply (div_le_iff₀ (mul_pos (by positivity : 0 < Real.sqrt Real.pi + 2) hR)).mpr
  simpa only [mul_comm] using
    T.width_le_local_barrier_norm hsch harea hG hε hπ hr hq l hU hqU hone hzero hP hPG hPW
end CircleDomainRigidity.FiniteTransfer.LocalEndTestGeometry
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.FixedCoreBarrierPayment ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer.AssignedRealModelLimit
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε}
  (A : AssignedRealModelLimit M)
theorem fixed_core_barrier_payment
    (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen G) (hε : Tendsto ε atTop (𝓝 0))
    (B : SmoothJordanCore G) (j : Fin B.count) (l : ℕ)
    (J₀ : ℂ ≃ₜ ℂ)
    (hboundary₀ : extendAtInfinity A.function ''
      (((↑) : ℂ → Sphere) '' frontier (jordanInterior (B.disk j))) =
        ((↑) : ℂ → Sphere) '' frontier (jordanInterior J₀))
    (hside₀ : extendAtInfinity A.function ''
      (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (B.disk j))) =
      (extendAtInfinity A.function '' G) ∩
        (((↑) : ℂ → Sphere) '' jordanInterior J₀))
    (hone : ∀ z ∈ frontier (jordanInterior (B.disk j)),
      d.physical l (Complex.equivRealProdCLM z) = 1)
    (H : ℂ ≃ₜ ℂ) (hHG : closure (jordanInterior H) ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    (hzero : ∀ z ∈ closure (jordanInterior H), d.physical l (Complex.equivRealProdCLM z) = 0)
    (c : ℂ) (δ : ℝ) (hanchor : closedBall c δ ⊆ A.function '' jordanInterior H)
    (hd : Disjoint (closedBall c δ) (closure (jordanInterior J₀)))
    {Q : Set ℂ} (hQ : IsCompact Q) (hQinner : Q ⊆ jordanInterior J₀)
    {W : Set ℂ} (hW : IsClosed W) (hWconvex : Convex ℝ W)
    (hQW : Q ⊆ W) (hBW : closedBall c δ ⊆ W)
    {P : Set ℂ} (hP : IsCompact P) (hPG : P ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    (hPW : Disjoint (A.function '' P) W)
    (rot : Circle) {J : Set ℝ} (hJ : MeasurableSet J)
    (hprojection : J ⊆ (fun z => ((rotation rot).symm z).im) '' Q ∩
      Ioo (((rotation rot).symm c).im - δ) (((rotation rot).symm c).im + δ))
    {R : ℝ} (hR : 3 * M.radius ≤ R) (hWR : W ⊆ closedBall 0 R) :
    (volume J).toReal ≤ Real.sqrt Real.pi * R * Real.sqrt
      (∫ x in realChartDomain G \ (Complex.equivRealProdCLM '' P),
        gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x) +
      2 * R * Real.sqrt (∑' s, (d.upper l s - d.lower l s) ^ 2) := by
  let _ : ∀ n, Fintype (M.stages (A.subsequence n)).indices :=
    fun n => (M.stages (A.subsequence n)).finite_indices.fintype
  have hF : ContinuousOn A.function (((↑) : ℂ → Sphere) ⁻¹' G) := by
    intro z hz
    have h := continuousAt_finite_part_of_conformalAt (A.conformal.1 _ hz)
      (by simp only [extendAtInfinity_coe]; exact OnePoint.coe_ne_infty _)
    simpa only [extendAtInfinity_coe, finiteCoord_coe] using h.continuousWithinAt
  have hret := A.strict.tendsto_atTop
    (M.eventually_model_contains B.isCompact B.subset)
  obtain ⟨Jn, p, _, _, hp, hγ, hfront, hγlim, hplim, hpa, hboundary, hBfront⟩ :=
    exists_anchored_retained_jordan_models hsch
      (fun n => (M.stages (A.subsequence n)).terminals.H)
      (fun n => (M.stages (A.subsequence n)).terminals.disjoint_closures)
      (fun n => (M.stages (A.subsequence n)).forward)
      (fun n => (M.stages (A.subsequence n)).inverse)
      (fun n => (M.stages (A.subsequence n)).domain)
      (fun n => (M.stages (A.subsequence n)).equivalence)
      (fun n => (M.stages (A.subsequence n)).circle_domain.1)
      (fun n => (M.stages (A.subsequence n)).principal.1)
      hG B j hret
      (fun z hz => A.strict.tendsto_atTop
        ((M.eventually_model_contains isCompact_singleton (singleton_subset_iff.mpr hz)).mono
          (fun _ hn => hn (mem_singleton z))))
      A.function hF A.converges J₀ hboundary₀ hside₀
  have hQin := eventually_compact_subset_jordanInterior_of_anchor
    J₀ Jn _ _ hγ hfront hBfront hγlim hp hplim hpa
    hQ hQinner
  have hBin := eventually_jordan_fill_subset_open J₀ Jn _ _
    hγ hfront hBfront hγlim isClosed_closedBall.isOpen_compl
    (fun z hz hzb => Set.disjoint_left.mp hd hzb hz)
  have hzeron := A.eventually_zero_on_anchor_image hsch hG H hHG l hzero (isCompact_closedBall c δ) hanchor
  have honen : ∀ᶠ n in atTop,
      frontier (jordanInterior (Jn n)) ⊆ ((↑) : ℂ → Sphere) ⁻¹' (M.stages (A.subsequence n)).domain ∧
      ∀ z ∈ frontier (jordanInterior (Jn n)),
        sphereRealFunction ((M.stages (A.subsequence n)).functions (prefixIndex l (A.subsequence n)))
          ((M.stages (A.subsequence n)).inverse z) = 1 := by
    filter_upwards [hret, hboundary, A.strict.tendsto_atTop
      (M.eventually_test_eq B.isCompact B.subset l)] with n hn hb hv
    apply values_on_image_jordan_boundary (M.stages (A.subsequence n)).equivalence
      ((B.inDomain hn).boundary_subset_domain j) hb
    intro z hz
    change (M.stages (A.subsequence n)).functions (prefixIndex l (A.subsequence n))
      (Complex.equivRealProdCLM z) = 1
    exact (hv z ((B.inDomain (Subset.refl _)).boundary_subset_domain j ⟨z, hz, rfl⟩)).trans (hone z hz)
  apply A.rotated_line_payment_away_from_compact harea hε rot l hR hP hPG hW hWR hPW hJ
  filter_upwards [hQin, hBin, hzeron, honen] with n hnQ hnB hnZ hnOne
  have hc := localized_frontier_crossings rot (jordanInterior_isOpen (Jn n)) hnQ hQW hWconvex
    (fun z hz => ⟨fun hzcl => hnB hzcl (ball_subset_closedBall hz),
      hBW (ball_subset_closedBall hz)⟩) hprojection
  intro y hy
  obtain ⟨s, t, hst, hs, ht, hsegment⟩ := hc y hy
  have hsZ := hnZ _ (ball_subset_closedBall hs)
  exact ⟨s, t, hst, hsZ.1, hnOne.1 ht,
    hWR (hsegment _ left_mem_uIcc), hWR (hsegment _ right_mem_uIcc),
    hsZ.2, hnOne.2 _ ht, fun x hx _ => hsegment x hx⟩
end CircleDomainRigidity.FiniteTransfer.AssignedRealModelLimit
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.JordanControlNeighborhood ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_jordan_control_radius
    (H : ℂ ≃ₜ ℂ) (γ : Circle → ℂ) (hγ : Continuous γ)
    (hfront : range γ = frontier (jordanInterior H))
    {z : ℂ} (hz : z ∈ jordanInterior H)
    {K O : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ jordanInterior H)
    (hO : IsOpen O) (hHO : closure (jordanInterior H) ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (γ' : Circle → ℂ) (z' : ℂ) (J : ℂ ≃ₜ ℂ),
      (∀ t, dist (γ' t) (γ t) < δ) → dist z' z < δ →
      range γ' = frontier (jordanInterior J) → z' ∈ jordanInterior J →
      K ⊆ jordanInterior J ∧ closure (jordanInterior J) ⊆ O := by
  by_contra! h
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have htδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose γn zn Jn hclose hzclose hfrontn hzn hfail using fun n => h (δ n) (hδ n)
  have hlim : TendstoUniformly γn γ atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [htδ.eventually (gt_mem_nhds hε)] with n hn t
    simpa only [dist_comm] using (hclose n t).trans hn
  have hzlim : Tendsto zn atTop (𝓝 z) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [htδ.eventually (gt_mem_nhds hε)] with n hn
    exact (hzclose n).trans hn
  have hinner := eventually_compact_subset_jordanInterior_of_anchor H Jn γ γn hγ hfront
    (Eventually.of_forall hfrontn) hlim hz hzlim (Eventually.of_forall hzn) hK hKH
  have houter := eventually_jordan_fill_subset_open H Jn γ γn hγ hfront
    (Eventually.of_forall hfrontn) hlim hO hHO
  obtain ⟨n, hn, hn'⟩ := (hinner.and houter).exists
  exact hfail n hn hn'
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SourceMapNeighborhood ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_open_jordan_map_control
    {X : Type*} [TopologicalSpace X] (f₀ : C(X, ℂ))
    (γ : C(Circle, X)) (a : X) (H : ℂ ≃ₜ ℂ)
    (hfront : range (f₀.comp γ) = frontier (jordanInterior H))
    (ha : f₀ a ∈ jordanInterior H)
    {K O : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ jordanInterior H)
    (hO : IsOpen O) (hHO : closure (jordanInterior H) ⊆ O) :
    ∃ V : Set C(X, ℂ), IsOpen V ∧ f₀ ∈ V ∧
      ∀ f ∈ V, ∀ J : ℂ ≃ₜ ℂ,
        range (f.comp γ) = frontier (jordanInterior J) →
        f a ∈ jordanInterior J →
        K ⊆ jordanInterior J ∧ closure (jordanInterior J) ⊆ O := by
  obtain ⟨δ, hδ, hcontrol⟩ := exists_jordan_control_radius H (f₀.comp γ)
    (f₀.comp γ).continuous hfront ha hK hKH hO hHO
  let V : Set C(X, ℂ) :=
    {f | dist (f.comp γ) (f₀.comp γ) < δ} ∩ {f | dist (f a) (f₀ a) < δ}
  have hV : IsOpen V :=
    (isOpen_lt ((ContinuousMap.continuous_precomp γ).dist continuous_const)
      continuous_const).inter
      (isOpen_lt ((continuous_eval_const a).dist continuous_const)
        continuous_const)
  refine ⟨V, hV, ⟨by simpa using hδ, by simpa using hδ⟩, ?_⟩
  intro f hf J hJ haJ
  exact hcontrol (f.comp γ) (f a) J
    (fun t => (ContinuousMap.dist_apply_le_dist t).trans_lt hf.1) hf.2 hJ haJ
 theorem jordan_circle_range (H : ℂ ≃ₜ ℂ) :
    range (fun t : Circle => H (t : ℂ)) = frontier (jordanInterior H) := by
  rw [frontier_jordanInterior]
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.property, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
 public def sourceJordanCircle {G : Set Sphere} (H : ℂ ≃ₜ ℂ)
    (hH : frontier (jordanInterior H) ⊆ ((↑) : ℂ → Sphere) ⁻¹' G) :
    C(Circle, FiniteSource G) :=
  ⟨fun t => ⟨H t, hH ((jordan_circle_range H).symm ▸ mem_range_self t)⟩,
    (H.continuous.comp continuous_subtype_val).subtype_mk _⟩
 theorem exists_open_source_anchor_control
    (hsch : PlanarSchoenflies) {G : Set Sphere} (hG : IsOpen G)
    (F₀ : ℂ → ℂ) (hF₀ : ContinuousOn F₀ (((↑) : ℂ → Sphere) ⁻¹' G))
    (ho₀ : ∀ U, IsOpen U → U ⊆ ((↑) : ℂ → Sphere) ⁻¹' G → IsOpen (F₀ '' U))
    (hi₀ : InjOn F₀ (((↑) : ℂ → Sphere) ⁻¹' G))
    (H : ℂ ≃ₜ ℂ) (hHG : closure (jordanInterior H) ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    {K : Set ℂ} (hK : IsCompact K) (hKF : K ⊆ F₀ '' jordanInterior H) :
    ∃ V : Set C(FiniteSource G, ℂ), IsOpen V ∧ finiteSourceMap F₀ hF₀ ∈ V ∧
      ∀ (F : ℂ → ℂ) (hF : ContinuousOn F (((↑) : ℂ → Sphere) ⁻¹' G)),
        finiteSourceMap F hF ∈ V →
        (∀ U, IsOpen U → U ⊆ ((↑) : ℂ → Sphere) ⁻¹' G → IsOpen (F '' U)) →
        InjOn F (((↑) : ℂ → Sphere) ⁻¹' G) → K ⊆ F '' jordanInterior H := by
  obtain ⟨J₀, hJ₀, _, hJ₀front⟩ := exists_jordan_image_disk hsch
    (hG.preimage OnePoint.continuous_coe) hF₀ ho₀ hi₀ H hHG
  let γ := sourceJordanCircle H (frontier_subset_closure.trans hHG)
  have h0H : H 0 ∈ jordanInterior H := ⟨0, by simp, rfl⟩
  let a : FiniteSource G := ⟨H 0, hHG (subset_closure h0H)⟩
  have hfront : range ((finiteSourceMap F₀ hF₀).comp γ) =
      frontier (jordanInterior J₀) := by
    change range (F₀ ∘ (fun t : Circle => H (t : ℂ))) = _
    rw [range_comp, jordan_circle_range, hJ₀front]
  have ha : (finiteSourceMap F₀ hF₀) a ∈ jordanInterior J₀ :=
    hJ₀ ▸ mem_image_of_mem F₀ h0H
  obtain ⟨V, hV, hfV, hcontrol⟩ := exists_open_jordan_map_control
    (finiteSourceMap F₀ hF₀) γ a J₀ hfront ha hK (hJ₀ ▸ hKF)
    isOpen_univ (subset_univ _)
  refine ⟨V, hV, hfV, ?_⟩
  intro F hF hFV ho hi
  obtain ⟨J, hJ, _, hJfront⟩ := exists_jordan_image_disk hsch
    (hG.preimage OnePoint.continuous_coe) hF ho hi H hHG
  have hfront' : range ((finiteSourceMap F hF).comp γ) = frontier (jordanInterior J) := by
    change range (F ∘ (fun t : Circle => H (t : ℂ))) = _
    rw [range_comp, jordan_circle_range, hJfront]
  have ha' : (finiteSourceMap F hF) a ∈ jordanInterior J :=
    hJ ▸ mem_image_of_mem F h0H
  exact hJ.symm ▸ (hcontrol _ hFV J hfront' ha').1
 theorem isOpen_source_image_disjoint {G : Set Sphere}
    {P W : Set ℂ} (hP : IsCompact P) (hPG : P ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    (hW : IsClosed W) :
    IsOpen {f : C(FiniteSource G, ℂ) | Disjoint (f '' {x | x.val ∈ P}) W} := by
  have hPC : IsCompact {x : FiniteSource G | x.val ∈ P} := by
    apply Subtype.isCompact_iff.mpr
    have he : Subtype.val '' {x : FiniteSource G | x.val ∈ P} = P := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hz; exact ⟨⟨z, hPG hz⟩, hz, rfl⟩
    rw [he]
    exact hP
  convert ContinuousMap.isOpen_setOfPred_mapsTo hPC hW.isOpen_compl using 1
  ext f
  simp only [Set.mem_ofPred_eq, Set.disjoint_left, Set.MapsTo, Set.mem_compl_iff,
    Set.forall_mem_image]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.FixedRealExclusion ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem exists_open_fixed_core_real_exclusion
    (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    {G : Set Sphere} (hG : IsOpen G) (hconn : IsConnected G)
    (B : SmoothJordanCore G) (j : Fin B.count)
    (F₀ : ℂ → ℂ) (hF₀ : ContinuousOn F₀ (((↑) : ℂ → Sphere) ⁻¹' G))
    (ho₀ : ∀ U, IsOpen U → U ⊆ ((↑) : ℂ → Sphere) ⁻¹' G → IsOpen (F₀ '' U))
    (hi₀ : InjOn F₀ (((↑) : ℂ → Sphere) ⁻¹' G))
    (J₀ : ℂ ≃ₜ ℂ)
    (hboundary₀ : extendAtInfinity F₀ ''
      (((↑) : ℂ → Sphere) '' frontier (jordanInterior (B.disk j))) =
        ((↑) : ℂ → Sphere) '' frontier (jordanInterior J₀))
    (hside₀ : extendAtInfinity F₀ ''
      (G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (B.disk j))) =
      (extendAtInfinity F₀ '' G) ∩ (((↑) : ℂ → Sphere) '' jordanInterior J₀))
    (H : ℂ ≃ₜ ℂ) (hHG : closure (jordanInterior H) ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    (c : ℂ) (δ : ℝ) (hanchor : closedBall c δ ⊆ F₀ '' jordanInterior H)
    (hd : Disjoint (closedBall c δ) (closure (jordanInterior J₀)))
    {Q : Set ℂ} (hQ : IsCompact Q) (hQinner : Q ⊆ jordanInterior J₀)
    {W : Set ℂ} (hW : IsClosed W) (hWconvex : Convex ℝ W)
    (hQW : Q ⊆ W) (hBW : closedBall c δ ⊆ W)
    {P : Set ℂ} (hP : IsCompact P) (hPG : P ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    (hPW : Disjoint (F₀ '' P) W)
    (rot : Circle) {J : Set ℝ} (hJ : MeasurableSet J)
    (hprojection : J ⊆ (fun z => ((rotation rot).symm z).im) '' Q ∩
      Ioo (((rotation rot).symm c).im - δ) (((rotation rot).symm c).im + δ))
    (R : ℝ) (hWR : W ⊆ closedBall 0 R) :
    ∃ V : Set C(FiniteSource G, ℂ), IsOpen V ∧ finiteSourceMap F₀ hF₀ ∈ V ∧
      ∀ {S : Type*} {π : Sphere → Sphere} {σ : S → Sphere}
        {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
        (M : RealModelExhaustion d O ε) (A : AssignedRealModelLimit M) (l : ℕ),
        Tendsto ε atTop (𝓝 0) → 3 * M.radius ≤ R →
        (∀ z ∈ frontier (jordanInterior (B.disk j)),
          d.physical l (Complex.equivRealProdCLM z) = 1) →
        (∀ z ∈ closure (jordanInterior H), d.physical l (Complex.equivRealProdCLM z) = 0) →
        Real.sqrt Real.pi * R * Real.sqrt
          (∫ x in realChartDomain G \ (Complex.equivRealProdCLM '' P),
            gradientEnergy (d.physical l) (fun z => sphericalMetricFactor z • 1) x) +
          2 * R * Real.sqrt (∑' s, (d.upper l s - d.lower l s) ^ 2) < (volume J).toReal →
        finiteSourceMap A.function (A.plane_open_embedding hG).1 ∉ V := by
  let γ : C(Circle, FiniteSource G) :=
    ⟨fun t => ⟨B.curve j t, B.boundary_subset_domain j
      ⟨B.curve j t, (B.boundary j) ▸ mem_range_self t, rfl⟩⟩,
      (B.embedding j).continuous.subtype_mk _⟩
  obtain ⟨q, hqG, hqB⟩ := exists_domain_point_inside_jordan hG (B.disk j)
    (B.boundary_subset_domain j)
  let a : FiniteSource G := ⟨q, hqG⟩
  have ha : (finiteSourceMap F₀ hF₀) a ∈ jordanInterior J₀ := by
    change F₀ q ∈ jordanInterior J₀
    have hh := mem_image_of_mem (extendAtInfinity F₀)
      (show (q : Sphere) ∈ G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (B.disk j)) from
        ⟨hqG, q, hqB, rfl⟩)
    rw [hside₀] at hh
    simpa only [finiteSourceMap, ContinuousMap.coe_mk, a, extendAtInfinity_coe, OnePoint.coe_injective.mem_set_image] using hh.2
  have hfront : range ((finiteSourceMap F₀ hF₀).comp γ) = frontier (jordanInterior J₀) := by
    change range (fun t => F₀ (B.curve j t)) = _
    simpa only [finiteSourceMap, γ, ContinuousMap.comp_apply, ContinuousMap.coe_mk, extendAtInfinity_coe, finiteCoord_coe, Function.comp_def] using
      range_finite_image_boundary (B.boundary j) hboundary₀
        (fun t => by simp only [extendAtInfinity_coe]; exact OnePoint.coe_ne_infty _)
  obtain ⟨V₁, hV₁, hmem₁, hcontrol⟩ := exists_open_jordan_map_control
    (finiteSourceMap F₀ hF₀) γ a J₀ hfront ha hQ hQinner
    isClosed_closedBall.isOpen_compl
    (fun z hz hzb => Set.disjoint_left.mp hd hzb hz)
  obtain ⟨V₂, hV₂, hmem₂, hanchorControl⟩ := exists_open_source_anchor_control
    hsch hG F₀ hF₀ ho₀ hi₀ H hHG (isCompact_closedBall c δ) hanchor
  let V₃ : Set C(FiniteSource G, ℂ) := {f | Disjoint (f '' {x | x.val ∈ P}) W}
  have hV₃ : IsOpen V₃ := isOpen_source_image_disjoint hP hPG hW
  have hmem₃ : finiteSourceMap F₀ hF₀ ∈ V₃ := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ hz
    exact Set.disjoint_left.mp hPW (mem_image_of_mem F₀ hx) hz
  refine ⟨V₁ ∩ V₂ ∩ V₃, (hV₁.inter hV₂).inter hV₃, ⟨⟨hmem₁, hmem₂⟩, hmem₃⟩, ?_⟩
  intro S π σ d O ε M A l hε hR hone hzero hsmall hmem
  have hA := A.plane_open_embedding hG
  obtain ⟨J', _, _, hb', hs'⟩ := exists_matched_image_core hsch hG hconn
    (B.subset (interior_subset B.infty_interior)) A.conformal.1 A.conformal.bijOn.injOn
    (by simp) B
  have ha' : (finiteSourceMap A.function hA.1) a ∈ jordanInterior (J' j) := by
    change A.function q ∈ jordanInterior (J' j)
    have hh := mem_image_of_mem (extendAtInfinity A.function)
      (show (q : Sphere) ∈ G ∩ (((↑) : ℂ → Sphere) '' jordanInterior (B.disk j)) from
        ⟨hqG, q, hqB, rfl⟩)
    rw [hs' j] at hh
    simpa only [finiteSourceMap, ContinuousMap.coe_mk, a, extendAtInfinity_coe, OnePoint.coe_injective.mem_set_image] using hh.2
  have hfront' : range ((finiteSourceMap A.function hA.1).comp γ) =
      frontier (jordanInterior (J' j)) := by
    change range (fun t => A.function (B.curve j t)) = _
    simpa only [finiteSourceMap, γ, ContinuousMap.comp_apply, ContinuousMap.coe_mk, extendAtInfinity_coe, finiteCoord_coe, Function.comp_def] using
      range_finite_image_boundary (B.boundary j) (hb' j)
        (fun t => by simp only [extendAtInfinity_coe]; exact OnePoint.coe_ne_infty _)
  have hgeometry := hcontrol _ hmem.1.1 (J' j) hfront' ha'
  have hanchor' := hanchorControl A.function hA.1 hmem.1.2 hA.2.1 hA.2.2
  have hPW' : Disjoint (A.function '' P) W := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ hz
    exact Set.disjoint_left.mp hmem.2
      (show A.function x ∈ (finiteSourceMap A.function hA.1) '' {y | y.val ∈ P} from
        ⟨⟨x, hPG hx⟩, hx, rfl⟩) hz
  have hbound := A.fixed_core_barrier_payment hsch harea hG hε B j l (J' j)
    (hb' j) (hs' j) hone H hHG hzero c δ hanchor'
    (Set.disjoint_left.mpr fun z hz hzc => hgeometry.2 hzc hz)
    hQ hgeometry.1 hW hWconvex hQW hBW hP hPG hPW' rot hJ hprojection hR hWR
  exact (not_lt_of_ge hbound) hsmall
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.LocalFixedRealExclusion ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
namespace RealTargetEnd
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} {A : AssignedRealModelLimit M} {q : Sphere}
  (E : RealTargetEnd A q)
 theorem exists_core_in_neighborhood_avoiding_anchor
    (hπ : Continuous π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hq : q ∈ Gᶜ) {U : Set Sphere} (hU : IsOpen U) (hqU : π q ∈ U)
    {K : Set ℂ} (hK : IsCompact K)
    (hKA : ((↑) : ℂ → Sphere) '' K ⊆ extendAtInfinity A.function '' G) :
    ∃ k : ℕ, closedTerminalCap ((A.cores k).disk (E.address k)) ⊆ π ⁻¹' U ∧
      Disjoint K (closure (jordanInterior (A.contours k (E.address k)))) := by
  obtain ⟨n, _, hsource⟩ := E.exists_positive_level_in_neighborhood hπ hr hq hU hqU
  have htarget : (⋂ n, closedTerminalCap (A.contours n (E.address n))) ⊆
      (((↑) : ℂ → Sphere) '' K)ᶜ := by
    rw [← E.target]
    intro p hp hpK
    exact connectedComponentIn_subset _ _ hp (hKA hpK)
  obtain ⟨m, htargetm⟩ := nested_sphere_sets_eventually_subset
    (fun n => (isCompact_closedTerminalCap _).isClosed) E.cap_antitone
    (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl htarget
  let k := max n m
  refine ⟨k, (E.source_cap_antitone (le_max_left n m)).trans hsource, ?_⟩
  apply Set.disjoint_left.mpr
  intro z hzK hzcap
  exact (E.cap_antitone (le_max_right n m)).trans htargetm
    ⟨z, hzcap, rfl⟩ (mem_image_of_mem _ hzK)
end RealTargetEnd
namespace LocalEndTestGeometry
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} {A : AssignedRealModelLimit M} {q : Sphere}
  {E : RealTargetEnd A q} (T : LocalEndTestGeometry E)
 theorem exists_open_real_barrier_exclusion
    (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen G) (hconn : IsConnected G) (hπ : Continuous π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hq : q ∈ Gᶜ) {U : Set Sphere} (hU : IsOpen U) (hqU : π q ∈ U)
    (u : (ℝ × ℝ) → ℝ)
    (hone : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ U →
      u (Complex.equivRealProdCLM z) = 1)
    (hzero : ∀ z ∈ closure (jordanInterior T.sourceAnchor),
      u (Complex.equivRealProdCLM z) = 0)
    {P : Set ℂ} (hP : IsCompact P) (hPG : P ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    (hPW : Disjoint (A.function '' P) (closedBall T.center T.radius))
    {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : Real.sqrt (∫ x in realChartDomain G \ (Complex.equivRealProdCLM '' P),
      gradientEnergy u (fun z => sphericalMetricFactor z • 1) x) + β < T.barrierThreshold) :
    ∃ V : Set C(FiniteSource G, ℂ), IsOpen V ∧
      finiteSourceMap A.function (A.plane_open_embedding hG).1 ∈ V ∧
      ∀ {S' : Type*} {π' : Sphere → Sphere} {σ' : S' → Sphere}
        {d' : CountableRealCoordinates G π' σ'} {O' : ℕ → S' → Set Sphere} {ε' : ℕ → ℝ}
        (M' : RealModelExhaustion d' O' ε') (A' : AssignedRealModelLimit M') (l : ℕ),
        Tendsto ε' atTop (𝓝 0) → 3 * M'.radius ≤ T.boundRadius →
        d'.physical l = u → Real.sqrt (∑' s, (d'.upper l s - d'.lower l s) ^ 2) ≤ β →
        finiteSourceMap A'.function (A'.plane_open_embedding hG).1 ∉ V := by
  have hKA : ((↑) : ℂ → Sphere) '' closedBall T.anchorCenter T.anchorRadius ⊆
      extendAtInfinity A.function '' G := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, hp, he⟩ := T.anchor_image hz
    exact ⟨p, T.source_inside (subset_closure hp), by simp only [extendAtInfinity_coe, he]⟩
  obtain ⟨k, hcap, hdisj⟩ := E.exists_core_in_neighborhood_avoiding_anchor
    hπ hr hq hU hqU (isCompact_closedBall _ _) hKA
  have hone' : ∀ z ∈ frontier (jordanInterior ((A.cores k).disk (E.address k))),
      u (Complex.equivRealProdCLM z) = 1 := by
    intro z hz
    exact hone z ((A.cores k).boundary_subset_domain (E.address k) ⟨z, hz, rfl⟩)
      (hcap ⟨z, frontier_subset_closure hz, rfl⟩)
  have hA := A.plane_open_embedding hG
  obtain ⟨V, hV, hmem, hexclude⟩ := exists_open_fixed_core_real_exclusion hsch harea hG hconn
    (A.cores k) (E.address k) A.function hA.1 hA.2.1 hA.2.2
    (A.contours k (E.address k)) (A.boundary k (E.address k)) (A.side k (E.address k))
    T.sourceAnchor T.source_inside T.anchorCenter T.anchorRadius T.anchor_image hdisj
    T.compact (T.in_component.trans (E.plane_inside k)) isClosed_closedBall
    (convex_closedBall T.center T.radius) T.in_region T.anchor_region hP hPG hPW
    T.direction measurableSet_Icc T.projection T.boundRadius T.region_bound
  refine ⟨V, hV, hmem, ?_⟩
  intro S' π' σ' d' O' ε' M' A' l hε' hR heq hband
  apply hexclude M' A' l hε' hR
    (by simpa only [heq] using hone') (by simpa only [heq] using hzero)
  rw [heq]
  have hRpos : 0 < T.boundRadius :=
    lt_of_lt_of_le (mul_pos (by norm_num) M.radius_pos) T.model_bound
  have hden : 0 < (Real.sqrt Real.pi + 2) * T.boundRadius := by positivity
  have hstrict : ((Real.sqrt Real.pi + 2) * T.boundRadius) *
      (Real.sqrt (∫ x in realChartDomain G \ (Complex.equivRealProdCLM '' P),
        gradientEnergy u (fun z => sphericalMetricFactor z • 1) x) + β) < T.upper - T.lower := by
    have h := (lt_div_iff₀ hden).mp hsmall
    simpa only [mul_comm] using h
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr T.width_pos.le)]
  calc
    _ ≤ Real.sqrt Real.pi * T.boundRadius * Real.sqrt
          (∫ x in realChartDomain G \ (Complex.equivRealProdCLM '' P),
            gradientEnergy u (fun z => sphericalMetricFactor z • 1) x) +
        2 * T.boundRadius * β := by gcongr
    _ ≤ ((Real.sqrt Real.pi + 2) * T.boundRadius) *
        (Real.sqrt (∫ x in realChartDomain G \ (Complex.equivRealProdCLM '' P),
          gradientEnergy u (fun z => sphericalMetricFactor z • 1) x) + β) := by
      nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg Real.pi) hRpos.le) hβ,
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hRpos.le)
          (Real.sqrt_nonneg (∫ x in realChartDomain G \ (Complex.equivRealProdCLM '' P),
            gradientEnergy u (fun z => sphericalMetricFactor z • 1) x))]
    _ < T.upper - T.lower := hstrict
end LocalEndTestGeometry
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LevelBarrierOpenExclusion ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace CompatibleLevelBarrier
 theorem exists_open_exclusion
    (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    (hG : IsOpen base.physicalDomain) (hconn : IsConnected base.physicalDomain)
    (hπ : Continuous π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (hπG : ∀ z : ℂ, (z : Sphere) ∈ base.physicalDomain → π (z : Sphere) ∈ base.quotientDomain)
    (hpre : π ⁻¹' base.quotientDomain ⊆ base.physicalDomain)
    (hinf : π OnePoint.infty ∈ base.anchor)
    {S : Type*} {σ : S → Sphere} {d : CountableRealCoordinates base.physicalDomain π σ}
    {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ} {M : RealModelExhaustion d O ε}
    {A : AssignedRealModelLimit M} {q : Sphere} {E : RealTargetEnd A q}
    (T : LocalEndTestGeometry E) (hq : q ∈ base.physicalDomainᶜ)
    {previous : PriorLevelFamily base.physicalDomain π} {flags EStar : Set Sphere}
    {regions : ℕ → Set Sphere} {f : base.quotientDomain → Sphere} {W : Set Sphere}
    (R : CompatibleLevelBarrier base π previous flags EStar regions f W)
    (hregions : ∀ n, IsOpen (regions n)) (hqregions : ∀ n, π q ∈ regions n)
    (hzero : ∀ z ∈ closure (jordanInterior T.sourceAnchor), π (z : Sphere) ∈ EStar)
    (hf : ∀ (z : ℂ) (hz : (z : Sphere) ∈ base.physicalDomain),
      f ⟨π (z : Sphere), hπG z hz⟩ = (A.function z : Sphere))
    (hW : ((↑) : ℂ → Sphere) '' closedBall T.center T.radius ⊆ W)
    (hsmall : R.controlledSize.toReal < T.barrierThreshold) :
    ∃ V : Set C(FiniteSource base.physicalDomain, ℂ), IsOpen V ∧
      finiteSourceMap A.function (A.plane_open_embedding hG).1 ∈ V ∧
      ∀ {S' : Type*} {π' : Sphere → Sphere} {σ' : S' → Sphere}
        {d' : CountableRealCoordinates base.physicalDomain π' σ'}
        {O' : ℕ → S' → Set Sphere} {ε' : ℕ → ℝ}
        (M' : RealModelExhaustion d' O' ε') (A' : AssignedRealModelLimit M') (l : ℕ),
        Tendsto ε' atTop (𝓝 0) → 3 * M'.radius ≤ T.boundRadius →
        d'.physical l = R.coordinate.physical →
        Real.sqrt (∑' s, (d'.upper l s - d'.lower l s) ^ 2) ≤
          (countingSquareNorm R.weight).toReal →
        finiteSourceMap A'.function (A'.plane_open_embedding hG).1 ∉ V := by
  let P : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' (π ⁻¹' closure R.penalty)
  have hP : IsCompact P := isCompact_finite_preimage
    (isClosed_closure.preimage hπ) (fun hz => Set.disjoint_left.mp R.penalty_disjoint hinf hz)
  have hPG : P ⊆ ((↑) : ℂ → Sphere) ⁻¹' base.physicalDomain := by
    intro z hz
    exact hpre (R.penalty_inside hz)
  have hPW : Disjoint (A.function '' P) (closedBall T.center T.radius) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ hz
    have hn := R.penalty_avoids ⟨π (x : Sphere), R.penalty_inside hx⟩ hx
    rw [hf x (hPG hx)] at hn
    exact hn (hW (mem_image_of_mem _ hz))
  have hPcontains :
      (fun x : ℝ × ℝ => π (Complex.equivRealProdCLM.symm x : Sphere)) ⁻¹' R.penalty ⊆
        Complex.equivRealProdCLM '' P := by
    intro x hx
    exact ⟨Complex.equivRealProdCLM.symm x, subset_closure hx,
      Complex.equivRealProdCLM.apply_symm_apply x⟩
  have hnorm := R.localized_norm_le_controlledSize hPcontains
  apply T.exists_open_real_barrier_exclusion hsch harea hG hconn hπ hr hq
    (hregions R.level) (hqregions R.level) R.coordinate.physical
    (fun z hz hzu => (R.coordinate.pullback z hz).trans
      (R.one _ ⟨subset_closure hzu, hπG z hz⟩))
    (fun z hz => (R.coordinate.pullback z (T.source_inside hz)).trans
      (R.zero _ (hzero z hz))) hP hPG hPW ENNReal.toReal_nonneg
    (hnorm.trans_lt hsmall)
end CompatibleLevelBarrier
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SlackRealExclusion ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer.LocalEndTestGeometry
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} {A : AssignedRealModelLimit M} {q : Sphere}
  {E : RealTargetEnd A q} (T : LocalEndTestGeometry E)
 public def selectionRadius : ℝ := T.boundRadius + 1
 theorem model_lt_selectionRadius : 3 * M.radius < T.selectionRadius := by
  have h := T.model_bound
  dsimp [selectionRadius]
  linarith
 public def selectionThreshold : ℝ := (T.upper - T.lower) /
   ((Real.sqrt Real.pi + 2) * T.selectionRadius)
 theorem selectionThreshold_pos : 0 < T.selectionThreshold := by
  apply div_pos (sub_pos.mpr T.width_pos)
  apply mul_pos (by positivity)
  exact (mul_pos (by norm_num) M.radius_pos).trans T.model_lt_selectionRadius
 theorem exists_open_real_barrier_exclusion_at_radius
    (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen G) (hconn : IsConnected G) (hπ : Continuous π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hq : q ∈ Gᶜ) {U : Set Sphere} (hU : IsOpen U) (hqU : π q ∈ U)
    (u : (ℝ × ℝ) → ℝ)
    (hone : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ U →
      u (Complex.equivRealProdCLM z) = 1)
    (hzero : ∀ z ∈ closure (jordanInterior T.sourceAnchor),
      u (Complex.equivRealProdCLM z) = 0)
    {P : Set ℂ} (hP : IsCompact P) (hPG : P ⊆ ((↑) : ℂ → Sphere) ⁻¹' G)
    (hPW : Disjoint (A.function '' P) (closedBall T.center T.radius))
    (R : ℝ) (hTR : T.boundRadius ≤ R)
    {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : Real.sqrt (∫ x in realChartDomain G \ (Complex.equivRealProdCLM '' P),
      gradientEnergy u (fun z => sphericalMetricFactor z • 1) x) + β < (T.upper - T.lower) / ((Real.sqrt Real.pi + 2) * R)) :
    ∃ V : Set C(FiniteSource G, ℂ), IsOpen V ∧
      finiteSourceMap A.function (A.plane_open_embedding hG).1 ∈ V ∧
      ∀ {S' : Type*} {π' : Sphere → Sphere} {σ' : S' → Sphere}
        {d' : CountableRealCoordinates G π' σ'} {O' : ℕ → S' → Set Sphere} {ε' : ℕ → ℝ}
        (M' : RealModelExhaustion d' O' ε') (A' : AssignedRealModelLimit M') (l : ℕ),
        Tendsto ε' atTop (𝓝 0) → 3 * M'.radius ≤ R →
        d'.physical l = u → Real.sqrt (∑' s, (d'.upper l s - d'.lower l s) ^ 2) ≤ β →
        finiteSourceMap A'.function (A'.plane_open_embedding hG).1 ∉ V := by
  have hKA : ((↑) : ℂ → Sphere) '' closedBall T.anchorCenter T.anchorRadius ⊆
      extendAtInfinity A.function '' G := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, hp, he⟩ := T.anchor_image hz
    exact ⟨p, T.source_inside (subset_closure hp), by simp only [extendAtInfinity_coe, he]⟩
  obtain ⟨k, hcap, hdisj⟩ := E.exists_core_in_neighborhood_avoiding_anchor
    hπ hr hq hU hqU (isCompact_closedBall _ _) hKA
  have hone' : ∀ z ∈ frontier (jordanInterior ((A.cores k).disk (E.address k))),
      u (Complex.equivRealProdCLM z) = 1 := by
    intro z hz
    exact hone z ((A.cores k).boundary_subset_domain (E.address k) ⟨z, hz, rfl⟩)
      (hcap ⟨z, frontier_subset_closure hz, rfl⟩)
  have hA := A.plane_open_embedding hG
  obtain ⟨V, hV, hmem, hexclude⟩ := exists_open_fixed_core_real_exclusion hsch harea hG hconn
    (A.cores k) (E.address k) A.function hA.1 hA.2.1 hA.2.2
    (A.contours k (E.address k)) (A.boundary k (E.address k)) (A.side k (E.address k))
    T.sourceAnchor T.source_inside T.anchorCenter T.anchorRadius T.anchor_image hdisj
    T.compact (T.in_component.trans (E.plane_inside k)) isClosed_closedBall
    (convex_closedBall T.center T.radius) T.in_region T.anchor_region hP hPG hPW
    T.direction measurableSet_Icc T.projection R
      (T.region_bound.trans (closedBall_subset_closedBall hTR))
  refine ⟨V, hV, hmem, ?_⟩
  intro S' π' σ' d' O' ε' M' A' l hε' hR heq hband
  apply hexclude M' A' l hε' hR
    (by simpa only [heq] using hone') (by simpa only [heq] using hzero)
  rw [heq]
  have hRpos : 0 < R :=
    lt_of_lt_of_le (mul_pos (by norm_num) M.radius_pos) (T.model_bound.trans hTR)
  have hden : 0 < (Real.sqrt Real.pi + 2) * R := by positivity
  have hstrict : ((Real.sqrt Real.pi + 2) * R) *
      (Real.sqrt (∫ x in realChartDomain G \ (Complex.equivRealProdCLM '' P),
        gradientEnergy u (fun z => sphericalMetricFactor z • 1) x) + β) < T.upper - T.lower := by
    have h := (lt_div_iff₀ hden).mp hsmall
    simpa only [mul_comm] using h
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr T.width_pos.le)]
  calc
    _ ≤ Real.sqrt Real.pi * R * Real.sqrt
          (∫ x in realChartDomain G \ (Complex.equivRealProdCLM '' P),
            gradientEnergy u (fun z => sphericalMetricFactor z • 1) x) +
        2 * R * β := by gcongr
    _ ≤ ((Real.sqrt Real.pi + 2) * R) *
        (Real.sqrt (∫ x in realChartDomain G \ (Complex.equivRealProdCLM '' P),
          gradientEnergy u (fun z => sphericalMetricFactor z • 1) x) + β) := by
      nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg Real.pi) hRpos.le) hβ,
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hRpos.le)
          (Real.sqrt_nonneg (∫ x in realChartDomain G \ (Complex.equivRealProdCLM '' P),
            gradientEnergy u (fun z => sphericalMetricFactor z • 1) x))]
    _ < T.upper - T.lower := hstrict
end CircleDomainRigidity.FiniteTransfer.LocalEndTestGeometry
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LevelBarrierSlackExclusion ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace CompatibleLevelBarrier
 theorem exists_open_exclusion_with_slack
    (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    (hG : IsOpen base.physicalDomain) (hconn : IsConnected base.physicalDomain)
    (hπ : Continuous π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (hπG : ∀ z : ℂ, (z : Sphere) ∈ base.physicalDomain → π (z : Sphere) ∈ base.quotientDomain)
    (hpre : π ⁻¹' base.quotientDomain ⊆ base.physicalDomain)
    (hinf : π OnePoint.infty ∈ base.anchor)
    {S : Type*} {σ : S → Sphere} {d : CountableRealCoordinates base.physicalDomain π σ}
    {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ} {M : RealModelExhaustion d O ε}
    {A : AssignedRealModelLimit M} {q : Sphere} {E : RealTargetEnd A q}
    (T : LocalEndTestGeometry E) (hq : q ∈ base.physicalDomainᶜ)
    {previous : PriorLevelFamily base.physicalDomain π} {flags EStar : Set Sphere}
    {regions : ℕ → Set Sphere} {f : base.quotientDomain → Sphere} {W : Set Sphere}
    (R : CompatibleLevelBarrier base π previous flags EStar regions f W)
    (hregions : ∀ n, IsOpen (regions n)) (hqregions : ∀ n, π q ∈ regions n)
    (hzero : ∀ z ∈ closure (jordanInterior T.sourceAnchor), π (z : Sphere) ∈ EStar)
    (hf : ∀ (z : ℂ) (hz : (z : Sphere) ∈ base.physicalDomain),
      f ⟨π (z : Sphere), hπG z hz⟩ = (A.function z : Sphere))
    (hW : ((↑) : ℂ → Sphere) '' closedBall T.center T.radius ⊆ W)
    (hsmall : R.controlledSize.toReal < T.selectionThreshold) :
    ∃ V : Set C(FiniteSource base.physicalDomain, ℂ), IsOpen V ∧
      finiteSourceMap A.function (A.plane_open_embedding hG).1 ∈ V ∧
      ∀ {S' : Type*} {π' : Sphere → Sphere} {σ' : S' → Sphere}
        {d' : CountableRealCoordinates base.physicalDomain π' σ'}
        {O' : ℕ → S' → Set Sphere} {ε' : ℕ → ℝ}
        (M' : RealModelExhaustion d' O' ε') (A' : AssignedRealModelLimit M') (l : ℕ),
        Tendsto ε' atTop (𝓝 0) → 3 * M'.radius ≤ T.selectionRadius →
        d'.physical l = R.coordinate.physical →
        Real.sqrt (∑' s, (d'.upper l s - d'.lower l s) ^ 2) ≤
          (countingSquareNorm R.weight).toReal →
        finiteSourceMap A'.function (A'.plane_open_embedding hG).1 ∉ V := by
  let P : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' (π ⁻¹' closure R.penalty)
  have hP : IsCompact P := isCompact_finite_preimage
    (isClosed_closure.preimage hπ) (fun hz => Set.disjoint_left.mp R.penalty_disjoint hinf hz)
  have hPG : P ⊆ ((↑) : ℂ → Sphere) ⁻¹' base.physicalDomain := by
    intro z hz
    exact hpre (R.penalty_inside hz)
  have hPW : Disjoint (A.function '' P) (closedBall T.center T.radius) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ hz
    have hn := R.penalty_avoids ⟨π (x : Sphere), R.penalty_inside hx⟩ hx
    rw [hf x (hPG hx)] at hn
    exact hn (hW (mem_image_of_mem _ hz))
  have hPcontains :
      (fun x : ℝ × ℝ => π (Complex.equivRealProdCLM.symm x : Sphere)) ⁻¹' R.penalty ⊆
        Complex.equivRealProdCLM '' P := by
    intro x hx
    exact ⟨Complex.equivRealProdCLM.symm x, subset_closure hx,
      Complex.equivRealProdCLM.apply_symm_apply x⟩
  have hnorm := R.localized_norm_le_controlledSize hPcontains
  apply T.exists_open_real_barrier_exclusion_at_radius hsch harea hG hconn hπ hr hq
    (hregions R.level) (hqregions R.level) R.coordinate.physical
    (fun z hz hzu => (R.coordinate.pullback z hz).trans
      (R.one _ ⟨subset_closure hzu, hπG z hz⟩))
    (fun z hz => (R.coordinate.pullback z (T.source_inside hz)).trans
      (R.zero _ (hzero z hz))) hP hPG hPW T.selectionRadius (by
      dsimp [LocalEndTestGeometry.selectionRadius]; linarith) ENNReal.toReal_nonneg
    (hnorm.trans_lt hsmall)
end CompatibleLevelBarrier
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RealTestCoordinateFamily ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
public def realTestCoordinateFamily
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hdense : Dense d.quotientDomain) (π : Sphere → Sphere)
    (he : ∀ x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : d.dust = π '' d.physicalDomainᶜ) {EStar : Set Sphere}
    (c : ℕ → UngatedRealTest d π EStar) (M : Set Sphere) (hMB : M ⊆ d.dust)
    (hM : ∀ i, (c i).exclusions ∩ d.dust ⊆ M)
    (hcompat : OrderedLevelNullCompatibility (realTestLevelData d c).levels (d.dust \ M)) :
    FiniteTransfer.CountableRealCoordinates d.physicalDomain π (fun x : M => x.val) := by
  apply realCoordinateFamily d hU hdense π he hB (fun i => (c i).coordinate) M hMB
    (fun i => (c i).weight) (fun i => (c i).weight_finite)
    (fun i x hx hw => hM i ⟨(c i).weight_support hw, hx⟩)
    (fun i => (c i).band_bound)
  intro j n labels hlt
  have h := hcompat j n labels hlt
  have hrel : levelRelation (realTestLevelData d c).levels =
      (fun i => circleBandGraph d.quotientDomain (c i).coordinate.quotient) :=
    funext (realTestLevelData.level_relation c)
  simpa only [hrel, volume_pi] using h
theorem realTestCoordinateFamily_naturalCompatibility
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hdense : Dense d.quotientDomain) (π : Sphere → Sphere)
    (he : ∀ x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : d.dust = π '' d.physicalDomainᶜ) {EStar : Set Sphere}
    (c : ℕ → UngatedRealTest d π EStar) (M : Set Sphere) (hMB : M ⊆ d.dust)
    (hM : ∀ i, (c i).exclusions ∩ d.dust ⊆ M)
    (hcompat : OrderedLevelNullCompatibility (realTestLevelData d c).levels (d.dust \ M)) :
    (realTestCoordinateFamily d hU hdense π he hB c M hMB hM hcompat).NaturalCompatibility := by
  intro j n labels hlt
  have h := hcompat j n labels hlt
  have hrel : levelRelation (realTestLevelData d c).levels =
      (fun i => circleBandGraph d.quotientDomain (c i).coordinate.quotient) :=
    funext (realTestLevelData.level_relation c)
  have hm : range (fun x : M => x.val) = M := Subtype.range_coe_subtype
  change (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
    (freeComponentFailure ((π '' d.physicalDomainᶜ) \ range (fun x : M => x.val))
      (circleBandGraph d.quotientDomain (c j).coordinate.quotient)
      (fun i => circleBandGraph d.quotientDomain (c i).coordinate.quotient) labels) = 0
  simpa only [hrel, volume_pi, ← hB, hm] using h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SelectedRealSmallness ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
public def SmallAnchoredPlateaus {S : Type*} {G : Set Sphere} {π : Sphere → Sphere}
    {σ : S → Sphere} (F : FiniteTransfer.CountableRealCoordinates G π σ)
    (EStar : Set Sphere) (p : Sphere) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (i : ℕ) (U : Set Sphere), IsOpen U ∧ p ∈ U ∧
    (∀ x ∈ U ∩ F.source, F.coordinate i x = 1) ∧
    (∀ x ∈ EStar, F.coordinate i x = 0) ∧
    Real.sqrt (∫ x in FiniteTransfer.realChartDomain G,
      FiniteTransfer.gradientEnergy (F.physical i)
        (fun z => FiniteTransfer.sphericalMetricFactor z • 1) x) +
    Real.sqrt (∑' s, (F.upper i s - F.lower i s) ^ 2) < δ
theorem selected_real_family_smallness
    {d : PathCodeData Sphere Sphere} (hdense : Dense d.quotientDomain)
    {π : Sphere → Sphere} {EStar : Set Sphere}
    (A : Set (GradedRealTest d π EStar)) (c : ℕ → UngatedRealTest d π EStar)
    (M : Set Sphere) (hMB : M ⊆ d.dust)
    (hselected : ∀ b ∈ A, ∃ i, c i = b.toUngatedRealTest)
    (hcover : ∀ p ∈ d.dust \ M, ∀ k, ∃ b ∈ A, b.grade = k ∧ p ∈ b.region)
    (F : FiniteTransfer.CountableRealCoordinates d.physicalDomain π (fun x : M => x.val))
    (hsource : F.source = d.quotientDomain)
    (hcoordinate : ∀ i, F.coordinate i = (c i).coordinate.quotient)
    (hphysical : ∀ i, F.physical i = (c i).coordinate.physical)
    (hbands : ∀ i (s : M),
      F.lower i s = liminf (c i).coordinate.quotient (𝓝[d.quotientDomain] s.val) ∧
      F.upper i s = limsup (c i).coordinate.quotient (𝓝[d.quotientDomain] s.val))
    (p : Sphere) (hp : p ∈ d.dust \ M) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (i : ℕ) (U : Set Sphere), IsOpen U ∧ p ∈ U ∧
      (∀ x ∈ U ∩ F.source, F.coordinate i x = 1) ∧
      (∀ x ∈ EStar, F.coordinate i x = 0) ∧
      Real.sqrt (∫ x in FiniteTransfer.realChartDomain d.physicalDomain,
        FiniteTransfer.gradientEnergy (F.physical i)
          (fun z => FiniteTransfer.sphericalMetricFactor z • 1) x) +
      Real.sqrt (∑' s, (F.upper i s - F.lower i s) ^ 2) < δ := by
  obtain ⟨k, hk⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hδ)).exists
  obtain ⟨b, hb, hbk, hpb⟩ := hcover p hp k
  obtain ⟨i, hi⟩ := hselected b hb
  refine ⟨i, b.region, b.region_open, hpb, ?_, ?_, ?_⟩
  · intro x hx
    rw [hcoordinate i, hi]
    exact b.one x ⟨hx.1, hsource ▸ hx.2⟩
  · intro x hx
    rw [hcoordinate i, hi]
    exact b.zero x hx
  · have hn := (c i).ordinary_norm_le_size
      (by rw [hdense.closure_eq]; exact subset_univ _) (fun s : M => s.val)
      Subtype.val_injective (by simpa only [Subtype.range_val] using hMB)
    have hbsmall : (c i).size.toReal < 1 / ((k : ℝ) + 1) := by
      apply ENNReal.toReal_lt_of_lt_ofReal
      rw [hi, ← hbk]
      exact b.small
    apply lt_of_le_of_lt _ (hbsmall.trans hk)
    simpa only [hphysical, fun i s => (hbands i s).1, fun i s => (hbands i s).2] using hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SelectedMixedSmallness ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace SelectedMixedModels
variable {hsch : PlanarSchoenflies} {base : PathCodeData Sphere Sphere}
  {hU : IsOpen base.quotientDomain} {hdense : Dense base.quotientDomain}
  {π : Sphere → Sphere}
  {he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val}
  {hB : base.dust = π '' base.physicalDomainᶜ}
  {L : Type*} [LinearOrder L] {D : L → SelectableMaskedCoordinate base π}
  {presentation : ∀ l, SelectedLevelPresentation hsch base π (D l).coordinate}
  {B₀ : Set base.dust}
 public def realCoordinates (F : SelectedMixedModels hsch base hU hdense π he hB D presentation B₀) :
    CountableRealCoordinates base.physicalDomain π (fun s : F.marks => s.val.val) :=
  realCoordinatesFromPresentations base hU hdense π he hB
    (fun l => (D l).coordinate) F.realLabels F.realPresentation F.marks F.support
 public def withRadius (F : SelectedMixedModels hsch base hU hdense π he hB D presentation B₀)
    (R : ℝ) (hR : F.model.real.radius ≤ R) :
    SelectedMixedModels hsch base hU hdense π he hB D presentation B₀ :=
  { F with model := F.model.withRadius R hR }
 theorem retains_real_presentation
    (F : SelectedMixedModels hsch base hU hdense π he hB D presentation B₀)
    (l : L) (R : RealCoordinatePresentation base π (D l).coordinate)
    (hR : presentation l = Sum.inl R) :
    ∃ n, F.realLabels n = l ∧ F.realCoordinates.physical n = R.coordinate.physical ∧
      F.realCoordinates.coordinate n = R.coordinate.quotient :=
  F.real_cover l R hR
 theorem small_anchored_of_retained_tests
    (F : SelectedMixedModels hsch base hU hdense π he hB D presentation B₀)
    (EStar : Set Sphere) (A : Set (GradedRealTest base π EStar))
    (hpresentation : ∀ b ∈ A, ∃ (l : L)
      (R : RealCoordinatePresentation base π (D l).coordinate),
        presentation l = Sum.inl R ∧ R.coordinate = b.coordinate)
    (hcover : ∀ p ∈ base.dust \ (Subtype.val '' F.marks), ∀ k,
      ∃ b ∈ A, b.grade = k ∧ p ∈ b.region)
    (p : Sphere) (hp : p ∈ base.dust \ (Subtype.val '' F.marks)) :
    SmallAnchoredPlateaus F.realCoordinates EStar p := by
  intro δ hδ
  obtain ⟨k, hk⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hδ)).exists
  obtain ⟨b, hb, hbk, hpb⟩ := hcover p hp k
  obtain ⟨l, R, hR, hRb⟩ := hpresentation b hb
  obtain ⟨n, _, hphysical, hquotient⟩ := F.retains_real_presentation l R hR
  have hpq : F.realCoordinates.physical n = b.coordinate.physical := by
    rw [hphysical, hRb]
  have hqq : F.realCoordinates.coordinate n = b.coordinate.quotient := by
    rw [hquotient, hRb]
  refine ⟨n, b.region, b.region_open, hpb, ?_, ?_, ?_⟩
  · intro x hx
    rw [hqq]
    exact b.one x hx
  · intro x hx
    rw [hqq]
    exact b.zero x hx
  · have hn := b.toUngatedRealTest.ordinary_norm_le_size
      (by rw [hdense.closure_eq]; exact subset_univ _)
      (fun s : F.marks => s.val.val)
      (Subtype.val_injective.comp Subtype.val_injective)
      (by rintro _ ⟨s, rfl⟩; exact s.val.property)
    have hbsmall : b.toUngatedRealTest.size.toReal < 1 / ((k : ℝ) + 1) := by
      apply ENNReal.toReal_lt_of_lt_ofReal
      rw [← hbk]
      exact b.small
    apply lt_of_le_of_lt _ (hbsmall.trans hk)
    change Real.sqrt (∫ x in realChartDomain base.physicalDomain,
      gradientEnergy (F.realCoordinates.physical n)
        (fun z => sphericalMetricFactor z • 1) x) +
      Real.sqrt (∑' s : F.marks,
        (limsup (F.realPresentation n).coordinate.quotient (𝓝[base.quotientDomain] s.val.val) -
          liminf (F.realPresentation n).coordinate.quotient (𝓝[base.quotientDomain] s.val.val)) ^ 2) ≤ _
    change (F.realPresentation n).coordinate.quotient = b.coordinate.quotient at hqq
    simpa only [hpq, hqq] using hn
end SelectedMixedModels
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.SelectedRealBandNorm ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace SelectedMixedModels
variable {hsch : PlanarSchoenflies} {base : PathCodeData Sphere Sphere}
  {hU : IsOpen base.quotientDomain} {hdense : Dense base.quotientDomain}
  {π : Sphere → Sphere}
  {he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val}
  {hB : base.dust = π '' base.physicalDomainᶜ}
  {I : Type*} [LinearOrder I] {D : I → SelectableMaskedCoordinate base π}
  {presentation : ∀ l, SelectedLevelPresentation hsch base π (D l).coordinate}
  {B₀ : Set base.dust}
 theorem retains_real_band_norm
    (F : SelectedMixedModels hsch base hU hdense π he hB D presentation B₀)
    (l : I) (P : RealCoordinatePresentation base π (D l).coordinate)
    (hP : presentation l = Sum.inl P)
    (w : Sphere → ℝ≥0∞) (hw : (∑' x, w x ^ 2) < ∞)
    (hband : ∀ x ∈ base.dust, ENNReal.ofReal
      (limsup P.coordinate.quotient (𝓝[base.quotientDomain] x) -
        liminf P.coordinate.quotient (𝓝[base.quotientDomain] x)) ≤ w x) :
    ∃ n, F.realCoordinates.physical n = P.coordinate.physical ∧
      Real.sqrt (∑' s, (F.realCoordinates.upper n s - F.realCoordinates.lower n s) ^ 2) ≤
        (countingSquareNorm w).toReal := by
  obtain ⟨n, _, hphysical, hquotient⟩ := F.retains_real_presentation l P hP
  refine ⟨n, hphysical, ?_⟩
  apply real_square_norm_le_counting _ w (fun s : F.marks => s.val.val)
    (Subtype.val_injective.comp Subtype.val_injective)
    (F.realCoordinates.width_nonneg n) _ hw
  intro s
  change ENNReal.ofReal
    (limsup (F.realPresentation n).coordinate.quotient (𝓝[base.quotientDomain] s.val.val) -
      liminf (F.realPresentation n).coordinate.quotient (𝓝[base.quotientDomain] s.val.val)) ≤ _
  change (F.realPresentation n).coordinate.quotient = P.coordinate.quotient at hquotient
  rw [hquotient]
  exact hband s.val.val s.val.property
end SelectedMixedModels
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Uniformization.MixedLimitRealProjection ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem PhysicalTerminalDisks.exists_reindexed_assignment
    {S : Type*} {G : Set Sphere} {π : Sphere → Sphere}
    {τ : S → Sphere} {O : S → Set Sphere} {A B : Set S}
    (hAB : A = B)
    (T : PhysicalTerminalDisks G π (π '' Gᶜ) (fun s : A => τ s) (fun s => O s))
    (T' : PhysicalTerminalDisks G π (π '' Gᶜ) (fun s : B => τ s) (fun s => O s))
    (hT : HEq T T') {f : Sphere → Sphere} {V : Set Sphere}
    (a : TerminalComponentAssignment T.H f V) :
    ∃ a' : TerminalComponentAssignment T'.H f V,
      ∀ (i : A) (j : B), (i : S) = j → a.point i = a'.point j := by
  subst B
  have hTT : T = T' := eq_of_heq hT
  subst T'
  exact ⟨a, fun i j h => congrArg a.point (Subtype.ext h)⟩
 public def TerminalComponentAssignment.changeMap
    {I : Type*} {T : I → ℂ ≃ₜ ℂ} {f f' : Sphere → Sphere} {V V' : Set Sphere}
    (a : TerminalComponentAssignment T f V) (hf : f = f') (hV : V = V') :
    TerminalComponentAssignment T f' V' := by
  subst f'
  subst V'
  exact a
 theorem TerminalComponentAssignment.changeMap_point
    {I : Type*} {T : I → ℂ ≃ₜ ℂ} {f f' : Sphere → Sphere} {V V' : Set Sphere}
    (a : TerminalComponentAssignment T f V) (hf : f = f') (hV : V = V') (i : I) :
    (a.changeMap hf hV).point i = a.point i := by
  subst f'
  subst V'
  rfl
namespace FiniteTransfer
variable {S C : Type*} [LinearOrder C]
  {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ}
  {data : C → MaskedCoordinateData G d.source π σ} {retained : ℕ → C}
  {O : ℕ → S → Set Sphere} {ε ρ : ℕ → ℝ}
  {M : MixedModelExhaustion d data retained O ε ρ}
 theorem AssignedMixedModelLimit.exists_real_assignment
    (L : AssignedMixedModelLimit M) (n : ℕ) :
    ∃ a : TerminalComponentAssignment (M.real.stages n).terminals.H
      (M.real.stages n).forward (M.real.stages n).domain,
      ∀ (i : (M.stages n).indices) (j : (M.real.stages n).indices),
        (i : S) = j → (L.assignment n).point i = a.point j := by
  obtain ⟨a, ha⟩ := PhysicalTerminalDisks.exists_reindexed_assignment (M.same_indices n)
    (M.stages n).terminals (M.real.stages n).terminals (M.same_terminals n) (L.assignment n)
  refine ⟨a.changeMap (M.same_forward n) (M.same_domain n), ?_⟩
  intro i j hij
  rw [TerminalComponentAssignment.changeMap_point]
  exact ha i j hij
 public def AssignedMixedModelLimit.toReal (L : AssignedMixedModelLimit M) : AssignedRealModelLimit M.real := by
  classical
  choose a ha using L.exists_real_assignment
  refine {
    assignment := a
    subsequence := L.subsequence
    function := L.function
    center := L.center
    radius := L.radius
    cores := L.cores
    contours := L.contours
    strict := L.strict
    converges := ?_
    normalized := L.normalized
    conformal := L.conformal
    bounds := L.bounds
    nested := L.nested
    exhausts := L.exhausts
    boundary := L.boundary
    disjoint := L.disjoint
    image_core := L.image_core
    side := L.side
    marked := ?_ }
  · simpa only [M.same_forward] using L.converges
  · intro s
    obtain ⟨i, p, hp, hsrc, htgt, hsub, hlim⟩ := L.marked s
    refine ⟨i, p, hp, hsrc, htgt, hsub, ?_⟩
    have he (n : ℕ) : (L.assignment (L.subsequence n)).point
        (M.markIndex (L.subsequence n) s) =
        (a (L.subsequence n)).point (M.real.markIndex (L.subsequence n) s) :=
      ha _ _ _ rfl
    simpa only [he, M.same_domain] using hlim
end FiniteTransfer
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RealExclusionWitness ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
public structure RealExclusionWitness (base : PathCodeData Sphere Sphere) (π : Sphere → Sphere)
    (C : MaskedCoordinateData base.physicalDomain base.quotientDomain π
      (fun x : base.dust => x.val)) where
  presentation : RealCoordinatePresentation base π C
  weight : Sphere → ℝ≥0∞
  weight_finite : (∑' x, weight x ^ 2) < ∞
  band_bound : ∀ x ∈ base.dust, ENNReal.ofReal
    (limsup presentation.coordinate.quotient (𝓝[base.quotientDomain] x) -
      liminf presentation.coordinate.quotient (𝓝[base.quotientDomain] x)) ≤ weight x
  radius : ℝ
  neighborhood : Set C(FiniteSource base.physicalDomain, ℂ)
  isOpen_neighborhood : IsOpen neighborhood
  excludes : ∀ {S : Type} {π' : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates base.physicalDomain π' σ}
    {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
    (M : RealModelExhaustion d O ε) (A : AssignedRealModelLimit M) (l : ℕ)
    (hG : IsOpen base.physicalDomain),
    Tendsto ε atTop (𝓝 0) → 3 * M.radius ≤ radius →
    d.physical l = presentation.coordinate.physical →
    Real.sqrt (∑' s, (d.upper l s - d.lower l s) ^ 2) ≤ (countingSquareNorm weight).toReal →
    finiteSourceMap A.function (A.plane_open_embedding hG).1 ∉ neighborhood
namespace RealExclusionWitness
variable {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
  {C : MaskedCoordinateData base.physicalDomain base.quotientDomain π
    (fun x : base.dust => x.val)}
  (W : RealExclusionWitness base π C)
 public def sizedNeighborhood : Set (MapDiskData base.physicalDomain × ℝ) :=
    (W.neighborhood ×ˢ univ) ×ˢ Iio (W.radius / 3)
 theorem isOpen_sizedNeighborhood : IsOpen W.sizedNeighborhood :=
    (W.isOpen_neighborhood.prod isOpen_univ).prod isOpen_Iio
 theorem mem_sizedNeighborhood {F : C(FiniteSource base.physicalDomain, ℂ)}
    {c : ℂ} {r : ℝ≥0} {R : ℝ} (hF : F ∈ W.neighborhood) (hR : 3 * R < W.radius) :
    ((F, c, r), R) ∈ W.sizedNeighborhood :=
    ⟨⟨hF, mem_univ _⟩, by change R < W.radius / 3; linarith⟩
end RealExclusionWitness
namespace SelectedMixedModels
variable {hsch : PlanarSchoenflies} {base : PathCodeData Sphere Sphere}
  {hU : IsOpen base.quotientDomain} {hdense : Dense base.quotientDomain}
  {π : Sphere → Sphere}
  {he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val}
  {hB : base.dust = π '' base.physicalDomainᶜ}
  {I : Type*} [LinearOrder I] {D : I → SelectableMaskedCoordinate base π}
  {presentation : ∀ l, SelectedLevelPresentation hsch base π (D l).coordinate}
  {B₀ : Set base.dust}
 theorem excludes_retained_sized_real
    (F : SelectedMixedModels hsch base hU hdense π he hB D presentation B₀)
    (A : AssignedMixedModelLimit F.model) (hG : IsOpen base.physicalDomain)
    (l : I) (W : RealExclusionWitness base π (D l).coordinate)
    (hW : presentation l = Sum.inl W.presentation) (c : ℂ) (r : ℝ≥0) :
    ((finiteSourceMap A.function A.continuousOn, c, r), F.model.real.radius) ∉
      W.sizedNeighborhood := by
  intro hp
  obtain ⟨n, hphysical, hnorm⟩ := F.retains_real_band_norm l W.presentation hW
    W.weight W.weight_finite W.band_bound
  have hn := W.excludes F.model.real A.toReal n hG modelError_tendsto
    (show 3 * F.model.real.radius ≤ W.radius from by
      have h : F.model.real.radius < W.radius / 3 := hp.2
      linarith) hphysical hnorm
  exact hn hp.1.1
end SelectedMixedModels
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.SelectableBarrierExclusion ===
section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
 theorem CompatibleLevelBarrier.exists_selectable_exclusion
    (hweighted : WeightedPlanarScalarCoarea)
    (hsch : PlanarSchoenflies) (harea : ExteriorCoefficientAreaTheorem)
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    (hG : IsOpen base.physicalDomain) (hconn : IsConnected base.physicalDomain)
    (hU : IsOpen base.quotientDomain) (hdense : Dense base.quotientDomain)
    (hπ : Continuous π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val)
    (hB : base.dust = π '' base.physicalDomainᶜ)
    (hπG : ∀ z : ℂ, (z : Sphere) ∈ base.physicalDomain → π (z : Sphere) ∈ base.quotientDomain)
    (hpre : π ⁻¹' base.quotientDomain ⊆ base.physicalDomain)
    (hinf : π OnePoint.infty ∈ base.anchor)
    (p : base.dust)
    {S : Type*} {σ : S → Sphere} {d : CountableRealCoordinates base.physicalDomain π σ}
    {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ} {M : RealModelExhaustion d O ε}
    {A : AssignedRealModelLimit M} {q : Sphere} {E : RealTargetEnd A q}
    (T : LocalEndTestGeometry E) (hq : q ∈ base.physicalDomainᶜ)
    {previous : PriorLevelFamily base.physicalDomain π} {flags EStar : Set Sphere}
    {regions : ℕ → Set Sphere} {f : base.quotientDomain → Sphere} {W₁ : Set Sphere}
    (R : CompatibleLevelBarrier base π previous flags EStar regions f W₁)
    (hregions : ∀ n, IsOpen (regions n)) (hqregions : ∀ n, π q ∈ regions n)
    (hzero : ∀ z ∈ closure (jordanInterior T.sourceAnchor), π (z : Sphere) ∈ EStar)
    (hf : ∀ (z : ℂ) (hz : (z : Sphere) ∈ base.physicalDomain),
      f ⟨π (z : Sphere), hπG z hz⟩ = (A.function z : Sphere))
    (hW : ((↑) : ℂ → Sphere) '' closedBall T.center T.radius ⊆ W₁)
    (hsmall : R.controlledSize.toReal < T.selectionThreshold)
    (hinfty : π OnePoint.infty ∈ interior EStar)
    (Candidates : Set (SelectableMaskedCoordinate base π))
    (label : SelectableMaskedCoordinate base π → ℕ)
    (hflags : ∀ c ∈ Candidates, c.flags ⊆ flags)
    (hgraphs : ∀ c ∈ Candidates, c.coordinate.graph = previous.graph (label c)) :
    ∃ c : SelectableMaskedCoordinate base π, c.CompatibleWith Candidates ∧
      ∃ W : RealExclusionWitness base π c.coordinate,
        W.radius = T.selectionRadius ∧
        finiteSourceMap A.function (A.plane_open_embedding hG).1 ∈ W.neighborhood ∧
        ∀ a : ℂ, ∀ r : ℝ≥0,
          ((finiteSourceMap A.function (A.plane_open_embedding hG).1, a, r), M.radius) ∈
            W.sizedNeighborhood := by
  obtain ⟨c, hcomp, _, P, hP⟩ := exists_selectable_level_barrier hweighted base hU hG hdense
    π hπ he hB p previous flags EStar hinfty regions f W₁ R Candidates label hflags hgraphs
  obtain ⟨V, hV, hmem, hexclude⟩ := R.exists_open_exclusion_with_slack hsch harea hG hconn
    hπ hr hπG hpre hinf T hq hregions hqregions hzero hf hW hsmall
  let X : RealExclusionWitness base π c.coordinate := {
    presentation := P
    weight := R.weight
    weight_finite := R.weight_finite
    band_bound := by rw [hP]; exact R.band_bound
    radius := T.selectionRadius
    neighborhood := V
    isOpen_neighborhood := hV
    excludes := by
      intro S' π' σ' d' O' ε' M' A' l hG' hε hR hphysical hnorm
      apply hexclude M' A' l hε hR
      · rwa [← hP]
      · exact hnorm }
  refine ⟨c, hcomp, X, rfl, hmem, ?_⟩
  intro a r
  exact X.mem_sizedNeighborhood hmem T.model_lt_selectionRadius
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CoordinateMapExclusion ===
section
open Set Function Filter
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem MaskedCoordinateData.exists_mapDisk_exclusion
    {S : Type*} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    (C : MaskedCoordinateData G U π σ) (hG : IsOpen G)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G)
    (hmask : realChartDomain (closedTerminalCap H) ⊆ interior (physicalMask π C.mask))
    (F : ℂ → ℂ) (hF : ContinuousOn F (((↑) : ℂ → Sphere) ⁻¹' G))
    (c : ℂ) (r : ℝ≥0) (R : ℝ)
    (hlower : C.sourceStokesBudget R < |circleFormIntegral
      (fun z => Metric.infDist (F z) (Metric.closedBall c (r : ℝ)))
      (C.physical ∘ Complex.equivRealProdCLM) γ|) :
    ∃ v : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧
      (∀ t, (v t : UnitAddCircle) = C.physical (Complex.equivRealProdCLM (γ t))) ∧
      IsOpen (mapDiskExclusion
        (sourceCircuit γ hγ.smooth.continuous (fun t => hbd (mem_image_of_mem _ (hγ.mem_frontier t))))
        v (C.sourceStokesBudget R)) ∧
      (finiteSourceMap F hF, c, r) ∈ mapDiskExclusion
        (sourceCircuit γ hγ.smooth.continuous (fun t => hbd (mem_image_of_mem _ (hγ.mem_frontier t))))
        v (C.sourceStokesBudget R) := by
  let W := Complex.equivRealProdCLM ⁻¹' (realChartDomain G ∩ interior (physicalMask π C.mask))
  have hW : IsOpen W := ((isOpen_realChartDomain hG).inter isOpen_interior).preimage
    Complex.equivRealProdCLM.continuous
  have hγW : ∀ t, γ t ∈ W := by
    intro t
    refine ⟨?_, ?_⟩
    · change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (γ t)) : ℂ) : Sphere) ∈ G
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hbd (mem_image_of_mem _ (hγ.mem_frontier t))
    · apply hmask
      change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (γ t)) : ℂ) : Sphere) ∈
        closedTerminalCap H
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact mem_image_of_mem _ (frontier_subset_closure (hγ.mem_frontier t))
  have hw : SmoothCircleOn (C.physical ∘ Complex.equivRealProdCLM) W := by
    intro z hz a ha
    exact (C.smooth _ hz a ha).comp z Complex.equivRealProdCLM.contDiff.contDiffAt
  have hFW : ContinuousOn F W := hF.mono (by
    intro z hz
    have hzG := hz.1
    change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z) : ℂ) : Sphere) ∈ G at hzG
    rw [ContinuousLinearEquiv.symm_apply_apply] at hzG
    change (z : Sphere) ∈ G
    exact hzG)
  obtain ⟨v, hv, hp, _, hmem⟩ := exists_open_fixed_circuit_exclusion hW hw hγ.smooth hγW
    F hFW c r (C.sourceStokesBudget R) hlower
  refine ⟨v, hv, hp, isOpen_mapDiskExclusion _ v hv _, ?_⟩
  exact hmem
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CircleIntegralCongruence ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem circleFormIntegral_eq_of_eq_on_curve
    {O P : Set ℂ} (hO : IsOpen O) (hP : IsOpen P)
    {u v : ℂ → UnitAddCircle} (hu : SmoothCircleOn u O) (hv : SmoothCircleOn v P)
    (φ : ℂ → ℝ) {γ : ℝ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hγO : ∀ t, γ t ∈ O) (hγP : ∀ t, γ t ∈ P)
    (heq : ∀ t, u (γ t) = v (γ t)) :
    circleFormIntegral φ u γ = circleFormIntegral φ v γ := by
  obtain ⟨w, hw, hproj⟩ := exists_smooth_real_circuit_lift hO hu hγ hγO
  rw [circleFormIntegral_eq_real_lift hO hu φ γ (hγ.differentiable (by simp))
    hγO w hw.continuous hproj,
    circleFormIntegral_eq_real_lift hP hv φ γ (hγ.differentiable (by simp))
    hγP w hw.continuous (fun t => (hproj t).trans (heq t))]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanCircuitExclusion ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem MaskedCoordinateData.circleFormIntegral_eq_of_physical_values
    {T : Type*} {G U S : Set Sphere} {π : Sphere → Sphere} {σ : T → Sphere}
    (C : MaskedCoordinateData G U π σ) (hG : IsOpen G) (hS : IsOpen S) (hπ : Continuous π)
    (u : ℂ → UnitAddCircle)
    (hu : SmoothCircleOn u (((↑) : ℂ → Sphere) ⁻¹' G ∩
      (fun z : ℂ => π (z : Sphere)) ⁻¹' S))
    (hvalue : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ S →
      C.physical (Complex.equivRealProdCLM z) = u z)
    (φ : ℂ → ℝ) {γ : ℝ → ℂ} (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hγG : ∀ t, (γ t : Sphere) ∈ G) (hγS : ∀ t, π (γ t : Sphere) ∈ S)
    (hγM : ∀ t, Complex.equivRealProdCLM (γ t) ∈ interior (physicalMask π C.mask)) :
    circleFormIntegral φ (C.physical ∘ Complex.equivRealProdCLM) γ =
      circleFormIntegral φ u γ := by
  let O := Complex.equivRealProdCLM ⁻¹'
    (realChartDomain G ∩ interior (physicalMask π C.mask))
  have hO : IsOpen O := ((isOpen_realChartDomain hG).inter isOpen_interior).preimage
    Complex.equivRealProdCLM.continuous
  have hP : IsOpen (((↑) : ℂ → Sphere) ⁻¹' G ∩
      (fun z : ℂ => π (z : Sphere)) ⁻¹' S) :=
    (hG.preimage OnePoint.continuous_coe).inter
      (hS.preimage (hπ.comp OnePoint.continuous_coe))
  apply circleFormIntegral_eq_of_eq_on_curve hO hP _ hu φ hγ _
    (fun t => ⟨hγG t, hγS t⟩) (fun t => hvalue _ (hγG t) (hγS t))
  · intro z hz a ha
    exact (C.smooth _ hz a ha).comp z Complex.equivRealProdCLM.contDiff.contDiffAt
  · intro t
    refine ⟨?_, hγM t⟩
    change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (γ t)) : ℂ) : Sphere) ∈ G
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hγG t
 theorem MaskedCoordinateData.exists_mapDisk_exclusion_of_mean
    {T : Type*} {G U S : Set Sphere} {π : Sphere → Sphere} {σ : T → Sphere}
    (C : MaskedCoordinateData G U π σ) (hG : IsOpen G) (hS : IsOpen S) (hπ : Continuous π)
    (u : ℂ → UnitAddCircle)
    (hu : SmoothCircleOn u (((↑) : ℂ → Sphere) ⁻¹' G ∩
      (fun z : ℂ => π (z : Sphere)) ⁻¹' S))
    (hvalue : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ S →
      C.physical (Complex.equivRealProdCLM z) = u z)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G)
    (hmask : realChartDomain (closedTerminalCap H) ⊆ interior (physicalMask π C.mask))
    (hγS : ∀ t, π (γ t : Sphere) ∈ S)
    (F : ℂ → ℂ) (hF : ContinuousOn F (((↑) : ℂ → Sphere) ⁻¹' G))
    (c : ℂ) (r : ℝ≥0) (R : ℝ) (a : ℝ)
    (hbudget : C.sourceStokesBudget R ≤ a)
    (hlower : a < |circleFormIntegral
      (fun z => Metric.infDist (F z) (Metric.closedBall c (r : ℝ))) u γ|) :
    ∃ v : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧
      (∀ t, (v t : UnitAddCircle) = C.physical (Complex.equivRealProdCLM (γ t))) ∧
      IsOpen (mapDiskExclusion
        (sourceCircuit γ hγ.smooth.continuous (fun t => hbd (mem_image_of_mem _ (hγ.mem_frontier t))))
        v (C.sourceStokesBudget R)) ∧
      (finiteSourceMap F hF, c, r) ∈ mapDiskExclusion
        (sourceCircuit γ hγ.smooth.continuous (fun t => hbd (mem_image_of_mem _ (hγ.mem_frontier t))))
        v (C.sourceStokesBudget R) := by
  apply C.exists_mapDisk_exclusion hG H γ hγ hbd hmask F hF c r R
  rw [C.circleFormIntegral_eq_of_physical_values hG hS hπ u hu hvalue _ hγ.smooth
    (fun t => hbd (mem_image_of_mem _ (hγ.mem_frontier t))) hγS]
  · exact hbudget.trans_lt hlower
  · intro t
    apply hmask
    change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (γ t)) : ℂ) : Sphere) ∈
      closedTerminalCap H
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact mem_image_of_mem _ (frontier_subset_closure (hγ.mem_frontier t))
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MixedMapDiskExclusion ===
section
open Set Function Filter
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem AssignedMixedModelLimit.not_mem_mapDiskExclusion
    (hgreen : UnorientedFiniteCircleGreenFormula) (hsch : PlanarSchoenflies)
    (harea : ExteriorCoefficientAreaTheorem)
    {S C : Type*} [LinearOrder C] {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    {d : CountableRealCoordinates G π σ}
    {data : C → MaskedCoordinateData G d.source π σ} {retained : ℕ → C} {ρ : ℕ → ℝ}
    {M : MixedModelExhaustion d data retained (markedNeighborhoods σ) modelError ρ}
    (L : AssignedMixedModelLimit M)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) (hπ : Continuous π) (hclosed : IsClosedMap π)
    (H : ℂ ≃ₜ ℂ) (γ : ℝ → ℂ) (hγ : PositiveJordanParametrization H γ)
    (hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior H) ⊆ G)
    (hH : ∀ z ∈ frontier (jordanInterior H), ‖z‖ ≤ 4 * M.real.radius)
    (j : C)
    (hmask : realChartDomain (closedTerminalCap H) ⊆ interior (physicalMask π (data j).mask))
    (hfiber : π ⁻¹' {σ (data j).singular} ⊆ ((↑) : ℂ → Sphere) '' jordanInterior H)
    (v : ℝ → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hp : ∀ t, (v t : UnitAddCircle) = (data j).physical (Complex.equivRealProdCLM (γ t))) :
    (finiteSourceMap L.function L.continuousOn, L.center (data j).singular,
      (⟨L.radius (data j).singular, (L.bounds _).2.1⟩ : ℝ≥0)) ∉
      mapDiskExclusion
        (sourceCircuit γ hγ.smooth.continuous (fun t => hbd (mem_image_of_mem _ (hγ.mem_frontier t))))
        v ((data j).sourceStokesBudget (5 * M.real.radius)) := by
  exact L.excludes_source_collar hgreen hsch harea hG hinf hπ hclosed H γ hγ hbd hH j
    hmask hfiber v hv hp
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanExclusionWitness ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public structure MeanExclusionWitness {T : Type*} {G U : Set Sphere}
    {π : Sphere → Sphere} {σ : T → Sphere} (N : MaskedCoordinateData G U π σ)
    (F₀ : ℂ → ℂ) (hF₀ : ContinuousOn F₀ (((↑) : ℂ → Sphere) ⁻¹' G))
    (c : ℂ) (r : ℝ≥0) (R : ℝ) where
  disk : ℂ ≃ₜ ℂ
  curve : ℝ → ℂ
  regular : PositiveJordanParametrization disk curve
  boundary : ((↑) : ℂ → Sphere) '' frontier (jordanInterior disk) ⊆ G
  mask : realChartDomain (closedTerminalCap disk) ⊆ interior (physicalMask π N.mask)
  fiber : π ⁻¹' {σ N.singular} ⊆ ((↑) : ℂ → Sphere) '' jordanInterior disk
  lift : ℝ → ℝ
  smooth_lift : ContDiff ℝ (⊤ : ℕ∞) lift
  projects : ∀ t, (lift t : UnitAddCircle) = N.physical (Complex.equivRealProdCLM (curve t))
  member : (finiteSourceMap F₀ hF₀, c, r) ∈ mapDiskExclusion
    (sourceCircuit curve regular.smooth.continuous
      (fun t => boundary (mem_image_of_mem _ (regular.mem_frontier t)))) lift (N.sourceStokesBudget R)
namespace MeanExclusionWitness
variable {T : Type*} {G U : Set Sphere} {π : Sphere → Sphere} {σ : T → Sphere}
    {N : MaskedCoordinateData G U π σ} {F₀ : ℂ → ℂ}
    {hF₀ : ContinuousOn F₀ (((↑) : ℂ → Sphere) ⁻¹' G)} {c : ℂ} {r : ℝ≥0} {R : ℝ}
    (W : MeanExclusionWitness N F₀ hF₀ c r R)
 public def neighborhood : Set (MapDiskData G) := mapDiskExclusion
    (sourceCircuit W.curve W.regular.smooth.continuous
      (fun t => W.boundary (mem_image_of_mem _ (W.regular.mem_frontier t))))
    W.lift (N.sourceStokesBudget R)
 theorem isOpen_neighborhood : IsOpen W.neighborhood :=
  isOpen_mapDiskExclusion _ W.lift W.smooth_lift _
 theorem mem_neighborhood : (finiteSourceMap F₀ hF₀, c, r) ∈ W.neighborhood := W.member
end MeanExclusionWitness
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RestrictedMeanExclusion ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MeanExclusionWitness
variable {T : Type*} {G U : Set Sphere} {π : Sphere → Sphere} {σ : T → Sphere}
    {N : MaskedCoordinateData G U π σ} {F₀ : ℂ → ℂ}
    {hF₀ : ContinuousOn F₀ (((↑) : ℂ → Sphere) ⁻¹' G)} {c : ℂ} {r : ℝ≥0} {R : ℝ}
    (W : MeanExclusionWitness N F₀ hF₀ c r R)
 public def restrictMarks (A : Set T) (hsing : N.singular ∈ A)
    (hsupport : ∀ s, N.upper s - N.lower s ≠ 0 → s ∈ A) (hR : 0 ≤ R) :
    MeanExclusionWitness (N.restrictMarks A hsing hsupport) F₀ hF₀ c r R where
  disk := W.disk
  curve := W.curve
  regular := W.regular
  boundary := W.boundary
  mask := W.mask
  fiber := W.fiber
  lift := W.lift
  smooth_lift := W.smooth_lift
  projects := W.projects
  member := (N.restrictMarks_sourceStokesBudget_le A hsing hsupport hR).trans_lt W.member
 theorem neighborhood_subset_restrictMarks (A : Set T) (hsing : N.singular ∈ A)
    (hsupport : ∀ s, N.upper s - N.lower s ≠ 0 → s ∈ A) (hR : 0 ≤ R) :
    W.neighborhood ⊆ (W.restrictMarks A hsing hsupport hR).neighborhood := by
  intro p hp
  exact (N.restrictMarks_sourceStokesBudget_le A hsing hsupport hR).trans_lt hp
 theorem not_mem_neighborhood
    (hgreen : UnorientedFiniteCircleGreenFormula) (hsch : PlanarSchoenflies)
    (harea : ExteriorCoefficientAreaTheorem)
    {J : Type*} [LinearOrder J] {d : CountableRealCoordinates G π σ}
    {data : J → MaskedCoordinateData G d.source π σ} {retained : ℕ → J} {ρ : ℕ → ℝ}
    {M : MixedModelExhaustion d data retained (markedNeighborhoods σ) modelError ρ}
    (L : AssignedMixedModelLimit M)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) (hπ : Continuous π) (hclosed : IsClosedMap π)
    (hU : d.source = U) (j : J) (hN : HEq (data j) N)
    (hsize : R = 5 * M.real.radius)
    (hbound : ∀ z ∈ frontier (jordanInterior W.disk), ‖z‖ ≤ 4 * M.real.radius) :
    (finiteSourceMap L.function L.continuousOn, L.center (data j).singular,
      (⟨L.radius (data j).singular, (L.bounds _).2.1⟩ : ℝ≥0)) ∉ W.neighborhood := by
  subst U
  cases eq_of_heq hN
  subst R
  exact L.not_mem_mapDiskExclusion hgreen hsch harea hG hinf hπ hclosed
    W.disk W.curve W.regular W.boundary hbound j W.mask W.fiber W.lift W.smooth_lift W.projects
end MeanExclusionWitness
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SelectedMixedMeanExclusion ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace SelectedMixedModels
variable {hsch : PlanarSchoenflies} {base : PathCodeData Sphere Sphere}
  {hU : IsOpen base.quotientDomain} {hdense : Dense base.quotientDomain}
  {π : Sphere → Sphere}
  {he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val}
  {hB : base.dust = π '' base.physicalDomainᶜ}
  {I : Type*} [LinearOrder I] {D : I → SelectableMaskedCoordinate base π}
  {presentation : ∀ l, SelectedLevelPresentation hsch base π (D l).coordinate}
  {B₀ : Set base.dust}
 theorem excludes_retained_mean
    (F : SelectedMixedModels hsch base hU hdense π he hB D presentation B₀)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (A : AssignedMixedModelLimit F.model)
    (hG : IsOpen base.physicalDomain) (hinf : OnePoint.infty ∈ base.physicalDomain)
    (hπ : Continuous π) (hclosed : IsClosedMap π)
    (l : I) {F₀ : ℂ → ℂ}
    {hF₀ : ContinuousOn F₀ (((↑) : ℂ → Sphere) ⁻¹' base.physicalDomain)}
    {c : ℂ} {r : ℝ≥0} {R : ℝ}
    (W : MeanExclusionWitness (D l).coordinate F₀ hF₀ c r R)
    (hsize : R = 5 * F.model.real.radius)
    (hbound : ∀ z ∈ frontier (jordanInterior W.disk), ‖z‖ ≤ 4 * F.model.real.radius) :
    (finiteSourceMap A.function A.continuousOn,
      A.center ⟨(D l).coordinate.singular, F.singular l⟩,
      (⟨A.radius ⟨(D l).coordinate.singular, F.singular l⟩,
        (A.bounds _).2.1⟩ : ℝ≥0)) ∉ W.neighborhood := by
  have hR : 0 ≤ R := by rw [hsize]; exact mul_nonneg (by norm_num) F.model.real.radius_pos.le
  let W' := W.restrictMarks F.marks (F.singular l) (F.support l) hR
  have hnot := W'.not_mem_neighborhood hgreen hsch harea A hG hinf hπ hclosed rfl l
    HEq.rfl hsize hbound
  exact fun hp => hnot (W.neighborhood_subset_restrictMarks F.marks (F.singular l) (F.support l) hR hp)
end SelectedMixedModels
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanExclusionRadius ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem FiniteTransfer.MaskedCoordinateData.sourceStokesBudget_mono
    {T : Type*} {G U : Set Sphere} {π : Sphere → Sphere} {σ : T → Sphere}
    (N : MaskedCoordinateData G U π σ) : Monotone N.sourceStokesBudget := by
  intro R R' hR
  unfold MaskedCoordinateData.sourceStokesBudget
  gcongr
namespace MeanExclusionWitness
variable {T : Type*} {G U : Set Sphere} {π : Sphere → Sphere} {σ : T → Sphere}
    {N : MaskedCoordinateData G U π σ} {F₀ : ℂ → ℂ}
    {hF₀ : ContinuousOn F₀ (((↑) : ℂ → Sphere) ⁻¹' G)} {c : ℂ} {r : ℝ≥0} {R : ℝ}
    (W : MeanExclusionWitness N F₀ hF₀ c r R)
 theorem boundary_in_mask (z : ℂ) (hz : z ∈ frontier (jordanInterior W.disk)) :
    π (z : Sphere) ∈ N.mask := by
  have hx : Complex.equivRealProdCLM z ∈ realChartDomain (closedTerminalCap W.disk) := by
    change ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z) : ℂ) : Sphere) ∈ closedTerminalCap W.disk
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact mem_image_of_mem _ (frontier_subset_closure hz)
  have hm := interior_subset (W.mask hx)
  change π ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z) : ℂ) : Sphere) ∈ N.mask at hm
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hm
 theorem boundary_norm_lt {B : ℝ}
    (hB : ∀ z : ℂ, B ≤ ‖z‖ → π (z : Sphere) ∉ N.mask) :
    ∀ z ∈ frontier (jordanInterior W.disk), ‖z‖ < B := by
  intro z hz
  by_contra hn
  exact hB z (not_lt.mp hn) (W.boundary_in_mask z hz)
 public def smallerRadius {R' : ℝ} (hR : R' ≤ R) : MeanExclusionWitness N F₀ hF₀ c r R' where
  disk := W.disk
  curve := W.curve
  regular := W.regular
  boundary := W.boundary
  mask := W.mask
  fiber := W.fiber
  lift := W.lift
  smooth_lift := W.smooth_lift
  projects := W.projects
  member := (N.sourceStokesBudget_mono hR).trans_lt W.member
 theorem neighborhood_subset_smallerRadius {R' : ℝ} (hR : R' ≤ R) :
    W.neighborhood ⊆ (W.smallerRadius hR).neighborhood :=
  fun _ hp => (N.sourceStokesBudget_mono hR).trans_lt hp
 theorem not_mem_of_radius_le
    (hgreen : UnorientedFiniteCircleGreenFormula) (hsch : PlanarSchoenflies)
    (harea : ExteriorCoefficientAreaTheorem)
    {J : Type*} [LinearOrder J] {d : CountableRealCoordinates G π σ}
    {data : J → MaskedCoordinateData G d.source π σ} {retained : ℕ → J} {ρ : ℕ → ℝ}
    {M : MixedModelExhaustion d data retained (markedNeighborhoods σ) modelError ρ}
    (L : AssignedMixedModelLimit M)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) (hπ : Continuous π) (hclosed : IsClosedMap π)
    (hU : d.source = U) (j : J) (hN : HEq (data j) N)
    (hsize : 5 * M.real.radius ≤ R)
    (hbound : ∀ z ∈ frontier (jordanInterior W.disk), ‖z‖ ≤ 4 * M.real.radius) :
    (finiteSourceMap L.function L.continuousOn, L.center (data j).singular,
      (⟨L.radius (data j).singular, (L.bounds _).2.1⟩ : ℝ≥0)) ∉ W.neighborhood := by
  have hnot := (W.smallerRadius hsize).not_mem_neighborhood hgreen hsch harea L
    hG hinf hπ hclosed hU j hN rfl hbound
  exact fun hp => hnot (W.neighborhood_subset_smallerRadius hsize hp)
end MeanExclusionWitness
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SizedMeanExclusion ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MeanExclusionWitness
variable {T : Type*} {G U : Set Sphere} {π : Sphere → Sphere} {σ : T → Sphere}
    {N : MaskedCoordinateData G U π σ} {F₀ : ℂ → ℂ}
    {hF₀ : ContinuousOn F₀ (((↑) : ℂ → Sphere) ⁻¹' G)} {c : ℂ} {r : ℝ≥0} {R : ℝ}
    (W : MeanExclusionWitness N F₀ hF₀ c r R)
 public def sizedNeighborhood (B : ℝ) : Set (MapDiskData G × ℝ) :=
  W.neighborhood ×ˢ Ioo B (R / 5)
 theorem isOpen_sizedNeighborhood (B : ℝ) : IsOpen (W.sizedNeighborhood B) :=
  W.isOpen_neighborhood.prod isOpen_Ioo
 theorem mem_sizedNeighborhood {B ρ : ℝ} (hB : B < ρ) (hρ : 5 * ρ < R) :
    ((finiteSourceMap F₀ hF₀, c, r), ρ) ∈ W.sizedNeighborhood B :=
  ⟨W.member, hB, by linarith⟩
 theorem not_mem_sizedNeighborhood
    (hgreen : UnorientedFiniteCircleGreenFormula) (hsch : PlanarSchoenflies)
    (harea : ExteriorCoefficientAreaTheorem)
    {J : Type*} [LinearOrder J] {d : CountableRealCoordinates G π σ}
    {data : J → MaskedCoordinateData G d.source π σ} {retained : ℕ → J} {ρ : ℕ → ℝ}
    {M : MixedModelExhaustion d data retained (markedNeighborhoods σ) modelError ρ}
    (L : AssignedMixedModelLimit M)
    (hG : IsOpen G) (hinf : OnePoint.infty ∈ G) (hπ : Continuous π) (hclosed : IsClosedMap π)
    (hU : d.source = U) (j : J) (hN : HEq (data j) N)
    (B : ℝ) (hbound : ∀ z ∈ frontier (jordanInterior W.disk), ‖z‖ ≤ 4 * B) :
    ((finiteSourceMap L.function L.continuousOn, L.center (data j).singular,
      (⟨L.radius (data j).singular, (L.bounds _).2.1⟩ : ℝ≥0)), M.real.radius) ∉
        W.sizedNeighborhood B := by
  intro hp
  apply W.not_mem_of_radius_le hgreen hsch harea L hG hinf hπ hclosed hU j hN
    (by have h := hp.2.2; linarith) (fun z hz => (hbound z hz).trans (by have h := hp.2.1; linarith))
  exact hp.1
end MeanExclusionWitness
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SelectedMixedSizedMeanExclusion ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
namespace SelectedMixedModels
variable {hsch : PlanarSchoenflies} {base : PathCodeData Sphere Sphere}
  {hU : IsOpen base.quotientDomain} {hdense : Dense base.quotientDomain}
  {π : Sphere → Sphere}
  {he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val}
  {hB : base.dust = π '' base.physicalDomainᶜ}
  {I : Type*} [LinearOrder I] {D : I → SelectableMaskedCoordinate base π}
  {presentation : ∀ l, SelectedLevelPresentation hsch base π (D l).coordinate}
  {B₀ : Set base.dust}
 theorem excludes_retained_sized_mean
    (F : SelectedMixedModels hsch base hU hdense π he hB D presentation B₀)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (A : AssignedMixedModelLimit F.model)
    (hG : IsOpen base.physicalDomain) (hinf : OnePoint.infty ∈ base.physicalDomain)
    (hπ : Continuous π) (hclosed : IsClosedMap π)
    (l : I) {F₀ : ℂ → ℂ}
    {hF₀ : ContinuousOn F₀ (((↑) : ℂ → Sphere) ⁻¹' base.physicalDomain)}
    {c : ℂ} {r : ℝ≥0} {R : ℝ}
    (W : MeanExclusionWitness (D l).coordinate F₀ hF₀ c r R)
    (B : ℝ) (hbound : ∀ z ∈ frontier (jordanInterior W.disk), ‖z‖ ≤ 4 * B) :
    ((finiteSourceMap A.function A.continuousOn,
      A.center ⟨(D l).coordinate.singular, F.singular l⟩,
      (⟨A.radius ⟨(D l).coordinate.singular, F.singular l⟩,
        (A.bounds _).2.1⟩ : ℝ≥0)), F.model.real.radius) ∉ W.sizedNeighborhood B := by
  intro hp
  have hR : 0 ≤ R := by
    have hpos := F.model.real.radius_pos
    have hupper := hp.2.2
    linarith
  let W' := W.restrictMarks F.marks (F.singular l) (F.support l) hR
  apply W'.not_mem_sizedNeighborhood hgreen hsch harea A hG hinf hπ hclosed rfl l
    HEq.rfl B hbound
  exact ⟨W.neighborhood_subset_restrictMarks F.marks (F.singular l) (F.support l) hR hp.1,
    hp.2⟩
end SelectedMixedModels
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CoordinateExclusionTest ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
public structure MeanExclusionTest (hsch : PlanarSchoenflies) (base : PathCodeData Sphere Sphere)
    (π : Sphere → Sphere)
    (C : MaskedCoordinateData base.physicalDomain base.quotientDomain π
      (fun x : base.dust => x.val)) (p : base.dust) (B : ℝ) where
  presentation : MeanCoordinatePresentation hsch base π C
  function : ℂ → ℂ
  continuousOn : ContinuousOn function (((↑) : ℂ → Sphere) ⁻¹' base.physicalDomain)
  center : ℂ
  radius : ℝ≥0
  budgetRadius : ℝ
  witness : MeanExclusionWitness C function continuousOn center radius budgetRadius
  singular : C.singular = p
  source_bound : ∀ z ∈ frontier (jordanInterior witness.disk), ‖z‖ ≤ 4 * B
public structure CoordinateExclusionTest (hsch : PlanarSchoenflies) (base : PathCodeData Sphere Sphere)
    (π : Sphere → Sphere) (B₀ : Set base.dust) (B : ℝ) where
  mark : B₀
  coordinate : SelectableMaskedCoordinate base π
  witness : Sum (RealExclusionWitness base π coordinate.coordinate)
    (MeanExclusionTest hsch base π coordinate.coordinate mark.val B)
namespace CoordinateExclusionTest
variable {hsch : PlanarSchoenflies} {base : PathCodeData Sphere Sphere}
  {π : Sphere → Sphere} {B₀ : Set base.dust} {B : ℝ}
  (T : CoordinateExclusionTest hsch base π B₀ B)
 public def presentation : SelectedLevelPresentation hsch base π T.coordinate.coordinate :=
  T.witness.elim (fun W => Sum.inl W.presentation) (fun W => Sum.inr W.presentation)
 public def neighborhood : Set (B₀ × (MapDiskData base.physicalDomain × ℝ)) :=
    {T.mark} ×ˢ T.witness.elim (fun W => W.sizedNeighborhood)
      (fun W => W.witness.sizedNeighborhood B)
 theorem isOpen_neighborhood [TopologicalSpace B₀] [DiscreteTopology B₀] :
    IsOpen T.neighborhood := by
  change IsOpen ({T.mark} ×ˢ _)
  apply IsOpen.prod (isOpen_discrete _)
  cases h : T.witness with
  | inl W => exact W.isOpen_sizedNeighborhood
  | inr W => exact W.witness.isOpen_sizedNeighborhood B
 theorem excludes_retained
    {hU : IsOpen base.quotientDomain} {hdense : Dense base.quotientDomain}
    {he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val}
    {hB : base.dust = π '' base.physicalDomainᶜ}
    {I : Type*} [LinearOrder I] {D : I → SelectableMaskedCoordinate base π}
    {pres : ∀ l, SelectedLevelPresentation hsch base π (D l).coordinate}
    (F : SelectedMixedModels hsch base hU hdense π he hB D pres B₀)
    (A : AssignedMixedModelLimit F.model)
    (hgreen : UnorientedFiniteCircleGreenFormula) (harea : ExteriorCoefficientAreaTheorem)
    (hG : IsOpen base.physicalDomain) (hinf : OnePoint.infty ∈ base.physicalDomain)
    (hπ : Continuous π) (hclosed : IsClosedMap π)
    (l : I) (hD : D l = T.coordinate) (hpres : HEq (pres l) T.presentation) :
    (T.mark, (finiteSourceMap A.function A.continuousOn,
      A.center ⟨T.mark.val, F.mandatory T.mark.property⟩,
      (⟨A.radius ⟨T.mark.val, F.mandatory T.mark.property⟩,
        (A.bounds _).2.1⟩ : ℝ≥0)), F.model.real.radius) ∉ T.neighborhood := by
  rcases T with ⟨p, c, W⟩
  dsimp only at hD
  cases hD
  cases W with
  | inl W =>
    have hp : pres l = Sum.inl W.presentation := eq_of_heq hpres
    exact fun hx => F.excludes_retained_sized_real A hG l W hp _ _ hx.2
  | inr W =>
    have hs : (D l).coordinate.singular = p.val := W.singular
    have hidx : (⟨(D l).coordinate.singular, F.singular l⟩ : F.marks) =
        ⟨p.val, F.mandatory p.property⟩ := Subtype.ext hs
    have hn := F.excludes_retained_sized_mean hgreen harea A hG hinf hπ hclosed l
      W.witness B W.source_bound
    rw [hidx] at hn
    exact fun hx => hn hx.2
end CoordinateExclusionTest
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.LevelBarrierRebase ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
public def CompatibleLevelBarrier.rebase {d e : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {previous : PriorLevelFamily d.physicalDomain π} {next : PriorLevelFamily e.physicalDomain π}
    {flags EStar : Set Sphere} {regions : ℕ → Set Sphere}
    {f : d.quotientDomain → Sphere} {g : e.quotientDomain → Sphere} {W : Set Sphere}
    (R : CompatibleLevelBarrier d π previous flags EStar regions f W)
    (hG : e.physicalDomain = d.physicalDomain) (hU : e.quotientDomain = d.quotientDomain)
    (hE : e.anchor = d.anchor) (hB : e.dust = d.dust)
    (hprev : ∀ i, next.graph i = previous.graph i)
    (hfg : ∀ x : e.quotientDomain, g x = f ⟨x.val, hU ▸ x.property⟩) :
    CompatibleLevelBarrier e π next flags EStar regions g W where
  coordinate := R.coordinate.rebase hG hU
  level := R.level
  penalty := R.penalty
  penalty_open := R.penalty_open
  penalty_inside := by simpa only [hU] using R.penalty_inside
  penalty_disjoint := by simpa only [hE] using R.penalty_disjoint
  penalty_avoids := by
    intro x hx
    rw [hfg x]
    exact R.penalty_avoids ⟨x.val, hU ▸ x.property⟩ hx
  zero := R.zero
  one := by simpa only [PhysicalRealCoordinate.rebase, hU] using R.one
  exclusions := R.exclusions
  exclusions_countable := R.exclusions_countable
  prior_flags := R.prior_flags
  weight := R.weight
  weight_finite := R.weight_finite
  weight_support := R.weight_support
  band_bound := by
    intro s hs
    change ENNReal.ofReal (limsup R.coordinate.quotient (𝓝[e.quotientDomain] s) -
      liminf R.coordinate.quotient (𝓝[e.quotientDomain] s)) ≤ R.weight s
    rw [hU]
    exact R.band_bound s (hB ▸ hs)
  compatible := by
    intro n labels
    simpa only [PhysicalRealCoordinate.rebase, hU, hB, hprev] using R.compatible n labels
theorem CompatibleLevelBarrier.controlledSize_rebase
    {d e : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {previous : PriorLevelFamily d.physicalDomain π} {next : PriorLevelFamily e.physicalDomain π}
    {flags EStar : Set Sphere} {regions : ℕ → Set Sphere}
    {f : d.quotientDomain → Sphere} {g : e.quotientDomain → Sphere} {W : Set Sphere}
    (R : CompatibleLevelBarrier d π previous flags EStar regions f W)
    (hG : e.physicalDomain = d.physicalDomain) (hU : e.quotientDomain = d.quotientDomain)
    (hE : e.anchor = d.anchor) (hB : e.dust = d.dust)
    (hprev : ∀ i, next.graph i = previous.graph i)
    (hfg : ∀ x : e.quotientDomain, g x = f ⟨x.val, hU ▸ x.property⟩) :
    (R.rebase hG hU hE hB hprev hfg).controlledSize = R.controlledSize := by
  simp only [CompatibleLevelBarrier.controlledSize, CompatibleLevelBarrier.rebase,
    PhysicalRealCoordinate.rebase, hG]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.PriorFilledSmoothBarrier ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_compatible_smooth_first_arrival_barrier_for_levels
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : IsClosed d.dust) (hTD : IsTotallyDisconnected d.dust)
    (hBU : d.dustᶜ ⊆ d.quotientDomain)
    (hdense : Dense d.quotientDomain) (hinfty : π OnePoint.infty ∉ d.dust)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ d.dust)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (hinf : OnePoint.infty ∈ d.physicalDomain)
    (E EStar : Set Sphere) (hE : IsClosed E) (hEU : E ⊆ d.quotientDomain)
    (hEStar : IsCompact EStar) (hEStarE : EStar ⊆ interior E)
    (hinfE : π OnePoint.infty ∈ interior E)
    (p : Sphere) (hpDust : p ∈ d.dust) (hp : p ≠ π OnePoint.infty)
    {g₀ : ℂ → ℝ≥0∞} (D : ℕ → WeightedCollar d.physicalDomain π d.dust p g₀)
    (hnest : ∀n, closure (D (n+1)).region ⊆ (D n).region)
    (hshrink : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀n ≥ k, closure (D n).region ⊆ V)
    (hED : Disjoint E (closure (D 0).region))
    (f : d.quotientDomain → Sphere) (hf : Continuous f)
    (W₁ W₂ : Set Sphere) (hW₁ : IsClosed W₁) (hW₂ : IsOpen W₂) (hW₁₂ : W₁ ⊆ W₂)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hm₂ : (∑' x, m x ^ 2) ≠ ∞)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    (hunit : ∀(ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) → ρ.val ⊥ ∈ E → ρ.val ⊤ = p →
      (∀t < (⊤ : PathTime), ρ.val t ≠ p) →
      GateRules (fun j => frontier (D j).region)
        (fun _ => Subtype.val '' (f ⁻¹' closure W₂)) ρ.val →
      1 ≤ (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
        preterminalToll ρ.val m)
    (hfiber : ∀x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (previous : PriorLevelFamily d.physicalDomain π)
    (hlevels : ∀i, d.levels i = Prod.swap ⁻¹'
      previous.graph i)
    (hweights : ∀i, (∑'x, d.levelWeights i x ^ 2) ≠ ∞)
    (hN : ∀n labels, (Measure.pi (fun _ : Fin (n + 1) =>
      (volume : Measure UnitAddCircle))) (N n labels) = 0)
    (F : Set Sphere) (hF : MeasurableSet F) (hFB : F ⊆ d.dust)
    (hmF : ∀x ∈ F, m x = 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃(k l : ℕ) (O : Set Sphere) (Q : PhysicalRealCoordinate d π),
      k < l ∧ IsOpen O ∧ closure O ⊆ d.quotientDomain ∧ Disjoint E (closure O) ∧
      (∀x : d.quotientDomain, x.val ∈ closure O → f x ∉ W₁) ∧
      (∀x ∈ EStar, Q.quotient x = 0) ∧
      (∀x ∈ closure (D l).region ∩ d.quotientDomain, Q.quotient x = 1) ∧
      (∀s ∈ d.dust, ENNReal.ofReal (limsup Q.quotient (𝓝[d.quotientDomain] s) -
        liminf Q.quotient (𝓝[d.quotientDomain] s)) ≤ 4 * m s) ∧
      (∀i : Fin 2, eLpNorm (fun y => (fderiv ℝ Q.physical y)
          (if i = 0 then (1, 0) else (0, 1))) 2
          (volume.restrict (FiniteTransfer.realChartDomain d.physicalDomain \
            (fun y : ℝ × ℝ => π (Complex.equivRealProdCLM.symm y : Sphere)) ⁻¹' O)) ≤
        ε + ENNReal.ofReal (4 * (9 * C)) *
          (∫⁻y, g y ^ 2 ∂sphericalArea) ^ (1 / 2 : ℝ)) ∧
      ∀n labels, (volume.prod (Measure.pi (fun _ : Fin (n + 1) =>
        (volume : Measure UnitAddCircle))))
        (freeComponentFailure F (circleBandGraph d.quotientDomain Q.quotient)
          (fun i => previous.graph i) labels) = 0 := by
  obtain ⟨k, O, g₁, u, hO, hOU, hEO, hfO, hg₁, _, hagree, henergy₁,
    hu, huE, huD, hpath, hband⟩ := exists_filled_first_arrival_barrier_potential
      hcoarea hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hdisj hBU
      hdense hinfty hbad ν N E hE hEU p hpDust hp D hnest hshrink hED f hf W₁ W₂
      hW₁ hW₂ hW₁₂ g hg henergy m hm hm₂ w hw hpos hpoint hunit
  have hDk := (D k).isOpen_region hπ hclosed hsurj hr
  obtain ⟨j, hj⟩ := hshrink ((D k).region \ {π OnePoint.infty})
    ((hDk.sdiff isClosed_singleton).mem_nhds ⟨(D k).point_mem_region hsurj hp, hp⟩)
  let l := max j (k + 1)
  have hl : closure (D l).region ⊆ (D k).region \ {π OnePoint.infty} :=
    hj l (le_max_left _ _)
  let T : Set (ℝ × ℝ) := FiniteTransfer.realChartDomain d.physicalDomain \
    (fun y : ℝ × ℝ => π (Complex.equivRealProdCLM.symm y : Sphere)) ⁻¹' O
  let S := euclideanPlaneCoordinates ⁻¹' T
  have hT : MeasurableSet T :=
    (FiniteTransfer.isOpen_realChartDomain hG).measurableSet.diff
      ((hO.preimage (hπ.comp (OnePoint.continuous_coe.comp
        Complex.equivRealProdCLM.symm.continuous))).measurableSet)
  have hS : S ⊆ physicalPlaneDomain d.physicalDomain := fun _ hx => hx.1
  obtain ⟨v, Q, hv, hQ, hzero, hone, hcontract, hnorm⟩ :=
    smooth_barrier_with_anchor_and_terminal d hG hdisj π hπ he hinf hinfty hB ⟨p, hpDust⟩
      E EStar (closure (D l).region) (D k).region hEU hEStar hEStarE hinfE
      isClosed_closure (fun x hx => (hl hx).1) hDk
      (fun hx => (hl hx).2 rfl) ν N u hu huE (fun x hx => huD x (subset_closure hx))
      g₁ hg₁ henergy₁ m hm hpath C hC hderiv S hS hε
  refine ⟨k, l, O, Q, lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _),
    hO, hOU, hEO, hfO, hzero, hone, ?_, ?_, ?_⟩
  · intro s hs
    apply le_trans (ENNReal.ofReal_le_ofReal (sub_le_sub (hcontract s hs
      (by rw [hdense.closure_eq]; trivial)).2 (hcontract s hs
      (by rw [hdense.closure_eq]; trivial)).1)) (hband s hs)
  · intro i
    have hlocal := (hnorm i).1.mono_measure (Measure.restrict_mono_set volume hS)
    rw [physical_coordinate_partial_eLpNorm_on d hG π he v hv Q hQ hT
      (fun _ hx => hx.1) i hlocal]
    refine (hnorm i).2.trans (add_le_add le_rfl ?_)
    exact localized_perturbed_density_eLpNorm_le π O S
      (hT.preimage euclideanPlaneCoordinates.continuous.measurable) (fun _ hx => hx.2)
      g g₁ hg henergy hagree (4 * (9 * C)) (by positivity)
  · intro n labels
    apply smoothed_barrier_compatibility_with_prior_levels hLusin d hU hG hdisj
      π hπ hsurj hfiber (fun y => (he y).symm) hB.isCompact hTD
      (by rintro _ ⟨y, hy, rfl⟩; exact hbad y hy) hBU hdisj
      (by rw [hdense.closure_eq]; exact subset_univ _) hF hFB harcs previous hlevels
      g₁ hg₁ henergy₁ m hm₂ hmF hweights hpoint ν N u hu hpath hband Q
      (fun s hs => hcontract s hs (by rw [hdense.closure_eq]; trivial)) n labels (hN n labels)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PriorBarrierConstruction ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem exists_controlled_compatible_level_barrier
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : IsClosed d.dust) (hTD : IsTotallyDisconnected d.dust)
    (hBU : d.dustᶜ ⊆ d.quotientDomain)
    (hdense : Dense d.quotientDomain) (hinfty : π OnePoint.infty ∉ d.dust)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ d.dust)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (N : ∀n : ℕ, (Fin (n+1) → ℕ) → Set (Fin (n+1) → UnitAddCircle))
    (hinf : OnePoint.infty ∈ d.physicalDomain)
    (EStar : Set Sphere) (hE : IsClosed d.anchor) (hEU : d.anchor ⊆ d.quotientDomain)
    (hEStar : IsCompact EStar) (hEStarE : EStar ⊆ interior d.anchor)
    (hinfE : π OnePoint.infty ∈ interior d.anchor)
    (p : Sphere) (hpDust : p ∈ d.dust) (hp : p ≠ π OnePoint.infty)
    {g₀ : ℂ → ℝ≥0∞} (D : ℕ → WeightedCollar d.physicalDomain π d.dust p g₀)
    (hnest : ∀n, closure (D (n+1)).region ⊆ (D n).region)
    (hshrink : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀n ≥ k, closure (D n).region ⊆ V)
    (hED : Disjoint d.anchor (closure (D 0).region))
    (f : d.quotientDomain → Sphere) (hf : Continuous f)
    (W₁ W₂ : Set Sphere) (hW₁ : IsClosed W₁) (hW₂ : IsOpen W₂) (hW₁₂ : W₁ ⊆ W₂)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻x, g x ^ 2 ∂sphericalArea) < ∞)
    (m : Sphere → ℝ≥0∞) (hm : ∀x ∈ d.quotientDomain, m x = 0)
    (hm₂ : (∑' x, m x ^ 2) ≠ ∞)
    (w : ℝ≥0∞) (hw : w ≠ 0) (hpos : ∀z ∈ d.physicalDomain, w ≤ g z)
    (hpoint : ∀i z, volume {t | (t, z) ∈ d.levels i} ≤ d.levelWeights i z)
    (hunit : ∀(ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot),
      AllowedTaggedPath d ν N (ρ.val, θ) → ρ.val ⊥ ∈ d.anchor → ρ.val ⊤ = p →
      (∀t < (⊤ : PathTime), ρ.val t ≠ p) →
      GateRules (fun j => frontier (D j).region)
        (fun _ => Subtype.val '' (f ⁻¹' closure W₂)) ρ.val →
      1 ≤ (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
        preterminalToll ρ.val m)
    (hfiber : ∀x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (previous : PriorLevelFamily d.physicalDomain π)
    (hlevels : ∀i, d.levels i = Prod.swap ⁻¹'
      previous.graph i)
    (hweights : ∀i, (∑'x, d.levelWeights i x ^ 2) ≠ ∞)
    (hN : ∀n labels, (Measure.pi (fun _ : Fin (n + 1) =>
      (volume : Measure UnitAddCircle))) (N n labels) = 0)
    (flags : Set Sphere) (hflags : flags.Countable)
    (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    {ε : ℝ≥0∞} (hε : 0 < ε) (hεfin : ε ≠ ∞) :
    ∃ R : CompatibleLevelBarrier d π previous flags EStar (fun j => (D j).region) f W₁,
      R.controlledSize ≤ 2 * (ε + ENNReal.ofReal (4 * (9 * C)) *
        squareIntegralNorm sphericalArea g) + 4 * countingSquareNorm m := by
  let exceptions := flags ∪ support m
  have hcount : exceptions.Countable := hflags.union (countable_square_toll_support hm₂)
  let F := d.dust \ exceptions
  have hF : MeasurableSet F := hB.measurableSet.diff hcount.measurableSet
  have hmF : ∀x ∈ F, m x = 0 := by
    intro x hx
    by_contra hz
    exact hx.2 (Or.inr hz)
  obtain ⟨_, l, O, Q, _, hO, hOU, hEO, hfO, hzero, hone, hband, hnorm, hcompat⟩ :=
    exists_compatible_smooth_first_arrival_barrier_for_levels hcoarea hLusin hsard hsch
      d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hBU hdense hinfty hbad ν N hinf
      d.anchor EStar hE hEU hEStar hEStarE hinfE p hpDust hp D hnest hshrink hED
      f hf W₁ W₂ hW₁ hW₂ hW₁₂ g hg henergy m hm hm₂ w hw hpos hpoint hunit
      hfiber harcs previous hlevels hweights hN F hF inter_subset_left hmF C hC hderiv hε
  have hweight : (∑'s, (4 * m s) ^ 2) < ∞ := by
    simp_rw [mul_pow]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by norm_num) hm₂.lt_top
  let R : CompatibleLevelBarrier d π previous flags EStar (fun j => (D j).region) f W₁ := {
    coordinate := Q
    level := l
    penalty := O
    penalty_open := hO
    penalty_inside := hOU
    penalty_disjoint := hEO
    penalty_avoids := hfO
    zero := hzero
    one := hone
    exclusions := exceptions
    exclusions_countable := hcount
    prior_flags := subset_union_left
    weight := fun s => 4 * m s
    weight_finite := hweight
    weight_support := fun s hs => Or.inr (fun hz => hs (by
      change 4 * m s = 0
      rw [hz, mul_zero]))
    band_bound := hband
    compatible := hcompat }
  refine ⟨R, ?_⟩
  have hA : ε + ENNReal.ofReal (4 * (9 * C)) * squareIntegralNorm sphericalArea g ≠ ∞ := by
    apply ENNReal.add_ne_top.mpr
    refine ⟨hεfin, ENNReal.mul_ne_top (ENNReal.ofReal_ne_top) ?_⟩
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) henergy.ne
  have hR := R.controlledSize_le_of_partial_bounds hA hnorm
  simpa only [R, countingSquareNorm_mul] using hR
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PriorBarrierTrialMetric ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem trial_metric_norm_lower_bound_for_levels
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : IsClosed d.dust) (hTD : IsTotallyDisconnected d.dust)
    (hBU : d.dustᶜ ⊆ d.quotientDomain)
    (hdense : Dense d.quotientDomain) (hinfty : π OnePoint.infty ∉ d.dust)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ d.dust)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (hinf : OnePoint.infty ∈ d.physicalDomain)
    (EStar : Set Sphere) (hE : IsClosed d.anchor) (hEU : d.anchor ⊆ d.quotientDomain)
    (hEStar : IsCompact EStar) (hEStarE : EStar ⊆ interior d.anchor)
    (hinfE : π OnePoint.infty ∈ interior d.anchor)
    (p : Sphere) (hpDust : p ∈ d.dust) (hp : p ≠ π OnePoint.infty)
    {g₀ : ℂ → ℝ≥0∞} (D : ℕ → WeightedCollar d.physicalDomain π d.dust p g₀)
    (hnest : ∀n, closure (D (n+1)).region ⊆ (D n).region)
    (hshrink : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀n ≥ k, closure (D n).region ⊆ V)
    (hED : Disjoint d.anchor (closure (D 0).region))
    (f : d.quotientDomain → Sphere) (hf : Continuous f)
    (W₁ W₂ : Set Sphere) (hW₁ : IsClosed W₁) (hW₂ : IsOpen W₂) (hW₁₂ : W₁ ⊆ W₂)
    (hfiber : ∀x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (previous : PriorLevelFamily d.physicalDomain π)
    (hlevels : ∀i, d.levels i = Prod.swap ⁻¹'
      previous.graph i)
    (hweights : ∀i, (∑'x, d.levelWeights i x ^ 2) ≠ ∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    (flags : Set Sphere) (hflags : flags.Countable)
    (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    (htarget : d.target = p)
    (hcontours : d.gateContours = fun j => frontier (D j).region)
    (hgates : d.gateSets = fun _ => Subtype.val '' (f ⁻¹' closure W₂))
    {A : Type*} [TopologicalSpace A] [Countable A] [MeasurableSpace A] [BorelSpace A]
    (a : A → Sphere) (ha : Injective a) (haB : range a ⊆ d.dust)
    (c : A → ℝ≥0∞) (hc : (∑'s, c s ^ 2) < ∞)
    (ω : TupleType → ℝ≥0∞) (hω : ∀i, ω i ≠ 0)
    (h : PathCostSpace Sphere A → ℝ≥0∞) (hh : Measurable h)
    (heh : (∫⁻z, h z ^ 2 ∂pathCostReference sphericalArea c (tupleReference ω)) < ∞)
    (hadm : CostAdmissible d a c ν h)
    (β : ℝ≥0∞)
    (hno : ∀R : CompatibleLevelBarrier d π previous flags EStar (fun j => (D j).region) f W₁,
      β ≤ R.controlledSize) :
    β ≤ 2 * barrierConstructionConstant C *
      squareIntegralNorm (pathCostReference sphericalArea c (tupleReference ω)) h := by
  let K := barrierConstructionConstant C
  have hK : K ≠ ∞ := barrierConstructionConstant_ne_top C
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hpos : 0 < (ε : ℝ≥0∞) := ENNReal.coe_pos.mpr hε
  have hKadd : 2 + K ≠ ∞ := ENNReal.add_ne_top.mpr ⟨by norm_num, hK⟩
  obtain ⟨η, hη, hηsmall⟩ := ENNReal.exists_nnreal_pos_mul_lt hKadd hpos.ne'
  obtain ⟨δ, g, m, hδ, hg, hpositive, hge, hme, hmoff, hsize, hcost⟩ :=
    exists_perturbed_barrier_data d a ha c hc ν (tupleReference ω) h hh hadm heh
      (ENNReal.coe_pos.mpr hη) ENNReal.coe_ne_top
  let N := tupleInfiniteExclusions (h ∘ costTuple)
  have hN (n : ℕ) (labels : Fin (n + 1) → ℕ) :
      (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure UnitAddCircle))) (N n labels) = 0 :=
    null_tupleExclusions_of_reference_energy sphericalArea c ω hω h hh heh n labels
  have hm : ∀x ∈ d.quotientDomain, m x = 0 := by
    intro x hx
    apply hmoff
    intro hxa
    exact Set.disjoint_left.mp hdisj hx (haB hxa)
  have hunit (ρ : FinitePhysicalPath d.domainEquiv d.basePoint) (θ : ℕ → TagSlot)
      (hallowed : AllowedTaggedPath d ν N (ρ.val, θ)) (hstart : ρ.val ⊥ ∈ d.anchor)
      (hend : ρ.val ⊤ = p) (hfirst : ∀t < (⊤ : PathTime), ρ.val t ≠ p)
      (hgate : GateRules (fun j => frontier (D j).region)
        (fun _ => Subtype.val '' (f ⁻¹' closure W₂)) ρ.val) :
      1 ≤ (∫⁻y, g y ∂dyadicPhysicalOccupation d.domainEquiv d.basePoint ρ) +
        preterminalToll ρ.val m := by
    apply hcost ρ θ
    refine ⟨hallowed, ⟨hstart, ?_⟩, ?_⟩
    · rw [htarget]
      exact ⟨hend, hfirst⟩
    · simpa only [hcontours, hgates] using hgate
  obtain ⟨R, hR⟩ := exists_controlled_compatible_level_barrier
    hcoarea hLusin hsard hsch d hU hG hdisj π hπ hclosed hsurj hr he
    hB hTD hBU hdense hinfty hbad ν N hinf EStar hE hEU hEStar hEStarE hinfE
    p hpDust hp D hnest hshrink hED f hf W₁ W₂ hW₁ hW₂ hW₁₂ g hg hge m hm hme.ne
    (δ : ℝ≥0∞) (ENNReal.coe_pos.mpr hδ).ne' (fun y _ => hpositive y) hpoint hunit
    hfiber harcs previous hlevels hweights hN flags hflags C hC hderiv
    (ENNReal.coe_pos.mpr hη) ENNReal.coe_ne_top
  refine (hno R).trans (hR.trans ?_)
  calc
    2 * (↑η + ENNReal.ofReal (4 * (9 * C)) * squareIntegralNorm sphericalArea g) +
        4 * countingSquareNorm m =
      2 * ↑η + (2 * ENNReal.ofReal (4 * (9 * C))) * squareIntegralNorm sphericalArea g +
        4 * countingSquareNorm m := by ring
    _ ≤ 2 * ↑η + K * squareIntegralNorm sphericalArea g + K * countingSquareNorm m := by
      exact add_le_add
        (add_le_add le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
        (mul_le_mul' (le_max_right _ _) le_rfl)
    _ = 2 * ↑η + K * (squareIntegralNorm sphericalArea g + countingSquareNorm m) := by ring
    _ ≤ 2 * ↑η + K * (2 * squareIntegralNorm
        (pathCostReference sphericalArea c (tupleReference ω)) h + ↑η) :=
      add_le_add le_rfl (mul_le_mul' le_rfl hsize)
    _ = 2 * K * squareIntegralNorm (pathCostReference sphericalArea c (tupleReference ω)) h +
        ↑η * (2 + K) := by ring
    _ ≤ _ := add_le_add le_rfl hηsmall.le
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.PriorBarrierModulus ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem barrier_modulus_lower_bound_for_levels
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : IsClosed d.dust) (hTD : IsTotallyDisconnected d.dust)
    (hBU : d.dustᶜ ⊆ d.quotientDomain)
    (hdense : Dense d.quotientDomain) (hinfty : π OnePoint.infty ∉ d.dust)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ d.dust)
    (ν : Measure Sphere) [NullSingletonClass ν]
    (hinf : OnePoint.infty ∈ d.physicalDomain)
    (EStar : Set Sphere) (hE : IsClosed d.anchor) (hEU : d.anchor ⊆ d.quotientDomain)
    (hEStar : IsCompact EStar) (hEStarE : EStar ⊆ interior d.anchor)
    (hinfE : π OnePoint.infty ∈ interior d.anchor)
    (p : Sphere) (hpDust : p ∈ d.dust) (hp : p ≠ π OnePoint.infty)
    {g₀ : ℂ → ℝ≥0∞} (D : ℕ → WeightedCollar d.physicalDomain π d.dust p g₀)
    (hnest : ∀n, closure (D (n+1)).region ⊆ (D n).region)
    (hshrink : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀n ≥ k, closure (D n).region ⊆ V)
    (hED : Disjoint d.anchor (closure (D 0).region))
    (f : d.quotientDomain → Sphere) (hf : Continuous f)
    (W₁ W₂ : Set Sphere) (hW₁ : IsClosed W₁) (hW₂ : IsOpen W₂) (hW₁₂ : W₁ ⊆ W₂)
    (hfiber : ∀x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (previous : PriorLevelFamily d.physicalDomain π)
    (hlevels : ∀i, d.levels i = Prod.swap ⁻¹'
      previous.graph i)
    (hweights : ∀i, (∑'x, d.levelWeights i x ^ 2) ≠ ∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    (flags : Set Sphere) (hflags : flags.Countable)
    (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    (htarget : d.target = p)
    (hcontours : d.gateContours = fun j => frontier (D j).region)
    (hgates : d.gateSets = fun _ => Subtype.val '' (f ⁻¹' closure W₂))
    {A : Type*} [TopologicalSpace A] [Countable A] [MeasurableSpace A] [BorelSpace A]
    (a : A → Sphere) (ha : Injective a) (haB : range a ⊆ d.dust)
    (c : A → ℝ≥0∞) (hc : (∑'s, c s ^ 2) < ∞)
    (ω : TupleType → ℝ≥0∞) (hω : ∀i, ω i ≠ 0)
    [PolishSpace A] [StandardBorelSpace (ConstrainedCostCode d a c ν)]
    (β : ℝ≥0∞)
    (hno : ∀R : CompatibleLevelBarrier d π previous flags EStar (fun j => (D j).region) f W₁,
      β ≤ R.controlledSize) :
    (β / (2 * barrierConstructionConstant C)) ^ 2 ≤
      measureFamilyModulus (ConstrainedCostCode d a c ν) (PathCostSpace Sphere A)
        (pathCostReference sphericalArea c (tupleReference ω)) (constrainedCodeMeasure d a c ν) := by
  apply le_modulus_of_admissible_norm_bound
  intro h hh hadm
  by_cases heh : (∫⁻z, h z ^ 2 ∂pathCostReference sphericalArea c (tupleReference ω)) < ∞
  · apply ENNReal.div_le_of_le_mul'
    exact trial_metric_norm_lower_bound_for_levels hcoarea hLusin hsard hsch d hU hG hdisj
      π hπ hclosed hsurj hr he hB hTD hBU hdense hinfty hbad ν hinf EStar hE hEU hEStar hEStarE
      hinfE p hpDust hp D hnest hshrink hED f hf W₁ W₂ hW₁ hW₂ hW₁₂ hfiber harcs previous
      hlevels hweights hpoint flags hflags C hC hderiv htarget hcontours hgates a ha haB c hc ω hω
      h hh heh ((costAdmissible_iff_constrained d a c ν h).mpr hadm) β hno
  · have ht : (∫⁻z, h z ^ 2 ∂pathCostReference sphericalArea c (tupleReference ω)) = ∞ :=
      top_unique (not_lt.mp heh)
    simp [squareIntegralNorm, ht]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PriorBarrierCodeLaw ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem code_law_of_no_small_compatible_level_barrier
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : IsClosed d.dust) (hTD : IsTotallyDisconnected d.dust)
    (hBU : d.dustᶜ ⊆ d.quotientDomain)
    (hdense : Dense d.quotientDomain) (hinfty : π OnePoint.infty ∉ d.dust)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ d.dust)
    (ν : Measure Sphere) [IsFiniteMeasure ν] [NullSingletonClass ν]
    (hinf : OnePoint.infty ∈ d.physicalDomain)
    (EStar : Set Sphere) (hE : IsClosed d.anchor) (hEU : d.anchor ⊆ d.quotientDomain)
    (hEStar : IsCompact EStar) (hEStarE : EStar ⊆ interior d.anchor)
    (hinfE : π OnePoint.infty ∈ interior d.anchor)
    (p : Sphere) (hpDust : p ∈ d.dust) (hp : p ≠ π OnePoint.infty)
    {g₀ : ℂ → ℝ≥0∞} (D : ℕ → WeightedCollar d.physicalDomain π d.dust p g₀)
    (hnest : ∀n, closure (D (n+1)).region ⊆ (D n).region)
    (hshrink : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀n ≥ k, closure (D n).region ⊆ V)
    (hED : Disjoint d.anchor (closure (D 0).region))
    (f : d.quotientDomain → Sphere) (hf : Continuous f)
    (W₁ W₂ : Set Sphere) (hW₁ : IsClosed W₁) (hW₂ : IsOpen W₂) (hW₁₂ : W₁ ⊆ W₂)
    (hfiber : ∀x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (previous : PriorLevelFamily d.physicalDomain π)
    (hlevels : ∀i, d.levels i = Prod.swap ⁻¹'
      previous.graph i)
    (hweights : ∀i, (∑'x, d.levelWeights i x ^ 2) ≠ ∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    (flags : Set Sphere) (hflags : flags.Countable)
    (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    (htarget : d.target = p)
    (hcontours : d.gateContours = fun j => frontier (D j).region)
    (hgates : d.gateSets = fun _ => Subtype.val '' (f ⁻¹' closure W₂))
    {A : Type*} [TopologicalSpace A] [Countable A] [MeasurableSpace A] [BorelSpace A]
    (a : A → Sphere) (ha : Injective a) (haB : range a ⊆ d.dust)
    (c : A → ℝ≥0∞) (hc : (∑'s, c s ^ 2) < ∞)
    (ω : TupleType → ℝ≥0∞) (hω : ∀i, ω i ≠ 0)
    [PolishSpace A] [StandardBorelSpace (ConstrainedCostCode d a c ν)]
    (β : ℝ≥0∞)
    (hno : ∀R : CompatibleLevelBarrier d π previous flags EStar (fun j => (D j).region) f W₁,
      β ≤ R.controlledSize)
    (hωsum : (∑'i, ω i) < ∞)
    (hdual : MeasureImageDuality (ConstrainedCostCode d a c ν) (PathCostSpace Sphere A))
    (hlift : MeasurePlanLifting (ConstrainedCostCode d a c ν) (PathCostSpace Sphere A))
    (r : ℝ≥0) (hrpos : 0 < r)
    (hrbound : (r : ℝ≥0∞) < (β / (2 * barrierConstructionConstant C)) ^ 2) :
    ∃(P : ProbabilityMeasure (BasePathCode d)) (q : PathCostSpace Sphere A → ℝ≥0∞),
      Measurable q ∧
      meanCodeCost d a c P = (pathCostReference sphericalArea c (tupleReference ω)).withDensity q ∧
      (∫⁻z, q z ^ 2 ∂pathCostReference sphericalArea c (tupleReference ω)) ≤ (r : ℝ≥0∞)⁻¹ ∧
      (∀ᵐ Γ ∂(P : Measure (BasePathCode d)), pathCostMeasure d a c Γ univ < ∞) ∧
      (∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ν (residualImage d.dust Γ.val) = 0) := by
  let : IsFiniteMeasure (tupleReference ω) := finite_tupleReference hωsum
  have hmod := hrbound.trans_le (barrier_modulus_lower_bound_for_levels hcoarea hLusin hsard hsch
    d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hBU hdense hinfty hbad ν hinf
    EStar hE hEU hEStar hEStarE hinfE p hpDust hp D hnest hshrink hED f hf W₁ W₂
    hW₁ hW₂ hW₁₂ hfiber harcs previous hlevels hweights hpoint flags hflags C hC hderiv
    htarget hcontours hgates a ha haB c hc ω hω β hno)
  exact positive_modulus_code_law d hU hB a c ν sphericalArea (tupleReference ω)
    hc hdual hlift r hrpos hmod
theorem prescribed_countable_law_of_no_small_level_barrier
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : IsClosed d.dust) (hTD : IsTotallyDisconnected d.dust)
    (hBU : d.dustᶜ ⊆ d.quotientDomain)
    (hdense : Dense d.quotientDomain) (hinfty : π OnePoint.infty ∉ d.dust)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ d.dust)
    (ν : Measure Sphere) [IsFiniteMeasure ν] [NullSingletonClass ν]
    (hinf : OnePoint.infty ∈ d.physicalDomain)
    (EStar : Set Sphere) (hE : IsClosed d.anchor) (hEU : d.anchor ⊆ d.quotientDomain)
    (hEStar : IsCompact EStar) (hEStarE : EStar ⊆ interior d.anchor)
    (hinfE : π OnePoint.infty ∈ interior d.anchor)
    (p : Sphere) (hpDust : p ∈ d.dust) (hp : p ≠ π OnePoint.infty)
    {g₀ : ℂ → ℝ≥0∞} (D : ℕ → WeightedCollar d.physicalDomain π d.dust p g₀)
    (hnest : ∀n, closure (D (n+1)).region ⊆ (D n).region)
    (hshrink : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀n ≥ k, closure (D n).region ⊆ V)
    (hED : Disjoint d.anchor (closure (D 0).region))
    (f : d.quotientDomain → Sphere) (hf : Continuous f)
    (W₁ W₂ : Set Sphere) (hW₁ : IsClosed W₁) (hW₂ : IsOpen W₂) (hW₁₂ : W₁ ⊆ W₂)
    (hfiber : ∀x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (previous : PriorLevelFamily d.physicalDomain π)
    (hlevels : ∀i, d.levels i = Prod.swap ⁻¹'
      previous.graph i)
    (hweights : ∀i, (∑'x, d.levelWeights i x ^ 2) ≠ ∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    (flags : Set Sphere) (hflags : flags.Countable)
    (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    (htarget : d.target = p)
    (hcontours : d.gateContours = fun j => frontier (D j).region)
    (hgates : d.gateSets = fun _ => Subtype.val '' (f ⁻¹' closure W₂))
    {A : Type*} [TopologicalSpace A] [Countable A] [MeasurableSpace A] [BorelSpace A]
    (a : A → Sphere) (ha : Injective a) (haB : range a ⊆ d.dust)
    (c : A → ℝ≥0∞) (hc : (∑'s, c s ^ 2) < ∞)
    (ω : TupleType → ℝ≥0∞) (hω : ∀i, ω i ≠ 0)
    [PolishSpace A] [StandardBorelSpace (ConstrainedCostCode d a c ν)]
    (β : ℝ≥0∞)
    (hno : ∀R : CompatibleLevelBarrier d π previous flags EStar (fun j => (D j).region) f W₁,
      β ≤ R.controlledSize)
    (hωsum : (∑'i, ω i) < ∞)
    (hdual : MeasureImageDuality (ConstrainedCostCode d a c ν) (PathCostSpace Sphere A))
    (hlift : MeasurePlanLifting (ConstrainedCostCode d a c ν) (PathCostSpace Sphere A))
    (r : ℝ≥0) (hrpos : 0 < r)
    (hrbound : (r : ℝ≥0∞) < (β / (2 * barrierConstructionConstant C)) ^ 2)
    (hc0 : ∀s, c s ≠ 0) (hct : ∀s, c s ≠ ∞)
    (hν : ν d.dustᶜ = 0)
    (hunique : ∀x ∈ d.dust \ flags, ∀i t u,
      (t, x) ∈ d.levels i → (u, x) ∈ d.levels i → t = u) :
    ∃(P : ProbabilityMeasure (BasePathCode d)) (g : Sphere → ℝ≥0∞) (q : LevelTuple → ℝ≥0∞),
      Measurable g ∧ Measurable q ∧
      meanCodeOccupation d P = sphericalArea.withDensity g ∧
      (∫⁻y, g y ^ 2 ∂sphericalArea) ≤ (r : ℝ≥0∞)⁻¹ ∧
      countingSquareNorm (fun s => meanVisitCount (codePathLaw d P) (a s)) ≤
        (r : ℝ≥0∞)⁻¹ ^ (1 / 2 : ℝ) + 1 ∧
      meanCodeTuple d P = (tupleReference ω).withDensity q ∧
      (∫⁻t, q t ^ 2 ∂tupleReference ω) ≤ (r : ℝ≥0∞)⁻¹ ∧
      (∀k, slotLaw d P k ≪ tupleReference ω) ∧
      (∫⁻x, pathHitProbability (codePathLaw d P) x ∂ν) = 0 ∧
      (∀ᵐ Γ ∂(P : Measure (BasePathCode d)), ν (residualImage d.dust Γ.val) = 0) := by
  have hmod := hrbound.trans_le (barrier_modulus_lower_bound_for_levels hcoarea hLusin hsard hsch
    d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hBU hdense hinfty hbad ν hinf
    EStar hE hEU hEStar hEStarE hinfE p hpDust hp D hnest hshrink hED f hf W₁ W₂
    hW₁ hW₂ hW₁₂ hfiber harcs previous hlevels hweights hpoint flags hflags C hC hderiv
    htarget hcontours hgates a ha haB c hc ω hω β hno)
  have hH (i : ℕ) : IsClosed (d.levels i) := by
    rw [hlevels]
    exact (previous.closed i).preimage continuous_swap
  exact prescribed_countable_law_of_positive_modulus d hU hB hH a ha c hc0 hct hc ν
    flags hflags hν hunique sphericalArea ω hωsum hdual hlift r hrpos hmod
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PriorPositiveBarrierLaw ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem positive_code_law_of_no_small_level_barrier
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability) (hsard : SmoothPlanarSard)
    (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : IsClosed d.dust) (hTD : IsTotallyDisconnected d.dust)
    (hBU : d.dustᶜ ⊆ d.quotientDomain)
    (hdense : Dense d.quotientDomain) (hinfty : π OnePoint.infty ∉ d.dust)
    (hbad : ∀x ∈ d.physicalDomainᶜ, π x ∈ d.dust)
    (hinf : OnePoint.infty ∈ d.physicalDomain)
    (EStar : Set Sphere) (hEStar_anchor : IsClosed d.anchor) (hEU : d.anchor ⊆ d.quotientDomain)
    (hEStar : IsCompact EStar) (hEStarE : EStar ⊆ interior d.anchor)
    (hinfE : π OnePoint.infty ∈ interior d.anchor)
    (p : Sphere) (hpDust : p ∈ d.dust) (hp : p ≠ π OnePoint.infty)
    {g₀ : ℂ → ℝ≥0∞} (D : ℕ → WeightedCollar d.physicalDomain π d.dust p g₀)
    (hnest : ∀n, closure (D (n+1)).region ⊆ (D n).region)
    (hshrink : ∀V ∈ 𝓝 p, ∃k : ℕ, ∀n ≥ k, closure (D n).region ⊆ V)
    (hED : Disjoint d.anchor (closure (D 0).region))
    (f : d.quotientDomain → Sphere) (hf : Continuous f)
    (W₁ W₂ : Set Sphere) (hW₁ : IsClosed W₁) (hW₂ : IsOpen W₂) (hW₁₂ : W₁ ⊆ W₂)
    (hfiber : ∀x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (previous : PriorLevelFamily d.physicalDomain π)
    (hlevels : ∀i, d.levels i = Prod.swap ⁻¹'
      previous.graph i)
    (hweights : ∀i, (∑'x, d.levelWeights i x ^ 2) ≠ ∞)
    (hpoint : ∀i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    (flags : Set Sphere) (hflags : flags.Countable)
    (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    (htarget : d.target = p)
    (hcontours : d.gateContours = fun j => frontier (D j).region)
    (hgates : d.gateSets = fun _ => Subtype.val '' (f ⁻¹' closure W₂))
    {S : Type*} [Countable S] (a : S → Sphere) (ha : Injective a)
    (haB : range a ⊆ d.dust)
    [StandardBorelSpace (BasePathCode d)]
    (hstandard : StandardBorelProbabilityLaws (BasePathCode d))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (ω : TupleType → ℝ≥0∞) (hω : ∀ i, ω i ≠ 0) (hωsum : (∑' i, ω i) < ∞)
    (β : ℝ≥0∞)
    (hno : ∀ R : CompatibleLevelBarrier d π previous flags EStar (fun j => (D j).region) f W₁,
      β ≤ R.controlledSize)
    (hdual : ∀ (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode d b c ν)],
      MeasureImageDuality (ConstrainedCostCode d b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode d b c ν)],
      MeasurePlanLifting (ConstrainedCostCode d b c ν) (PathCostSpace Sphere I))
    (r : ℝ≥0) (hrpos : 0 < r)
    (hrbound : (r : ℝ≥0∞) < (β / (2 * barrierConstructionConstant C)) ^ 2)
    (hunique : ∀ x ∈ d.dust \ flags, ∀ i t u,
      (t, x) ∈ d.levels i → (u, x) ∈ d.levels i → t = u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P, CodeLawCandidate d a sphericalArea (tupleReference ω)
        (densityMassBound sphericalArea (r : ℝ≥0∞)⁻¹)
        (densityMassBound (tupleReference ω) (r : ℝ≥0∞)⁻¹)
        (r : ℝ≥0∞)⁻¹ (((r : ℝ≥0∞)⁻¹ ^ (1 / 2 : ℝ) + 1) ^ 2) P ∧
      (∀ F : Finset d.dust,
        ∑ x ∈ F, pathHitReal (codePathLaw d P) x.val ^ 2 ≤
          (((r : ℝ≥0∞)⁻¹ ^ (1 / 2 : ℝ) + 1).toReal + ε) ^ 2) ∧
      {x : Sphere | x ∈ d.dust ∧
        0 < pathHitProbability (codePathLaw d P) x}.Countable := by
  let : IsFiniteMeasure (tupleReference ω) := finite_tupleReference hωsum
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hrpos.ne'
  have hE : (r : ℝ≥0∞)⁻¹ < ∞ := ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hr0)
  let K : ℝ≥0∞ := (r : ℝ≥0∞)⁻¹ ^ (1 / 2 : ℝ) + 1
  have hKt : K ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) hE.ne, by simp⟩
  have hKr : ENNReal.ofReal K.toReal = K := ENNReal.ofReal_toReal hKt
  suffices hs : ∃ P, CodeLawCandidate d a sphericalArea (tupleReference ω)
      (densityMassBound sphericalArea (r : ℝ≥0∞)⁻¹)
      (densityMassBound (tupleReference ω) (r : ℝ≥0∞)⁻¹)
      (r : ℝ≥0∞)⁻¹ ((ENNReal.ofReal K.toReal) ^ 2) P ∧
      (∀ F : Finset d.dust,
        ∑ x ∈ F, pathHitReal (codePathLaw d P) x.val ^ 2 ≤ (K.toReal + ε) ^ 2) ∧
      {x : Sphere | x ∈ d.dust ∧
        0 < pathHitProbability (codePathLaw d P) x}.Countable by
    simpa only [hKr] using hs
  apply positive_code_law_of_countable_extraction d hU hB hstandard hpath a ha haB
    sphericalArea (tupleReference ω) (r : ℝ≥0∞)⁻¹ hE ENNReal.toReal_nonneg _ hε
  intro I hI b hb hbB ν hν hn hνB
  let : PolishSpace I := hI.polishSpace
  let : IsFiniteMeasure ν := hν
  let : NullSingletonClass ν := hn
  obtain ⟨c, hc0, hct, _, hc⟩ := exists_positive_finite_square_weights I
  let : StandardBorelSpace (FiniteCostCode d b c) := standardBorel_finiteCostCode d hU b c
  let : StandardBorelSpace (ConstrainedCostCode d b c ν) :=
    standardBorel_constrainedCostCode d b c ν hB
  obtain ⟨P, g, q, hg, hq, hocc, hgE, hv, htuple, hqE, _, hhit, _⟩ :=
    prescribed_countable_law_of_no_small_level_barrier hcoarea hLusin hsard hsch
      d hU hG hdisj π hπ hclosed hsurj hr he hB hTD hBU hdense hinfty hbad ν hinf
      EStar hEStar_anchor hEU hEStar hEStarE hinfE p hpDust hp D hnest hshrink hED
      f hf W₁ W₂ hW₁ hW₂ hW₁₂ hfiber harcs previous hlevels hweights hpoint flags hflags
      C hC hderiv htarget hcontours hgates b hb hbB c hc ω hω β hno hωsum
      (hdual I b c ν) (hlift I b c ν) r hrpos hrbound hc0 hct hνB hunique
  refine ⟨P, g, q, hg, hq, hocc, hgE, ?_, htuple, hqE, hhit⟩
  rw [hKr]
  exact hv
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.PhysicalLawRebasing ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {G : Set Y} {U : Set X}
 theorem physicalDomainLength_basePoint (e : G ≃ₜ U) (y₁ y₂ : Y)
    (γ : C(PathTime, X)) : physicalDomainLength e y₁ γ = physicalDomainLength e y₂ γ := by
  unfold physicalDomainLength physicalStageLength
  congr 1
  funext n
  apply Finset.sum_congr rfl
  intro i _
  unfold physicalDyadicLength physicalDyadicPath totalPhysicalSubpath
  split_ifs
  · rfl
  · have hz (y : Y) : eVariationOn (ContinuousMap.const PathTime y) univ = 0 := by
      apply (eVariationOn.eq_zero_iff _).mpr
      intro _ _ _ _
      exact edist_self y
    rw [hz, hz]
variable [MeasurableSpace Y] [BorelSpace Y]
 theorem physicalStageOccupation_basePoint (e : G ≃ₜ U) (y₁ y₂ : Y)
    (n : ℕ) (γ : C(PathTime, X)) :
    physicalStageOccupation e y₁ n γ = physicalStageOccupation e y₂ n γ := by
  unfold physicalStageOccupation
  apply Finset.sum_congr rfl
  intro i _
  unfold physicalDyadicPath totalPhysicalSubpath
  split_ifs
  · rfl
  · simp only [rectifiableOccupationCode_const]
 theorem physicalOccupationCode_basePoint (e : G ≃ₜ U) (y₁ y₂ : Y)
    (γ : C(PathTime, X)) : physicalOccupationCode e y₁ γ = physicalOccupationCode e y₂ γ := by
  have hlen := physicalDomainLength_basePoint e y₁ y₂ γ
  unfold physicalOccupationCode
  split_ifs with h₁ h₂ h₂
  · apply Measure.ext
    intro s hs
    rw [dyadicPhysicalOccupation_apply _ _ _ hs, dyadicPhysicalOccupation_apply _ _ _ hs]
    simp only [physicalStageOccupation_basePoint e y₁ y₂]
  · exact (h₂ (hlen ▸ h₁)).elim
  · exact (h₁ (hlen.symm ▸ h₂)).elim
  · rfl
 omit [MeasurableSpace Y] [BorelSpace Y] in
 theorem domainEquiv_eq_of_projection {G₁ G₂ : Set Y} {U₁ U₂ : Set X}
    (e₁ : G₁ ≃ₜ U₁) (e₂ : G₂ ≃ₜ U₂) (hG : G₁ = G₂) (hU : U₁ = U₂)
    (π : Y → X) (he₁ : ∀ x : G₁, (e₁ x).val = π x.val)
    (he₂ : ∀ x : G₂, (e₂ x).val = π x.val) :
    HEq e₁ e₂ := by
  subst G₂
  subst U₂
  apply heq_of_eq
  ext x
  exact (he₁ x).trans (he₂ x).symm
 omit [MeasurableSpace Y] [BorelSpace Y] in
 theorem physicalDomainLength_congr_projection {G₁ G₂ : Set Y} {U₁ U₂ : Set X}
    (e₁ : G₁ ≃ₜ U₁) (e₂ : G₂ ≃ₜ U₂) (hG : G₁ = G₂) (hU : U₁ = U₂)
    (π : Y → X) (he₁ : ∀ x : G₁, (e₁ x).val = π x.val)
    (he₂ : ∀ x : G₂, (e₂ x).val = π x.val) (y₁ y₂ : Y) (γ : C(PathTime, X)) :
    physicalDomainLength e₁ y₁ γ = physicalDomainLength e₂ y₂ γ := by
  have he := domainEquiv_eq_of_projection e₁ e₂ hG hU π he₁ he₂
  subst G₂
  subst U₂
  cases eq_of_heq he
  exact physicalDomainLength_basePoint e₁ y₁ y₂ γ
 theorem physicalOccupationCode_congr_projection {G₁ G₂ : Set Y} {U₁ U₂ : Set X}
    (e₁ : G₁ ≃ₜ U₁) (e₂ : G₂ ≃ₜ U₂) (hG : G₁ = G₂) (hU : U₁ = U₂)
    (π : Y → X) (he₁ : ∀ x : G₁, (e₁ x).val = π x.val)
    (he₂ : ∀ x : G₂, (e₂ x).val = π x.val) (y₁ y₂ : Y) (γ : C(PathTime, X)) :
    physicalOccupationCode e₁ y₁ γ = physicalOccupationCode e₂ y₂ γ := by
  have he := domainEquiv_eq_of_projection e₁ e₂ hG hU π he₁ he₂
  subst G₂
  subst U₂
  cases eq_of_heq he
  exact physicalOccupationCode_basePoint e₁ y₁ y₂ γ
variable [MeasurableSpace C(PathTime, X)]
 theorem meanPhysicalOccupation_congr_projection {G₁ G₂ : Set Y} {U₁ U₂ : Set X}
    (e₁ : G₁ ≃ₜ U₁) (e₂ : G₂ ≃ₜ U₂) (hG : G₁ = G₂) (hU : U₁ = U₂)
    (π : Y → X) (he₁ : ∀ x : G₁, (e₁ x).val = π x.val)
    (he₂ : ∀ x : G₂, (e₂ x).val = π x.val) (y₁ y₂ : Y)
    (μ : ProbabilityMeasure C(PathTime, X)) :
    meanPhysicalOccupation e₁ y₁ μ = meanPhysicalOccupation e₂ y₂ μ := by
  unfold meanPhysicalOccupation
  congr 1
  funext γ
  exact physicalOccupationCode_congr_projection e₁ e₂ hG hU π he₁ he₂ y₁ y₂ γ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MeanIndexBoundary ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem translatedHalfPlaneRay_start (γ : C(PathTime, ℂ))
    (hγ : γ ∈ diskTerminalArcSet) (k : ℤ) :
    (translatedHalfPlaneRay γ hγ k).curve ⟨0, bot_lt_top⟩ =
      ((circleRepresentative (normalizedArgument (γ 0)) + (k : ℝ) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [translatedHalfPlaneRay, ContinuousMap.coe_mk, Complex.add_re,
      Complex.intCast_re, diskRayComplex, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
      add_zero, diskRayAngle_zero]
  · simpa only [Complex.ofReal_im] using (translatedHalfPlaneRay γ hγ k).start
 theorem geometricRayIndex_boundary_of_avoids (hsch : PlanarSchoenflies)
    (γ : C(PathTime, ℂ)) (hγ : γ ∈ diskTerminalArcSet) (x : ℝ)
    (hx : diskRayProjection (x : ℂ) ∉ range γ) :
    geometricRayIndex hsch γ hγ (x : ℂ) =
      ⌊x - circleRepresentative (normalizedArgument (γ 0))⌋ := by
  apply geometricRayIndex_boundary_floor hsch γ hγ x
  intro k hk
  apply hx
  refine ⟨0, ?_⟩
  rw [hk, ← translatedHalfPlaneRay_start γ hγ k,
    diskRayProjection_translated]
 theorem measurable_compactArcStartingAngle (K : Set C(PathTime, ℂ)) :
    Measurable (fun γ : K => normalizedArgument (γ.val 0)) :=
  measurable_normalizedArgument.comp ((continuous_eval_const 0).comp continuous_subtype_val).measurable
 public def compactArcStartingAngleLaw (K : Set C(PathTime, ℂ)) (η : ProbabilityMeasure K) :
    ProbabilityMeasure UnitAddCircle := η.map (measurable_compactArcStartingAngle K).aemeasurable
 theorem meanGeometricIndex_boundary (hsch : PlanarSchoenflies)
    (K : Set C(PathTime, ℂ)) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (x : ℝ)
    (hx : ∀ᵐ γ : K ∂(η : Measure K), diskRayProjection (x : ℂ) ∉ range γ.val) :
    meanGeometricIndex hsch K hKS η ⟨(x : ℂ), by simp⟩ =
      boundaryIndexMean (compactArcStartingAngleLaw K η) x := by
  have he : (fun γ : K => (geometricRayIndex hsch γ.val (hKS γ.property) (x : ℂ) : ℝ)) =ᵐ[(η : Measure K)]
      fun γ => (⌊x - circleRepresentative (normalizedArgument (γ.val 0))⌋ : ℝ) := by
    filter_upwards [hx] with γ hγ
    rw [geometricRayIndex_boundary_of_avoids hsch γ.val (hKS γ.property) x hγ]
  rw [meanGeometricIndex, integral_congr_ae he]
  symm
  rw [boundaryIndexMean, compactArcStartingAngleLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_compactArcStartingAngle K).aemeasurable
      (measurable_boundaryIndex x).aestronglyMeasurable]
  rfl
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactArcBoundary ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem diskTerminalArc_boundary_hit_iff
    {γ : C(PathTime, ℂ)} (hγ : γ ∈ diskTerminalArcSet) {w : ℂ} (hw : ‖w‖ = 1) :
    w ∈ range γ ↔ γ 0 = w := by
  constructor
  · rintro ⟨t, ht⟩
    by_cases h0 : t = 0
    · simpa only [h0] using ht
    by_cases h1 : t = 1
    · rw [h1, hγ.2.2.1] at ht
      have hh := hw
      rw [← ht, norm_zero] at hh
      norm_num at hh
    · have hlt := hγ.2.2.2 t ⟨lt_of_le_of_ne (unitInterval.nonneg t) (Ne.symm h0),
        lt_of_le_of_ne (unitInterval.le_one t) h1⟩
      rw [ht, hw] at hlt
      exact (lt_irrefl _ hlt).elim
  · intro h
    exact ⟨0, h⟩
 theorem compactArc_boundary_avoidance
    (K : Set C(PathTime, ℂ)) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K)
    [NullSingletonClass (compactArcStartingAngleLaw K η : Measure UnitAddCircle)] (x : ℝ) :
    ∀ᵐ γ : K ∂(η : Measure K), diskRayProjection (x : ℂ) ∉ range γ.val := by
  have hnull : (η : Measure K) ((fun γ : K => normalizedArgument (γ.val 0)) ⁻¹'
      {(x : UnitAddCircle)}) = 0 := by
    rw [← ProbabilityMeasure.map_apply' η (measurable_compactArcStartingAngle K).aemeasurable
      (measurableSet_singleton (x : UnitAddCircle))]
    change (compactArcStartingAngleLaw K η : Measure UnitAddCircle) {(x : UnitAddCircle)} = 0
    exact measure_singleton _
  have ha : ∀ᵐ γ : K ∂(η : Measure K), normalizedArgument (γ.val 0) ≠ (x : UnitAddCircle) :=
    by
      apply ae_iff.mpr
      have hs : {γ : K | ¬ normalizedArgument (γ.val 0) ≠ (x : UnitAddCircle)} =
          ((fun γ : K => normalizedArgument (γ.val 0)) ⁻¹' {(x : UnitAddCircle)}) := by
        ext γ
        simp only [mem_ofPred_eq, not_not, mem_preimage, mem_singleton_iff]
      rw [hs]
      exact hnull
  filter_upwards [ha] with γ hγ hh
  have hw : ‖diskRayProjection (x : ℂ)‖ = 1 := by
    simp only [diskRayProjection_norm, Complex.ofReal_im, neg_zero, Real.exp_zero]
  have he := (diskTerminalArc_boundary_hit_iff (hKS γ.property) hw).mp hh
  apply hγ
  rw [he, diskRayProjection_argument, Complex.ofReal_re]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.StartingLawBoundaryGate ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem compact_startingLaw_eq_centered
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ)) (η : ProbabilityMeasure A)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val) :
    compactArcStartingAngleLaw K (η.map hf.aemeasurable) =
      arcStartingAngleLaw (centeredArcLaw (η.map measurable_subtype_coe.aemeasurable) F) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [compactArcStartingAngleLaw, arcStartingAngleLaw, centeredArcLaw,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_compactArcStartingAngle K) hf,
    Measure.map_map measurable_arcStartingAngle F.continuous_postcomp.measurable,
    Measure.map_map (measurable_arcStartingAngle.comp F.continuous_postcomp.measurable)
      measurable_subtype_coe]
  apply Measure.map_congr
  exact Eventually.of_forall (fun γ => by simp only [Function.comp_apply, hmap γ, ContinuousMap.comp_apply])
 theorem compact_startingLaw_atomless
    (J : ℂ ≃ₜ ℂ) {b : Sphere} (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior J)
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ)) (η : ProbabilityMeasure A)
    (hAS : A ⊆ terminalArcSet (((↑) : ℂ → Sphere) '' jordanInterior J) b)
    (F : C(Sphere, ℂ))
    (hF : EqOn F (centeredJordanCoordinate J b)
      (closure (((↑) : ℂ → Sphere) '' jordanInterior J)))
    (f : A → K) (hf : Measurable f) (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (havoid : ∀ x ∈ frontier (((↑) : ℂ → Sphere) '' jordanInterior J),
      pathHitProbability (η.map measurable_subtype_coe.aemeasurable) x = 0) :
    NullSingletonClass (compactArcStartingAngleLaw K (η.map hf.aemeasurable) : Measure UnitAddCircle) := by
  rw [compact_startingLaw_eq_centered A K η F f hf hmap]
  apply centeredArcLaw_start_atomless J hb F hF (η.map measurable_subtype_coe.aemeasurable) _ havoid
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff measurable_subtype_coe.aemeasurable (measurableSet_terminalArcSet _ (OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen J)) b)).mpr
  exact Eventually.of_forall fun γ => hAS γ.property
omit [BorelSpace C(PathTime, Sphere)] in
 theorem compact_startingLaw_gate
    (J : ℂ ≃ₜ ℂ) {b : Sphere} (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior J)
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ)) (η : ProbabilityMeasure A)
    (hAS : A ⊆ terminalArcSet (((↑) : ℂ → Sphere) '' jordanInterior J) b)
    (F : C(Sphere, ℂ))
    (hF : EqOn F (centeredJordanCoordinate J b)
      (closure (((↑) : ℂ → Sphere) '' jordanInterior J)))
    (f : A → K) (hf : Measurable f) (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (ψ : Sphere → ℝ) (hψ : Measurable ψ) (c : ℝ)
    (hgate : ∀ᵐ γ : A ∂(η : Measure A), c ≤ ψ (γ.val 0)) :
    ∀ᵐ θ : UnitAddCircle ∂(compactArcStartingAngleLaw K (η.map hf.aemeasurable) : Measure UnitAddCircle),
      c ≤ ψ (centeredJordanBoundary J b θ) := by
  have hm : Measurable (fun θ => ψ (centeredJordanBoundary J b θ)) :=
    hψ.comp (continuous_centeredJordanBoundary J hb).measurable
  have hs := measurableSet_le (measurable_const (a := c)) hm
  rw [compactArcStartingAngleLaw, ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (measurable_compactArcStartingAngle K).aemeasurable hs).mpr
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff hf.aemeasurable (hs.preimage (measurable_compactArcStartingAngle K))).mpr
  filter_upwards [hgate] with γ hγ
  change c ≤ ψ (centeredJordanBoundary J b (normalizedArgument ((f γ).val 0)))
  rw [hmap γ, ContinuousMap.comp_apply]
  change c ≤ ψ (centeredJordanBoundary J b (normalizedArgument (F (γ.val ⊥))))
  rw [hF (frontier_subset_closure (hAS γ.property).2.1),
    centeredJordanBoundary_inverse J hb (hAS γ.property).2.1]
  exact hγ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.CircuitReparametrization ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem periodic_eq_of_close {α : Type*} {f : ℝ → α}
    (hp : Function.Periodic f 1) (hi : InjOn f (Ico (0 : ℝ) 1))
    {x y : ℝ} (he : f x = f y) (hd : |x - y| < 1) : x = y := by
  have hx : f (Int.fract x) = f x := by
    simpa only [Int.fract, mul_one] using hp.sub_int_mul_eq (x := x) ⌊x⌋
  have hy : f (Int.fract y) = f y := by
    simpa only [Int.fract, mul_one] using hp.sub_int_mul_eq (x := y) ⌊y⌋
  have hh := hi ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩ (hx.trans (he.trans hy.symm))
  have hk : ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) = x - y := by
    simp only [Int.fract, Int.cast_sub] at hh ⊢
    linarith
  have hb := abs_lt.mp hd
  have hklo : (-1 : ℤ) < ⌊x⌋ - ⌊y⌋ := by exact_mod_cast (show (-1 : ℝ) < ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) by rw [hk]; exact hb.1)
  have hkhi : ⌊x⌋ - ⌊y⌋ < (1 : ℤ) := by exact_mod_cast (show ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) < (1 : ℝ) by rw [hk]; exact hb.2)
  have hk0 : ⌊x⌋ - ⌊y⌋ = 0 := by omega
  rw [hk0, Int.cast_zero] at hk
  linarith
 theorem periodic_shift_injOn {α : Type*} {f : ℝ → α}
    (hp : Function.Periodic f 1) (hi : InjOn f (Ico (0 : ℝ) 1)) (a : ℝ) :
    InjOn (fun t => f (a + t)) (Ico (0 : ℝ) 1) := by
  intro x hx y hy he
  have hh := periodic_eq_of_close hp hi he (show |(a + x) - (a + y)| < 1 by
    apply abs_lt.mpr
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
  linarith
 theorem periodic_shift {α : Type*} {f : ℝ → α}
    (hp : Function.Periodic f 1) (a : ℝ) :
    Function.Periodic (fun t => f (a + t)) 1 := by
  intro t
  simpa only [← add_assoc] using hp (a + t)
 theorem periodic_reverse {α : Type*} {f : ℝ → α}
    (hp : Function.Periodic f 1) : Function.Periodic (fun t => f (1 - t)) 1 := by
  intro t
  change f (1 - (t + 1)) = f (1 - t)
  rw [show 1 - (t + 1) = (1 - t) - 1 by ring]
  exact hp.sub_eq (1 - t)
 theorem deriv_periodic {f : ℝ → ℂ} (hp : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := by
  intro t
  rw [← deriv_comp_add_const]
  exact congrArg (fun g : ℝ → ℂ => deriv g t) (funext hp)
 theorem planarFormIntegral_shift (P Q : ℂ → ℝ) {γ : ℝ → ℂ}
    (hp : Function.Periodic γ 1) (a : ℝ) :
    planarFormIntegral P Q (fun t => γ (a + t)) = planarFormIntegral P Q γ := by
  let f : ℝ → ℝ := fun t => P (γ t) * (deriv γ t).re + Q (γ t) * (deriv γ t).im
  have hfp : Function.Periodic f 1 := by
    intro t
    simp only [f, hp t, deriv_periodic hp t]
  have hd (t : ℝ) : deriv (fun s => γ (a + s)) t = deriv γ (a + t) := by
    exact deriv_comp_const_add γ a t
  change (∫ t in (0 : ℝ)..1, _) = ∫ t in (0 : ℝ)..1, f t
  simp_rw [hd]
  change (∫ t in (0 : ℝ)..1, f (a + t)) = _
  rw [intervalIntegral.integral_comp_add_left]
  simpa only [add_zero, zero_add] using hfp.intervalIntegral_add_eq a 0
 theorem planarFormIntegral_reverse (P Q : ℂ → ℝ) {γ : ℝ → ℂ}
    (hγ : Differentiable ℝ γ) :
    planarFormIntegral P Q (fun t => γ (1 - t)) = -planarFormIntegral P Q γ := by
  have hd (t : ℝ) : deriv (fun s => γ (1 - s)) t = -deriv γ (1 - t) := by
    simpa only [Function.comp_def, neg_one_smul] using
      ((hγ (1 - t)).hasDerivAt.scomp t ((hasDerivAt_id t).const_sub 1)).deriv
  unfold planarFormIntegral
  simp_rw [hd, Complex.neg_re, Complex.neg_im, mul_neg, ← neg_add]
  rw [intervalIntegral.integral_neg]
  change -(∫ t in (0 : ℝ)..1, (fun s => P (γ s) * (deriv γ s).re +
    Q (γ s) * (deriv γ s).im) (1 - t)) = _
  exact congrArg Neg.neg (by
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left
        (fun s : ℝ => P (γ s) * (deriv γ s).re + Q (γ s) * (deriv γ s).im)
        (a := 0) (b := 1) (1 : ℝ))
 theorem circleFormIntegral_shift (φ : ℂ → ℝ) (u : ℂ → UnitAddCircle)
    {γ : ℝ → ℂ} (hp : Function.Periodic γ 1) (a : ℝ) :
    circleFormIntegral φ u (fun t => γ (a + t)) = circleFormIntegral φ u γ :=
  planarFormIntegral_shift _ _ hp a
 theorem circleFormIntegral_reverse (φ : ℂ → ℝ) (u : ℂ → UnitAddCircle)
    {γ : ℝ → ℂ} (hγ : Differentiable ℝ γ) :
    circleFormIntegral φ u (fun t => γ (1 - t)) = -circleFormIntegral φ u γ :=
  planarFormIntegral_reverse _ _ hγ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.BoundaryLiftOrder ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem strictMonoOn_Icc_of_continuous_strictMonoOn_Ioo
    (q : ℝ → ℝ) (hq : Continuous q) (hm : StrictMonoOn q (Ioo (0 : ℝ) 1)) :
    StrictMonoOn q (Icc (0 : ℝ) 1) := by
  have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have hm0 := hm.monotoneOn.insert_of_continuousWithinAt
    (mem_closure_iff_clusterPt.mp h0) hq.continuousAt.continuousWithinAt
  have hm1 := hm0.insert_of_continuousWithinAt
    (mem_closure_iff_clusterPt.mp ((closure_mono (subset_insert 0 _)) h1))
    hq.continuousAt.continuousWithinAt
  have hs : insert (1 : ℝ) (insert 0 (Ioo (0 : ℝ) 1)) = Icc 0 1 := by
    ext x
    simp only [mem_insert_iff, mem_Ioo, mem_Icc]
    constructor
    · rintro (rfl | rfl | hx)
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨hx.1.le, hx.2.le⟩
    · intro hx
      by_cases h0x : x = 0
      · exact Or.inr (Or.inl h0x)
      by_cases h1x : x = 1
      · exact Or.inl h1x
      exact Or.inr (Or.inr ⟨lt_of_le_of_ne hx.1 (Ne.symm h0x), lt_of_le_of_ne hx.2 h1x⟩)
  rw [hs] at hm1
  intro x hx y hy hxy
  obtain ⟨a, hxa, hay⟩ := exists_between hxy
  obtain ⟨b, hab, hby⟩ := exists_between hay
  have ha : a ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hx.1 hxa, hay.trans_le hy.2⟩
  have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans hab, hby.trans_le hy.2⟩
  exact (hm1 hx ⟨ha.1.le, ha.2.le⟩ hxa.le).trans_lt
    ((hm ha hb hab).trans_le (hm1 ⟨hb.1.le, hb.2.le⟩ hy hby.le))
 theorem positive_boundary_lift_one_turn
    (q : ℝ → ℝ) (hq : Continuous q) (hq0 : q 0 = 0)
    (hinj : InjOn (fun t => (q t : UnitAddCircle)) (Ico (0 : ℝ) 1))
    (hloop : (q 1 : UnitAddCircle) = (q 0 : UnitAddCircle)) (hpos : 0 < q 1) :
    q 1 = 1 := by
  obtain ⟨k, hk⟩ := (addCircle_eq_iff_exists_int 1 (q 1) (q 0)).mp hloop
  have hk' : q 1 = (k : ℝ) := by simpa only [hq0, zero_add, mul_one] using hk
  have hkpos : (0 : ℤ) < k := by exact_mod_cast (hk' ▸ hpos)
  have hle : (1 : ℝ) ≤ q 1 := by rw [hk']; exact_mod_cast (Int.add_one_le_iff.mpr hkpos)
  apply le_antisymm _ hle
  by_contra hn
  have hlt : 1 < q 1 := lt_of_not_ge hn
  obtain ⟨t, ht, hqt⟩ := intermediate_value_Icc zero_le_one hq.continuousOn
    (show (1 : ℝ) ∈ Icc (q 0) (q 1) by rw [hq0]; exact ⟨zero_le_one, hlt.le⟩)
  have ht0 : t ≠ 0 := by intro h; rw [h, hq0] at hqt; norm_num at hqt
  have ht1 : t ≠ 1 := by intro h; rw [h] at hqt; linarith
  have heq : (q t : UnitAddCircle) = (q 0 : UnitAddCircle) := by
    rw [hqt, hq0]
    exact (addCircle_eq_iff_exists_int 1 (1 : ℝ) 0).mpr ⟨1, by norm_num⟩
  exact ht0 (hinj ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩ ⟨le_rfl, zero_lt_one⟩ heq)
 theorem boundary_lift_order_and_period
    (q : ℝ → ℝ) (hq : Continuous q) (hq0 : q 0 = 0)
    (hinj : InjOn (fun t => (q t : UnitAddCircle)) (Ico (0 : ℝ) 1))
    (hloop : (q 1 : UnitAddCircle) = (q 0 : UnitAddCircle)) :
    (StrictMonoOn q (Icc (0 : ℝ) 1) ∧ q 1 = 1) ∨
      (StrictAntiOn q (Icc (0 : ℝ) 1) ∧ q 1 = -1) := by
  have hqi : InjOn q (Ioo (0 : ℝ) 1) := by
    intro x hx y hy heq
    exact hinj (Ioo_subset_Ico_self hx) (Ioo_subset_Ico_self hy) (congrArg (fun r : ℝ => (r : UnitAddCircle)) heq)
  rcases hq.continuousOn.strictMonoOn_of_injOn_Ioo zero_lt_one hqi with hm | ha
  · have hm' := strictMonoOn_Icc_of_continuous_strictMonoOn_Ioo q hq hm
    refine Or.inl ⟨hm', positive_boundary_lift_one_turn q hq hq0 hinj hloop ?_⟩
    simpa only [hq0] using hm' (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_lt_one
  · have hn : StrictMonoOn (fun t => -q t) (Ioo (0 : ℝ) 1) := by
      intro x hx y hy hxy
      exact neg_lt_neg (ha hx hy hxy)
    have hn' := strictMonoOn_Icc_of_continuous_strictMonoOn_Ioo _ hq.neg hn
    have hni : InjOn (fun t => ((-q t : ℝ) : UnitAddCircle)) (Ico (0 : ℝ) 1) := by
      intro x hx y hy heq
      apply hinj hx hy
      exact neg_injective (by simpa only [AddCircle.coe_neg] using heq)
    have hp : 0 < -q 1 := by
      have hh : -q 0 < -q 1 := hn' (left_mem_Icc.mpr zero_le_one)
        (right_mem_Icc.mpr zero_le_one) zero_lt_one
      simpa only [hq0, neg_zero] using hh
    have hperiod := positive_boundary_lift_one_turn (fun t => -q t) hq.neg
      (by simp only [hq0, neg_zero]) hni
      (by simpa only [AddCircle.coe_neg] using congrArg Neg.neg hloop) hp
    refine Or.inr ⟨?_, by linarith⟩
    intro x hx y hy hxy
    exact neg_lt_neg_iff.mp (hn' hx hy hxy)
 theorem exists_ordered_circle_boundary_lift
    (g : ℝ → UnitAddCircle) (hg : Continuous g) (hperiod : Function.Periodic g 1)
    (hg0 : g 0 = 0) (hinj : InjOn g (Ico (0 : ℝ) 1)) :
    ∃ q : ℝ → ℝ, Continuous q ∧ q 0 = 0 ∧ (∀ t, (q t : UnitAddCircle) = g t) ∧
      ((StrictMonoOn q (Icc (0 : ℝ) 1) ∧ q 1 = 1) ∨
        (StrictAntiOn q (Icc (0 : ℝ) 1) ∧ q 1 = -1)) := by
  let : ContractibleSpace (univ : Set ℝ) := convex_univ.contractibleSpace Set.univ_nonempty
  let : LocallyPathConnectedSpace (univ : Set ℝ) := isOpen_univ.locallyPathConnectedSpace
  obtain ⟨q, hq, hq0, hqp⟩ := exists_continuous_circle_lift g hg.continuousOn (mem_univ 0) 0
    (by simpa only [AddCircle.coe_zero] using hg0.symm)
  have hqp' : ∀ t, (q t : UnitAddCircle) = g t := fun t => hqp t (mem_univ t)
  have hqi : InjOn (fun t => (q t : UnitAddCircle)) (Ico (0 : ℝ) 1) := by
    intro x hx y hy heq
    apply hinj hx hy
    simpa only [hqp'] using heq
  refine ⟨q, continuousOn_univ.mp hq, hq0, hqp', ?_⟩
  apply boundary_lift_order_and_period q (continuousOn_univ.mp hq) hq0 hqi
  rw [hqp', hqp', hperiod.eq]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.BoundaryOrderExtension ===
section
open Set Function
noncomputable section
namespace CircleDomainRigidity
 theorem exists_boundary_orderIso
    (q : ℝ → ℝ) (hq : Continuous q) (hm : StrictMonoOn q (Icc (0 : ℝ) 1))
    (hq0 : q 0 = 0) (hq1 : q 1 = 1) :
    ∃ e : ℝ ≃o ℝ, e 0 = 0 ∧ e 1 = 1 ∧ EqOn e q (Icc (0 : ℝ) 1) := by
  classical
  let f : ℝ → ℝ := fun x => if x < 0 then x else if 1 < x then x else q x
  have hfx {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : f x = q x := by
    simp only [f, if_neg (not_lt.mpr hx.1), if_neg (not_lt.mpr hx.2)]
  have hb {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ q x ∧ q x ≤ 1 := by
    have h0 := hm.monotoneOn (left_mem_Icc.mpr zero_le_one) hx hx.1
    have h1 := hm.monotoneOn hx (right_mem_Icc.mpr zero_le_one) hx.2
    simpa only [hq0, hq1] using And.intro h0 h1
  have hf : StrictMono f := by
    intro x y hxy
    by_cases hx : x < 0
    · by_cases hy : y < 0
      · simpa only [f, if_pos hx, if_pos hy] using hxy
      · by_cases hy1 : 1 < y
        · simpa only [f, if_pos hx, if_neg hy, if_pos hy1] using hxy
        · rw [show f x = x by simp only [f, if_pos hx], hfx ⟨le_of_not_gt hy, le_of_not_gt hy1⟩]
          exact hx.trans_le (hb ⟨le_of_not_gt hy, le_of_not_gt hy1⟩).1
    · by_cases hx1 : 1 < x
      · have hy : ¬ y < 0 := by linarith
        have hy1 : 1 < y := hx1.trans hxy
        simpa only [f, if_neg hx, if_pos hx1, if_neg hy, if_pos hy1] using hxy
      · have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨le_of_not_gt hx, le_of_not_gt hx1⟩
        have hy : ¬ y < 0 := by linarith [hxI.1]
        by_cases hy1 : 1 < y
        · rw [hfx hxI, show f y = y by simp only [f, if_neg hy, if_pos hy1]]
          exact (hb hxI).2.trans_lt hy1
        · have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨le_of_not_gt hy, le_of_not_gt hy1⟩
          rw [hfx hxI, hfx hyI]
          exact hm hxI hyI hxy
  have hs : Surjective f := by
    intro y
    by_cases hy : y < 0
    · exact ⟨y, by simp only [f, if_pos hy]⟩
    · by_cases hy1 : 1 < y
      · exact ⟨y, by simp only [f, if_neg hy, if_pos hy1]⟩
      · obtain ⟨x, hx, hqx⟩ := intermediate_value_Icc zero_le_one hq.continuousOn
          (show y ∈ Icc (q 0) (q 1) by rw [hq0, hq1]; exact ⟨le_of_not_gt hy, le_of_not_gt hy1⟩)
        exact ⟨x, (hfx hx).trans hqx⟩
  let e := hf.orderIsoOfSurjective f hs
  refine ⟨e, ?_, ?_, ?_⟩
  · change f 0 = 0
    rw [hfx (left_mem_Icc.mpr zero_le_one), hq0]
  · change f 1 = 1
    rw [hfx (right_mem_Icc.mpr zero_le_one), hq1]
  · exact fun x hx => hfx hx
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CircleArgumentOrder ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem normalizedArgument_injective_on_unit_sphere {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h : normalizedArgument z = normalizedArgument w) : z = w := by
  apply Complex.ext_norm_arg
  · exact hz.trans hw.symm
  · apply Complex.arg_coe_angle_eq_iff.mp
    exact (AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero).injective h
 theorem normalizedArgument_div {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    normalizedArgument (z / w) = normalizedArgument z - normalizedArgument w := by
  let e : Real.Angle ≃+ UnitAddCircle :=
    AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero
  change e (Complex.arg (z / w) : Real.Angle) = e (Complex.arg z) - e (Complex.arg w)
  rw [Complex.arg_div_coe_angle hz hw, e.map_sub]
 theorem exists_ordered_argument_lift
    (z : ℝ → ℂ) (hz : Continuous z) (hnorm : ∀ t, ‖z t‖ = 1)
    (hperiod : Function.Periodic z 1) (hinj : InjOn z (Ico (0 : ℝ) 1)) :
    ∃ q : ℝ → ℝ, Continuous q ∧ q 0 = 0 ∧
      (∀ t, (q t : UnitAddCircle) = normalizedArgument (z t / z 0)) ∧
      ((StrictMonoOn q (Icc (0 : ℝ) 1) ∧ q 1 = 1) ∨
        (StrictAntiOn q (Icc (0 : ℝ) 1) ∧ q 1 = -1)) := by
  have hne (t : ℝ) : z t ≠ 0 := by
    intro h
    have hn := hnorm t
    rw [h, norm_zero] at hn
    norm_num at hn
  let g : ℝ → UnitAddCircle := fun t => normalizedArgument (z t) - normalizedArgument (z 0)
  have hc : Continuous (fun t : ℝ => normalizedArgument (z t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (continuousAt_normalizedArgument (hne t)).comp hz.continuousAt
  have hcont : Continuous g := hc.sub continuous_const
  have hgperiod : Function.Periodic g 1 := fun t => by dsimp only [g]; rw [hperiod t]
  have hgi : InjOn g (Ico (0 : ℝ) 1) := by
    intro x hx y hy heq
    exact hinj hx hy (normalizedArgument_injective_on_unit_sphere (hnorm x) (hnorm y)
      (by simpa only [g, sub_left_inj] using heq))
  obtain ⟨q, hq, hq0, hqp, hord⟩ := exists_ordered_circle_boundary_lift g hcont hgperiod
    (sub_self _) hgi
  refine ⟨q, hq, hq0, ?_, hord⟩
  intro t
  exact (hqp t).trans (normalizedArgument_div (hne t) (hne 0)).symm
 theorem exists_ordered_centered_collar_boundary_lift
    {H : ℂ ≃ₜ ℂ} (C : RegularJordanInwardCollar H) {b : ℂ} (hb : b ∈ jordanInterior H)
    (F : C(Sphere, ℂ))
    (hF : EqOn F (centeredJordanCoordinate H (b : Sphere))
      (closure (((↑) : ℂ → Sphere) '' jordanInterior H))) :
    ∃ q : ℝ → ℝ, Continuous q ∧ q 0 = 0 ∧
      (∀ t, (q t : UnitAddCircle) = normalizedArgument
        (F (C.curve 0 t : Sphere) / F (C.curve 0 0 : Sphere))) ∧
      ((StrictMonoOn q (Icc (0 : ℝ) 1) ∧ q 1 = 1) ∨
        (StrictAntiOn q (Icc (0 : ℝ) 1) ∧ q 1 = -1)) := by
  have hpar := C.parametrization 0 ⟨le_rfl, C.width_pos.le⟩
  have hbs : (b : Sphere) ∈ ((↑) : ℂ → Sphere) '' jordanInterior H := ⟨b, hb, rfl⟩
  have hfront (t : ℝ) : (C.curve 0 t : Sphere) ∈
      frontier (((↑) : ℂ → Sphere) '' jordanInterior H) := by
    rw [frontier_sphere_image_jordanInterior]
    have hh := hpar.mem_frontier t
    rw [C.disk_zero] at hh
    exact ⟨_, hh, rfl⟩
  apply exists_ordered_argument_lift (fun t => F (C.curve 0 t : Sphere))
    (F.continuous.comp (OnePoint.continuous_coe.comp hpar.smooth.continuous))
  · intro t
    rw [hF (frontier_subset_closure (hfront t))]
    exact centeredJordanCoordinate_norm_boundary H hbs (hfront t)
  · exact hpar.periodic.comp (fun z : ℂ => F (z : Sphere))
  · intro x hx y hy heq
    apply hpar.injective hx hy
    apply OnePoint.coe_injective
    apply centeredJordanCoordinate_injOn H hbs
      (frontier_subset_closure (hfront x)) (frontier_subset_closure (hfront y))
    simpa only [← hF (frontier_subset_closure (hfront x)),
      ← hF (frontier_subset_closure (hfront y))] using heq
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.OrderedPhysicalCollar ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 public def orientedParameter (a : ℝ) (reverse : Bool) (t : ℝ) : ℝ :=
  if reverse then a + (1 - t) else a + t
 theorem contDiff_orientedParameter (a : ℝ) (reverse : Bool) :
    ContDiff ℝ (⊤ : ℕ∞) (orientedParameter a reverse) := by
  cases reverse
  · exact contDiff_const.add contDiff_id
  · exact contDiff_const.add (contDiff_const.sub contDiff_id)
 theorem orientedCircuit_periodic {α : Type*} {γ : ℝ → α}
    (hp : Function.Periodic γ 1) (a : ℝ) (reverse : Bool) :
    Function.Periodic (γ ∘ orientedParameter a reverse) 1 := by
  cases reverse
  · exact periodic_shift hp a
  · exact periodic_reverse (periodic_shift hp a)
 theorem abs_circleFormIntegral_oriented
    (φ : ℂ → ℝ) (u : ℂ → UnitAddCircle) {γ : ℝ → ℂ}
    (hγ : Differentiable ℝ γ) (hp : Function.Periodic γ 1) (a : ℝ) (reverse : Bool) :
    |circleFormIntegral φ u (γ ∘ orientedParameter a reverse)| = |circleFormIntegral φ u γ| := by
  cases reverse
  · exact congrArg abs (circleFormIntegral_shift φ u hp a)
  · change |circleFormIntegral φ u (fun t => (fun s => γ (a + s)) (1 - t))| = _
    have hd : Differentiable ℝ (fun s : ℝ => γ (a + s)) := by
      apply hγ.comp
      exact (contDiff_const.add contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => a + s)).differentiable (by simp)
    rw [circleFormIntegral_reverse φ u hd, abs_neg, circleFormIntegral_shift φ u hp a]
 theorem exists_ordered_unit_circuit
    (γ : ℝ → ℂ) (hc : Continuous γ) (hn : ∀ t, ‖γ t‖ = 1)
    (hper : Function.Periodic γ 1) (hi : InjOn γ (Ico (0 : ℝ) 1))
    (hstart : ∃ a, γ a = 1) :
    ∃ (a : ℝ) (reverse : Bool) (q : ℝ → ℝ), Continuous q ∧ q 0 = 0 ∧ q 1 = 1 ∧
      StrictMonoOn q (Icc (0 : ℝ) 1) ∧
      ∀ t, γ (orientedParameter a reverse t) = diskRayProjection (q t : ℂ) := by
  obtain ⟨a, ha⟩ := hstart
  let z : ℝ → ℂ := fun t => γ (a + t)
  have hz : Continuous z := hc.comp (continuous_const.add continuous_id)
  have hz0 : z 0 = 1 := by simpa only [z, add_zero] using ha
  obtain ⟨q, hq, hq0, hproj, hord⟩ := exists_ordered_argument_lift z hz
    (fun t => hn (a + t)) (periodic_shift hper a) (periodic_shift_injOn hper hi a)
  have hp (t : ℝ) : z t = diskRayProjection (q t : ℂ) := by
    apply normalizedArgument_injective_on_unit_sphere (hn (a + t))
      (by rw [diskRayProjection_norm]; simp)
    rw [diskRayProjection_argument, Complex.ofReal_re, hproj t, hz0, div_one]
  rcases hord with ⟨hm, hq1⟩ | ⟨hm, hq1⟩
  · exact ⟨a, false, q, hq, hq0, hq1, hm, hp⟩
  · let r : ℝ → ℝ := fun t => q (1 - t) + 1
    have hr0 : r 0 = 0 := by simp only [r, sub_zero, hq1, neg_add_cancel]
    have hr1 : r 1 = 1 := by simp only [r, sub_self, hq0, zero_add]
    have hrm : StrictMonoOn r (Icc (0 : ℝ) 1) := by
      intro s hs t ht hst
      dsimp only [r]
      have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hh : q (1 - s) < q (1 - t) := hm ht' hs' (by linarith)
      exact add_lt_add_of_lt_of_le hh le_rfl
    refine ⟨a, true, r, (hq.comp (continuous_const.sub continuous_id)).add continuous_const,
      hr0, hr1, hrm, ?_⟩
    intro t
    change z (1 - t) = diskRayProjection (r t : ℂ)
    rw [hp]
    apply normalizedArgument_injective_on_unit_sphere
      (by rw [diskRayProjection_norm]; simp)
      (by rw [diskRayProjection_norm]; simp)
    rw [diskRayProjection_argument, diskRayProjection_argument, Complex.ofReal_re, Complex.ofReal_re]
    have hone : ((1 : ℝ) : UnitAddCircle) = 0 :=
      (addCircle_eq_iff_exists_int 1 1 0).mpr ⟨1, by norm_num⟩
    simp only [r, AddCircle.coe_add, hone, add_zero]
 theorem exists_ordered_physical_collar
    {H : ℂ ≃ₜ ℂ} (C : RegularJordanInwardCollar H) {b : ℂ} (hb : b ∈ jordanInterior H)
    (F : C(Sphere, ℂ))
    (hF : EqOn F (centeredJordanCoordinate H (b : Sphere))
      (closure (((↑) : ℂ → Sphere) '' jordanInterior H))) :
    ∃ (a : ℝ) (reverse : Bool) (q : ℝ → ℝ), Continuous q ∧ q 0 = 0 ∧ q 1 = 1 ∧
      StrictMonoOn q (Icc (0 : ℝ) 1) ∧
      ∀ t, F (C.curve 0 (orientedParameter a reverse t) : Sphere) =
        diskRayProjection (q t : ℂ) := by
  have hpar := C.parametrization 0 ⟨le_rfl, C.width_pos.le⟩
  have hbs : (b : Sphere) ∈ ((↑) : ℂ → Sphere) '' jordanInterior H := ⟨b, hb, rfl⟩
  have hbdy : C.curve 0 '' Icc (0 : ℝ) 1 = frontier (jordanInterior H) := by
    simpa only [C.disk_zero] using hpar.boundary
  have hfpoint := centeredJordanBoundary_mem_frontier H hbs (0 : UnitAddCircle)
  rw [frontier_sphere_image_jordanInterior] at hfpoint
  obtain ⟨x, hx, hxs⟩ := hfpoint
  obtain ⟨a, _ha, hca⟩ := (show x ∈ C.curve 0 '' Icc (0 : ℝ) 1 by rw [hbdy]; exact hx)
  have hfront (t : ℝ) : (C.curve 0 t : Sphere) ∈
      frontier (((↑) : ℂ → Sphere) '' jordanInterior H) := by
    rw [frontier_sphere_image_jordanInterior]
    refine ⟨_, ?_, rfl⟩
    simpa only [C.disk_zero] using hpar.mem_frontier t
  have ha1 : F (C.curve 0 a : Sphere) = 1 := by
    rw [hF (frontier_subset_closure (hfront a)), hca, hxs,
      centeredJordanCoordinate_boundary H hbs, standardCirclePoint_zero]
  let z : ℝ → ℂ := fun t => F (C.curve 0 (a + t) : Sphere)
  have hz : Continuous z := F.continuous.comp
    (OnePoint.continuous_coe.comp (hpar.smooth.continuous.comp (continuous_const.add continuous_id)))
  have hn (t : ℝ) : ‖z t‖ = 1 := by
    dsimp only [z]
    rw [hF (frontier_subset_closure (hfront _))]
    exact centeredJordanCoordinate_norm_boundary H hbs (hfront _)
  have hz0 : z 0 = 1 := by simpa only [z, add_zero] using ha1
  have hzi : InjOn z (Ico (0 : ℝ) 1) := by
    intro s hs t ht he
    apply periodic_shift_injOn hpar.periodic hpar.injective a hs ht
    apply OnePoint.coe_injective
    apply centeredJordanCoordinate_injOn H hbs
      (frontier_subset_closure (hfront _)) (frontier_subset_closure (hfront _))
    simpa only [z, hF (frontier_subset_closure (hfront _))] using he
  have hzp : Function.Periodic z 1 := (periodic_shift hpar.periodic a).comp
    (fun x : ℂ => F (x : Sphere))
  obtain ⟨q, hq, hq0, hproj, hord⟩ := exists_ordered_argument_lift z hz hn hzp hzi
  have hp (t : ℝ) : z t = diskRayProjection (q t : ℂ) := by
    apply normalizedArgument_injective_on_unit_sphere (hn t)
      (by rw [diskRayProjection_norm]; simp)
    rw [diskRayProjection_argument, Complex.ofReal_re, hproj t, hz0, div_one]
  rcases hord with ⟨hm, hq1⟩ | ⟨hm, hq1⟩
  · exact ⟨a, false, q, hq, hq0, hq1, hm, hp⟩
  · let r : ℝ → ℝ := fun t => q (1 - t) + 1
    have hr0 : r 0 = 0 := by simp only [r, sub_zero, hq1, neg_add_cancel]
    have hr1 : r 1 = 1 := by simp only [r, sub_self, hq0, zero_add]
    have hrm : StrictMonoOn r (Icc (0 : ℝ) 1) := by
      intro s hs t ht hst
      dsimp only [r]
      have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hh : q (1 - s) < q (1 - t) := hm ht' hs' (by linarith)
      exact add_lt_add_of_lt_of_le hh le_rfl
    refine ⟨a, true, r, (hq.comp (continuous_const.sub continuous_id)).add continuous_const,
      hr0, hr1, hrm, ?_⟩
    intro t
    change z (1 - t) = diskRayProjection (r t : ℂ)
    rw [hp]
    apply normalizedArgument_injective_on_unit_sphere
      (by rw [diskRayProjection_norm]; simp)
      (by rw [diskRayProjection_norm]; simp)
    rw [diskRayProjection_argument, diskRayProjection_argument, Complex.ofReal_re, Complex.ofReal_re]
    have hone : ((1 : ℝ) : UnitAddCircle) = 0 :=
      (addCircle_eq_iff_exists_int 1 1 0).mpr ⟨1, by norm_num⟩
    simp only [r, AddCircle.coe_add, hone, add_zero]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.OrderedCollarLift ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
public structure OrderedCollarLift {H : ℂ ≃ₜ ℂ} (C : RegularJordanInwardCollar H)
    (F : C(Sphere, ℂ)) where
  start : ℝ
  reverse : Bool
  width : ℝ
  width_pos : 0 < width
  width_le : width ≤ C.width
  angle : ℝ ≃o ℝ
  angle_zero : angle 0 = 0
  angle_one : angle 1 = 1
  lift : ℝ × ℝ → ClosedUpperHalfPlane
  continuous : ContinuousOn lift (Ioo (-width) width ×ˢ univ)
  projects : ∀ p ∈ Ioo (-width) width ×ˢ (univ : Set ℝ),
    diskRayProjection (lift p).val =
      F (C.curve |p.1| (orientedParameter start reverse p.2) : Sphere)
  period : ∀ ρ ∈ Ioo (-width) width, lift (ρ, 1) = (lift (ρ, 0)).translate 1
  boundary : ∀ t ∈ Icc (0 : ℝ) 1, (lift (0, t)).val = (angle t : ℂ)
  approach : ∀ ε > 0, ∃ η > 0, η < width ∧ ∀ ρ ∈ Ioo (-η) η,
    ∀ t ∈ Icc (0 : ℝ) 1, dist (lift (ρ, t)).val (angle t : ℂ) < ε
 theorem exists_ordered_collar_lift_of_parameter
    {H : ℂ ≃ₜ ℂ} (C : RegularJordanInwardCollar H) (F : C(Sphere, ℂ))
    (a : ℝ) (reverse : Bool) (q : ℝ → ℝ) (hq : Continuous q)
    (hq0 : q 0 = 0) (hq1 : q 1 = 1) (hqm : StrictMonoOn q (Icc (0 : ℝ) 1))
    (hqb : ∀ t, F (C.curve 0 (orientedParameter a reverse t) : Sphere) =
      diskRayProjection (q t : ℂ))
    (δ : ℝ) (hδ : 0 < δ) (hδw : δ ≤ C.width)
    (hw : ContinuousOn (fun p : ℝ × ℝ => F (C.curve |p.1| p.2 : Sphere))
      (Ioo (-δ) δ ×ˢ univ))
    (hw0 : ∀ p ∈ Ioo (-δ) δ ×ˢ (univ : Set ℝ), F (C.curve |p.1| p.2 : Sphere) ≠ 0)
    (hw1 : ∀ p ∈ Ioo (-δ) δ ×ˢ (univ : Set ℝ), ‖F (C.curve |p.1| p.2 : Sphere)‖ ≤ 1) :
    Nonempty (OrderedCollarLift C F) := by
  obtain ⟨e, he0, he1, heq⟩ := exists_boundary_orderIso q hq hqm hq0 hq1
  let w : ℝ × ℝ → ℂ := fun p => F (C.curve |p.1| (orientedParameter a reverse p.2) : Sphere)
  have hc : ContinuousOn w (Ioo (-δ) δ ×ˢ univ) := by
    apply hw.comp (continuous_fst.prodMk
      ((contDiff_orientedParameter a reverse).continuous.comp continuous_snd)).continuousOn
    intro p hp
    exact ⟨hp.1, mem_univ _⟩
  have hzero (p : ℝ × ℝ) (hp : p ∈ Ioo (-δ) δ ×ˢ (univ : Set ℝ)) : w p ≠ 0 :=
    hw0 (p.1, orientedParameter a reverse p.2) ⟨hp.1, mem_univ _⟩
  have hnorm (p : ℝ × ℝ) (hp : p ∈ Ioo (-δ) δ ×ˢ (univ : Set ℝ)) : ‖w p‖ ≤ 1 :=
    hw1 (p.1, orientedParameter a reverse p.2) ⟨hp.1, mem_univ _⟩
  have hboundary (t : ℝ) : w (0, t) = diskRayProjection (q t : ℂ) := by
    simpa only [w, abs_zero] using hqb t
  obtain ⟨L, hL, hp, hB⟩ := exists_boundary_normalized_logarithmic_lift hδ w hc hzero hnorm
    q hq hq0 hboundary
  have hloop (ρ : ℝ) (hρ : ρ ∈ Ioo (-δ) δ) : w (ρ, 1) = w (ρ, 0) := by
    have habs : |ρ| ∈ Icc 0 C.width := ⟨abs_nonneg _, (abs_lt.mpr hρ).le.trans hδw⟩
    exact congrArg (fun z : ℂ => F (z : Sphere))
      (orientedCircuit_periodic (C.parametrization |ρ| habs).periodic a reverse).eq
  have hperiod := boundary_normalized_collar_lift_period hδ w L hL hp hloop q
    (by rw [hq0, hq1]; norm_num) hB
  refine ⟨{
    start := a, reverse := reverse, width := δ, width_pos := hδ, width_le := hδw,
    angle := e, angle_zero := he0, angle_one := he1,
    lift := L, continuous := hL, projects := hp, period := hperiod,
    boundary := ?_, approach := ?_ }⟩
  · intro t ht
    rw [hB t, heq ht]
  · intro ε hε
    obtain ⟨η, hη, hηδ, hnear⟩ := uniform_collar_lift_approach hδ L hL q hB ε hε
    refine ⟨η, hη, hηδ, ?_⟩
    intro ρ hρ t ht
    rw [heq ht]
    exact hnear ρ hρ t ht
 theorem exists_ordered_collar_lift
    {H : ℂ ≃ₜ ℂ} (C : RegularJordanInwardCollar H) {b : ℂ} (hb : b ∈ jordanInterior H)
    (F : C(Sphere, ℂ))
    (hF : EqOn F (centeredJordanCoordinate H (b : Sphere))
      (closure (((↑) : ℂ → Sphere) '' jordanInterior H))) :
    Nonempty (OrderedCollarLift C F) := by
  obtain ⟨a, reverse, q, hq, hq0, hq1, hqm, hqb⟩ := exists_ordered_physical_collar C hb F hF
  obtain ⟨δ, hδ, hδw, hw, hw0, hw1, _⟩ := exists_centered_punctured_collar_family C hb F hF
  exact exists_ordered_collar_lift_of_parameter C F a reverse q hq hq0 hq1 hqm hqb
    δ hδ hδw hw hw0 hw1
namespace OrderedCollarLift
 public def circuit {H : ℂ ≃ₜ ℂ} {C : RegularJordanInwardCollar H} {F : C(Sphere, ℂ)}
    (D : OrderedCollarLift C F) (ρ : ℝ) : ℝ → ℂ :=
  C.curve ρ ∘ orientedParameter D.start D.reverse
 theorem circuit_smooth {H : ℂ ≃ₜ ℂ} {C : RegularJordanInwardCollar H} {F : C(Sphere, ℂ)}
    (D : OrderedCollarLift C F) {ρ : ℝ} (hρ : ρ ∈ Icc 0 C.width) :
    ContDiff ℝ (⊤ : ℕ∞) (D.circuit ρ) :=
  (C.parametrization ρ hρ).smooth.comp (contDiff_orientedParameter D.start D.reverse)
 theorem circuit_periodic {H : ℂ ≃ₜ ℂ} {C : RegularJordanInwardCollar H} {F : C(Sphere, ℂ)}
    (D : OrderedCollarLift C F) {ρ : ℝ} (hρ : ρ ∈ Icc 0 C.width) :
    Function.Periodic (D.circuit ρ) 1 :=
  orientedCircuit_periodic (C.parametrization ρ hρ).periodic D.start D.reverse
 theorem circuit_mem_frontier {H : ℂ ≃ₜ ℂ} {C : RegularJordanInwardCollar H} {F : C(Sphere, ℂ)}
    (D : OrderedCollarLift C F) {ρ : ℝ} (hρ : ρ ∈ Icc 0 C.width) (t : ℝ) :
    D.circuit ρ t ∈ frontier (jordanInterior (C.disk ρ)) :=
  (C.parametrization ρ hρ).mem_frontier _
 theorem abs_circleFormIntegral {H : ℂ ≃ₜ ℂ} {C : RegularJordanInwardCollar H} {F : C(Sphere, ℂ)}
    (D : OrderedCollarLift C F) {ρ : ℝ} (hρ : ρ ∈ Icc 0 C.width)
    (φ : ℂ → ℝ) (u : ℂ → UnitAddCircle) :
    |circleFormIntegral φ u (D.circuit ρ)| = |circleFormIntegral φ u (C.curve ρ)| :=
  abs_circleFormIntegral_oriented φ u ((C.parametrization ρ hρ).smooth.differentiable (by simp))
    (C.parametrization ρ hρ).periodic D.start D.reverse
 theorem continuous_slice {H : ℂ ≃ₜ ℂ} {C : RegularJordanInwardCollar H} {F : C(Sphere, ℂ)}
    (D : OrderedCollarLift C F) {ρ : ℝ} (hρ : ρ ∈ Ioo (-D.width) D.width) :
    Continuous (fun t : ℝ => D.lift (ρ, t)) :=
  D.continuous.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨hρ, mem_univ _⟩)
 theorem inverse_angle_mem {H : ℂ ≃ₜ ℂ} {C : RegularJordanInwardCollar H} {F : C(Sphere, ℂ)}
    (D : OrderedCollarLift C F) (θ : UnitAddCircle) :
    D.angle.symm (unitCircleCut θ) ∈ Icc (0 : ℝ) 1 := by
  constructor
  · apply D.angle.le_iff_le.mp
    simpa only [D.angle_zero, D.angle.apply_symm_apply] using (unitCircleCut_mem θ).1
  · apply D.angle.le_iff_le.mp
    simpa only [D.angle_one, D.angle.apply_symm_apply] using (unitCircleCut_mem θ).2.le
 theorem boundary_identification {H : ℂ ≃ₜ ℂ} {C : RegularJordanInwardCollar H} {F : C(Sphere, ℂ)}
    (D : OrderedCollarLift C F) {b : ℂ} (hb : b ∈ jordanInterior H)
    (hF : EqOn F (centeredJordanCoordinate H (b : Sphere))
      (closure (((↑) : ℂ → Sphere) '' jordanInterior H))) (θ : UnitAddCircle) :
    (D.circuit 0 (D.angle.symm (unitCircleCut θ)) : Sphere) = centeredJordanBoundary H (b : Sphere) θ := by
  let t := D.angle.symm (unitCircleCut θ)
  have ht : t ∈ Icc (0 : ℝ) 1 := D.inverse_angle_mem θ
  have hbs : (b : Sphere) ∈ ((↑) : ℂ → Sphere) '' jordanInterior H := ⟨b, hb, rfl⟩
  have hz : (D.circuit 0 t : Sphere) ∈ frontier (((↑) : ℂ → Sphere) '' jordanInterior H) := by
    rw [frontier_sphere_image_jordanInterior]
    refine ⟨_, ?_, rfl⟩
    simpa only [C.disk_zero] using D.circuit_mem_frontier ⟨le_rfl, C.width_pos.le⟩ t
  apply centeredJordanCoordinate_injOn H hbs (frontier_subset_closure hz)
    (frontier_subset_closure (centeredJordanBoundary_mem_frontier H hbs θ))
  rw [← hF (frontier_subset_closure hz), centeredJordanCoordinate_boundary H hbs]
  have hp := D.projects (0, t) ⟨⟨by linarith [D.width_pos], D.width_pos⟩, mem_univ _⟩
  rw [D.boundary t ht] at hp
  rw [show |(0 : ℝ)| = 0 from abs_zero] at hp
  change diskRayProjection (D.angle t : ℂ) = F (D.circuit 0 t : Sphere) at hp
  change F (D.circuit 0 t : Sphere) = standardCirclePoint θ
  rw [← hp]
  simp only [diskRayProjection, Complex.ofReal_im, neg_zero, Real.exp_zero, Complex.ofReal_one,
    Complex.ofReal_re, one_mul, t, D.angle.apply_symm_apply, unitCircleCut, AddCircle.coe_equivIco]
end OrderedCollarLift
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PuncturedPhysicalCollar ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_punctured_physical_collar
    {H : ℂ ≃ₜ ℂ} (C : RegularJordanInwardCollar H) (F : C(Sphere, ℂ))
    (hbound : ∀ z ∈ closure (jordanInterior H), ‖F (z : Sphere)‖ ≤ 1)
    (hboundary : ∀ z ∈ frontier (jordanInterior H), F (z : Sphere) ≠ 0) :
    ∃ η > 0, η ≤ C.width ∧
      ContinuousOn (fun p : ℝ × ℝ => F (C.curve |p.1| p.2 : Sphere))
        (Ioo (-η) η ×ˢ univ) ∧
      (∀ p ∈ Ioo (-η) η ×ˢ (univ : Set ℝ), F (C.curve |p.1| p.2 : Sphere) ≠ 0) ∧
      (∀ p ∈ Ioo (-η) η ×ˢ (univ : Set ℝ), ‖F (C.curve |p.1| p.2 : Sphere)‖ ≤ 1) := by
  let O : Set ℂ := {z | F (z : Sphere) ≠ 0}
  have hO : IsOpen O := isOpen_compl_singleton.preimage (F.continuous.comp OnePoint.continuous_coe)
  obtain ⟨η, hη, hηw, hnear⟩ := C.eventually_in_boundary_neighborhood hO hboundary
  have habs {ρ : ℝ} (hρ : ρ ∈ Ioo (-η) η) : |ρ| ∈ Icc 0 C.width :=
    ⟨abs_nonneg _, (abs_lt.mpr hρ).le.trans hηw⟩
  refine ⟨η, hη, hηw, ?_, ?_, ?_⟩
  · apply (F.continuous.comp OnePoint.continuous_coe).comp_continuousOn
    apply C.folded_continuous.mono
    intro p hp
    exact ⟨⟨lt_of_le_of_lt (neg_le_neg hηw) hp.1.1, hp.1.2.trans_le hηw⟩, hp.2⟩
  · intro p hp
    have hi : |p.1| ∈ Icc (0 : ℝ) η := ⟨abs_nonneg _, (abs_lt.mpr hp.1).le⟩
    have hγ := C.parametrization |p.1| (habs hp.1)
    have he : C.curve |p.1| (Int.fract p.2) = C.curve |p.1| p.2 := by
      simpa only [Int.fract, mul_one] using hγ.periodic.sub_int_mul_eq (x := p.2) ⌊p.2⌋
    have hh := hnear |p.1| hi (Int.fract p.2) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    change F (C.curve |p.1| (Int.fract p.2) : Sphere) ≠ 0 at hh
    rwa [he] at hh
  · intro p hp
    exact hbound _ (C.curve_mem_original_closure (habs hp.1) p.2)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.QuotientOrderedCollar ===
section
open Set Function Filter
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem frontier_quotient_jordan_collar
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (H J : ℂ ≃ₜ ℂ) (hboundary : ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G)
    (hregion : π '' (((↑) : ℂ → Sphere) '' jordanInterior H) =
      ((↑) : ℂ → Sphere) '' jordanInterior J) :
    frontier (((↑) : ℂ → Sphere) '' jordanInterior J) =
      π '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)) := by
  rw [← hregion]
  rw [frontier_image_of_saturated_open π hπ
    (((↑) : ℂ → Sphere) '' jordanInterior H)
    (OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen H))
    (isOpen_image_jordanInterior_of_component_collapse G π hπ hclosed hsurj hr H hboundary)
    (hclosed _ isClosed_closure)
    (preimage_image_jordanInterior_of_component_collapse G π hsurj hr H hboundary),
    frontier_sphere_image_jordanInterior]
 theorem exists_quotient_ordered_collar_lift
    (G : Set Sphere) (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (H J : ℂ ≃ₜ ℂ) (C : RegularJordanInwardCollar H)
    (hboundary : ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G)
    (hregion : π '' (((↑) : ℂ → Sphere) '' jordanInterior H) =
      ((↑) : ℂ → Sphere) '' jordanInterior J)
    {b : Sphere} (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior J)
    (F : C(Sphere, ℂ))
    (hF : EqOn F (centeredJordanCoordinate J b)
      (closure (((↑) : ℂ → Sphere) '' jordanInterior J))) :
    Nonempty (OrderedCollarLift C (F.comp ⟨π, hπ⟩)) := by
  let P : C(Sphere, ℂ) := F.comp ⟨π, hπ⟩
  have hfront := frontier_quotient_jordan_collar G π hπ hclosed hsurj hr H J hboundary hregion
  have hcl (z : ℂ) (hz : z ∈ closure (jordanInterior H)) :
      π (z : Sphere) ∈ closure (((↑) : ℂ → Sphere) '' jordanInterior J) := by
    rw [← hregion]
    apply image_closure_subset_closure_image hπ
    refine ⟨(z : Sphere), ?_, rfl⟩
    rw [closure_sphere_image_jordanInterior]
    exact ⟨z, hz, rfl⟩
  have hf (z : ℂ) (hz : z ∈ frontier (jordanInterior H)) :
      π (z : Sphere) ∈ frontier (((↑) : ℂ → Sphere) '' jordanInterior J) := by
    rw [hfront]
    exact ⟨(z : Sphere), ⟨z, hz, rfl⟩, rfl⟩
  have hn (z : ℂ) (hz : z ∈ closure (jordanInterior H)) : ‖P (z : Sphere)‖ ≤ 1 := by
    change ‖F (π (z : Sphere))‖ ≤ 1
    rw [hF (hcl z hz)]
    exact centeredJordanCoordinate_norm_le J hb (hcl z hz)
  have hbn (z : ℂ) (hz : z ∈ frontier (jordanInterior H)) : ‖P (z : Sphere)‖ = 1 := by
    change ‖F (π (z : Sphere))‖ = 1
    rw [hF (frontier_subset_closure (hf z hz))]
    exact centeredJordanCoordinate_norm_boundary J hb (hf z hz)
  have hb0 (z : ℂ) (hz : z ∈ frontier (jordanInterior H)) : P (z : Sphere) ≠ 0 := by
    intro he
    have hh := hbn z hz
    rw [he, norm_zero] at hh
    norm_num at hh
  have hpar := C.parametrization 0 ⟨le_rfl, C.width_pos.le⟩
  have hparfront (t : ℝ) : C.curve 0 t ∈ frontier (jordanInterior H) := by
    simpa only [C.disk_zero] using hpar.mem_frontier t
  have hnorm (t : ℝ) : ‖P (C.curve 0 t : Sphere)‖ = 1 := hbn _ (hparfront t)
  have hi : InjOn (fun t => P (C.curve 0 t : Sphere)) (Ico (0 : ℝ) 1) := by
    intro s hs t ht he
    have hp : π (C.curve 0 s : Sphere) = π (C.curve 0 t : Sphere) := by
      apply centeredJordanCoordinate_injOn J hb
        (frontier_subset_closure (hf _ (hparfront s)))
        (frontier_subset_closure (hf _ (hparfront t)))
      change F (π (C.curve 0 s : Sphere)) = F (π (C.curve 0 t : Sphere)) at he
      rwa [hF (frontier_subset_closure (hf _ (hparfront s))),
        hF (frontier_subset_closure (hf _ (hparfront t)))] at he
    rcases (hr _ _).mp hp with h | h
    · exact hpar.injective hs ht (OnePoint.coe_injective h)
    · exact (h.1 (hboundary _ (hparfront s))).elim
  have hstart : ∃ a, P (C.curve 0 a : Sphere) = 1 := by
    have hx := centeredJordanBoundary_mem_frontier J hb (0 : UnitAddCircle)
    rw [hfront] at hx
    obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hx
    have hzb : z ∈ C.curve 0 '' Icc (0 : ℝ) 1 := by
      have hh : C.curve 0 '' Icc (0 : ℝ) 1 = frontier (jordanInterior H) := by
        simpa only [C.disk_zero] using hpar.boundary
      rw [hh]
      exact hz
    obtain ⟨a, _ha, hca⟩ := hzb
    refine ⟨a, ?_⟩
    change F (π (C.curve 0 a : Sphere)) = 1
    rw [hca, hF (frontier_subset_closure (hf z hz)), he,
      centeredJordanCoordinate_boundary J hb, standardCirclePoint_zero]
  obtain ⟨a, reverse, q, hq, hq0, hq1, hqm, hqb⟩ := exists_ordered_unit_circuit
    (fun t => P (C.curve 0 t : Sphere))
    (P.continuous.comp (OnePoint.continuous_coe.comp hpar.smooth.continuous))
    hnorm (hpar.periodic.comp (fun z : ℂ => P (z : Sphere))) hi hstart
  obtain ⟨δ, hδ, hδw, hw, hw0, hw1⟩ := exists_punctured_physical_collar C P hn hb0
  exact exists_ordered_collar_lift_of_parameter C P a reverse q hq hq0 hq1 hqm hqb
    δ hδ hδw hw hw0 hw1
 theorem OrderedCollarLift.quotient_boundary_identification
    {π : Sphere → Sphere} (hπ : Continuous π)
    {H J : ℂ ≃ₜ ℂ} {C : RegularJordanInwardCollar H} {F : C(Sphere, ℂ)}
    (D : OrderedCollarLift C (F.comp ⟨π, hπ⟩))
    (hfront : frontier (((↑) : ℂ → Sphere) '' jordanInterior J) =
      π '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)))
    {b : Sphere} (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior J)
    (hF : EqOn F (centeredJordanCoordinate J b)
      (closure (((↑) : ℂ → Sphere) '' jordanInterior J))) (θ : UnitAddCircle) :
    π (D.circuit 0 (D.angle.symm (unitCircleCut θ)) : Sphere) = centeredJordanBoundary J b θ := by
  let t := D.angle.symm (unitCircleCut θ)
  have ht := D.inverse_angle_mem θ
  have hz : π (D.circuit 0 t : Sphere) ∈ frontier (((↑) : ℂ → Sphere) '' jordanInterior J) := by
    rw [hfront]
    refine ⟨_, ⟨D.circuit 0 t, ?_, rfl⟩, rfl⟩
    simpa only [C.disk_zero] using D.circuit_mem_frontier ⟨le_rfl, C.width_pos.le⟩ t
  apply centeredJordanCoordinate_injOn J hb (frontier_subset_closure hz)
    (frontier_subset_closure (centeredJordanBoundary_mem_frontier J hb θ))
  rw [← hF (frontier_subset_closure hz), centeredJordanCoordinate_boundary J hb]
  have hp := D.projects (0, t) ⟨⟨by linarith [D.width_pos], D.width_pos⟩, mem_univ _⟩
  rw [D.boundary t ht] at hp
  simp only [abs_zero] at hp
  change diskRayProjection (D.angle t : ℂ) = F (π (D.circuit 0 t : Sphere)) at hp
  rw [← hp]
  simp only [diskRayProjection, Complex.ofReal_im, neg_zero, Real.exp_zero, Complex.ofReal_one,
    Complex.ofReal_re, one_mul, t, D.angle.apply_symm_apply, unitCircleCut, AddCircle.coe_equivIco]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PhysicalBoundaryGate ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
omit [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)] in
 theorem physicalValue_quotient {G U : Set Sphere} (e : G ≃ₜ U) (y₀ : Sphere)
    (π : Sphere → Sphere) (he : ∀ x : G, (e x).val = π x.val) {x : Sphere} (hx : x ∈ G) :
    physicalValue e y₀ (π x) = x := by
  have hp : π x ∈ U := (he ⟨x, hx⟩) ▸ (e ⟨x, hx⟩).property
  have hh : (⟨π x, hp⟩ : U) = e ⟨x, hx⟩ := Subtype.ext (he ⟨x, hx⟩).symm
  simp only [physicalValue, dif_pos hp, hh, e.symm_apply_apply]
omit [BorelSpace C(PathTime, Sphere)] in
 theorem compact_startingLaw_physical_gate
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ x : G, (e x).val = π x.val)
    {H J : ℂ ≃ₜ ℂ} {C : RegularJordanInwardCollar H}
    (hboundary : ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G)
    (hfront : frontier (((↑) : ℂ → Sphere) '' jordanInterior J) =
      π '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)))
    {b : Sphere} (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior J)
    (F : C(Sphere, ℂ))
    (hF : EqOn F (centeredJordanCoordinate J b)
      (closure (((↑) : ℂ → Sphere) '' jordanInterior J)))
    (D : OrderedCollarLift C (F.comp ⟨π, hπ⟩))
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ)) (η : ProbabilityMeasure A)
    (hAS : A ⊆ terminalArcSet (((↑) : ℂ → Sphere) '' jordanInterior J) b)
    (f : A → K) (hf : Measurable f) (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (Φ : ℂ → ℝ) (hΦ : Measurable Φ) (d : ℝ)
    (hgate : ∀ᵐ γ : A ∂(η : Measure A), d ≤ Φ (finiteCoord (physicalValue e y₀ (γ.val 0)))) :
    ∀ᵐ θ : UnitAddCircle ∂(compactArcStartingAngleLaw K (η.map hf.aemeasurable) : Measure UnitAddCircle),
      d ≤ Φ (D.circuit 0 (D.angle.symm (unitCircleCut θ))) := by
  let ψ : Sphere → ℝ := fun x => Φ (finiteCoord (physicalValue e y₀ x))
  have hψ : Measurable ψ := hΦ.comp (measurable_finiteCoord.comp (measurable_physicalValue e hU y₀))
  have hg := compact_startingLaw_gate J hb A K η hAS F hF f hf hmap ψ hψ d hgate
  filter_upwards [hg] with θ hθ
  have hident := D.quotient_boundary_identification hπ hfront hb hF θ
  have hx : (D.circuit 0 (D.angle.symm (unitCircleCut θ)) : Sphere) ∈ G := by
    apply hboundary
    simpa only [C.disk_zero] using
      D.circuit_mem_frontier ⟨le_rfl, C.width_pos.le⟩ (D.angle.symm (unitCircleCut θ))
  change d ≤ Φ (finiteCoord (physicalValue e y₀ (centeredJordanBoundary J b θ))) at hθ
  rw [← hident, physicalValue_quotient e y₀ π he hx, finiteCoord_coe] at hθ
  exact hθ
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.SupportedProbability ===
section
open Set Filter MeasureTheory
noncomputable section
namespace CircleDomainRigidity
 theorem exists_probability_on_support {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) {K : Set X} (hK : MeasurableSet K)
    (hμ : ∀ᵐ x ∂(μ : Measure X), x ∈ K) :
    ∃ ν : ProbabilityMeasure K, ν.map measurable_subtype_coe.aemeasurable = μ := by
  let ν : Measure K := (μ : Measure X).comap Subtype.val
  have hrestrict : (μ : Measure X).restrict K = μ :=
    Measure.restrict_eq_self_of_ae_mem hμ
  have hmap : ν.map Subtype.val = (μ : Measure X) := by
    change ((μ : Measure X).comap ((↑) : K → X)).map Subtype.val = _
    rw [map_comap_subtype_coe hK, hrestrict]
  have hprob : IsProbabilityMeasure ν := by
    constructor
    have he := congrArg (fun σ : Measure X => σ univ) hmap
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ] at he
    exact he.trans (measure_univ : (μ : Measure X) univ = 1)
  refine ⟨⟨ν, hprob⟩, ?_⟩
  apply Subtype.ext
  exact hmap
variable {X : Type*} [MeasurableSpace X]
 public def supportedProbability (μ : ProbabilityMeasure X) (A : Set X)
    (hA : MeasurableSet A) (hmem : ∀ᵐ x ∂(μ : Measure X), x ∈ A) : ProbabilityMeasure A :=
  ⟨(μ : Measure X).comap Subtype.val, ⟨by
    rw [(MeasurableEmbedding.subtype_coe hA).comap_apply, image_univ, Subtype.range_coe]
    exact (measure_congr (ae_eq_univ.mpr hmem)).trans (measure_univ)⟩⟩
 theorem supportedProbability_map (μ : ProbabilityMeasure X) (A : Set X)
    (hA : MeasurableSet A) (hmem : ∀ᵐ x ∂(μ : Measure X), x ∈ A) :
    (supportedProbability μ A hA hmem).map measurable_subtype_coe.aemeasurable = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs]
  change (μ : Measure X).comap Subtype.val (Subtype.val ⁻¹' s) = (μ : Measure X) s
  rw [(MeasurableEmbedding.subtype_coe hA).comap_apply]
  rw [image_preimage_eq_inter_range, Subtype.range_coe]
  apply measure_congr
  filter_upwards [hmem] with x hx
  exact propext ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.ShrinkingHitEnergy ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
theorem tendsto_punctured_hit_energy {S : Type*} [Countable S]
    (m : S → ℝ≥0∞) (hm : (∑' s, m s ^ 2) ≠ ∞) (p : S) (U : ℕ → Set S)
    (hshrink : ∀ s ≠ p, ∀ᶠ n in atTop, s ∉ U n) :
    Tendsto (fun n => ∑' s, if s ∈ U n ∧ s ≠ p then m s ^ 2 else 0) atTop (𝓝 0) := by
  have hcover (s : S) : ∀ᶠ n in atTop, s ∈ {s | s ∉ U n ∨ s = p} := by
    by_cases hs : s = p
    · exact Eventually.of_forall fun _ => Or.inr hs
    · exact (hshrink s hs).mono fun _ hn => Or.inl hn
  have h := tendsto_deleted_series_zero (fun s => m s ^ 2) hm
    (fun n => {s | s ∉ U n ∨ s = p}) hcover
  convert h using 1
  funext n
  apply tsum_congr
  intro s
  by_cases hu : s ∈ U n <;> by_cases hs : s = p <;> simp [hu, hs]
theorem eventually_outside_shrinking_set {S : Type*} (U : ℕ → Set S)
    (hanti : Antitone U) (p : S) (hinter : (⋂ n, U n) ⊆ {p}) :
    ∀ s ≠ p, ∀ᶠ n in atTop, s ∉ U n := by
  intro s hsp
  have hn : ∃ n, s ∉ U n := by
    by_contra! h
    exact hsp (hinter (mem_iInter.mpr h))
  obtain ⟨n, hn⟩ := hn
  exact eventually_atTop.2 ⟨n, fun k hk hsk => hn (hanti hk hsk)⟩
theorem tendsto_punctured_hit_norm {S : Type*} [Countable S]
    (m : S → ℝ≥0∞) (hm : (∑' s, m s ^ 2) ≠ ∞) (p : S) (U : ℕ → Set S)
    (hshrink : ∀ s ≠ p, ∀ᶠ n in atTop, s ∉ U n) :
    Tendsto (fun n => countingSquareNorm
      (fun s => if s ∈ U n ∧ s ≠ p then m s else 0)) atTop (𝓝 0) := by
  have ht := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp
    (tendsto_punctured_hit_energy m hm p U hshrink)
  have he (n : ℕ) : (∑' s, if s ∈ U n ∧ s ≠ p then m s ^ 2 else 0) =
      ∑' s, (if s ∈ U n ∧ s ≠ p then m s else 0) ^ 2 := by
    apply tsum_congr
    intro s
    split_ifs <;> simp
  simpa only [he, countingSquareNorm, Function.comp_def,
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    using ht
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.UncountableHitTail ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
theorem tendsto_punctured_hit_energy_of_finite_tsum {S : Type*}
    (m : S → ℝ≥0∞) (hm : (∑' s, m s ^ 2) ≠ ∞) (p : S) (U : ℕ → Set S)
    (hshrink : ∀ s ≠ p, ∀ᶠ n in atTop, s ∉ U n) :
    Tendsto (fun n => ∑' s, if s ∈ U n ∧ s ≠ p then m s ^ 2 else 0) atTop (𝓝 0) := by
  let T := support (fun s => m s ^ 2)
  have hT : T.Countable := Summable.countable_support_ennreal hm
  let : Countable T := hT.to_subtype
  have hsum : (∑' t : T, m t.val ^ 2) ≠ ∞ := by
    simpa only [T, tsum_subtype_support] using hm
  have hcover (t : T) : ∀ᶠ n in atTop, t ∈ {t : T | t.val ∉ U n ∨ t.val = p} := by
    by_cases ht : t.val = p
    · exact Eventually.of_forall fun _ => Or.inr ht
    · exact (hshrink t.val ht).mono fun _ h => Or.inl h
  have ht := tendsto_deleted_series_zero (fun t : T => m t.val ^ 2) hsum
    (fun n => {t : T | t.val ∉ U n ∨ t.val = p}) hcover
  have he (n : ℕ) : (∑' t : T, if t.val ∉ U n ∨ t.val = p then 0 else m t.val ^ 2) =
      ∑' s, if s ∈ U n ∧ s ≠ p then m s ^ 2 else 0 := by
    have hc : (fun t : T => if t.val ∉ U n ∨ t.val = p then 0 else m t.val ^ 2) =
        fun t => if t.val ∈ U n ∧ t.val ≠ p then m t.val ^ 2 else 0 := by
      funext t
      by_cases hu : t.val ∈ U n <;> by_cases hp : t.val = p <;> simp [hu, hp]
    rw [hc]
    apply tsum_subtype_eq_of_support_subset
      (f := fun s : S => if s ∈ U n ∧ s ≠ p then m s ^ 2 else 0) (s := T)
    intro s hs
    by_contra hn
    have hz : m s ^ 2 = 0 := notMem_support.mp hn
    simp only [mem_support, ne_eq] at hs
    split_ifs at hs <;> simp_all
  convert ht using 1
  funext n
  rw [← he n]
  apply tsum_congr
  intro t
  by_cases hu : t.val ∈ U n <;> by_cases hp : t.val = p <;> simp [hu, hp]
theorem tendsto_punctured_hit_norm_of_finite_tsum {S : Type*}
    (m : S → ℝ≥0∞) (hm : (∑' s, m s ^ 2) ≠ ∞) (p : S) (U : ℕ → Set S)
    (hshrink : ∀ s ≠ p, ∀ᶠ n in atTop, s ∉ U n) :
    Tendsto (fun n => countingSquareNorm
      (fun s => if s ∈ U n ∧ s ≠ p then m s else 0)) atTop (𝓝 0) := by
  have ht := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp
    (tendsto_punctured_hit_energy_of_finite_tsum m hm p U hshrink)
  have he (n : ℕ) : (∑' s, if s ∈ U n ∧ s ≠ p then m s ^ 2 else 0) =
      ∑' s, (if s ∈ U n ∧ s ≠ p then m s else 0) ^ 2 := by
    apply tsum_congr
    intro s
    split_ifs <;> simp
  simpa only [he, countingSquareNorm, Function.comp_def,
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using ht
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SimpleArcPhysicalLocalization ===
section
open Set Function MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {G : Set Y} {U : Set X}
theorem simple_arc_physical_occupation (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (α : FinitePhysicalPath e y₀) (hi : Injective α.val) :
    dyadicPhysicalOccupation e y₀ α = (μH[1] : Measure Y).restrict
      ((physicalValue e y₀ ∘ α.val) '' (α.val ⁻¹' U)) :=
  le_antisymm (simple_arc_physical_occupation_le e hU y₀ α hi)
    (physical_image_hausdorff_le_occupation e hU y₀ α)
theorem simple_arc_physical_support (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (α : FinitePhysicalPath e y₀) (hi : Injective α.val)
    {W : Set Y} (hW : MeasurableSet W) (y : Y)
    (hout : ∀ t, α.val t ∈ U → physicalValue e y₀ (α.val t) ∉ W →
      physicalValue e y₀ (α.val t) = y) :
    (dyadicPhysicalOccupation e y₀ α).restrict W = dyadicPhysicalOccupation e y₀ α := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change dyadicPhysicalOccupation e y₀ α Wᶜ = 0
  rw [simple_arc_physical_occupation e hU y₀ α hi, Measure.restrict_apply hW.compl]
  let : NullSingletonClass (μH[1] : Measure Y) :=
    Measure.nullSingletonClass_hausdorff Y (by norm_num)
  apply measure_mono_null (t := {y})
  · rintro z ⟨hz, t, ht, rfl⟩
    exact hout t ht hz
  · exact measure_singleton y
theorem simple_subarc_physical_localized_le (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (γ α : FinitePhysicalPath e y₀)
    (hi : Injective α.val) (hs : range α.val ⊆ range γ.val)
    {W : Set Y} (hW : MeasurableSet W) (y : Y)
    (hout : ∀ t, α.val t ∈ U → physicalValue e y₀ (α.val t) ∉ W →
      physicalValue e y₀ (α.val t) = y) :
    dyadicPhysicalOccupation e y₀ α ≤ (dyadicPhysicalOccupation e y₀ γ).restrict W := by
  rw [← simple_arc_physical_support e hU y₀ α hi hW y hout]
  exact Measure.restrict_mono_measure (simple_subarc_physical_occupation_le e hU y₀ γ α hi hs) W
variable [MeasurableSpace X] [BorelSpace X]
omit [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace X] [BorelSpace X] in
lemma physicalValue_projects (e : G ≃ₜ U) (y₀ : Y) (π : Y → X)
    (hπ : ∀ y : G, π y.val = (e y).val) {x : X} (hx : x ∈ U) :
    π (physicalValue e y₀ x) = x := by
  simp only [physicalValue, dif_pos hx]
  rw [hπ]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
omit [BorelSpace X] in
theorem simple_subarc_physical_collar_le (e : G ≃ₜ U) (hU : IsOpen U)
    (y₀ : Y) (π : Y → X) (hπm : Measurable π)
    (hπ : ∀ y : G, π y.val = (e y).val)
    (γ α : FinitePhysicalPath e y₀)
    (hi : Injective α.val) (hs : range α.val ⊆ range γ.val)
    (V : Set X) (hV : MeasurableSet V)
    (hout : ∀ t, α.val t ∉ V → α.val t = α.val ⊥) :
    dyadicPhysicalOccupation e y₀ α ≤ (dyadicPhysicalOccupation e y₀ γ).restrict (π ⁻¹' V) := by
  apply simple_subarc_physical_localized_le e hU y₀ γ α hi hs (hπm hV)
    (physicalValue e y₀ (α.val ⊥))
  intro t ht hn
  apply congrArg (physicalValue e y₀)
  apply hout t
  simpa only [mem_preimage, physicalValue_projects e y₀ π hπ ht] using hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MeanArcLocalization ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  {G : Set Y} {U : Set X}
omit [MeasurableSpace X] [BorelSpace X] in
lemma physicalOccupationCode_localized_le (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (γ α : C(PathTime, X)) (hγ : physicalDomainLength e y₀ γ < ∞)
    (hi : Injective α) (hs : range α ⊆ range γ)
    {W : Set Y} (hW : MeasurableSet W) (y : Y)
    (hout : ∀ t, α t ∈ U → physicalValue e y₀ (α t) ∉ W → physicalValue e y₀ (α t) = y) :
    physicalOccupationCode e y₀ α ≤ (physicalOccupationCode e y₀ γ).restrict W := by
  have hα : physicalDomainLength e y₀ α < ∞ :=
    (simple_subarc_physical_length_le e hU y₀ ⟨γ, hγ⟩ α hi hs).trans_lt hγ
  rw [physicalOccupationCode_eq e y₀ ⟨α, hα⟩, physicalOccupationCode_eq e y₀ ⟨γ, hγ⟩]
  exact simple_subarc_physical_localized_le e hU y₀ ⟨γ, hγ⟩ ⟨α, hα⟩ hi hs hW y hout
omit [BorelSpace X] in
lemma physicalOccupationCode_collar_le (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (π : Y → X) (hπm : Measurable π) (hπ : ∀ y : G, π y.val = (e y).val)
    (γ α : C(PathTime, X)) (hγ : physicalDomainLength e y₀ γ < ∞)
    (hi : Injective α) (hs : range α ⊆ range γ)
    (V : Set X) (hV : MeasurableSet V) (hout : ∀ t, α t ∉ V → α t = α ⊥) :
    physicalOccupationCode e y₀ α ≤ (physicalOccupationCode e y₀ γ).restrict (π ⁻¹' V) := by
  apply physicalOccupationCode_localized_le e hU y₀ γ α hγ hi hs (hπm hV)
    (physicalValue e y₀ (α ⊥))
  intro t ht hn
  apply congrArg (physicalValue e y₀)
  apply hout t
  simpa only [mem_preimage, physicalValue_projects e y₀ π hπ ht] using hn
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
  [MeasurableSpace C(PathTime, Y)] [BorelSpace C(PathTime, Y)]
omit [BorelSpace X] in
lemma meanPhysicalOccupation_map_collar_le (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Y)
    (π : Y → X) (hπm : Measurable π) (hπ : ∀ y : G, π y.val = (e y).val)
    (μ : ProbabilityMeasure C(PathTime, X)) (f : C(PathTime, X) → C(PathTime, X))
    (hfm : AEMeasurable f (μ : Measure C(PathTime, X)))
    (V : Set X) (hV : MeasurableSet V)
    (hgood : ∀ᵐ γ ∂(μ : Measure C(PathTime, X)),
      physicalDomainLength e y₀ γ < ∞ ∧ Injective (f γ) ∧ range (f γ) ⊆ range γ ∧
      ∀ t, (f γ) t ∉ V → (f γ) t = (f γ) ⊥) :
    meanPhysicalOccupation e y₀ (μ.map hfm) ≤ (meanPhysicalOccupation e y₀ μ).restrict (π ⁻¹' V) := by
  apply Measure.le_iff.mpr
  intro S hS
  have hm : Measurable (fun γ => physicalOccupationCode e y₀ γ S) :=
    (Measure.measurable_coe hS).comp (measurable_physicalOccupationCode e hU y₀)
  rw [meanPhysicalOccupation_apply e hU y₀ _ hS, ProbabilityMeasure.toMeasure_map,
    lintegral_map' hm.aemeasurable hfm, Measure.restrict_apply hS,
    meanPhysicalOccupation_apply e hU y₀ _ (hS.inter (hπm hV))]
  apply lintegral_mono_ae
  filter_upwards [hgood] with γ hγ
  have h := physicalOccupationCode_collar_le e hU y₀ π hπm hπ γ (f γ)
    hγ.1 hγ.2.1 hγ.2.2.1 V hV hγ.2.2.2 S
  rwa [Measure.restrict_apply hS] at h
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CompactPhysicalArcLaw ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem exists_compact_physical_arc_law
    (hselect : BorelPathRelationSelection)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀ y : G, π y.val = (e y).val)
    (μ : ProbabilityMeasure C(PathTime, Sphere)) (V : Set Sphere) (hV : IsOpen V)
    (b : Sphere)
    (hμ : ∀ᵐ γ : C(PathTime, Sphere) ∂(μ : Measure C(PathTime, Sphere)),
      γ ⊥ ∉ V ∧ γ ⊤ ∈ V ∧ γ ⊤ = b ∧ physicalDomainLength e y₀ γ < ∞) :
    ∃ (K : Set C(PathTime, Sphere)) (η : ProbabilityMeasure C(PathTime, Sphere)),
      IsCompact K ∧
      (∀ α ∈ K, α ∈ terminalArcSet V b ∧ physicalDomainLength e y₀ α < ∞) ∧
      (∀ᵐ α ∂(η : Measure C(PathTime, Sphere)), α ∈ K) ∧
      (∀ x, pathHitProbability η x ≤ 2 * pathHitProbability μ x) ∧
      (∀ x ∉ closure V, pathHitProbability η x = 0) ∧
      meanPhysicalOccupation e y₀ η ≤
        (2 : ℝ≥0∞) • (meanPhysicalOccupation e y₀ μ).restrict (π ⁻¹' V) := by
  obtain ⟨f, hfm, hf⟩ := exists_measurable_terminal_arc_selector hselect harcs μ V hV
  have hends : ∀ᵐ γ : C(PathTime, Sphere) ∂(μ : Measure C(PathTime, Sphere)),
      γ ⊥ ∉ V ∧ γ ⊤ ∈ V := hμ.mono fun _ h => ⟨h.1, h.2.1⟩
  have hgood : ∀ᵐ γ : C(PathTime, Sphere) ∂(μ : Measure C(PathTime, Sphere)),
      physicalDomainLength e y₀ γ < ∞ ∧ Injective (f γ) ∧ range (f γ) ⊆ range γ ∧
      ∀ t, (f γ) t ∉ V → (f γ) t = (f γ) ⊥ := by
    filter_upwards [hμ] with γ hγ
    obtain ⟨hi, h0, _, hs, _, _⟩ := terminal_arc_selector_properties hV hf γ hγ.1 hγ.2.1
    refine ⟨hγ.2.2.2, hi, ?_, ?_⟩
    · exact hs.trans (image_subset_range γ _)
    · intro t ht
      exact (lastEntryTail_outside γ V (hs (mem_range_self t)) ht).trans h0.symm
  have hfinite : ∀ᵐ α : C(PathTime, Sphere) ∂(μ.map hfm : Measure C(PathTime, Sphere)),
      physicalDomainLength e y₀ α < ∞ := by
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff hfm (measurableSet_finitePhysicalDomainLength e hU y₀)).mpr
    filter_upwards [hgood] with γ hγ
    exact (simple_subarc_physical_length_le e hU y₀ ⟨γ, hγ.1⟩ (f γ) hγ.2.1 hγ.2.2.1).trans_lt hγ.1
  let S := terminalArcSet V b ∩ {α : C(PathTime, Sphere) | physicalDomainLength e y₀ α < ∞}
  have hS : MeasurableSet S := (measurableSet_terminalArcSet V hV b).inter
    (measurableSet_finitePhysicalDomainLength e hU y₀)
  have hall : ∀ᵐ α : C(PathTime, Sphere) ∂(μ.map hfm : Measure C(PathTime, Sphere)), α ∈ S := by
    filter_upwards [terminalArcLaw_mem μ V hV b f hfm hf
      (hμ.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩), hfinite] with α hα hfα
    exact ⟨hα, hfα⟩
  have hmass : (μ.map hfm : Measure C(PathTime, Sphere)) S = 1 := by
    rw [← measure_univ (μ := (μ.map hfm : Measure C(PathTime, Sphere)))]
    exact measure_congr (ae_eq_univ.mpr hall)
  obtain ⟨K, hKS, hK, hhalf⟩ := hS.exists_lt_isCompact
    (show (1/2 : ℝ≥0∞) < (μ.map hfm : Measure C(PathTime, Sphere)) S by rw [hmass]; norm_num)
  have hpos : (μ.map hfm : Measure C(PathTime, Sphere)) K ≠ 0 :=
    ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 1/2).trans hhalf)
  let η := restrictProbability (μ.map hfm) K hpos
  have hηle : (η : Measure C(PathTime, Sphere)) ≤
      (2 : ℝ≥0∞) • (μ.map hfm : Measure C(PathTime, Sphere)) :=
    restrictProbability_le_two (μ.map hfm) K hhalf.le
  refine ⟨K, η, hK, hKS, restrictProbability_ae_mem (μ.map hfm) K hpos hK.measurableSet, ?_, ?_, ?_⟩
  · intro x
    exact (hηle _).trans (mul_le_mul' le_rfl
      (terminalArcLaw_hit_le μ V hV f hfm hf hends x))
  · intro x hx
    apply le_antisymm ?_ bot_le
    have h := hηle {α | ∃ t : PathTime, α t = x}
    change pathHitProbability η x ≤ 2 * pathHitProbability (μ.map hfm) x at h
    rw [terminalArcLaw_hit_eq_zero μ V hV f hfm hf hends hx, mul_zero] at h
    exact h
  · apply (meanPhysicalOccupation_mono e hU y₀ η (μ.map hfm) 2 hηle).trans
    apply Measure.le_iff.mpr
    intro S hS
    simpa only [Measure.smul_apply, smul_eq_mul] using
      mul_le_mul' (le_refl (2 : ℝ≥0∞))
        ((meanPhysicalOccupation_map_collar_le e hU y₀ π hπ.measurable he
          μ f hfm V hV.measurableSet hgood) S)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.DominatedDensity ===
section
open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MeasurableSpace X]
theorem exists_density_le_of_domination (σ ν : Measure X) [SigmaFinite σ] [SigmaFinite ν]
    (g : X → ℝ≥0∞) (h : ν ≤ σ.withDensity g) :
    ∃ f : X → ℝ≥0∞, Measurable f ∧ ν = σ.withDensity f ∧ f ≤ᵐ[σ] g := by
  have hac : ν ≪ σ := (Measure.absolutelyContinuous_of_le h).trans (withDensity_absolutelyContinuous σ g)
  refine ⟨ν.rnDeriv σ, Measure.measurable_rnDeriv ν σ,
    (Measure.withDensity_rnDeriv_eq ν σ hac).symm, ?_⟩
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv ν σ)
  intro S hS _
  rw [← withDensity_apply _ hS, ← withDensity_apply _ hS]
  exact (Measure.withDensity_rnDeriv_le ν σ S).trans (h S)
theorem exists_localized_density_of_square_domination (σ ν : Measure X) [IsFiniteMeasure σ]
    (g : X → ℝ≥0∞) (hg : Measurable g) (he : (∫⁻ x, g x ^ 2 ∂σ) < ∞)
    (W : Set X) (hW : MeasurableSet W)
    (h : ν ≤ (2 : ℝ≥0∞) • (σ.withDensity g).restrict W) :
    ∃ f : X → ℝ≥0∞, Measurable f ∧ ν = σ.withDensity f ∧
      f ≤ᵐ[σ] (fun x => 2 * W.indicator g x) := by
  have hmass : (σ.withDensity g) univ < ∞ :=
    (mass_le_densityMassBound σ hg le_rfl).trans_lt (densityMassBound_lt_top σ he)
  let : IsFiniteMeasure (σ.withDensity g) := ⟨hmass⟩
  have hfin : ((2 : ℝ≥0∞) • (σ.withDensity g).restrict W) univ < ∞ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)
  let : IsFiniteMeasure ν := ⟨(h univ).trans_lt hfin⟩
  apply exists_density_le_of_domination σ ν (fun x => 2 * W.indicator g x)
  convert h using 1
  change σ.withDensity ((2 : ℝ≥0∞) • W.indicator g) = _
  rw [withDensity_smul 2 (hg.indicator hW), withDensity_indicator hW,
    restrict_withDensity hW]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactArcReduction ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem exists_compact_arc_reduction
    (hselect : BorelPathRelationSelection)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀ y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    (P : ProbabilityMeasure (BasePathCode d))
    (σ : Measure Sphere) [IsFiniteMeasure σ] (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanCodeOccupation d P = σ.withDensity g)
    (henergy : (∫⁻ x, g x ^ 2 ∂σ) < ∞)
    (V : Set Sphere) (hV : IsOpen V) (hanchor : Disjoint d.anchor V) (hb : d.target ∈ V) :
    ∃ (K : Set C(PathTime, Sphere)) (η : ProbabilityMeasure C(PathTime, Sphere))
      (gη : Sphere → ℝ≥0∞),
      IsCompact K ∧
      (∀ α ∈ K, α ∈ terminalArcSet V d.target ∧
        physicalDomainLength d.domainEquiv d.basePoint α < ∞) ∧
      (∀ᵐ α ∂(η : Measure C(PathTime, Sphere)), α ∈ K) ∧
      Measurable gη ∧ meanPhysicalOccupation d.domainEquiv d.basePoint η = σ.withDensity gη ∧
      (gη ≤ᵐ[σ] fun x => 2 * (π ⁻¹' V ∩ d.physicalDomain).indicator g x) ∧
      (∀ x, pathHitProbability η x ≤ 2 * pathHitProbability (codePathLaw d P) x) ∧
      (∀ x ∉ closure V, pathHitProbability η x = 0) := by
  obtain ⟨K, η, hK, hKS, hη, hhit, hout, hbound⟩ :=
    exists_compact_physical_arc_law hselect harcs d.domainEquiv hU d.basePoint π hπ he
      (codePathLaw d P) V hV d.target (codePathLaw_collar_endpoints d hU P V hV hanchor hb)
  rw [meanPhysicalOccupation_codePathLaw d hU P, hocc] at hbound
  have hmem : ∀ᵐ x ∂σ.withDensity g, x ∈ d.physicalDomain := by
    rw [ae_iff]
    exact hocc ▸ meanCodeOccupation_compl d hU hG P
  have hset : (π ⁻¹' V ∩ d.physicalDomain : Set Sphere) =ᵐ[σ.withDensity g] π ⁻¹' V := by
    filter_upwards [hmem] with x hx
    exact propext ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  have hbound' : meanPhysicalOccupation d.domainEquiv d.basePoint η ≤
      (2 : ℝ≥0∞) • (σ.withDensity g).restrict (π ⁻¹' V ∩ d.physicalDomain) := by
    rwa [Measure.restrict_congr_set hset]
  obtain ⟨gη, hgη, hηg, hle⟩ := exists_localized_density_of_square_domination σ
    (meanPhysicalOccupation d.domainEquiv d.basePoint η) g hg henergy
    (π ⁻¹' V ∩ d.physicalDomain) ((hπ.measurable hV.measurableSet).inter hG.measurableSet) hbound'
  exact ⟨K, η, gη, hK, hKS, hη, hgη, hηg, hle, hhit, hout⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.ArcReductionNormBounds ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
theorem countingSquareNorm_twice {S : Type*} (m : S → ℝ≥0∞) :
    countingSquareNorm (fun s => 2 * m s) = 2 * countingSquareNorm m := by
  simp only [countingSquareNorm, mul_pow]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have htwo : ((2 : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) = 2 := by
    simpa only [Nat.cast_ofNat, one_div] using ENNReal.pow_rpow_inv_natCast (by decide : (2 : ℕ) ≠ 0) (2 : ℝ≥0∞)
  rw [htwo]
theorem arc_density_squareNorm_le
    {X : Type*} [MeasurableSpace X] (σ : Measure X)
    (g f : X → ℝ≥0∞) (hg : Measurable g) (W : Set X) (hW : MeasurableSet W)
    (hf : f ≤ᵐ[σ] fun x => 2 * W.indicator g x) :
    (∫⁻ x, f x ^ 2 ∂σ) ^ (1 / 2 : ℝ) ≤
      2 * (∫⁻ x in W, g x ^ 2 ∂σ) ^ (1 / 2 : ℝ) := by
  have hbound : (∫⁻ x, f x ^ 2 ∂σ) ≤ (2 : ℝ≥0∞) ^ 2 * ∫⁻ x in W, g x ^ 2 ∂σ := by
    calc
      _ ≤ ∫⁻ x, (2 * W.indicator g x) ^ 2 ∂σ :=
        lintegral_mono_ae (hf.mono fun x hx => pow_le_pow_left' hx 2)
      _ = _ := by
        have he : (fun x => (2 * W.indicator g x) ^ 2) =
            fun x => (2 : ℝ≥0∞) ^ 2 * W.indicator (fun x => g x ^ 2) x := by
          funext x
          by_cases hx : x ∈ W <;> simp [hx, mul_pow]
        rw [he, lintegral_const_mul _ ((hg.pow_const 2).indicator hW), lintegral_indicator hW]
  calc
    _ ≤ ((2 : ℝ≥0∞) ^ 2 * ∫⁻ x in W, g x ^ 2 ∂σ) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hbound (by norm_num)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      have htwo : ((2 : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) = 2 := by
        simpa only [Nat.cast_ofNat, one_div] using ENNReal.pow_rpow_inv_natCast (by decide : (2 : ℕ) ≠ 0) (2 : ℝ≥0∞)
      rw [htwo]
theorem arc_hit_squareNorm_le {S : Type*} (m h : S → ℝ≥0∞) (p : S) (W : Set S)
    (hle : ∀ s, h s ≤ 2 * m s) (hout : ∀ s ∉ W, h s = 0) :
    countingSquareNorm (fun s => if s ≠ p then h s else 0) ≤
      2 * countingSquareNorm (fun s => if s ∈ W ∧ s ≠ p then m s else 0) := by
  calc
    _ ≤ countingSquareNorm (fun s => 2 * (if s ∈ W ∧ s ≠ p then m s else 0)) := by
      apply countingSquareNorm_mono
      intro s
      by_cases hp : s = p
      · simp [hp]
      · by_cases hs : s ∈ W
        · simpa only [hp, ne_eq, not_false_eq_true, hs, and_self, ite_true] using hle s
        · simp [hp, hs, hout s hs]
    _ = _ := countingSquareNorm_twice _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactArcIntersections ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem exists_compact_physical_arc_law_with_selection
    (hselect : BorelPathRelationSelection)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀ y : G, π y.val = (e y).val)
    (μ : ProbabilityMeasure C(PathTime, Sphere)) (V : Set Sphere) (hV : IsOpen V)
    (b : Sphere)
    (hμ : ∀ᵐ γ : C(PathTime, Sphere) ∂(μ : Measure C(PathTime, Sphere)),
      γ ⊥ ∉ V ∧ γ ⊤ ∈ V ∧ γ ⊤ = b ∧ physicalDomainLength e y₀ γ < ∞) :
    ∃ (K : Set C(PathTime, Sphere)) (η : ProbabilityMeasure C(PathTime, Sphere)),
      IsCompact K ∧
      (∀ α ∈ K, α ∈ terminalArcSet V b ∧ physicalDomainLength e y₀ α < ∞) ∧
      (∀ᵐ α ∂(η : Measure C(PathTime, Sphere)), α ∈ K) ∧
      (∀ x, pathHitProbability η x ≤ 2 * pathHitProbability μ x) ∧
      (∀ x ∉ closure V, pathHitProbability η x = 0) ∧
      meanPhysicalOccupation e y₀ η ≤
        (2 : ℝ≥0∞) • (meanPhysicalOccupation e y₀ μ).restrict (π ⁻¹' V) ∧
      (∀ H : Set Sphere, IsClosed H →
        (∫⁻ α, pathImageCount H α ∂(η : Measure C(PathTime, Sphere))) ≤
          2 * ∫⁻ γ, pathImageCount H γ ∂(μ : Measure C(PathTime, Sphere))) ∧
      IsSubarcLawReduction μ η := by
  obtain ⟨f, hfm, hf⟩ := exists_measurable_terminal_arc_selector hselect harcs μ V hV
  have hends : ∀ᵐ γ : C(PathTime, Sphere) ∂(μ : Measure C(PathTime, Sphere)),
      γ ⊥ ∉ V ∧ γ ⊤ ∈ V := hμ.mono fun _ h => ⟨h.1, h.2.1⟩
  have hgood : ∀ᵐ γ : C(PathTime, Sphere) ∂(μ : Measure C(PathTime, Sphere)),
      physicalDomainLength e y₀ γ < ∞ ∧ Injective (f γ) ∧ range (f γ) ⊆ range γ ∧
      ∀ t, (f γ) t ∉ V → (f γ) t = (f γ) ⊥ := by
    filter_upwards [hμ] with γ hγ
    obtain ⟨hi, h0, _, hs, _, _⟩ := terminal_arc_selector_properties hV hf γ hγ.1 hγ.2.1
    refine ⟨hγ.2.2.2, hi, ?_, ?_⟩
    · exact hs.trans (image_subset_range γ _)
    · intro t ht
      exact (lastEntryTail_outside γ V (hs (mem_range_self t)) ht).trans h0.symm
  have hfinite : ∀ᵐ α : C(PathTime, Sphere) ∂(μ.map hfm : Measure C(PathTime, Sphere)),
      physicalDomainLength e y₀ α < ∞ := by
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff hfm (measurableSet_finitePhysicalDomainLength e hU y₀)).mpr
    filter_upwards [hgood] with γ hγ
    exact (simple_subarc_physical_length_le e hU y₀ ⟨γ, hγ.1⟩ (f γ) hγ.2.1 hγ.2.2.1).trans_lt hγ.1
  let S := terminalArcSet V b ∩ {α : C(PathTime, Sphere) | physicalDomainLength e y₀ α < ∞}
  have hS : MeasurableSet S := (measurableSet_terminalArcSet V hV b).inter
    (measurableSet_finitePhysicalDomainLength e hU y₀)
  have hall : ∀ᵐ α : C(PathTime, Sphere) ∂(μ.map hfm : Measure C(PathTime, Sphere)), α ∈ S := by
    filter_upwards [terminalArcLaw_mem μ V hV b f hfm hf
      (hμ.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩), hfinite] with α hα hfα
    exact ⟨hα, hfα⟩
  have hmass : (μ.map hfm : Measure C(PathTime, Sphere)) S = 1 := by
    rw [← measure_univ (μ := (μ.map hfm : Measure C(PathTime, Sphere)))]
    exact measure_congr (ae_eq_univ.mpr hall)
  obtain ⟨K, hKS, hK, hhalf⟩ := hS.exists_lt_isCompact
    (show (1/2 : ℝ≥0∞) < (μ.map hfm : Measure C(PathTime, Sphere)) S by rw [hmass]; norm_num)
  have hpos : (μ.map hfm : Measure C(PathTime, Sphere)) K ≠ 0 :=
    ne_of_gt ((by norm_num : (0 : ℝ≥0∞) < 1/2).trans hhalf)
  let η := restrictProbability (μ.map hfm) K hpos
  have hηle : (η : Measure C(PathTime, Sphere)) ≤
      (2 : ℝ≥0∞) • (μ.map hfm : Measure C(PathTime, Sphere)) :=
    restrictProbability_le_two (μ.map hfm) K hhalf.le
  refine ⟨K, η, hK, hKS, restrictProbability_ae_mem (μ.map hfm) K hpos hK.measurableSet, ?_, ?_, ?_, ?_,
    ⟨f, hfm, hgood.mono (fun _ h => h.2.2.1), hηle⟩⟩
  · intro x
    exact (hηle _).trans (mul_le_mul' le_rfl
      (terminalArcLaw_hit_le μ V hV f hfm hf hends x))
  · intro x hx
    apply le_antisymm ?_ bot_le
    have h := hηle {α | ∃ t : PathTime, α t = x}
    change pathHitProbability η x ≤ 2 * pathHitProbability (μ.map hfm) x at h
    rw [terminalArcLaw_hit_eq_zero μ V hV f hfm hf hends hx, mul_zero] at h
    exact h
  · apply (meanPhysicalOccupation_mono e hU y₀ η (μ.map hfm) 2 hηle).trans
    apply Measure.le_iff.mpr
    intro S hS
    simpa only [Measure.smul_apply, smul_eq_mul] using
      mul_le_mul' (le_refl (2 : ℝ≥0∞))
        ((meanPhysicalOccupation_map_collar_le e hU y₀ π hπ.measurable he
          μ f hfm V hV.measurableSet hgood) S)
  · intro H hH
    apply mean_subarc_intersections_le μ η f hfm _ hηle hH
    exact hgood.mono fun _ h => h.2.2.1
theorem exists_compact_physical_arc_law_with_intersections
    (hselect : BorelPathRelationSelection)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    {G U : Set Sphere} (e : G ≃ₜ U) (hU : IsOpen U) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀ y : G, π y.val = (e y).val)
    (μ : ProbabilityMeasure C(PathTime, Sphere)) (V : Set Sphere) (hV : IsOpen V)
    (b : Sphere)
    (hμ : ∀ᵐ γ : C(PathTime, Sphere) ∂(μ : Measure C(PathTime, Sphere)),
      γ ⊥ ∉ V ∧ γ ⊤ ∈ V ∧ γ ⊤ = b ∧ physicalDomainLength e y₀ γ < ∞) :
    ∃ (K : Set C(PathTime, Sphere)) (η : ProbabilityMeasure C(PathTime, Sphere)),
      IsCompact K ∧
      (∀ α ∈ K, α ∈ terminalArcSet V b ∧ physicalDomainLength e y₀ α < ∞) ∧
      (∀ᵐ α ∂(η : Measure C(PathTime, Sphere)), α ∈ K) ∧
      (∀ x, pathHitProbability η x ≤ 2 * pathHitProbability μ x) ∧
      (∀ x ∉ closure V, pathHitProbability η x = 0) ∧
      meanPhysicalOccupation e y₀ η ≤
        (2 : ℝ≥0∞) • (meanPhysicalOccupation e y₀ μ).restrict (π ⁻¹' V) ∧
      ∀ H : Set Sphere, IsClosed H →
        (∫⁻ α, pathImageCount H α ∂(η : Measure C(PathTime, Sphere))) ≤
          2 * ∫⁻ γ, pathImageCount H γ ∂(μ : Measure C(PathTime, Sphere)) := by
  obtain ⟨K, η, hK, hKS, hη, hhit, hout, hocc, hcounts, _⟩ :=
    exists_compact_physical_arc_law_with_selection hselect harcs e hU y₀ π hπ he μ V hV b hμ
  exact ⟨K, η, hK, hKS, hη, hhit, hout, hocc, hcounts⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CompactReductionIntersections ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem exists_compact_arc_reduction_with_selection
    (hselect : BorelPathRelationSelection)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀ y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    (P : ProbabilityMeasure (BasePathCode d))
    (σ : Measure Sphere) [IsFiniteMeasure σ] (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanCodeOccupation d P = σ.withDensity g)
    (henergy : (∫⁻ x, g x ^ 2 ∂σ) < ∞)
    (V : Set Sphere) (hV : IsOpen V) (hanchor : Disjoint d.anchor V) (hb : d.target ∈ V) :
    ∃ (K : Set C(PathTime, Sphere)) (η : ProbabilityMeasure C(PathTime, Sphere))
      (gη : Sphere → ℝ≥0∞),
      IsCompact K ∧
      (∀ α ∈ K, α ∈ terminalArcSet V d.target ∧
        physicalDomainLength d.domainEquiv d.basePoint α < ∞) ∧
      (∀ᵐ α ∂(η : Measure C(PathTime, Sphere)), α ∈ K) ∧
      Measurable gη ∧ meanPhysicalOccupation d.domainEquiv d.basePoint η = σ.withDensity gη ∧
      (gη ≤ᵐ[σ] fun x => 2 * (π ⁻¹' V ∩ d.physicalDomain).indicator g x) ∧
      (∀ x, pathHitProbability η x ≤ 2 * pathHitProbability (codePathLaw d P) x) ∧
      (∀ x ∉ closure V, pathHitProbability η x = 0) ∧
      (∀ H : Set Sphere, IsClosed H →
        (∫⁻ α, pathImageCount H α ∂(η : Measure C(PathTime, Sphere))) ≤
          2 * ∫⁻ γ, pathImageCount H γ ∂(codePathLaw d P : Measure C(PathTime, Sphere))) ∧
      IsSubarcLawReduction (codePathLaw d P) η := by
  obtain ⟨K, η, hK, hKS, hη, hhit, hout, hbound, hcounts, hsel⟩ :=
    exists_compact_physical_arc_law_with_selection hselect harcs d.domainEquiv hU d.basePoint π hπ he
      (codePathLaw d P) V hV d.target (codePathLaw_collar_endpoints d hU P V hV hanchor hb)
  rw [meanPhysicalOccupation_codePathLaw d hU P, hocc] at hbound
  have hmem : ∀ᵐ x ∂σ.withDensity g, x ∈ d.physicalDomain := by
    rw [ae_iff]
    exact hocc ▸ meanCodeOccupation_compl d hU hG P
  have hset : (π ⁻¹' V ∩ d.physicalDomain : Set Sphere) =ᵐ[σ.withDensity g] π ⁻¹' V := by
    filter_upwards [hmem] with x hx
    exact propext ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  have hbound' : meanPhysicalOccupation d.domainEquiv d.basePoint η ≤
      (2 : ℝ≥0∞) • (σ.withDensity g).restrict (π ⁻¹' V ∩ d.physicalDomain) := by
    rwa [Measure.restrict_congr_set hset]
  obtain ⟨gη, hgη, hηg, hle⟩ := exists_localized_density_of_square_domination σ
    (meanPhysicalOccupation d.domainEquiv d.basePoint η) g hg henergy
    (π ⁻¹' V ∩ d.physicalDomain) ((hπ.measurable hV.measurableSet).inter hG.measurableSet) hbound'
  exact ⟨K, η, gη, hK, hKS, hη, hgη, hηg, hle, hhit, hout, hcounts, hsel⟩
theorem exists_compact_arc_reduction_with_intersections
    (hselect : BorelPathRelationSelection)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀ y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    (P : ProbabilityMeasure (BasePathCode d))
    (σ : Measure Sphere) [IsFiniteMeasure σ] (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanCodeOccupation d P = σ.withDensity g)
    (henergy : (∫⁻ x, g x ^ 2 ∂σ) < ∞)
    (V : Set Sphere) (hV : IsOpen V) (hanchor : Disjoint d.anchor V) (hb : d.target ∈ V) :
    ∃ (K : Set C(PathTime, Sphere)) (η : ProbabilityMeasure C(PathTime, Sphere))
      (gη : Sphere → ℝ≥0∞),
      IsCompact K ∧
      (∀ α ∈ K, α ∈ terminalArcSet V d.target ∧
        physicalDomainLength d.domainEquiv d.basePoint α < ∞) ∧
      (∀ᵐ α ∂(η : Measure C(PathTime, Sphere)), α ∈ K) ∧
      Measurable gη ∧ meanPhysicalOccupation d.domainEquiv d.basePoint η = σ.withDensity gη ∧
      (gη ≤ᵐ[σ] fun x => 2 * (π ⁻¹' V ∩ d.physicalDomain).indicator g x) ∧
      (∀ x, pathHitProbability η x ≤ 2 * pathHitProbability (codePathLaw d P) x) ∧
      (∀ x ∉ closure V, pathHitProbability η x = 0) ∧
      ∀ H : Set Sphere, IsClosed H →
        (∫⁻ α, pathImageCount H α ∂(η : Measure C(PathTime, Sphere))) ≤
          2 * ∫⁻ γ, pathImageCount H γ ∂(codePathLaw d P : Measure C(PathTime, Sphere)) := by
  obtain ⟨K, η, gη, hK, hKS, hη, hgη, hoccη, hle, hhit, hout, hcounts, _⟩ :=
    exists_compact_arc_reduction_with_selection hselect harcs d hU hG π hπ he P σ g hg
      hocc henergy V hV hanchor hb
  exact ⟨K, η, gη, hK, hKS, hη, hgη, hoccη, hle, hhit, hout, hcounts⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SmallCompactArcReduction ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology Classical
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem eventually_exists_small_compact_arc_law_with_selection
    (hselect : BorelPathRelationSelection)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀ y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    (P : ProbabilityMeasure (BasePathCode d))
    (σ : Measure Sphere) [IsFiniteMeasure σ] (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanCodeOccupation d P = σ.withDensity g)
    (henergy : (∫⁻ x, g x ^ 2 ∂σ) < ∞)
    (hb : d.target ∈ d.dust) (htarget : d.target ∉ d.quotientDomain)
    (hhit : (∑' s : d.dust, pathHitProbability (codePathLaw d P) s.val ^ 2) < ∞)
    (V : ℕ → Set Sphere) (hV : ∀ n, IsOpen (V n))
    (hanchor : ∀ n, Disjoint d.anchor (V n)) (hbV : ∀ n, d.target ∈ V n)
    (hanti : Antitone V) (hshrink : (⋂ n, closure (V n)) ⊆ {d.target})
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∃ (K : Set C(PathTime, Sphere)) (η : ProbabilityMeasure C(PathTime, Sphere))
        (gη : Sphere → ℝ≥0∞),
        IsCompact K ∧
        (∀ α ∈ K, α ∈ terminalArcSet (V n) d.target ∧
          physicalDomainLength d.domainEquiv d.basePoint α < ∞) ∧
        (∀ᵐ α ∂(η : Measure C(PathTime, Sphere)), α ∈ K) ∧
        Measurable gη ∧ meanPhysicalOccupation d.domainEquiv d.basePoint η = σ.withDensity gη ∧
        (gη ≤ᵐ[σ] fun x => 2 * (π ⁻¹' V n ∩ d.physicalDomain).indicator g x) ∧
        (∀ x, pathHitProbability η x ≤ 2 * pathHitProbability (codePathLaw d P) x) ∧
        (∀ x ∉ closure (V n), pathHitProbability η x = 0) ∧
        (∫⁻ x, gη x ^ 2 ∂σ) ^ (1 / 2 : ℝ) +
          countingSquareNorm (fun s : d.dust =>
            if s ≠ ⟨d.target, hb⟩ then pathHitProbability η s.val else 0) < ε ∧
        (∀ H : Set Sphere, IsClosed H →
          (∫⁻ α, pathImageCount H α ∂(η : Measure C(PathTime, Sphere))) ≤
            2 * ∫⁻ γ, pathImageCount H γ ∂(codePathLaw d P : Measure C(PathTime, Sphere))) ∧
        IsSubarcLawReduction (codePathLaw d P) η := by
  let A : ℕ → Set Sphere := fun n => π ⁻¹' V n ∩ d.physicalDomain
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    (hπ.measurable (hV n).measurableSet).inter hG.measurableSet
  have hAa : Antitone A := fun i j hij x hx => ⟨hanti hij hx.1, hx.2⟩
  have hAi : (⋂ n, A n) ⊆ d.physicalDomainᶜ := by
    intro x hx hxG
    have hpx : π x = d.target := hshrink (mem_iInter.mpr fun n =>
      subset_closure (mem_iInter.mp hx n).1)
    have hu : π x ∈ d.quotientDomain := by
      rw [he ⟨x, hxG⟩]
      exact (d.domainEquiv ⟨x, hxG⟩).property
    exact htarget (hpx ▸ hu)
  have hE := tendsto_shrinking_occupation_energy d hU hG P σ g hg hocc henergy A hAm hAa hAi
  have hgNorm : Tendsto (fun n => (∫⁻ x in A n, g x ^ 2 ∂σ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hE
  let W : ℕ → Set d.dust := fun n => {s | s.val ∈ closure (V n)}
  have hWa : Antitone (fun n => closure (V n)) := fun i j hij => closure_mono (hanti hij)
  have hW : ∀ s : d.dust, s ≠ ⟨d.target, hb⟩ → ∀ᶠ n in atTop, s ∉ W n := by
    intro s hs
    exact eventually_outside_shrinking_set (fun n => closure (V n)) hWa d.target hshrink
      s.val (fun h => hs (Subtype.ext h))
  have hmNorm := tendsto_punctured_hit_norm_of_finite_tsum
    (fun s : d.dust => pathHitProbability (codePathLaw d P) s.val) hhit.ne
    ⟨d.target, hb⟩ W hW
  have hsum := (ENNReal.Tendsto.const_mul hgNorm (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ∞))).add
    (ENNReal.Tendsto.const_mul hmNorm (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ∞)))
  simp only [mul_zero, add_zero] at hsum
  filter_upwards [hsum.eventually (gt_mem_nhds hε)] with n hn
  obtain ⟨K, η, gη, hK, hKS, hη, hgm, hgmean, hgl, hhi, hho, hcounts, hsel⟩ :=
    exists_compact_arc_reduction_with_selection hselect harcs d hU hG π hπ he P σ g hg hocc henergy
      (V n) (hV n) (hanchor n) (hbV n)
  refine ⟨K, η, gη, hK, hKS, hη, hgm, hgmean, hgl, hhi, hho, ?_, hcounts, hsel⟩
  have hN : countingSquareNorm (fun s : d.dust =>
      if s ≠ ⟨d.target, hb⟩ then pathHitProbability η s.val else 0) ≤
      2 * countingSquareNorm (fun s : d.dust =>
        if s ∈ W n ∧ s ≠ ⟨d.target, hb⟩ then pathHitProbability (codePathLaw d P) s.val else 0) := by
    convert arc_hit_squareNorm_le _ _ ⟨d.target, hb⟩ (W n)
      (fun s => hhi s.val) (fun s hs => hho s.val hs) using 2 <;>
      (congr 1; funext s; split_ifs <;> rfl)
  apply lt_of_le_of_lt (add_le_add (arc_density_squareNorm_le σ g gη hg (A n) (hAm n) hgl) hN)
  convert hn using 2
  congr 2
  funext s
  split_ifs <;> rfl
theorem eventually_exists_small_compact_arc_law
    (hselect : BorelPathRelationSelection)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (π : Sphere → Sphere) (hπ : Continuous π)
    (he : ∀ y : d.physicalDomain, π y.val = (d.domainEquiv y).val)
    (P : ProbabilityMeasure (BasePathCode d))
    (σ : Measure Sphere) [IsFiniteMeasure σ] (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanCodeOccupation d P = σ.withDensity g)
    (henergy : (∫⁻ x, g x ^ 2 ∂σ) < ∞)
    (hb : d.target ∈ d.dust) (htarget : d.target ∉ d.quotientDomain)
    (hhit : (∑' s : d.dust, pathHitProbability (codePathLaw d P) s.val ^ 2) < ∞)
    (V : ℕ → Set Sphere) (hV : ∀ n, IsOpen (V n))
    (hanchor : ∀ n, Disjoint d.anchor (V n)) (hbV : ∀ n, d.target ∈ V n)
    (hanti : Antitone V) (hshrink : (⋂ n, closure (V n)) ⊆ {d.target})
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      ∃ (K : Set C(PathTime, Sphere)) (η : ProbabilityMeasure C(PathTime, Sphere))
        (gη : Sphere → ℝ≥0∞),
        IsCompact K ∧
        (∀ α ∈ K, α ∈ terminalArcSet (V n) d.target ∧
          physicalDomainLength d.domainEquiv d.basePoint α < ∞) ∧
        (∀ᵐ α ∂(η : Measure C(PathTime, Sphere)), α ∈ K) ∧
        Measurable gη ∧ meanPhysicalOccupation d.domainEquiv d.basePoint η = σ.withDensity gη ∧
        (gη ≤ᵐ[σ] fun x => 2 * (π ⁻¹' V n ∩ d.physicalDomain).indicator g x) ∧
        (∀ x, pathHitProbability η x ≤ 2 * pathHitProbability (codePathLaw d P) x) ∧
        (∀ x ∉ closure (V n), pathHitProbability η x = 0) ∧
        (∫⁻ x, gη x ^ 2 ∂σ) ^ (1 / 2 : ℝ) +
          countingSquareNorm (fun s : d.dust =>
            if s ≠ ⟨d.target, hb⟩ then pathHitProbability η s.val else 0) < ε ∧
        ∀ H : Set Sphere, IsClosed H →
          (∫⁻ α, pathImageCount H α ∂(η : Measure C(PathTime, Sphere))) ≤
            2 * ∫⁻ γ, pathImageCount H γ ∂(codePathLaw d P : Measure C(PathTime, Sphere)) := by
  filter_upwards [eventually_exists_small_compact_arc_law_with_selection hselect harcs d hU hG
    π hπ he P σ g hg hocc henergy hb htarget hhit V hV hanchor hbV hanti hshrink hε] with n hn
  obtain ⟨K, η, gη, hK, hKS, hη, hgm, hgmean, hgl, hhi, hho, hnorm, hcounts, _⟩ := hn
  exact ⟨K, η, gη, hK, hKS, hη, hgm, hgmean, hgl, hhi, hho, hnorm, hcounts⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SubarcGates ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
 theorem GateRule.of_range_subset {C K : Set X} {γ α : C(PathTime, X)}
    (hγ : GateRule C K γ) (hsub : range α ⊆ range γ) : GateRule C K α := by
  intro t ht
  obtain ⟨u, hu⟩ := hsub (mem_range_self t)
  rw [← hu] at ht ⊢
  exact hγ u ht
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
 theorem IsSubarcLawReduction.gates
    {μ ν : ProbabilityMeasure C(PathTime, X)} (hred : IsSubarcLawReduction μ ν)
    (C K : ℕ → Set X) (hC : ∀ n, IsClosed (C n)) (hK : ∀ n, IsClosed (K n))
    (hμ : ∀ᵐ γ ∂(μ : Measure C(PathTime, X)), GateRules C K γ) :
    ∀ᵐ γ ∂(ν : Measure C(PathTime, X)), GateRules C K γ := by
  obtain ⟨f, hf, hs, hν⟩ := hred
  have hsel : ∀ᵐ γ ∂(μ : Measure C(PathTime, X)), GateRules C K (f γ) := by
    filter_upwards [hμ, hs] with γ hγ hsub
    exact fun n => (hγ n).of_range_subset hsub
  have hmap : ∀ᵐ γ ∂(μ.map hf : Measure C(PathTime, X)), GateRules C K γ := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff hf (measurableSet_gateRules hC hK)).mpr hsel
  exact (Measure.absolutelyContinuous_of_le_smul hν).ae_le hmap
variable [MeasurableSpace X]
 theorem codePathLaw_gates (d : PathCodeData X Y)
    (hC : ∀ n, IsClosed (d.gateContours n)) (hK : ∀ n, IsClosed (d.gateSets n))
    (P : ProbabilityMeasure (BasePathCode d)) :
    ∀ᵐ γ ∂(codePathLaw d P : Measure C(PathTime, X)),
      GateRules d.gateContours d.gateSets γ := by
  change ∀ᵐ γ ∂(P.map (measurable_codePath d).aemeasurable : Measure C(PathTime, X)), _
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (measurable_codePath d).aemeasurable
    (measurableSet_gateRules hC hK)).mpr
  exact Eventually.of_forall fun Γ => Γ.property.2.2
 theorem IsSubarcLawReduction.code_gates
    (d : PathCodeData X Y) (P : ProbabilityMeasure (BasePathCode d))
    {ν : ProbabilityMeasure C(PathTime, X)} (hred : IsSubarcLawReduction (codePathLaw d P) ν)
    (hC : ∀ n, IsClosed (d.gateContours n)) (hK : ∀ n, IsClosed (d.gateSets n)) :
    ∀ᵐ γ ∂(ν : Measure C(PathTime, X)), GateRules d.gateContours d.gateSets γ :=
  hred.gates d.gateContours d.gateSets hC hK (codePathLaw_gates d hC hK P)
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem IsSubarcLawReduction.terminal_start_gate
    (d : PathCodeData Sphere Sphere) (P : ProbabilityMeasure (BasePathCode d))
    {ν : ProbabilityMeasure C(PathTime, Sphere)} (hred : IsSubarcLawReduction (codePathLaw d P) ν)
    (hC : ∀ n, IsClosed (d.gateContours n)) (hK : ∀ n, IsClosed (d.gateSets n))
    (n : ℕ) (V : Set Sphere) (hfront : frontier V ⊆ d.gateContours n)
    (hterminal : ∀ᵐ γ ∂(ν : Measure C(PathTime, Sphere)), γ ∈ terminalArcSet V d.target) :
    ∀ᵐ γ ∂(ν : Measure C(PathTime, Sphere)), γ ⊥ ∈ d.gateSets n := by
  filter_upwards [hred.code_gates d P hC hK, hterminal] with γ hγ ht
  exact hγ n ⊥ (hfront ht.2.1)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RecursiveCompactReduction ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
public structure CompactRecursiveReduction
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {Flags : Set Sphere} {ω : TupleType → ℝ≥0∞}
    (L : RecursiveCodeLaw base π Flags ω) (V : Set Sphere) (ε : ℝ≥0∞) where
  arcs : Set C(PathTime, Sphere)
  compact : IsCompact arcs
  terminal : arcs ⊆ terminalArcSet V L.data.target
  finite_length : ∀ γ ∈ arcs, physicalDomainLength L.data.domainEquiv L.data.basePoint γ < ∞
  law : ProbabilityMeasure arcs
  density : Sphere → ℝ≥0∞
  density_measurable : Measurable density
  occupation : meanPhysicalOccupation L.data.domainEquiv L.data.basePoint (law.map measurable_subtype_coe.aemeasurable) =
    sphericalArea.withDensity density
  hit_le : ∀ x, pathHitProbability (law.map measurable_subtype_coe.aemeasurable) x ≤
    2 * pathHitProbability (codePathLaw L.data L.law) x
  outside : ∀ x ∉ closure V, pathHitProbability (law.map measurable_subtype_coe.aemeasurable) x = 0
  small : (∫⁻ x, density x ^ 2 ∂sphericalArea) ^ (1 / 2 : ℝ) +
    countingSquareNorm (fun s : L.data.dust =>
      if s.val ≠ L.data.target then pathHitProbability (law.map measurable_subtype_coe.aemeasurable) s.val else 0) < ε
  reduction : IsSubarcLawReduction (codePathLaw L.data L.law) (law.map measurable_subtype_coe.aemeasurable)
 theorem RecursiveCodeLaw.eventually_compact_reduction
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {Flags : Set Sphere} {ω : TupleType → ℝ≥0∞}
    (L : RecursiveCodeLaw base π Flags ω)
    (hselect : BorelPathRelationSelection)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (hU : IsOpen base.quotientDomain) (hG : IsOpen base.physicalDomain)
    (hπ : Continuous π) (hdisj : Disjoint base.quotientDomain base.dust)
    (V : ℕ → Set Sphere) (hV : ∀ n, IsOpen (V n))
    (hanchor : ∀ n, Disjoint base.anchor (V n)) (hbV : ∀ n, L.data.target ∈ V n)
    (hanti : Antitone V) (hshrink : (⋂ n, closure (V n)) ⊆ {L.data.target})
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Nonempty (CompactRecursiveReduction L (V n) ε) := by
  have hb : L.data.target ∈ L.data.dust := L.dust_eq.symm ▸ L.target_dust
  have hout : L.data.target ∉ L.data.quotientDomain := by
    intro h
    exact disjoint_left.mp hdisj (L.quotient_eq ▸ h) L.target_dust
  have hhit : (∑' s : L.data.dust, pathHitProbability (codePathLaw L.data L.law) s.val ^ 2) < ∞ := by
    rw [L.dust_eq]
    simpa only [pathHitProbability_codePathLaw] using L.hit_square_finite
  filter_upwards [eventually_exists_small_compact_arc_law_with_selection hselect harcs L.data
    (L.quotient_eq.symm ▸ hU) (L.physical_eq.symm ▸ hG) π hπ
    (fun y => (L.domain_agrees y).symm) L.law sphericalArea L.density L.density_measurable
    L.occupation_eq L.density_energy_finite hb hout hhit V hV
    (fun n => L.anchor_eq.symm ▸ hanchor n) hbV hanti hshrink hε] with n hn
  obtain ⟨K, ν, g, hK, hterminal, hν, hg, hocc, _, hhitν, houtν, hsmall, _, hred⟩ := hn
  let η := supportedProbability ν K hK.measurableSet hν
  have hη : η.map measurable_subtype_coe.aemeasurable = ν := supportedProbability_map ν K hK.measurableSet hν
  refine ⟨{
    arcs := K
    compact := hK
    terminal := fun _ h => (hterminal _ h).1
    finite_length := fun _ h => (hterminal _ h).2
    law := η
    density := g
    density_measurable := hg
    occupation := by rw [hη]; exact hocc
    hit_le := by rw [hη]; exact hhitν
    outside := by rw [hη]; exact houtν
    small := ?_
    reduction := by rw [hη]; exact hred }⟩
  rw [hη]
  convert hsmall using 2
  congr 1
  funext s
  have hs : s ≠ (⟨L.data.target, hb⟩ : L.data.dust) ↔ s.val ≠ L.data.target := by
    simp only [ne_eq, Subtype.ext_iff]
  simp only [hs]
 theorem CompactRecursiveReduction.start_gate
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {Flags : Set Sphere} {ω : TupleType → ℝ≥0∞}
    {L : RecursiveCodeLaw base π Flags ω} {V : Set Sphere} {ε : ℝ≥0∞}
    (Q : CompactRecursiveReduction L V ε)
    (hC : ∀ n, IsClosed (L.data.gateContours n)) (hK : ∀ n, IsClosed (L.data.gateSets n))
    (n : ℕ) (hfront : frontier V ⊆ L.data.gateContours n) :
    ∀ᵐ γ : Q.arcs ∂(Q.law : Measure Q.arcs), γ.val ⊥ ∈ L.data.gateSets n := by
  have hgate := Q.reduction.code_gates L.data L.law hC hK
  rw [ProbabilityMeasure.toMeasure_map] at hgate
  have hg := ae_of_ae_map measurable_subtype_coe.aemeasurable hgate
  filter_upwards [hg] with γ hγ
  exact hγ n ⊥ (hfront (Q.terminal γ.property).2.1)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RecursiveReductionBounds ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
namespace CompactRecursiveReduction
variable {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
  {Flags : Set Sphere} {ω : TupleType → ℝ≥0∞}
  {L : RecursiveCodeLaw base π Flags ω} {V : Set Sphere} {ε : ℝ≥0∞}
  (Q : CompactRecursiveReduction L V ε)
 theorem hit_probability (x : Sphere) :
    pathHitProbability (Q.law.map measurable_subtype_coe.aemeasurable) x =
      (Q.law : Measure Q.arcs) {γ | x ∈ range γ.val} := by
  rw [pathHitProbability, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_subtype_coe (isClosed_paths_hitting x).measurableSet]
  rfl
 omit [BorelSpace C(PathTime, Sphere)] in
 theorem density_energy_finite :
    (∫⁻ x, Q.density x ^ 2 ∂sphericalArea) < ∞ := by
  apply (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp
  exact ((le_add_right le_rfl).trans_lt Q.small).trans_le le_top
 theorem hit_square_summable :
    Summable (fun s : L.data.dust => ((Q.law : Measure Q.arcs).real {γ | s.val ∈ range γ.val}) ^ 2) := by
  have hr (x : Sphere) : pathHitReal (Q.law.map measurable_subtype_coe.aemeasurable) x ≤
      2 * pathHitReal (codePathLaw L.data L.law) x := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top (by norm_num)
        (pathHitProbability_le_one (codePathLaw L.data L.law) x))) (Q.hit_le x)
    simpa only [pathHitReal, ENNReal.toReal_mul, ENNReal.toReal_ofNat] using h
  have ht : Summable (fun s : L.data.dust => pathHitReal (Q.law.map measurable_subtype_coe.aemeasurable) s.val ^ 2) := by
    apply summable_of_sum_le (fun _ => sq_nonneg _) (c := (2 * L.hitConstant) ^ 2)
    intro F
    calc
      _ ≤ ∑ s ∈ F, (2 * pathHitReal (codePathLaw L.data L.law) s.val) ^ 2 := by
        apply Finset.sum_le_sum
        intro s _
        exact pow_le_pow_left₀ (pathHitReal_nonneg _ _) (hr s.val) 2
      _ = 4 * ∑ s ∈ F, pathHitReal (codePathLaw L.data L.law) s.val ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ ≤ 4 * L.hitConstant ^ 2 := mul_le_mul_of_nonneg_left (L.finite_hit_tests F) (by norm_num)
      _ = _ := by ring
  exact ht.congr (fun s => congrArg (fun t : ℝ≥0∞ => t.toReal ^ 2) (Q.hit_probability s.val))
 theorem physical_start_distance
    (hC : ∀ n, IsClosed (L.data.gateContours n)) (hK : ∀ n, IsClosed (L.data.gateSets n))
    (n : ℕ) (hfront : frontier V ⊆ L.data.gateContours n)
    (f : L.data.quotientDomain → Sphere) (W : Set Sphere)
    (hgate : L.data.gateSets n = Subtype.val '' (f ⁻¹' closure W))
    (F₀ : ℂ → ℂ)
    (hF : ∀ x : L.data.quotientDomain,
      f x = (F₀ (finiteCoord (physicalValue L.data.domainEquiv L.data.basePoint x.val)) : Sphere))
    (c : ℂ) (r : ℝ≥0) (δ : ℝ)
    (hgap : ∀ z : ℂ, (z : Sphere) ∈ closure W → δ ≤ Metric.infDist z (closedBall c (r : ℝ))) :
    ∀ᵐ γ : Q.arcs ∂(Q.law : Measure Q.arcs),
      δ ≤ Metric.infDist
        (F₀ (finiteCoord (physicalValue L.data.domainEquiv L.data.basePoint (γ.val 0))))
        (closedBall c (r : ℝ)) := by
  filter_upwards [Q.start_gate hC hK n hfront] with γ hγ
  rw [hgate] at hγ
  obtain ⟨x, hx, hxeq⟩ := hγ
  apply hgap
  change f x ∈ closure W at hx
  rw [hF, hxeq] at hx
  exact hx
end CompactRecursiveReduction
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.SubarcPointAvoidance ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem IsSubarcLawReduction.avoids_point
    {μ ν : ProbabilityMeasure C(PathTime, Sphere)} (hred : IsSubarcLawReduction μ ν)
    {x : Sphere} (hx : pathHitProbability μ x = 0) :
    ∀ᵐ γ : C(PathTime, Sphere) ∂(ν : Measure C(PathTime, Sphere)), x ∉ range γ := by
  obtain ⟨f, hf, hs, hν⟩ := hred
  have hμ : ∀ᵐ γ : C(PathTime, Sphere) ∂(μ : Measure C(PathTime, Sphere)), x ∉ range γ := by
    apply ae_iff.mpr
    simpa only [not_not, mem_range, pathHitProbability] using hx
  have hsel : ∀ᵐ γ : C(PathTime, Sphere) ∂(μ : Measure C(PathTime, Sphere)),
      x ∉ range (f γ) := by
    filter_upwards [hμ, hs] with γ hγ hsub
    exact fun hx => hγ (hsub hx)
  have hmap : ∀ᵐ γ : C(PathTime, Sphere) ∂(μ.map hf : Measure C(PathTime, Sphere)),
      x ∉ range γ := by
    rw [ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff hf ?_).mpr hsel
    exact (isClosed_paths_hitting x).isOpen_compl.measurableSet
  exact (Measure.absolutelyContinuous_of_le_smul hν).ae_le hmap
 theorem RecursiveCodeLaw.subarc_avoids_unmarked_point
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {Flags : Set Sphere} {ω : TupleType → ℝ≥0∞}
    (L : RecursiveCodeLaw base π Flags ω)
    (T : Set Sphere)
    (hT : {x | x ∈ L.data.dust ∧ 0 < codeHitProbability L.data L.law x} ⊆ T)
    {ν : ProbabilityMeasure C(PathTime, Sphere)}
    (hred : IsSubarcLawReduction (codePathLaw L.data L.law) ν)
    {A : Set C(PathTime, Sphere)} (η : ProbabilityMeasure A) (hη : η.map measurable_subtype_coe.aemeasurable = ν)
    {x : Sphere} (hx : x ∈ base.dust \ T) :
    ∀ᵐ γ : A ∂(η : Measure A), x ∉ range γ.val := by
  have hz : pathHitProbability (codePathLaw L.data L.law) x = 0 := by
    rw [pathHitProbability_codePathLaw]
    by_contra hn
    exact hx.2 (hT ⟨L.dust_eq.symm ▸ hx.1, pos_iff_ne_zero.mpr hn⟩)
  have hν := hred.avoids_point hz
  rw [← hη, ProbabilityMeasure.toMeasure_map] at hν
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable hν
public def RecursiveCodeLaw.extendedHitFlags
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {Flags : Set Sphere} {ω : TupleType → ℝ≥0∞} (L : RecursiveCodeLaw base π Flags ω) :
    Set Sphere := Flags ∪ {x | x ∈ L.data.dust ∧ 0 < codeHitProbability L.data L.law x}
 omit [BorelSpace C(PathTime, Sphere)] in
 theorem RecursiveCodeLaw.extendedHitFlags_countable
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {Flags : Set Sphere} {ω : TupleType → ℝ≥0∞} (L : RecursiveCodeLaw base π Flags ω)
    (hFlags : Flags.Countable) : L.extendedHitFlags.Countable :=
  hFlags.union L.countable_dust_hits
 omit [BorelSpace C(PathTime, Sphere)] in
 theorem RecursiveCodeLaw.extendedHitFlags_subset
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {Flags : Set Sphere} {ω : TupleType → ℝ≥0∞} (L : RecursiveCodeLaw base π Flags ω)
    (hFlags : Flags ⊆ base.dust) : L.extendedHitFlags ⊆ base.dust := by
  intro x hx
  rcases hx with hx | hx
  · exact hFlags hx
  · exact L.dust_eq ▸ hx.1
 omit [BorelSpace C(PathTime, Sphere)] in
 theorem RecursiveCodeLaw.target_mem_extendedHitFlags
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {Flags : Set Sphere} {ω : TupleType → ℝ≥0∞} (L : RecursiveCodeLaw base π Flags ω) :
    L.data.target ∈ L.extendedHitFlags := by
  right
  refine ⟨L.dust_eq.symm ▸ L.target_dust, ?_⟩
  have heq : {Γ : BasePathCode L.data | L.data.target ∈ range Γ.val.1} = univ := by
    apply eq_univ_of_forall
    intro Γ
    exact ⟨⊤, Γ.property.2.1.2.1⟩
  change 0 < (L.law : Measure (BasePathCode L.data)) _
  rw [heq, measure_univ]
  norm_num
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RecursiveReductionBase ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
namespace CompactRecursiveReduction
variable {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
  {Flags : Set Sphere} {ω : TupleType → ℝ≥0∞}
  {L : RecursiveCodeLaw base π Flags ω} {V : Set Sphere} {ε : ℝ≥0∞}
  (Q : CompactRecursiveReduction L V ε)
 omit [BorelSpace C(PathTime, Sphere)] in
 theorem base_finite_length
    (he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val) :
    ∀ γ ∈ Q.arcs, physicalDomainLength base.domainEquiv base.basePoint γ < ∞ := by
  intro γ hγ
  rw [← physicalDomainLength_congr_projection L.data.domainEquiv base.domainEquiv
    L.physical_eq L.quotient_eq π L.domain_agrees he L.data.basePoint base.basePoint γ]
  exact Q.finite_length γ hγ
 omit [BorelSpace C(PathTime, Sphere)] in
 theorem base_occupation
    (he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val) :
    meanPhysicalOccupation base.domainEquiv base.basePoint (Q.law.map measurable_subtype_coe.aemeasurable) =
      sphericalArea.withDensity Q.density := by
  rw [← meanPhysicalOccupation_congr_projection L.data.domainEquiv base.domainEquiv
    L.physical_eq L.quotient_eq π L.domain_agrees he L.data.basePoint base.basePoint]
  exact Q.occupation
 theorem base_hit_square_summable :
    Summable (fun s : base.dust => ((Q.law : Measure Q.arcs).real {γ | s.val ∈ range γ.val}) ^ 2) := by
  have h := Q.hit_square_summable
  rw [L.dust_eq] at h
  exact h
 public def baseHitWeight (s : base.dust) : ℝ≥0∞ :=
    if s.val ≠ L.data.target then pathHitProbability (Q.law.map measurable_subtype_coe.aemeasurable) s.val else 0
 omit [BorelSpace C(PathTime, Sphere)] in
 theorem base_small :
    (∫⁻ x, Q.density x ^ 2 ∂sphericalArea) ^ (1 / 2 : ℝ) +
      countingSquareNorm Q.baseHitWeight < ε := by
  have h := Q.small
  rw [L.dust_eq] at h
  exact h
 omit [BorelSpace C(PathTime, Sphere)] in
 theorem baseHitWeight_square_finite : (∑' s, Q.baseHitWeight s ^ 2) < ∞ := by
  have h : countingSquareNorm Q.baseHitWeight < ∞ :=
    ((le_add_left le_rfl).trans_lt Q.base_small).trans_le le_top
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp h
 theorem baseHitWeight_le (s : base.dust) (hs : s.val ≠ L.data.target) :
    (Q.law : Measure Q.arcs) {γ | s.val ∈ range γ.val} ≤ Q.baseHitWeight s := by
  rw [baseHitWeight, if_pos hs, Q.hit_probability]
 theorem avoids_domain
    (hU : IsOpen base.quotientDomain) (hG : IsOpen base.physicalDomain)
    (hdust : base.dust = base.quotientDomainᶜ)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (x : Sphere) (hx : x ∈ base.quotientDomain) (hxi : x ≠ π OnePoint.infty) :
    ∀ᵐ γ : Q.arcs ∂(Q.law : Measure Q.arcs), x ∉ range γ.val := by
  have hout : L.data.target ∉ L.data.quotientDomain := by
    rw [L.quotient_eq]
    have hb := L.target_dust
    rw [hdust] at hb
    exact hb
  have hz := codeHitProbability_zero_off_dust L.data
    (L.quotient_eq.symm ▸ hU) (L.physical_eq.symm ▸ hG)
    (by rw [L.dust_eq, L.quotient_eq, hdust, compl_compl])
    π hπ hclosed hsurj (L.physical_eq.symm ▸ hr) L.domain_agrees hout
    L.law L.density L.density_measurable L.occupation_eq L.density_energy_finite
    x (by rw [L.dust_eq, hdust, mem_compl_iff, not_not]; exact hx) hxi
  have havoid := Q.reduction.avoids_point (by rwa [pathHitProbability_codePathLaw])
  rw [ProbabilityMeasure.toMeasure_map] at havoid
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable havoid
 theorem physical_start_distance_base
    (hC : ∀ n, IsClosed (L.data.gateContours n)) (hK : ∀ n, IsClosed (L.data.gateSets n))
    (n : ℕ) (hfront : frontier V ⊆ L.data.gateContours n)
    (f : base.quotientDomain → Sphere) (W : Set Sphere)
    (hgate : L.data.gateSets n = Subtype.val '' (f ⁻¹' closure W))
    (F₀ : ℂ → ℂ)
    (hF : ∀ x : base.quotientDomain,
      f x = (F₀ (finiteCoord (physicalValue base.domainEquiv base.basePoint x.val)) : Sphere))
    (c : ℂ) (r : ℝ≥0) (δ : ℝ)
    (hgap : ∀ z : ℂ, (z : Sphere) ∈ closure W →
      δ ≤ Metric.infDist z (Metric.closedBall c (r : ℝ))) :
    ∀ᵐ γ : Q.arcs ∂(Q.law : Measure Q.arcs),
      δ ≤ Metric.infDist
        (F₀ (finiteCoord (physicalValue base.domainEquiv base.basePoint (γ.val 0))))
        (Metric.closedBall c (r : ℝ)) := by
  filter_upwards [Q.start_gate hC hK n hfront] with γ hγ
  rw [hgate] at hγ
  obtain ⟨x, hx, hxeq⟩ := hγ
  apply hgap
  change f x ∈ closure W at hx
  rw [hF, hxeq] at hx
  exact hx
end CompactRecursiveReduction
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.RelativelyClosedGates ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
 theorem isClosed_contour_gate {U C : Set X} (hC : IsClosed C) (hCU : C ⊆ U)
    {f : U → Y} (hf : Continuous f) {W : Set Y} (hW : IsClosed W) :
    IsClosed (C ∩ (Subtype.val '' (f ⁻¹' W))) := by
  let g : C → Y := fun x => f ⟨x.val, hCU x.property⟩
  have hg : Continuous g := hf.comp (continuous_subtype_val.subtype_mk _)
  have hs : IsClosed (Subtype.val '' (g ⁻¹' W)) :=
    hC.isClosedMap_subtype_val _ (hW.preimage hg)
  convert hs using 1
  ext x
  constructor
  · rintro ⟨hx, y, hy, hyx⟩
    subst x
    exact ⟨⟨y.val, hx⟩, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, ⟨x.val, hCU x.property⟩, hx, rfl⟩
 theorem gateRule_inter_contour {C K : Set X} (γ : C(PathTime, X)) :
    GateRule C (C ∩ K) γ ↔ GateRule C K γ :=
  ⟨fun h t ht => (h t ht).2, fun h t ht => ⟨ht, h t ht⟩⟩
variable [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
 theorem measurableSet_gateRules_of_inter_closed {C K : ℕ → Set X}
    (hC : ∀ n, IsClosed (C n)) (hCK : ∀ n, IsClosed (C n ∩ K n)) :
    MeasurableSet {γ | GateRules C K γ} := by
  have heq : {γ | GateRules C K γ} = {γ | GateRules C (fun n => C n ∩ K n) γ} := by
    ext γ
    exact forall_congr' fun n => (gateRule_inter_contour γ).symm
  rw [heq]
  exact measurableSet_gateRules hC hCK
variable [MeasurableSpace X]
 theorem codePathLaw_gates_of_inter_closed (d : PathCodeData X X)
    (hC : ∀ n, IsClosed (d.gateContours n))
    (hCK : ∀ n, IsClosed (d.gateContours n ∩ d.gateSets n))
    (P : ProbabilityMeasure (BasePathCode d)) :
    ∀ᵐ γ ∂(codePathLaw d P : Measure C(PathTime, X)),
      GateRules d.gateContours d.gateSets γ := by
  change ∀ᵐ γ ∂(P.map (measurable_codePath d).aemeasurable : Measure C(PathTime, X)), _
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (measurable_codePath d).aemeasurable
    (measurableSet_gateRules_of_inter_closed hC hCK)).mpr
  exact Eventually.of_forall fun Γ => Γ.property.2.2
 theorem IsSubarcLawReduction.code_gates_of_inter_closed
    (d : PathCodeData X X) (P : ProbabilityMeasure (BasePathCode d))
    {ν : ProbabilityMeasure C(PathTime, X)} (hred : IsSubarcLawReduction (codePathLaw d P) ν)
    (hC : ∀ n, IsClosed (d.gateContours n))
    (hCK : ∀ n, IsClosed (d.gateContours n ∩ d.gateSets n)) :
    ∀ᵐ γ ∂(ν : Measure C(PathTime, X)), GateRules d.gateContours d.gateSets γ := by
  have hμ := codePathLaw_gates_of_inter_closed d hC hCK P
  have hμ' : ∀ᵐ γ ∂(codePathLaw d P : Measure C(PathTime, X)),
      GateRules d.gateContours (fun n => d.gateContours n ∩ d.gateSets n) γ := by
    filter_upwards [hμ] with γ hγ
    exact fun n => (gateRule_inter_contour γ).mpr (hγ n)
  filter_upwards [hred.gates _ _ hC hCK hμ'] with γ hγ
  exact fun n => (gateRule_inter_contour γ).mp (hγ n)
variable [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
 theorem standardBorel_basePathCode_of_inter_closed (d : PathCodeData X X)
    (hU : IsOpen d.quotientDomain) (hB : IsClosed d.dust)
    (hH : ∀ i, IsClosed (d.levels i)) [∀ i, SFinite (d.priorLaws i)]
    (hprior : ∀ i, (support (priorHitMass (d.priorLaws i))).Countable)
    (hlevel : ∀ i, (support (d.levelWeights i)).Countable)
    (hE : MeasurableSet d.anchor)
    (hC : ∀ i, IsClosed (d.gateContours i))
    (hCK : ∀ i, IsClosed (d.gateContours i ∩ d.gateSets i)) :
    StandardBorelSpace (BasePathCode d) := by
  have hm : MeasurableSet {Γ | EndpointCode d 0 (fun _ _ => ∅) Γ} :=
    (measurableSet_allowedTaggedPath d hU hB hH hprior hlevel 0
      (fun _ _ => MeasurableSet.empty)).inter
      ((measurableSet_endpointCodes hE d.target).inter
        ((measurableSet_gateRules_of_inter_closed hC hCK).preimage measurable_fst))
  exact hm.standardBorel
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
namespace CompactRecursiveReduction
variable {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
  {Flags : Set Sphere} {ω : TupleType → ℝ≥0∞}
  {L : RecursiveCodeLaw base π Flags ω} {V : Set Sphere} {ε : ℝ≥0∞}
  (Q : CompactRecursiveReduction L V ε)
 theorem start_gate_of_inter_closed
    (hC : ∀ n, IsClosed (L.data.gateContours n))
    (hCK : ∀ n, IsClosed (L.data.gateContours n ∩ L.data.gateSets n))
    (n : ℕ) (hfront : frontier V ⊆ L.data.gateContours n) :
    ∀ᵐ γ : Q.arcs ∂(Q.law : Measure Q.arcs), γ.val ⊥ ∈ L.data.gateSets n := by
  have hgate := Q.reduction.code_gates_of_inter_closed L.data L.law hC hCK
  rw [ProbabilityMeasure.toMeasure_map] at hgate
  filter_upwards [ae_of_ae_map measurable_subtype_coe.aemeasurable hgate] with γ hγ
  exact hγ n ⊥ (hfront (Q.terminal γ.property).2.1)
 theorem physical_start_distance_of_inter_closed
    (hC : ∀ n, IsClosed (L.data.gateContours n))
    (hCK : ∀ n, IsClosed (L.data.gateContours n ∩ L.data.gateSets n))
    (n : ℕ) (hfront : frontier V ⊆ L.data.gateContours n)
    (f : base.quotientDomain → Sphere) (W : Set Sphere)
    (hgate : L.data.gateSets n = Subtype.val '' (f ⁻¹' closure W))
    (F₀ : ℂ → ℂ)
    (hF : ∀ x : base.quotientDomain, f x ∈ closure W →
      f x = (F₀ (finiteCoord (physicalValue base.domainEquiv base.basePoint x.val)) : Sphere))
    (c : ℂ) (r : ℝ≥0) (δ : ℝ)
    (hgap : ∀ z : ℂ, (z : Sphere) ∈ closure W →
      δ ≤ Metric.infDist z (Metric.closedBall c (r : ℝ))) :
    ∀ᵐ γ : Q.arcs ∂(Q.law : Measure Q.arcs),
      δ ≤ Metric.infDist
        (F₀ (finiteCoord (physicalValue base.domainEquiv base.basePoint (γ.val 0))))
        (Metric.closedBall c (r : ℝ)) := by
  filter_upwards [Q.start_gate_of_inter_closed hC hCK n hfront] with γ hγ
  rw [hgate] at hγ
  obtain ⟨x, hx, hxeq⟩ := hγ
  apply hgap
  change f x ∈ closure W at hx
  have heq := hF x hx
  rw [heq, hxeq] at hx
  exact hx
end CompactRecursiveReduction
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.GatedRecursiveLaw ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem exists_gated_recursive_law_of_no_small_barrier
    (hcoarea : WeightedPlanarScalarCoarea) (hLusin : FiniteTorusAnalyticMeasurability)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies)
    (d : PathCodeData Sphere Sphere) (hU : IsOpen d.quotientDomain)
    (hG : IsOpen d.physicalDomain) (hdisj : Disjoint d.quotientDomain d.dust)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀ x : d.physicalDomain, (d.domainEquiv x).val = π x.val)
    (hB : IsClosed d.dust) (hTD : IsTotallyDisconnected d.dust)
    (hBU : d.dustᶜ ⊆ d.quotientDomain) (hdense : Dense d.quotientDomain)
    (hinfty : π OnePoint.infty ∉ d.dust)
    (hbad : ∀ x ∈ d.physicalDomainᶜ, π x ∈ d.dust)
    (hinf : OnePoint.infty ∈ d.physicalDomain)
    (EStar : Set Sphere) (hE : IsClosed d.anchor) (hEU : d.anchor ⊆ d.quotientDomain)
    (hEStar : IsCompact EStar) (hEStarE : EStar ⊆ interior d.anchor)
    (hinfE : π OnePoint.infty ∈ interior d.anchor)
    (p : Sphere) (hp : p ∈ d.dust)
    {g : ℂ → ℝ≥0∞} (D : ℕ → WeightedCollar d.physicalDomain π d.dust p g)
    (hnest : ∀ n, closure (D (n+1)).region ⊆ (D n).region)
    (hshrink : ∀ V ∈ 𝓝 p, ∃ k : ℕ, ∀ n ≥ k, closure (D n).region ⊆ V)
    (hED : Disjoint d.anchor (closure (D 0).region))
    (f : d.quotientDomain → Sphere) (hf : Continuous f)
    (W₁ W₂ : Set Sphere) (hW₁ : IsClosed W₁) (hW₂ : IsOpen W₂) (hW₁₂ : W₁ ⊆ W₂)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    (previous : PriorLevelFamily d.physicalDomain π)
    (hlevels : ∀ i, d.levels i = Prod.swap ⁻¹' previous.graph i)
    (hweights : ∀ i, (∑' x, d.levelWeights i x ^ 2) < ∞)
    (hpoint : ∀ i x, volume {t | (t, x) ∈ d.levels i} ≤ d.levelWeights i x)
    (flags : Set Sphere) (hflags : flags.Countable) (hflagsB : flags ⊆ d.dust)
    (hmarked : ∀ i, support (d.levelWeights i) ⊆ flags)
    (hunique : ∀ x ∈ d.dust \ flags, ∀ i t u,
      (t, x) ∈ d.levels i → (u, x) ∈ d.levels i → t = u)
    (C : ℝ) (hC : 0 ≤ C)
    (hderiv : ∀ z : ℂ,
      ‖fderiv ℝ (fun z : ℂ => (roundSphereEquiv (z : Sphere) : RoundAmbient)) z‖ ≤
        C / (1 + ‖z‖ ^ 2))
    (hstandard : ∀ e : PathCodeData Sphere Sphere, [StandardBorelSpace (BasePathCode e)] →
      StandardBorelProbabilityLaws (BasePathCode e))
    (hpath : PolishProbabilityLaws C(PathTime, Sphere))
    (ω : TupleType → ℝ≥0∞) (hω : ∀ i, ω i ≠ 0) (hωsum : (∑' i, ω i) < ∞)
    (hdual : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasureImageDuality (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (hlift : ∀ (e : PathCodeData Sphere Sphere)
      (I : Set ℕ) [PolishSpace I] (b : I → Sphere) (c : I → ℝ≥0∞)
      (ν : Measure Sphere) [IsFiniteMeasure ν]
      [StandardBorelSpace (ConstrainedCostCode e b c ν)],
      MeasurePlanLifting (ConstrainedCostCode e b c ν) (PathCostSpace Sphere I))
    (β : ℝ≥0∞) (hβ : 0 < β)
    (hno : ∀ R : CompatibleLevelBarrier d π previous flags EStar
      (fun n => (D n).region) f W₁, β ≤ R.controlledSize)
    (μ : ℕ → Measure C(PathTime, Sphere))
    (hfinite : ∀ n, IsFiniteMeasure (μ n))
    (hμ : ∀ n, (support (priorHitMass (μ n))).Countable) :
    ∃ L : RecursiveCodeLaw d π flags ω,
      L.data.target = p ∧ L.data.priorLaws = μ ∧
      L.data.gateContours = (fun n => frontier (D n).region) ∧
      L.data.gateSets = (fun _ => Subtype.val '' (f ⁻¹' closure W₂)) := by
  let P := Classical.choice (nonempty_priorLawPresentation d.dust flags μ hflags hflagsB hμ)
  let G := RecursiveCodeGeometry.of_presentation d π he p hp P
    (fun n => frontier (D n).region) (fun _ => Subtype.val '' (f ⁻¹' closure W₂))
  let e := G.data
  let prev : PriorLevelFamily e.physicalDomain π := previous
  let : ∀ n, IsFiniteMeasure (e.priorLaws n) := hfinite
  let : Countable P.marks := P.marks_countable.to_subtype
  have hH (i : ℕ) : IsClosed (e.levels i) := by
    rw [show e.levels i = d.levels i from rfl, hlevels]
    exact (previous.closed i).preimage continuous_swap
  have hcontours : ∀ n, IsClosed (e.gateContours n) := fun _ => isClosed_frontier
  have hgates : ∀ n, IsClosed (e.gateContours n ∩ e.gateSets n) := by
    intro n
    apply isClosed_contour_gate isClosed_frontier ?_ hf isClosed_closure
    exact (D n).frontier_region_subset_quotient d π hπ he
      ((D n).isOpen_region hπ hclosed hsurj hr)
  let : StandardBorelSpace (BasePathCode e) := standardBorel_basePathCode_of_inter_closed
    e hU hB hH hμ (fun i => hflags.mono (hmarked i)) hE.measurableSet hcontours hgates
  have hno' (R : CompatibleLevelBarrier e π prev flags EStar (fun n => (D n).region) f W₁) :
      β ≤ R.controlledSize := by
    have h := hno (R.rebase rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl))
    exact h
  obtain ⟨r, hrpos, hrbound⟩ := exists_positive_barrier_duality_parameter C hβ
  obtain ⟨Q, hQ, htest, hcount⟩ := positive_code_law_of_no_small_level_barrier
    hcoarea hLusin hsard hsch e hU hG hdisj π hπ hclosed hsurj hr he
    hB hTD hBU hdense hinfty hbad hinf EStar hE hEU hEStar hEStarE hinfE
    p hp (fun h => hinfty (h ▸ hp)) D hnest hshrink hED f hf W₁ W₂ hW₁ hW₂ hW₁₂
    hfiber harcs prev hlevels (fun i => (hweights i).ne) hpoint flags hflags C hC hderiv
    rfl rfl rfl (fun x : P.marks => x.val) Subtype.val_injective
    (by rintro _ ⟨x, rfl⟩; exact P.marks_dust x.property)
    (hstandard e) hpath ω hω hωsum β hno' (hdual e) (hlift e)
    r hrpos hrbound hunique (by norm_num : (0 : ℝ) < 1)
  exact ⟨RecursiveCodeLaw.of_positive_candidate G ω r hrpos 1 Q hQ htest hcount,
    rfl, rfl, rfl, rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanExclusionCongruence ===
section
open Set Function
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
namespace MeanExclusionWitness
 public def congr_map {T : Type*} {G U : Set Sphere} {π : Sphere → Sphere} {σ : T → Sphere}
    {N : MaskedCoordinateData G U π σ} {F₀ F₁ : ℂ → ℂ}
    {hF₀ : ContinuousOn F₀ (((↑) : ℂ → Sphere) ⁻¹' G)}
    {hF₁ : ContinuousOn F₁ (((↑) : ℂ → Sphere) ⁻¹' G)}
    {c : ℂ} {r : ℝ≥0} {R : ℝ} (W : MeanExclusionWitness N F₀ hF₀ c r R)
    (hEq : EqOn F₀ F₁ (((↑) : ℂ → Sphere) ⁻¹' G)) :
    MeanExclusionWitness N F₁ hF₁ c r R where
  disk := W.disk
  curve := W.curve
  regular := W.regular
  boundary := W.boundary
  mask := W.mask
  fiber := W.fiber
  lift := W.lift
  smooth_lift := W.smooth_lift
  projects := W.projects
  member := by
    have hmaps : finiteSourceMap F₀ hF₀ = finiteSourceMap F₁ hF₁ := by
      ext x
      exact hEq x.property
    rw [← hmaps]
    exact W.member
end MeanExclusionWitness
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.GatedQuotientMap ===
section
open Set Function Filter MeasureTheory Metric
open scoped Topology NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 public def quotientNormalizedMap {G U : Set Sphere} (e : G ≃ₜ U) (F : ℂ → ℂ) : U → Sphere :=
  fun x => extendAtInfinity F (e.symm x).val
 theorem quotientNormalizedMap_continuous {G U : Set Sphere} (e : G ≃ₜ U) (F : ℂ → ℂ)
    (hF : IsConformalOn (extendAtInfinity F) G) : Continuous (quotientNormalizedMap e F) := by
  have hc : Continuous (fun x : G => extendAtInfinity F x.val) :=
    continuousOn_iff_continuous_domRestrict.mp (fun x hx => (hF x hx).1.continuousWithinAt)
  exact hc.comp e.symm.continuous
 theorem quotientNormalizedMap_finite_gate {G U : Set Sphere} (e : G ≃ₜ U) (F : ℂ → ℂ)
    (y₀ : Sphere) {W : Set Sphere} (hW : OnePoint.infty ∉ W) :
    ∀ x : U, quotientNormalizedMap e F x ∈ W →
      quotientNormalizedMap e F x =
        (F (finiteCoord (physicalValue e y₀ x.val)) : Sphere) := by
  intro x hx
  have hphys : physicalValue e y₀ x.val = (e.symm x).val := by
    simp only [physicalValue, dif_pos x.property]
  rw [hphys]
  change extendAtInfinity F (e.symm x).val = _
  cases hy : (e.symm x).val using OnePoint.rec with
  | infty =>
    apply (hW ?_).elim
    simpa only [quotientNormalizedMap, hy, extendAtInfinity_infty] using hx
  | coe z => simp only [extendAtInfinity_coe, finiteCoord_coe]
 theorem quotientNormalizedMap_physical {G U : Set Sphere} (e : G ≃ₜ U)
    (π : Sphere → Sphere) (he : ∀ x : G, (e x).val = π x.val) (F : ℂ → ℂ)
    (z : ℂ) (hz : (z : Sphere) ∈ G) :
    quotientNormalizedMap e F ⟨π (z : Sphere), (he ⟨_, hz⟩) ▸ (e ⟨_, hz⟩).property⟩ =
      (F z : Sphere) := by
  have h : (⟨π (z : Sphere), (he ⟨_, hz⟩) ▸ (e ⟨_, hz⟩).property⟩ : U) = e ⟨_, hz⟩ :=
    Subtype.ext (he ⟨(z : Sphere), hz⟩).symm
  simp only [quotientNormalizedMap, h, e.symm_apply_apply, extendAtInfinity_coe]
 theorem exists_uniform_infDist_gap {K : Set ℂ} (hK : IsCompact K) (hKn : K.Nonempty)
    {D : Set ℂ} (hD : IsClosed D) (hDn : D.Nonempty) (hKD : Disjoint K D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, δ ≤ infDist z D := by
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hKn (continuous_infDist_pt D).continuousOn
  exact ⟨infDist z D, (hD.notMem_iff_infDist_pos hDn).mp
    (fun hd => disjoint_left.mp hKD hz hd), hmin⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.NormalizedSourceRepresentative ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem exists_normalized_source_representative
    {G : Set Sphere} (hG : IsOpen G) (F : ℂ → ℂ)
    (hF : IsConformalOn (extendAtInfinity F) G) :
    ∃ F₀ : ℂ → ℂ, Measurable F₀ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) F₀ (((↑) : ℂ → Sphere) ⁻¹' G) ∧
      EqOn F₀ F (((↑) : ℂ → Sphere) ⁻¹' G) := by
  classical
  let D := ((↑) : ℂ → Sphere) ⁻¹' G
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) F D := by
    intro z hz
    have ha := analyticAt_finite_map_of_conformal hG hF hz
      (by simp only [extendAtInfinity_coe]; exact OnePoint.coe_ne_infty _)
    simp only [extendAtInfinity_coe, finiteCoord_coe] at ha
    exact (ha.contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  let F₀ : ℂ → ℂ := D.piecewise F (fun _ => 0)
  have hEq : EqOn F₀ F D := fun z hz => piecewise_eq_of_mem D F (fun _ => 0) hz
  exact ⟨F₀, hs.continuousOn.measurable_piecewise continuousOn_const
    (hG.preimage OnePoint.continuous_coe).measurableSet,
    hs.congr hEq, hEq⟩
 theorem quotientNormalizedMap_eq_of_eqOn {G U : Set Sphere} (e : G ≃ₜ U)
    {F₀ F : ℂ → ℂ} (hEq : EqOn F₀ F (((↑) : ℂ → Sphere) ⁻¹' G)) :
    quotientNormalizedMap e F₀ = quotientNormalizedMap e F := by
  funext x
  unfold quotientNormalizedMap
  have hy : (e.symm x).val ∈ G := (e.symm x).property
  cases h : (e.symm x).val using OnePoint.rec with
  | infty => rfl
  | coe z =>
    simp only [extendAtInfinity_coe]
    have hz : z ∈ ((↑) : ℂ → Sphere) ⁻¹' G := by
      change (z : Sphere) ∈ G
      simpa only [h] using hy
    have hval : F₀ z = F z := hEq hz
    exact congrArg ((↑) : ℂ → Sphere) hval
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ProtrusionGateGeometry ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
namespace LocalEndTestGeometry
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} {A : AssignedRealModelLimit M} {q : Sphere}
  {E : RealTargetEnd A q} (T : LocalEndTestGeometry E)
 public def closedGate : Set Sphere := ((↑) : ℂ → Sphere) '' closedBall T.center T.radius
 public def openGate : Set Sphere := ((↑) : ℂ → Sphere) '' ball T.center (2 * T.radius)
 theorem closed_closedGate : IsClosed T.closedGate :=
  OnePoint.isClosed_image_coe.mpr ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
 theorem open_openGate : IsOpen T.openGate := OnePoint.isOpen_image_coe.mpr isOpen_ball
 theorem closedGate_subset_openGate : T.closedGate ⊆ T.openGate :=
  image_mono (closedBall_subset_ball (by linarith [T.radius_pos]))
 theorem closure_openGate : closure T.openGate =
    ((↑) : ℂ → Sphere) '' closedBall T.center (2 * T.radius) := by
  apply Subset.antisymm
  · exact closure_minimal (image_mono ball_subset_closedBall)
      (OnePoint.isClosed_image_coe.mpr ⟨isClosed_closedBall, isCompact_closedBall _ _⟩)
  · rw [← closure_ball T.center (show 2 * T.radius ≠ 0 by linarith [T.radius_pos])]
    exact image_closure_subset_closure_image OnePoint.continuous_coe
 theorem infinity_notMem_closure_openGate : OnePoint.infty ∉ closure T.openGate := by
  rw [T.closure_openGate]
  exact OnePoint.infty_notMem_image_coe
 theorem uniform_gate_gap {s : S}
    (hsep : Disjoint (closedBall T.center (2 * T.radius))
      (closedBall (A.center s) (A.radius s))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, (z : Sphere) ∈ closure T.openGate →
      δ ≤ infDist z (closedBall (A.center s) (A.radius s)) := by
  obtain ⟨δ, hδ, hgap⟩ := exists_uniform_infDist_gap
    (isCompact_closedBall T.center (2 * T.radius))
    (nonempty_closedBall.mpr (by linarith [T.radius_pos])) isClosed_closedBall
    (nonempty_closedBall.mpr (A.bounds s).2.1) hsep
  refine ⟨δ, hδ, fun z hz => hgap z ?_⟩
  rw [T.closure_openGate] at hz
  exact OnePoint.coe_injective.mem_set_image.mp hz
end LocalEndTestGeometry
namespace RealTargetEnd
variable {S : Type*} {G : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
  {d : CountableRealCoordinates G π σ} {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ}
  {M : RealModelExhaustion d O ε} {A : AssignedRealModelLimit M} {q : Sphere}
  (E : RealTargetEnd A q)
include E in
 theorem source_outside_marked_disk
    (hr : ∀ x y, π x = π y ↔ x = y ∨ (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hq : q ∈ Gᶜ) {s : S} (hqs : π q = σ s) :
    ∀ z : ℂ, (z : Sphere) ∈ G → A.radius s < dist (A.function z) (A.center s) := by
  intro z hz
  apply lt_of_not_ge
  intro hdist
  have hmem : (A.function z : Sphere) ∈
      connectedComponentIn (extendAtInfinity A.function '' G)ᶜ E.point :=
    E.marked_disk_subset hr hq hqs (mem_image_of_mem _ hdist)
  exact connectedComponentIn_subset _ _ hmem ⟨(z : Sphere), hz, rfl⟩
end RealTargetEnd
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CenteredSubtypeLaw ===
section
open Set Function MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
theorem exists_centered_subtype_arc_law (J : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior J)
    (A : Set C(PathTime, Sphere)) (hA : IsCompact A)
    (hAS : A ⊆ terminalArcSet (((↑) : ℂ → Sphere) '' jordanInterior J) b)
    (μ : ProbabilityMeasure C(PathTime, Sphere))
    (hμ : ∀ᵐ γ ∂(μ : Measure C(PathTime, Sphere)), γ ∈ A) :
    ∃ (F : C(Sphere, ℂ)) (K : Set C(PathTime, ℂ)) (η : ProbabilityMeasure A)
      (f : A → K),
      EqOn F (centeredJordanCoordinate J b)
        (closure (((↑) : ℂ → Sphere) '' jordanInterior J)) ∧
      IsCompact K ∧ K ⊆ diskTerminalArcSet ∧ η.map measurable_subtype_coe.aemeasurable = μ ∧
      Measurable f ∧ (∀ γ : A, (f γ).val = F.comp γ.val) := by
  obtain ⟨F, hF⟩ := exists_centeredJordanExtension J hb
  let K := F.comp '' A
  have hK : IsCompact K := hA.image F.continuous_postcomp
  let η := supportedProbability μ A hA.measurableSet hμ
  let f : A → K := fun γ => ⟨F.comp γ.val, mem_image_of_mem F.comp γ.property⟩
  have hf : Continuous f :=
    (F.continuous_postcomp.comp continuous_subtype_val).subtype_mk _
  refine ⟨F, K, η, f, hF, hK, ?_, supportedProbability_map μ A hA.measurableSet hμ,
    hf.measurable, fun _ => rfl⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact centeredJordanPath_mem J hb F hF (hAS hγ)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.CenteredTerminalLaw ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
public structure CenteredTerminalFamily (J : ℂ ≃ₜ ℂ) (b : Sphere)
    (A : Set C(PathTime, Sphere)) where
  map : C(Sphere, ℂ)
  map_eq : EqOn map (centeredJordanCoordinate J b)
    (closure (((↑) : ℂ → Sphere) '' jordanInterior J))
  diskArcs : Set C(PathTime, ℂ)
  compact : IsCompact diskArcs
  terminal : diskArcs ⊆ diskTerminalArcSet
  arcMap : A → diskArcs
  continuous_arcMap : Continuous arcMap
  arcMap_eq : ∀ γ : A, (arcMap γ).val = map.comp γ.val
 theorem exists_centered_terminal_family (J : ℂ ≃ₜ ℂ) {b : Sphere}
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior J)
    (A : Set C(PathTime, Sphere)) (hA : IsCompact A)
    (hAS : A ⊆ terminalArcSet (((↑) : ℂ → Sphere) '' jordanInterior J) b) :
    Nonempty (CenteredTerminalFamily J b A) := by
  obtain ⟨F, hF⟩ := exists_centeredJordanExtension J hb
  let K := F.comp '' A
  let f : A → K := fun γ => ⟨F.comp γ.val, mem_image_of_mem F.comp γ.property⟩
  refine ⟨⟨F, hF, K, hA.image F.continuous_postcomp, ?_, f,
    (F.continuous_postcomp.comp continuous_subtype_val).subtype_mk _, fun _ => rfl⟩⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact centeredJordanPath_mem J hb F hF (hAS hγ)
namespace CenteredTerminalFamily
variable {J : ℂ ≃ₜ ℂ} {b : Sphere} {A : Set C(PathTime, Sphere)}
    (P : CenteredTerminalFamily J b A)
    (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior J)
 public def punctured (_P : CenteredTerminalFamily J b A) : Set Sphere := (((↑) : ℂ → Sphere) '' jordanInterior J) \ {b}
 theorem punctured_open : IsOpen P.punctured :=
  (OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen J)).sdiff isClosed_singleton
 include hb
 theorem nonzero : ∀ x ∈ P.punctured, P.map x ≠ 0 := by
  intro x hx he
  apply hx.2
  apply (centeredJordanCoordinate_injOn J hb (subset_closure hx.1) (subset_closure hb))
  rw [← P.map_eq (subset_closure hx.1), centeredJordanCoordinate_self]
  exact he
 theorem norm_lt : ∀ x ∈ ((↑) : ℂ → Sphere) '' jordanInterior J, ‖P.map x‖ < 1 := by
  intro x hx
  rw [P.map_eq (subset_closure hx)]
  exact diskCentering_norm_lt (sphereJordanCoordinate_norm_lt J hb)
    (sphereJordanCoordinate_norm_lt J hx)
 theorem norm_le : ∀ x ∈ P.punctured, ‖P.map x‖ ≤ 1 :=
  fun x hx => (P.norm_lt hb x hx.1).le
 theorem injective : InjOn P.map (closure (((↑) : ℂ → Sphere) '' jordanInterior J)) := by
  intro x hx y hy he
  apply centeredJordanCoordinate_injOn J hb hx hy
  rwa [← P.map_eq hx, ← P.map_eq hy]
 theorem injective_punctured : InjOn P.map P.punctured :=
  (P.injective hb).mono (fun _ hx => subset_closure hx.1)
 theorem injective_arcs
    (hAS : A ⊆ terminalArcSet (((↑) : ℂ → Sphere) '' jordanInterior J) b) :
    ∀ γ : A, InjOn P.map (range γ.val ∪ P.punctured) := by
  intro γ
  apply (P.injective hb).mono
  rintro x (⟨t, rfl⟩ | hx)
  · exact terminalArcSet_mapsTo_closure (hAS γ.property) hb (mem_univ t)
  · exact subset_closure hx.1
 omit hb in
 theorem endpoint
    (hAS : A ⊆ terminalArcSet (((↑) : ℂ → Sphere) '' jordanInterior J) b) :
    ∀ γ : A, b ∈ range γ.val := fun γ => ⟨⊤, (hAS γ.property).2.2.1⟩
end CenteredTerminalFamily
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.InnerPeriodMask ===
section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem RegularJordanInwardCollar.exists_inner_period_mask
    {G U : Set Sphere} (hG : IsOpen G) (π : Sphere → Sphere)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (hPU : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ U)
    {H : ℂ ≃ₜ ℂ} (C : RegularJordanInwardCollar H)
    (hboundary : ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G)
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ jordanInterior H) :
    ∃ M : Set Sphere, IsClosed M ∧ frontier M ⊆ U ∧
      π OnePoint.infty ∉ M ∧ M ⊆ π '' (((↑) : ℂ → Sphere) '' jordanInterior H) ∧
      realChartDomain (((↑) : ℂ → Sphere) '' K) ⊆ interior (physicalMask π M) := by
  obtain ⟨t, ht, htw, hKt, hin, hbd, _⟩ := C.select_inner hK hKH
    (hG.preimage OnePoint.continuous_coe) hboundary (by norm_num : (0 : ℝ) < 1)
  let V := π '' (((↑) : ℂ → Sphere) '' jordanInterior (C.disk t))
  have hbdG : ∀ z ∈ frontier (jordanInterior (C.disk t)), (z : Sphere) ∈ G := hbd
  have hVo : IsOpen V := isOpen_image_jordanInterior_of_component_collapse G π hπ hclosed
    hsurj hr (C.disk t) hbdG
  have hsat := preimage_image_jordanInterior_of_component_collapse G π hsurj hr (C.disk t) hbdG
  have hfront : frontier V = π '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior (C.disk t))) := by
    change frontier (π '' (((↑) : ℂ → Sphere) '' jordanInterior (C.disk t))) = _
    rw [frontier_image_of_saturated_open π hπ
      (((↑) : ℂ → Sphere) '' jordanInterior (C.disk t))
      (OnePoint.isOpen_image_coe.mpr (jordanInterior_isOpen _)) hVo
      (hclosed _ isClosed_closure) hsat, frontier_sphere_image_jordanInterior]
  refine ⟨closure V, isClosed_closure, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxV := frontier_closure_subset hx
    rw [hfront] at hxV
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hxV
    exact hPU z (hbdG z hz)
  · exact infty_notMem_closure_image_jordanInterior G π hπ hclosed hsurj hr (C.disk t) hbdG
  · change closure (π '' (((↑) : ℂ → Sphere) '' jordanInterior (C.disk t))) ⊆ _
    rw [closure_image_jordanInterior π hπ hclosed]
    exact image_mono (image_mono hin)
  · have hopen : IsOpen (realChartDomain (π ⁻¹' V)) :=
      isOpen_realChartDomain (hVo.preimage hπ)
    have hsub : realChartDomain (π ⁻¹' V) ⊆ physicalMask π (closure V) :=
      preimage_mono (preimage_mono subset_closure)
    intro x hx
    apply (hopen.subset_interior_iff.mpr hsub)
    change π ((Complex.equivRealProdCLM.symm x : ℂ) : Sphere) ∈ V
    change (Complex.equivRealProdCLM.symm x : Sphere) ∈ ((↑) : ℂ → Sphere) '' K at hx
    obtain ⟨z, hz, hzx⟩ := hx
    have heq : z = Complex.equivRealProdCLM.symm x := OnePoint.coe_injective hzx
    exact ⟨(z : Sphere), ⟨z, hKt hz, rfl⟩, by rw [heq]⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.MeanBoundaryCollar ===
section
open Set Function Filter MeasureTheory
open scoped Topology Uniformity
noncomputable section
namespace CircleDomainRigidity
 theorem mean_uniform_boundary_approximation_of_dist
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K)
    (hmiss : ∀ x ∈ Icc (0 : ℝ) 1,
      ∀ᵐ γ : K ∂(η : Measure K), diskRayProjection (x : ℂ) ∉ range γ.val)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ClosedUpperHalfPlane,
      dist z.val (t : ℂ) < δ →
      |meanGeometricIndex hsch K hKS η z -
        boundaryIndexMean (compactArcStartingAngleLaw K η) t| < ε := by
  let B : ℝ → ClosedUpperHalfPlane := fun x => ⟨(x : ℂ), by simp⟩
  have hB : Continuous B := Complex.continuous_ofReal.subtype_mk _
  have hc : IsCompact (B '' Icc (0 : ℝ) 1) := isCompact_Icc.image hB
  have hcont : ∀ z ∈ B '' Icc (0 : ℝ) 1,
      ContinuousAt (meanGeometricIndex hsch K hKS η) z := by
    rintro _ ⟨x, hx, rfl⟩
    exact continuousAt_meanGeometricIndex hsch hsep K hK hKS η (B x) (hmiss x hx)
  have hu := hc.uniformContinuousAt_of_continuousAt
    (meanGeometricIndex hsch K hKS η) hcont (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp hu
  refine ⟨δ, hδ, ?_⟩
  intro t ht z hz
  have hdist : dist (B t) z < δ := by
    change dist (t : ℂ) z.val < δ
    simpa only [dist_comm] using hz
  have he := hd hdist ⟨t, ht, rfl⟩
  change dist (meanGeometricIndex hsch K hKS η (B t))
    (meanGeometricIndex hsch K hKS η z) < ε at he
  rw [meanGeometricIndex_boundary hsch K hKS η t (hmiss t ht)] at he
  simpa only [Real.dist_eq, abs_sub_comm] using he
 theorem mean_uniform_boundary_approximation
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K)
    (hmiss : ∀ x ∈ Icc (0 : ℝ) 1,
      ∀ᵐ γ : K ∂(η : Measure K), diskRayProjection (x : ℂ) ∉ range γ.val)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : ClosedUpperHalfPlane, z.val.re ∈ Icc (0 : ℝ) 1 → z.val.im < δ →
      |meanGeometricIndex hsch K hKS η z -
        boundaryIndexMean (compactArcStartingAngleLaw K η) z.val.re| < ε := by
  obtain ⟨δ, hδ, hd⟩ :=
    mean_uniform_boundary_approximation_of_dist hsch hsep K hK hKS η hmiss hε
  refine ⟨δ, hδ, fun z hz hy => hd z.val.re hz z ?_⟩
  rw [Complex.dist_of_re_eq (by simp), Complex.ofReal_im, Real.dist_eq,
    sub_zero, abs_of_nonneg z.property]
  exact hy
 theorem perturbed_mean_uniform_boundary_approximation
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K)
    (hmiss : ∀ x ∈ Icc (0 : ℝ) 1,
      ∀ᵐ γ : K ∂(η : Measure K), diskRayProjection (x : ℂ) ∉ range γ.val)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (z : ClosedUpperHalfPlane) (r : ℝ),
      z.val.re ∈ Icc (0 : ℝ) 1 → z.val.im < δ →
      |meanGeometricIndex hsch K hKS η z + r -
        boundaryIndexMean (compactArcStartingAngleLaw K η) z.val.re| < ε + |r| := by
  obtain ⟨δ, hδ, hd⟩ := mean_uniform_boundary_approximation hsch hsep K hK hKS η hmiss hε
  refine ⟨δ, hδ, ?_⟩
  intro z r hz hy
  calc
    |meanGeometricIndex hsch K hKS η z + r -
        boundaryIndexMean (compactArcStartingAngleLaw K η) z.val.re| =
        |(meanGeometricIndex hsch K hKS η z -
        boundaryIndexMean (compactArcStartingAngleLaw K η) z.val.re) + r| := by congr 1; ring
    _ ≤ |meanGeometricIndex hsch K hKS η z -
        boundaryIndexMean (compactArcStartingAngleLaw K η) z.val.re| + |r| := abs_add_le _ _
    _ < ε + |r| := add_lt_add_left (hd z hz hy) _
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.PeriodicBoundaryPairing ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
public def liftedBoundaryPairing (φ dφ v : ℝ → ℝ) : ℝ :=
  φ 1 * v 1 - φ 0 * v 0 - ∫ x in (0 : ℝ)..1, dφ x * v x
theorem liftedBoundaryPairing_eq_integral
    (φ dφ v dv : ℝ → ℝ)
    (hφ : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (dφ x) x)
    (hv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt v (dv x) x)
    (hdφ : IntervalIntegrable dφ volume 0 1)
    (hdv : IntervalIntegrable dv volume 0 1) :
    liftedBoundaryPairing φ dφ v = ∫ x in (0 : ℝ)..1, φ x * dv x :=
  (intervalIntegral.integral_mul_deriv_eq_deriv_mul hφ hv hdφ hdv).symm
theorem liftedBoundaryPairing_stability
    (φ dφ u v : ℝ → ℝ) (hφ : φ 1 = φ 0)
    (hperiod : u 1 - u 0 = v 1 - v 0)
    (hu : ContinuousOn u (Icc (0 : ℝ) 1))
    (hv : ContinuousOn v (Icc (0 : ℝ) 1))
    (hdφ : IntervalIntegrable dφ volume 0 1)
    (δ : ℝ) (hclose : ∀ x ∈ Icc (0 : ℝ) 1, |u x - v x| ≤ δ) :
    |liftedBoundaryPairing φ dφ u - liftedBoundaryPairing φ dφ v| ≤
      δ * ∫ x in (0 : ℝ)..1, |dφ x| := by
  have hu' : ContinuousOn u (uIcc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hu
  have hv' : ContinuousOn v (uIcc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hv
  have hdu := hdφ.mul_continuousOn hu'
  have hdv := hdφ.mul_continuousOn hv'
  have hi : (∫ x in (0 : ℝ)..1, dφ x * (u x - v x)) =
      (∫ x in (0 : ℝ)..1, dφ x * u x) - ∫ x in (0 : ℝ)..1, dφ x * v x := by
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub hdu hdv
  have he : liftedBoundaryPairing φ dφ u - liftedBoundaryPairing φ dφ v =
      -(∫ x in (0 : ℝ)..1, dφ x * (u x - v x)) := by
    unfold liftedBoundaryPairing
    rw [hi, hφ]
    have hp := congrArg (fun t : ℝ => φ 0 * t) hperiod
    nlinarith only [hp]
  have hw : IntervalIntegrable (fun x => δ * |dφ x|) volume 0 1 := by
    simpa only [Real.norm_eq_abs] using hdφ.norm.const_mul δ
  have hb : ‖∫ x in (0 : ℝ)..1, dφ x * (u x - v x)‖ ≤
      ∫ x in (0 : ℝ)..1, δ * |dφ x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ hw
    apply Eventually.of_forall
    intro x hx
    simp only [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hclose x ⟨hx.1.le, hx.2⟩) (abs_nonneg _)).trans_eq
      (mul_comm _ _)
  rw [he, abs_neg]
  simpa only [Real.norm_eq_abs, intervalIntegral.integral_const_mul] using hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.BoundaryIndexPairing ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem integral_single_boundary_index
    (φ dφ : ℝ → ℝ) (hφ : ∀ x, HasDerivAt φ (dφ x) x) (hdφ : Continuous dφ)
    (a : UnitAddCircle) :
    (∫ x in (0 : ℝ)..1, dφ x * (⌊x - unitCircleCut a⌋ : ℝ)) =
      φ 0 - φ (unitCircleCut a) := by
  let t := unitCircleCut a
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨(unitCircleCut_mem a).1, (unitCircleCut_mem a).2.le⟩
  have he : (fun x => dφ x * (⌊x - t⌋ : ℝ)) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      (fun x => -((Iic t).indicator dφ x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (volume.restrict (Ioc (0 : ℝ) 1)).ae_ne 1,
      (volume.restrict (Ioc (0 : ℝ) 1)).ae_ne t] with x hx hx1 hxt
    by_cases hlt : x < t
    · have hfloor : ⌊x - t⌋ = (-1 : ℤ) := by
        apply Int.floor_eq_iff.mpr
        constructor <;> norm_num
        · linarith [ht.2, hx.1]
        · linarith
      simp only [hfloor, Int.cast_neg, Int.cast_one, mul_neg, mul_one,
        indicator_of_mem (show x ∈ Iic t from hlt.le)]
    · have htx : t < x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hxt)
      have hfloor : ⌊x - t⌋ = (0 : ℤ) := by
        apply Int.floor_eq_iff.mpr
        constructor <;> norm_num
        · linarith
        · have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
          linarith [ht.1]
      simp only [hfloor, Int.cast_zero, mul_zero,
        indicator_of_notMem (show x ∉ Iic t from not_le_of_gt htx), neg_zero]
  have hEq : (∫ x in (0 : ℝ)..1, dφ x * (⌊x - t⌋ : ℝ)) =
      -(∫ x in (0 : ℝ)..t, dφ x) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      integral_congr_ae he, integral_neg,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact congrArg Neg.neg (intervalIntegral.integral_indicator (f := dφ) (μ := volume) ht)
  rw [hEq, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hφ x) (hdφ.intervalIntegrable 0 t)]
  ring
 theorem integrable_weighted_boundary_index
    (β : ProbabilityMeasure UnitAddCircle) (dφ : ℝ → ℝ) (hdφ : Continuous dφ) :
    Integrable (fun p : ℝ × UnitAddCircle => dφ p.1 * (⌊p.1 - unitCircleCut p.2⌋ : ℝ))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (β : Measure UnitAddCircle)) := by
  have hidx : Measurable (fun p : ℝ × UnitAddCircle => (⌊p.1 - unitCircleCut p.2⌋ : ℝ)) :=
    (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
      (measurable_fst.sub (measurable_unitCircleCut.comp measurable_snd)).floor
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hdφ.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg (dφ 0)).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  have hfirst : ∀ᵐ p : ℝ × UnitAddCircle
      ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod (β : Measure UnitAddCircle)),
      p.1 ∈ Ioc (0 : ℝ) 1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
    exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx => Eventually.of_forall fun _ => hx
  apply Integrable.of_bound ((hdφ.measurable.comp measurable_fst).mul hidx).aestronglyMeasurable
    (C * 3)
  filter_upwards [hfirst] with p hp
  have hcount : |(⌊p.1 - unitCircleCut p.2⌋ : ℝ)| ≤ 3 := by
    have hb := boundaryIndex_bound p.1 p.2
    have habs : |p.1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
    linarith
  change ‖dφ p.1 * (⌊p.1 - unitCircleCut p.2⌋ : ℝ)‖ ≤ C * 3
  rw [norm_mul, Real.norm_eq_abs (⌊p.1 - unitCircleCut p.2⌋ : ℝ)]
  exact mul_le_mul (hC p.1 ⟨hp.1.le, hp.2⟩) hcount (abs_nonneg _) hC0
 theorem integral_weighted_boundaryIndexMean
    (β : ProbabilityMeasure UnitAddCircle) (φ dφ : ℝ → ℝ)
    (hφ : ∀ x, HasDerivAt φ (dφ x) x) (hdφ : Continuous dφ) :
    (∫ x in (0 : ℝ)..1, dφ x * boundaryIndexMean β x) =
      ∫ a, φ 0 - φ (unitCircleCut a) ∂(β : Measure UnitAddCircle) := by
  have hF := integrable_weighted_boundary_index β dφ hdφ
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = ∫ x, ∫ a, dφ x * (⌊x - unitCircleCut a⌋ : ℝ)
        ∂(β : Measure UnitAddCircle) ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change dφ x * (∫ a, (⌊x - unitCircleCut a⌋ : ℝ) ∂(β : Measure UnitAddCircle)) = _
      exact (integral_const_mul (dφ x) (fun a => (⌊x - unitCircleCut a⌋ : ℝ))).symm
    _ = ∫ a, ∫ x, dφ x * (⌊x - unitCircleCut a⌋ : ℝ)
        ∂(volume.restrict (Ioc (0 : ℝ) 1)) ∂(β : Measure UnitAddCircle) :=
      integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro a
      simpa only [intervalIntegral.integral_of_le zero_le_one] using
        integral_single_boundary_index φ dφ hφ hdφ a
 theorem liftedBoundaryPairing_boundaryIndexMean
    (β : ProbabilityMeasure UnitAddCircle) (φ dφ : ℝ → ℝ)
    (hφ : ∀ x, HasDerivAt φ (dφ x) x) (hdφ : Continuous dφ)
    (hperiod : φ 1 = φ 0) :
    liftedBoundaryPairing φ dφ (boundaryIndexMean β) =
      ∫ a, φ (unitCircleCut a) ∂(β : Measure UnitAddCircle) := by
  have hc : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hc.continuousOn
  have hi : Integrable (fun a : UnitAddCircle => φ (unitCircleCut a))
      (β : Measure UnitAddCircle) := by
    apply Integrable.of_bound (hc.measurable.comp measurable_unitCircleCut).aestronglyMeasurable C
    exact Eventually.of_forall fun a => hC _ ⟨(unitCircleCut_mem a).1, (unitCircleCut_mem a).2.le⟩
  have hb : boundaryIndexMean β 1 = boundaryIndexMean β 0 + 1 := by
    simpa only [zero_add] using boundaryIndexMean_add_one β 0
  unfold liftedBoundaryPairing
  rw [hperiod, integral_weighted_boundaryIndexMean β φ dφ hφ hdφ,
    integral_sub (integrable_const (φ 0)) hi, integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hb]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ReparametrizedBoundaryPairing ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem integral_single_reparametrized_boundary_index
    (q : ℝ ≃o ℝ) (hq0 : q 0 = 0) (hq1 : q 1 = 1)
    (φ dφ : ℝ → ℝ) (hφ : ∀ x, HasDerivAt φ (dφ x) x) (hdφ : Continuous dφ)
    (a : UnitAddCircle) :
    (∫ x in (0 : ℝ)..1, dφ x * (⌊q x - unitCircleCut a⌋ : ℝ)) =
      φ 0 - φ (q.symm (unitCircleCut a)) := by
  let t := q.symm (unitCircleCut a)
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    constructor
    · apply q.le_iff_le.mp
      simpa only [hq0, t, q.apply_symm_apply] using (unitCircleCut_mem a).1
    · apply q.le_iff_le.mp
      simpa only [hq1, t, q.apply_symm_apply] using (unitCircleCut_mem a).2.le
  have he : (fun x => dφ x * (⌊q x - unitCircleCut a⌋ : ℝ)) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      (fun x => -((Iic t).indicator dφ x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      (volume.restrict (Ioc (0 : ℝ) 1)).ae_ne 1,
      (volume.restrict (Ioc (0 : ℝ) 1)).ae_ne t] with x hx hx1 hxt
    have hqx0 : 0 < q x := by simpa only [hq0] using q.strictMono hx.1
    have hqx1 : q x < 1 := by
      simpa only [hq1] using q.strictMono (lt_of_le_of_ne hx.2 hx1)
    by_cases hlt : x < t
    · have hqt : q x < unitCircleCut a := by
        simpa only [t, q.apply_symm_apply] using q.strictMono hlt
      have hfloor : ⌊q x - unitCircleCut a⌋ = (-1 : ℤ) := by
        apply Int.floor_eq_iff.mpr
        constructor <;> norm_num
        · linarith [(unitCircleCut_mem a).2]
        · linarith
      simp only [hfloor, Int.cast_neg, Int.cast_one, mul_neg, mul_one,
        indicator_of_mem (show x ∈ Iic t from hlt.le)]
    · have htx : t < x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hxt)
      have hqt : unitCircleCut a < q x := by
        simpa only [t, q.apply_symm_apply] using q.strictMono htx
      have hfloor : ⌊q x - unitCircleCut a⌋ = (0 : ℤ) := by
        apply Int.floor_eq_iff.mpr
        constructor <;> norm_num
        · linarith
        · linarith [(unitCircleCut_mem a).1]
      simp only [hfloor, Int.cast_zero, mul_zero,
        indicator_of_notMem (show x ∉ Iic t from not_le_of_gt htx), neg_zero]
  have hEq : (∫ x in (0 : ℝ)..1, dφ x * (⌊q x - unitCircleCut a⌋ : ℝ)) =
      -(∫ x in (0 : ℝ)..t, dφ x) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae he, integral_neg,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact congrArg Neg.neg (intervalIntegral.integral_indicator (f := dφ) (μ := volume) ht)
  rw [hEq, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hφ x) (hdφ.intervalIntegrable 0 t)]
  ring
 theorem integrable_weighted_reparametrized_boundary_index
    (β : ProbabilityMeasure UnitAddCircle) (q : ℝ ≃o ℝ)
    (hq0 : q 0 = 0) (hq1 : q 1 = 1) (dφ : ℝ → ℝ) (hdφ : Continuous dφ) :
    Integrable (fun p : ℝ × UnitAddCircle => dφ p.1 * (⌊q p.1 - unitCircleCut p.2⌋ : ℝ))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (β : Measure UnitAddCircle)) := by
  have hidx : Measurable (fun p : ℝ × UnitAddCircle => (⌊q p.1 - unitCircleCut p.2⌋ : ℝ)) :=
    (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
      ((q.continuous.measurable.comp measurable_fst).sub
        (measurable_unitCircleCut.comp measurable_snd)).floor
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hdφ.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg (dφ 0)).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  have hfirst : ∀ᵐ p : ℝ × UnitAddCircle
      ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod (β : Measure UnitAddCircle)),
      p.1 ∈ Ioc (0 : ℝ) 1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
    exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx => Eventually.of_forall fun _ => hx
  apply Integrable.of_bound ((hdφ.measurable.comp measurable_fst).mul hidx).aestronglyMeasurable
    (C * 3)
  filter_upwards [hfirst] with p hp
  have hq : q p.1 ∈ Icc (0 : ℝ) 1 := by
    constructor
    · simpa only [hq0] using q.monotone hp.1.le
    · simpa only [hq1] using q.monotone hp.2
  have hcount : |(⌊q p.1 - unitCircleCut p.2⌋ : ℝ)| ≤ 3 := by
    have hb := boundaryIndex_bound (q p.1) p.2
    have habs : |q p.1| ≤ 1 := abs_le.mpr ⟨by linarith [hq.1], hq.2⟩
    linarith
  change ‖dφ p.1 * (⌊q p.1 - unitCircleCut p.2⌋ : ℝ)‖ ≤ C * 3
  rw [norm_mul, Real.norm_eq_abs (⌊q p.1 - unitCircleCut p.2⌋ : ℝ)]
  exact mul_le_mul (hC p.1 ⟨hp.1.le, hp.2⟩) hcount (abs_nonneg _) hC0
 theorem liftedBoundaryPairing_reparametrized_boundaryIndexMean
    (β : ProbabilityMeasure UnitAddCircle) (q : ℝ ≃o ℝ)
    (hq0 : q 0 = 0) (hq1 : q 1 = 1) (φ dφ : ℝ → ℝ)
    (hφ : ∀ x, HasDerivAt φ (dφ x) x) (hdφ : Continuous dφ)
    (hperiod : φ 1 = φ 0) :
    liftedBoundaryPairing φ dφ (boundaryIndexMean β ∘ q) =
      ∫ a, φ (q.symm (unitCircleCut a)) ∂(β : Measure UnitAddCircle) := by
  have hF := integrable_weighted_reparametrized_boundary_index β q hq0 hq1 dφ hdφ
  have hc : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hc.continuousOn
  have ht (a : UnitAddCircle) : q.symm (unitCircleCut a) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · apply q.le_iff_le.mp
      simpa only [hq0, q.apply_symm_apply] using (unitCircleCut_mem a).1
    · apply q.le_iff_le.mp
      simpa only [hq1, q.apply_symm_apply] using (unitCircleCut_mem a).2.le
  have hi : Integrable (fun a : UnitAddCircle => φ (q.symm (unitCircleCut a)))
      (β : Measure UnitAddCircle) := by
    apply Integrable.of_bound (hc.measurable.comp
      (q.symm.continuous.measurable.comp measurable_unitCircleCut)).aestronglyMeasurable C
    exact Eventually.of_forall fun a => hC _ (ht a)
  have hswap : (∫ x in (0 : ℝ)..1, dφ x * boundaryIndexMean β (q x)) =
      ∫ a, φ 0 - φ (q.symm (unitCircleCut a)) ∂(β : Measure UnitAddCircle) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    calc
      _ = ∫ x, ∫ a, dφ x * (⌊q x - unitCircleCut a⌋ : ℝ)
          ∂(β : Measure UnitAddCircle) ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        change dφ x * (∫ a, (⌊q x - unitCircleCut a⌋ : ℝ) ∂(β : Measure UnitAddCircle)) = _
        exact (integral_const_mul (dφ x) (fun a => (⌊q x - unitCircleCut a⌋ : ℝ))).symm
      _ = ∫ a, ∫ x, dφ x * (⌊q x - unitCircleCut a⌋ : ℝ)
          ∂(volume.restrict (Ioc (0 : ℝ) 1)) ∂(β : Measure UnitAddCircle) :=
        integral_integral_swap hF
      _ = _ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro a
        simpa only [intervalIntegral.integral_of_le zero_le_one] using
          integral_single_reparametrized_boundary_index q hq0 hq1 φ dφ hφ hdφ a
  have hb : boundaryIndexMean β 1 = boundaryIndexMean β 0 + 1 := by
    simpa only [zero_add] using boundaryIndexMean_add_one β 0
  unfold liftedBoundaryPairing
  simp only [Function.comp_apply, hq0, hq1]
  rw [hperiod, hswap, integral_sub (integrable_const (φ 0)) hi, integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hb]
  ring
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.ReparametrizedBoundaryLowerBound ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem smooth_reparametrized_boundary_integral_lower_bound
    (β : ProbabilityMeasure UnitAddCircle) [NullSingletonClass (β : Measure UnitAddCircle)]
    (q : ℝ ≃o ℝ) (hq0 : q 0 = 0) (hq1 : q 1 = 1)
    (φ dφ u du : ℝ → ℝ)
    (hφ : ∀ x, HasDerivAt φ (dφ x) x) (hdφ : Continuous dφ) (hφperiod : φ 1 = φ 0)
    (hu : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt u (du x) x)
    (hdu : IntervalIntegrable du volume 0 1) (huperiod : u 1 = u 0 + 1)
    (δ c : ℝ) (hclose : ∀ x ∈ Icc (0 : ℝ) 1, |u x - boundaryIndexMean β (q x)| ≤ δ)
    (hpositive : ∀ᵐ a : UnitAddCircle ∂(β : Measure UnitAddCircle),
      c ≤ φ (q.symm (unitCircleCut a))) :
    c ≤ (∫ x in (0 : ℝ)..1, φ x * du x) + δ * ∫ x in (0 : ℝ)..1, |dφ x| := by
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hφc.continuousOn
  have hi : Integrable (fun a : UnitAddCircle => φ (q.symm (unitCircleCut a)))
      (β : Measure UnitAddCircle) := by
    apply Integrable.of_bound (hφc.measurable.comp
      (q.symm.continuous.measurable.comp measurable_unitCircleCut)).aestronglyMeasurable C
    apply Eventually.of_forall
    intro a
    apply hC
    constructor
    · apply q.le_iff_le.mp
      simpa only [Function.comp_apply, hq0, q.apply_symm_apply] using (unitCircleCut_mem a).1
    · apply q.le_iff_le.mp
      simpa only [Function.comp_apply, hq1, q.apply_symm_apply] using (unitCircleCut_mem a).2.le
  have hc : c ≤ ∫ a, φ (q.symm (unitCircleCut a)) ∂(β : Measure UnitAddCircle) := by
    calc
      c = ∫ _a : UnitAddCircle, c ∂(β : Measure UnitAddCircle) := by simp
      _ ≤ _ := integral_mono_ae (integrable_const c) hi hpositive
  have huc : ContinuousOn u (Icc (0 : ℝ) 1) := by
    intro x hx
    exact (hu x (by simpa only [uIcc_of_le zero_le_one] using hx)).continuousAt.continuousWithinAt
  have hvperiod : boundaryIndexMean β (q 1) = boundaryIndexMean β (q 0) + 1 := by
    simpa only [hq0, hq1, zero_add] using boundaryIndexMean_add_one β 0
  have hsame : u 1 - u 0 = (boundaryIndexMean β ∘ q) 1 - (boundaryIndexMean β ∘ q) 0 := by
    simp only [Function.comp_apply]
    rw [huperiod, hvperiod]
    ring
  have hs := liftedBoundaryPairing_stability φ dφ u (boundaryIndexMean β ∘ q) hφperiod hsame
    huc ((continuous_boundaryIndexMean β).comp q.continuous).continuousOn
    (hdφ.intervalIntegrable 0 1) δ hclose
  rw [liftedBoundaryPairing_eq_integral φ dφ u du (fun x _ => hφ x) hu
    (hdφ.intervalIntegrable 0 1) hdu,
    liftedBoundaryPairing_reparametrized_boundaryIndexMean β q hq0 hq1 φ dφ hφ hdφ hφperiod] at hs
  linarith [neg_abs_le ((∫ x in (0 : ℝ)..1, φ x * du x) -
    ∫ a, φ (q.symm (unitCircleCut a)) ∂(β : Measure UnitAddCircle))]
 theorem exists_mean_collar_boundary_lower_bound
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K)
    [NullSingletonClass (compactArcStartingAngleLaw K η : Measure UnitAddCircle)]
    (q : ℝ ≃o ℝ) (hq0 : q 0 = 0) (hq1 : q 1 = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (L : ℝ → ClosedUpperHalfPlane) (φ dφ u du : ℝ → ℝ),
      (∀ x, HasDerivAt φ (dφ x) x) → Continuous dφ → φ 1 = φ 0 →
      (∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt u (du x) x) →
      IntervalIntegrable du volume 0 1 → u 1 = u 0 + 1 →
      (∀ x ∈ Icc (0 : ℝ) 1, dist (L x).val (q x : ℂ) < δ) →
      (∀ x ∈ Icc (0 : ℝ) 1, |u x - meanGeometricIndex hsch K hKS η (L x)| ≤ ε) →
      ∀ c : ℝ, (∀ᵐ a : UnitAddCircle ∂(compactArcStartingAngleLaw K η : Measure UnitAddCircle),
        c ≤ φ (q.symm (unitCircleCut a))) →
      c ≤ (∫ x in (0 : ℝ)..1, φ x * du x) + (2 * ε) * ∫ x in (0 : ℝ)..1, |dφ x| := by
  obtain ⟨δ, hδ, hd⟩ := mean_uniform_boundary_approximation_of_dist hsch hsep K hK hKS η
    (fun x _ => compactArc_boundary_avoidance K hKS η x) hε
  refine ⟨δ, hδ, ?_⟩
  intro L φ dφ u du hφ hdφ hφperiod hu hdu huperiod hL herror c hpositive
  apply smooth_reparametrized_boundary_integral_lower_bound
    (compactArcStartingAngleLaw K η) q hq0 hq1 φ dφ u du hφ hdφ hφperiod
    hu hdu huperiod (2 * ε) c ?_ hpositive
  intro x hx
  have hqx : q x ∈ Icc (0 : ℝ) 1 := by
    constructor
    · simpa only [hq0] using q.monotone hx.1
    · simpa only [hq1] using q.monotone hx.2
  have hb := hd (q x) hqx (L x) (hL x hx)
  have he := herror x hx
  calc
    |u x - boundaryIndexMean (compactArcStartingAngleLaw K η) (q x)| =
        |(u x - meanGeometricIndex hsch K hKS η (L x)) +
          (meanGeometricIndex hsch K hKS η (L x) -
            boundaryIndexMean (compactArcStartingAngleLaw K η) (q x))| := by congr 1; ring
    _ ≤ |u x - meanGeometricIndex hsch K hKS η (L x)| +
        |meanGeometricIndex hsch K hKS η (L x) -
          boundaryIndexMean (compactArcStartingAngleLaw K η) (q x)| := abs_add_le _ _
    _ ≤ 2 * ε := by linarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothMeanCircuit ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem exists_smooth_mean_circuit_lift
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K) (L : ℝ → ClosedUpperHalfPlane) (hL : Continuous L)
    (hmiss : ∀ t, ∀ᵐ α : K ∂(η : Measure K), diskRayProjection (L t).val ∉ range α.val)
    (hperiod : L 1 = (L 0).translate 1)
    (O : Set ℂ) (w : ℂ → UnitAddCircle) (hw : SmoothCircleOn w O)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hγO : ∀ t, γ t ∈ O)
    (hloop : γ 1 = γ 0) (R : ℂ → ℝ) (hR : Continuous (R ∘ γ))
    (hvalue : ∀ t, w (γ t) = diskMeanCircle hsch K hKS η (diskRayProjection (L t).val) +
      (R (γ t) : UnitAddCircle)) :
    ∃ v : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧
      (∀ t, v t = meanGeometricIndex hsch K hKS η (L t) + R (γ t)) ∧
      (∀ t, (v t : UnitAddCircle) = w (γ t)) ∧ v 1 = v 0 + 1 := by
  let v : ℝ → ℝ := fun t => meanGeometricIndex hsch K hKS η (L t) + R (γ t)
  have hc : Continuous v := by
    apply Continuous.add _ hR
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (continuousAt_meanGeometricIndex hsch hsep K hK hKS η (L t) (hmiss t)).comp
      hL.continuousAt
  have hp (t : ℝ) : (v t : UnitAddCircle) = w (γ t) := by
    rw [hvalue t, diskMeanCircle_projection hsch hsep K hK hKS η]
    simp only [v, AddCircle.coe_add]
  refine ⟨v, contDiff_real_lift_along hw hγ hγO hc hp, fun _ => rfl, hp, ?_⟩
  change meanGeometricIndex hsch K hKS η (L 1) + R (γ 1) =
    (meanGeometricIndex hsch K hKS η (L 0) + R (γ 0)) + 1
  rw [hperiod, hloop, meanGeometricIndex_translate hsch hsep K hK hKS η]
  simp only [Int.cast_one]
  ring
 theorem mean_circuit_integral_lower_bound
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K)
    [NullSingletonClass (compactArcStartingAngleLaw K η : Measure UnitAddCircle)]
    (q : ℝ ≃o ℝ) (hq0 : q 0 = 0) (hq1 : q 1 = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (L : ℝ → ClosedUpperHalfPlane), Continuous L →
      (∀ t, ∀ᵐ α : K ∂(η : Measure K), diskRayProjection (L t).val ∉ range α.val) →
      L 1 = (L 0).translate 1 →
      ∀ (O : Set ℂ), IsOpen O → ∀ (w : ℂ → UnitAddCircle), SmoothCircleOn w O →
      ∀ (γ : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) γ → (∀ t, γ t ∈ O) → γ 1 = γ 0 →
      ∀ (R : ℂ → ℝ), Continuous (R ∘ γ) →
      (∀ t, w (γ t) = diskMeanCircle hsch K hKS η (diskRayProjection (L t).val) +
        (R (γ t) : UnitAddCircle)) →
      (∀ t ∈ Icc (0 : ℝ) 1, |R (γ t)| ≤ ε) →
      (∀ t ∈ Icc (0 : ℝ) 1, dist (L t).val (q t : ℂ) < δ) →
      ∀ (Φ : ℂ → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) Φ O →
      ∀ c : ℝ, (∀ᵐ a : UnitAddCircle ∂(compactArcStartingAngleLaw K η : Measure UnitAddCircle),
        c ≤ Φ (γ (q.symm (unitCircleCut a)))) →
      c ≤ circleFormIntegral Φ w γ +
        (2 * ε) * ∫ t in (0 : ℝ)..1, |deriv (Φ ∘ γ) t| := by
  obtain ⟨δ, hδ, hbound⟩ := exists_mean_collar_boundary_lower_bound hsch hsep K hK hKS η
    q hq0 hq1 hε
  refine ⟨δ, hδ, ?_⟩
  intro L hL hmiss hperiod O hO w hw γ hγ hγO hloop R hR hvalue hRbound hnear Φ hΦ c hpositive
  obtain ⟨v, hv, hvvalue, hvproj, hvperiod⟩ := exists_smooth_mean_circuit_lift hsch hsep
    K hK hKS η L hL hmiss hperiod O w hw γ hγ hγO hloop R hR hvalue
  have hΦγ : ContDiff ℝ (⊤ : ℕ∞) (Φ ∘ γ) := by
    apply contDiffOn_univ.mp
    intro t _
    exact ((hΦ.contDiffAt (hO.mem_nhds (hγO t))).comp t hγ.contDiffAt).contDiffWithinAt
  have hb := hbound L (Φ ∘ γ) (deriv (Φ ∘ γ)) v (deriv v)
    (fun t => (hΦγ.differentiable (by simp) t).hasDerivAt)
    (hΦγ.continuous_deriv (by simp)) (by simp only [Function.comp_apply, hloop])
    (fun t _ => (hv.differentiable (by simp) t).hasDerivAt)
    ((hv.continuous_deriv (by simp)).intervalIntegrable 0 1) hvperiod hnear
    (fun t ht => by rw [hvvalue t]; simpa only [add_sub_cancel_left] using hRbound t ht)
    c hpositive
  rw [circleFormIntegral_eq_real_lift hO hw Φ γ (hγ.differentiable (by simp)) hγO v
    hv.continuous hvproj]
  exact hb
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CollarMeanLowerBound ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem OrderedCollarLift.mean_boundary_lower_bound
    {H : ℂ ≃ₜ ℂ} {C : RegularJordanInwardCollar H} {F : C(Sphere, ℂ)}
    (D : OrderedCollarLift C F)
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K)
    [NullSingletonClass (compactArcStartingAngleLaw K η : Measure UnitAddCircle)]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ > 0, σ < D.width ∧ ∀ ρ ∈ Ioc (0 : ℝ) σ,
      ∀ (O : Set ℂ), IsOpen O → ∀ (w : ℂ → UnitAddCircle), SmoothCircleOn w O →
      (∀ t, D.circuit ρ t ∈ O) →
      (∀ t, ∀ᵐ α : K ∂(η : Measure K), F (D.circuit ρ t : Sphere) ∉ range α.val) →
      ∀ (R : ℂ → ℝ), Continuous (R ∘ D.circuit ρ) →
      (∀ t, w (D.circuit ρ t) = diskMeanCircle hsch K hKS η (F (D.circuit ρ t : Sphere)) +
        (R (D.circuit ρ t) : UnitAddCircle)) →
      (∀ t ∈ Icc (0 : ℝ) 1, |R (D.circuit ρ t)| ≤ ε) →
      ∀ (Φ : ℂ → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) Φ O →
      ∀ c : ℝ, (∀ᵐ θ : UnitAddCircle ∂(compactArcStartingAngleLaw K η : Measure UnitAddCircle),
        c ≤ Φ (D.circuit ρ (D.angle.symm (unitCircleCut θ)))) →
      c ≤ |circleFormIntegral Φ w (C.curve ρ)| +
        (2 * ε) * ∫ t in (0 : ℝ)..1, |deriv (Φ ∘ D.circuit ρ) t| := by
  obtain ⟨δ, hδ, hbound⟩ := mean_circuit_integral_lower_bound hsch hsep K hK hKS η
    D.angle D.angle_zero D.angle_one hε
  obtain ⟨σ, hσ, hσw, hnear⟩ := D.approach δ hδ
  refine ⟨σ / 2, half_pos hσ, (half_lt_self hσ).trans hσw, ?_⟩
  intro ρ hρ O hO w hw hc hm R hR hv hRb Φ hΦ c hpositive
  have hρw : ρ ∈ Ioo (-D.width) D.width :=
    ⟨by linarith [D.width_pos, hρ.1], by linarith [hρ.2]⟩
  have hρC : ρ ∈ Icc (0 : ℝ) C.width :=
    ⟨hρ.1.le, hρw.2.le.trans D.width_le⟩
  have hp (t : ℝ) : diskRayProjection (D.lift (ρ, t)).val = F (D.circuit ρ t : Sphere) := by
    simpa only [abs_of_pos hρ.1, OrderedCollarLift.circuit, Function.comp_apply] using
      D.projects (ρ, t) ⟨hρw, mem_univ _⟩
  have hb := hbound (fun t => D.lift (ρ, t)) (D.continuous_slice hρw)
    (fun t => by simpa only [hp t] using hm t) (D.period ρ hρw)
    O hO w hw (D.circuit ρ) (D.circuit_smooth hρC) hc (D.circuit_periodic hρC).eq
    R hR (fun t => by simpa only [hp t] using hv t) hRb
    (hnear ρ ⟨by linarith [hρ.1], by linarith [hρ.2]⟩)
    Φ hΦ c hpositive
  calc
    c ≤ circleFormIntegral Φ w (D.circuit ρ) +
        (2 * ε) * ∫ t in (0 : ℝ)..1, |deriv (Φ ∘ D.circuit ρ) t| := hb
    _ ≤ |circleFormIntegral Φ w (D.circuit ρ)| +
        (2 * ε) * ∫ t in (0 : ℝ)..1, |deriv (Φ ∘ D.circuit ρ) t| :=
      add_le_add (le_abs_self _) le_rfl
    _ = _ := by rw [D.abs_circleFormIntegral hρC Φ w]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.CollarScalarControl ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
 theorem RegularJordanInwardCollar.scalar_uniform_approach
    {H : ℂ ≃ₜ ℂ} (C : RegularJordanInwardCollar H)
    {O : Set ℂ} (hO : IsOpen O) (hCO : frontier (jordanInterior H) ⊆ O)
    (Φ : ℂ → ℝ) (hΦ : ContinuousOn Φ O) :
    ∀ ε > 0, ∃ η > 0, η ≤ C.width ∧ ∀ ρ ∈ Icc 0 η, ∀ t : ℝ,
      |Φ (C.curve ρ t) - Φ (C.curve 0 t)| < ε := by
  obtain ⟨ζ, hζ, hζw, hinside⟩ := C.eventually_in_boundary_neighborhood hO hCO
  let K : Set (ℝ × ℝ) := Icc 0 ζ ×ˢ Icc 0 1
  have hsub : K ⊆ Icc 0 C.width ×ˢ (univ : Set ℝ) := fun p hp =>
    ⟨⟨hp.1.1, hp.1.2.trans hζw⟩, mem_univ _⟩
  have hc : ContinuousOn (fun p : ℝ × ℝ => Φ (C.curve p.1 p.2)) K :=
    hΦ.comp (C.continuous.mono hsub) (fun p hp => hinside p.1 hp.1 p.2 hp.2)
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc
  intro ε hε
  obtain ⟨d, hd, hdist⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  let η := min ζ (d / 2)
  have hη : 0 < η := lt_min hζ (half_pos hd)
  have hηζ : η ≤ ζ := min_le_left _ _
  refine ⟨η, hη, hηζ.trans hζw, ?_⟩
  intro ρ hρ t
  have hρζ : ρ ∈ Icc (0 : ℝ) ζ := ⟨hρ.1, hρ.2.trans hηζ⟩
  have ht : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hb := hdist (ρ, Int.fract t) ⟨hρζ, ht⟩ (0, Int.fract t) ⟨⟨le_rfl, hζ.le⟩, ht⟩
    (show dist (ρ, Int.fract t) (0, Int.fract t) < d by
      rw [Prod.dist_eq, dist_self, max_eq_left (show (0 : ℝ) ≤ dist ρ 0 from dist_nonneg),
        Real.dist_eq, sub_zero, abs_of_nonneg hρ.1]
      exact hρ.2.trans_lt ((min_le_right ζ (d / 2)).trans_lt (half_lt_self hd)))
  have heρ : C.curve ρ (Int.fract t) = C.curve ρ t := by
    simpa only [Int.fract, mul_one] using
      (C.parametrization ρ ⟨hρ.1, hρζ.2.trans hζw⟩).periodic.sub_int_mul_eq (x := t) ⌊t⌋
  have he0 : C.curve 0 (Int.fract t) = C.curve 0 t := by
    simpa only [Int.fract, mul_one] using
      (C.parametrization 0 ⟨le_rfl, C.width_pos.le⟩).periodic.sub_int_mul_eq (x := t) ⌊t⌋
  simpa only [heρ, he0, Real.dist_eq] using hb
 theorem abs_deriv_oriented (f : ℝ → ℝ) (a : ℝ) (reverse : Bool) (t : ℝ) :
    |deriv (f ∘ orientedParameter a reverse) t| = |deriv f (orientedParameter a reverse t)| := by
  cases reverse
  · exact congrArg abs (deriv_comp_const_add f a t)
  · change |deriv (fun s => (fun x => f (a + x)) (1 - s)) t| = _
    rw [deriv_comp_const_sub (fun x => f (a + x)) 1 t, abs_neg, deriv_comp_const_add]
    rfl
 theorem real_deriv_periodic {f : ℝ → ℝ} (hp : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := by
  intro t
  rw [← deriv_comp_add_const]
  exact congrArg (fun g : ℝ → ℝ => deriv g t) (funext hp)
 theorem RegularJordanInwardCollar.scalar_derivative_bound
    {H : ℂ ≃ₜ ℂ} (C : RegularJordanInwardCollar H)
    {O : Set ℂ} (hO : IsOpen O) (hCO : frontier (jordanInterior H) ⊆ O)
    (Φ : ℂ → ℝ) (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ O) :
    ∃ (ζ B : ℝ), 0 < ζ ∧ ζ ≤ C.width ∧ 0 ≤ B ∧
      ∀ ρ ∈ Icc 0 ζ, ∀ (a : ℝ) (reverse : Bool) (t : ℝ),
        |deriv (Φ ∘ C.curve ρ ∘ orientedParameter a reverse) t| ≤ B := by
  obtain ⟨ζ, hζ, hζw, hinside⟩ := C.eventually_in_boundary_neighborhood hO hCO
  let K : Set (ℝ × ℝ) := Icc 0 ζ ×ˢ Icc 0 1
  have hsub : K ⊆ Icc 0 C.width ×ˢ (univ : Set ℝ) := fun p hp =>
    ⟨⟨hp.1.1, hp.1.2.trans hζw⟩, mem_univ _⟩
  have hf : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ Φ (C.curve p.1 p.2)) K :=
    ((hΦ.fderiv_of_isOpen (m := 0) hO (by simp)).continuousOn).comp
      (C.continuous.mono hsub) (fun p hp => hinside p.1 hp.1 p.2 hp.2)
  have hc := hf.clm_apply (C.tangent_continuous.mono hsub)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (0, 0) ⟨⟨le_rfl, hζ.le⟩, ⟨le_rfl, zero_le_one⟩⟩)
  refine ⟨ζ, B, hζ, hζw, hB0, ?_⟩
  intro ρ hρ a reverse t
  let s := orientedParameter a reverse t
  have hρw : ρ ∈ Icc (0 : ℝ) C.width := ⟨hρ.1, hρ.2.trans hζw⟩
  have hper : Function.Periodic (deriv (Φ ∘ C.curve ρ)) 1 :=
    real_deriv_periodic ((C.parametrization ρ hρw).periodic.comp Φ)
  have he : deriv (Φ ∘ C.curve ρ) (Int.fract s) = deriv (Φ ∘ C.curve ρ) s := by
    simpa only [Int.fract, mul_one] using hper.sub_int_mul_eq (x := s) ⌊s⌋
  change |deriv ((Φ ∘ C.curve ρ) ∘ orientedParameter a reverse) t| ≤ B
  rw [abs_deriv_oriented (Φ ∘ C.curve ρ) a reverse t]
  change |deriv (Φ ∘ C.curve ρ) s| ≤ B
  rw [← he]
  have hs : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hd : deriv (Φ ∘ C.curve ρ) (Int.fract s) =
      (fderiv ℝ Φ (C.curve ρ (Int.fract s))) (deriv (C.curve ρ) (Int.fract s)) := by
    exact (((hΦ.contDiffAt (hO.mem_nhds (hinside ρ hρ _ hs))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _
      (((C.parametrization ρ hρw).smooth.differentiable (by simp) _).hasDerivAt)).deriv
  rw [hd]
  simpa only [Real.norm_eq_abs] using hB (ρ, Int.fract s) ⟨hρ, hs⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothCollarLowerBound ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem OrderedCollarLift.exists_strict_mean_lower_bound
    {H : ℂ ≃ₜ ℂ} {C : RegularJordanInwardCollar H} {F : C(Sphere, ℂ)}
    (D : OrderedCollarLift C F)
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K)
    [NullSingletonClass (compactArcStartingAngleLaw K η : Measure UnitAddCircle)]
    (O : Set ℂ) (hO : IsOpen O) (hCO : frontier (jordanInterior H) ⊆ O)
    (Φ : ℂ → ℝ) (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ O)
    {d : ℝ} (hd : 0 < d)
    (hgate : ∀ᵐ θ : UnitAddCircle ∂(compactArcStartingAngleLaw K η : Measure UnitAddCircle),
      d ≤ Φ (D.circuit 0 (D.angle.symm (unitCircleCut θ)))) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ σ > 0, σ < D.width ∧ ∀ ρ ∈ Ioc (0 : ℝ) σ,
      ∀ (W : Set ℂ), IsOpen W → ∀ (w : ℂ → UnitAddCircle), SmoothCircleOn w W →
      (∀ t, D.circuit ρ t ∈ W) →
      (∀ t, ∀ᵐ α : K ∂(η : Measure K), F (D.circuit ρ t : Sphere) ∉ range α.val) →
      ∀ (R : ℂ → ℝ), Continuous (R ∘ D.circuit ρ) →
      (∀ t, w (D.circuit ρ t) = diskMeanCircle hsch K hKS η (F (D.circuit ρ t : Sphere)) +
        (R (D.circuit ρ t) : UnitAddCircle)) →
      (∀ t ∈ Icc (0 : ℝ) 1, |R (D.circuit ρ t)| ≤ ε) →
      d / 2 < |circleFormIntegral Φ w (C.curve ρ)| := by
  obtain ⟨ζ, B, hζ, hζw, hB, hderiv⟩ := C.scalar_derivative_bound hO hCO Φ hΦ
  let ε := min 1 (d / (16 * (B + 1)))
  have hden : 0 < 16 * (B + 1) := by positivity
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hd hden)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hprod : ε * (16 * (B + 1)) ≤ d :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have herror : 2 * ε * B < d / 8 := by nlinarith
  obtain ⟨α, hα, _hαw, hnear⟩ := C.scalar_uniform_approach hO hCO Φ hΦ.continuousOn (d / 8) (by positivity)
  obtain ⟨μ, hμ, hμw, hinside⟩ := C.eventually_in_boundary_neighborhood hO hCO
  obtain ⟨τ, hτ, hτw, hmean⟩ := D.mean_boundary_lower_bound hsch hsep K hK hKS η hε
  let σ := min ζ (min α (min μ τ))
  have hσ : 0 < σ := lt_min hζ (lt_min hα (lt_min hμ hτ))
  have hσζ : σ ≤ ζ := min_le_left _ _
  have hσα : σ ≤ α := (min_le_right _ _).trans (min_le_left _ _)
  have hσμ : σ ≤ μ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hστ : σ ≤ τ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε, hε, hε1, σ, hσ, hστ.trans_lt hτw, ?_⟩
  intro ρ hρ W hW w hw hγW hmiss R hR hv hRb
  have hρζ : ρ ∈ Icc (0 : ℝ) ζ := ⟨hρ.1.le, hρ.2.trans hσζ⟩
  have hρα : ρ ∈ Icc (0 : ℝ) α := ⟨hρ.1.le, hρ.2.trans hσα⟩
  have hρμ : ρ ∈ Icc (0 : ℝ) μ := ⟨hρ.1.le, hρ.2.trans hσμ⟩
  have hρC : ρ ∈ Icc (0 : ℝ) C.width := ⟨hρ.1.le, hρμ.2.trans hμw⟩
  have hγO (t : ℝ) : D.circuit ρ t ∈ O := by
    let s := orientedParameter D.start D.reverse t
    have hh := hinside ρ hρμ (Int.fract s) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have he : C.curve ρ (Int.fract s) = C.curve ρ s := by
      simpa only [Int.fract, mul_one] using
        (C.parametrization ρ hρC).periodic.sub_int_mul_eq (x := s) ⌊s⌋
    rwa [he] at hh
  have hpositive : ∀ᵐ θ : UnitAddCircle ∂(compactArcStartingAngleLaw K η : Measure UnitAddCircle),
      d - d / 8 ≤ Φ (D.circuit ρ (D.angle.symm (unitCircleCut θ))) := by
    filter_upwards [hgate] with θ hθ
    have hn := hnear ρ hρα (orientedParameter D.start D.reverse (D.angle.symm (unitCircleCut θ)))
    change |Φ (D.circuit ρ (D.angle.symm (unitCircleCut θ))) -
      Φ (D.circuit 0 (D.angle.symm (unitCircleCut θ)))| < d / 8 at hn
    linarith [(abs_lt.mp hn).1]
  have hb := hmean ρ ⟨hρ.1, hρ.2.trans hστ⟩ (O ∩ W) (hO.inter hW) w
    (fun x hx => hw x hx.2) (fun t => ⟨hγO t, hγW t⟩) hmiss
    R hR hv hRb Φ (hΦ.mono inter_subset_left) (d - d / 8) hpositive
  have hV : (∫ t in (0 : ℝ)..1, |deriv (Φ ∘ D.circuit ρ) t|) ≤ B := by
    have hbound (t : ℝ) : |deriv (Φ ∘ D.circuit ρ) t| ≤ B :=
      hderiv ρ hρζ D.start D.reverse t
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (1 : ℝ))
      (f := fun t : ℝ => |deriv (Φ ∘ D.circuit ρ) t|) (C := B)
      (fun t _ => by simpa only [Real.norm_eq_abs, abs_abs] using hbound t)
    have hh' : |(∫ t in (0 : ℝ)..1, |deriv (Φ ∘ D.circuit ρ) t|)| ≤ B := by
      simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hh
    exact (le_abs_self _).trans hh'
  have hVε := mul_le_mul_of_nonneg_left hV (show 0 ≤ 2 * ε by positivity)
  nlinarith
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothMeanCollarApplication ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem exists_smooth_mean_collar_lower_bound
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K)
    [NullSingletonClass (compactArcStartingAngleLaw K η : Measure UnitAddCircle)]
    (G U S M : Set Sphere) (hG : IsOpen G) (hS : IsOpen S) (b : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (hπU : ∀ x ∈ G, π x ∈ U)
    (F : C(Sphere, ℂ))
    {H : ℂ ≃ₜ ℂ} {C : RegularJordanInwardCollar H}
    (D : OrderedCollarLift C (F.comp ⟨π, hπ⟩))
    (O : Set ℂ) (hO : IsOpen O) (hCO : frontier (jordanInterior H) ⊆ O)
    (Φ : ℂ → ℝ) (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ O)
    {d : ℝ} (hd : 0 < d)
    (hgate : ∀ᵐ θ : UnitAddCircle ∂(compactArcStartingAngleLaw K η : Measure UnitAddCircle),
      d ≤ Φ (D.circuit 0 (D.angle.symm (unitCircleCut θ)))) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ σ > 0, σ < D.width ∧ ∀ ρ ∈ Ioc (0 : ℝ) σ,
      ∀ Q : SmoothMeanPeriodData hsch K hKS η F G U S M b π,
      (∀ x, |Q.error x| ≤ ε) →
      (∀ t, (D.circuit ρ t : Sphere) ∈ G ∧ π (D.circuit ρ t : Sphere) ∈ S) →
      (∀ t, ∀ᵐ α : K ∂(η : Measure K), F (π (D.circuit ρ t : Sphere)) ∉ range α.val) →
      d / 2 < |circleFormIntegral Φ Q.physical (C.curve ρ)| := by
  obtain ⟨ε, hε, hε1, σ, hσ, hσw, hbound⟩ :=
    D.exists_strict_mean_lower_bound hsch hsep K hK hKS η O hO hCO Φ hΦ hd hgate
  refine ⟨ε, hε, hε1, σ, hσ, hσw, ?_⟩
  intro ρ hρ Q herror hcurve hmiss
  let W : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' G ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' S
  have hW : IsOpen W := (hG.preimage OnePoint.continuous_coe).inter
    (hS.preimage (hπ.comp OnePoint.continuous_coe))
  have hρC : ρ ∈ Icc (0 : ℝ) C.width :=
    ⟨hρ.1.le, hρ.2.trans (hσw.le.trans D.width_le)⟩
  have hRc : Continuous (fun t => Q.error (π (D.circuit ρ t : Sphere))) := by
    apply Q.error_continuous.comp_continuous
      (hπ.comp (OnePoint.continuous_coe.comp (D.circuit_smooth hρC).continuous))
    intro t
    exact ⟨hπU _ (hcurve t).1, (hcurve t).2⟩
  exact hbound ρ hρ W hW Q.physical Q.physical_smooth hcurve hmiss
    (fun z => Q.error (π (z : Sphere))) hRc
    (fun t => Q.physical_value _ (hcurve t).1 (hcurve t).2)
    (fun t _ => herror _)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.GatedMeanCollar ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem exists_gated_mean_collar_lower_bound
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (G U S M : Set Sphere) (e : G ≃ₜ U)
    (hG : IsOpen G) (hU : IsOpen U) (hS : IsOpen S) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ x : G, (e x).val = π x.val)
    {H J : ℂ ≃ₜ ℂ} {C : RegularJordanInwardCollar H}
    (hboundary : ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G)
    (hfront : frontier (((↑) : ℂ → Sphere) '' jordanInterior J) =
      π '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)))
    {b : Sphere} (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior J)
    (F : C(Sphere, ℂ))
    (hF : EqOn F (centeredJordanCoordinate J b)
      (closure (((↑) : ℂ → Sphere) '' jordanInterior J)))
    (D : OrderedCollarLift C (F.comp ⟨π, hπ⟩))
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ)) (η : ProbabilityMeasure A)
    (hAS : A ⊆ terminalArcSet (((↑) : ℂ → Sphere) '' jordanInterior J) b)
    (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (f : A → K) (hf : Measurable f) (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (havoid : ∀ x ∈ frontier (((↑) : ℂ → Sphere) '' jordanInterior J),
      pathHitProbability (η.map measurable_subtype_coe.aemeasurable) x = 0)
    (O : Set ℂ) (hO : IsOpen O) (hCO : frontier (jordanInterior H) ⊆ O)
    (Φ : ℂ → ℝ) (hΦm : Measurable Φ) (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ O)
    {d : ℝ} (hd : 0 < d)
    (hgate : ∀ᵐ γ : A ∂(η : Measure A), d ≤ Φ (finiteCoord (physicalValue e y₀ (γ.val 0)))) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ σ > 0, σ < D.width ∧ ∀ ρ ∈ Ioc (0 : ℝ) σ,
      ∀ Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F G U S M b π,
      (∀ x, |Q.error x| ≤ ε) →
      (∀ t, (D.circuit ρ t : Sphere) ∈ G ∧ π (D.circuit ρ t : Sphere) ∈ S) →
      (∀ t, ∀ᵐ α : K ∂(η.map hf.aemeasurable : Measure K), F (π (D.circuit ρ t : Sphere)) ∉ range α.val) →
      d / 2 < |circleFormIntegral Φ Q.physical (C.curve ρ)| := by
  let := compact_startingLaw_atomless J hb A K η hAS F hF f hf hmap havoid
  have hgate' := compact_startingLaw_physical_gate e hU y₀ π hπ he hboundary hfront hb
    F hF D A K η hAS f hf hmap Φ hΦm d hgate
  exact exists_smooth_mean_collar_lower_bound hsch hsep K hK hKS (η.map hf.aemeasurable)
    G U S M hG hS b π hπ (fun x hx => (he ⟨x, hx⟩) ▸ (e ⟨x, hx⟩).property)
    F D O hO hCO Φ hΦ hd hgate'
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Rigidity.MaskIndependentMeanLowerBound ===
section
open Set Function Filter MeasureTheory
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
omit [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)] in
 theorem exists_smooth_mean_collar_lower_bound_all_masks
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (η : ProbabilityMeasure K)
    [NullSingletonClass (compactArcStartingAngleLaw K η : Measure UnitAddCircle)]
    (G U S : Set Sphere) (hG : IsOpen G) (hS : IsOpen S) (b : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (hπU : ∀ x ∈ G, π x ∈ U)
    (F : C(Sphere, ℂ))
    {H : ℂ ≃ₜ ℂ} {C : RegularJordanInwardCollar H}
    (D : OrderedCollarLift C (F.comp ⟨π, hπ⟩))
    (O : Set ℂ) (hO : IsOpen O) (hCO : frontier (jordanInterior H) ⊆ O)
    (Φ : ℂ → ℝ) (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ O)
    {d : ℝ} (hd : 0 < d)
    (hgate : ∀ᵐ θ : UnitAddCircle ∂(compactArcStartingAngleLaw K η : Measure UnitAddCircle),
      d ≤ Φ (D.circuit 0 (D.angle.symm (unitCircleCut θ)))) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ σ > 0, σ < D.width ∧ ∀ ρ ∈ Ioc (0 : ℝ) σ,
      ∀ (M : Set Sphere) (Q : SmoothMeanPeriodData hsch K hKS η F G U S M b π),
      (∀ x, |Q.error x| ≤ ε) →
      (∀ t, (D.circuit ρ t : Sphere) ∈ G ∧ π (D.circuit ρ t : Sphere) ∈ S) →
      (∀ t, ∀ᵐ α : K ∂(η : Measure K), F (π (D.circuit ρ t : Sphere)) ∉ range α.val) →
      d / 2 < |circleFormIntegral Φ Q.physical (C.curve ρ)| := by
  obtain ⟨ε, hε, hε1, σ, hσ, hσw, hbound⟩ :=
    D.exists_strict_mean_lower_bound hsch hsep K hK hKS η O hO hCO Φ hΦ hd hgate
  refine ⟨ε, hε, hε1, σ, hσ, hσw, ?_⟩
  intro ρ hρ M Q herror hcurve hmiss
  let W : Set ℂ := ((↑) : ℂ → Sphere) ⁻¹' G ∩ (fun z : ℂ => π (z : Sphere)) ⁻¹' S
  have hW : IsOpen W := (hG.preimage OnePoint.continuous_coe).inter
    (hS.preimage (hπ.comp OnePoint.continuous_coe))
  have hρC : ρ ∈ Icc (0 : ℝ) C.width :=
    ⟨hρ.1.le, hρ.2.trans (hσw.le.trans D.width_le)⟩
  have hRc : Continuous (fun t => Q.error (π (D.circuit ρ t : Sphere))) := by
    apply Q.error_continuous.comp_continuous
      (hπ.comp (OnePoint.continuous_coe.comp (D.circuit_smooth hρC).continuous))
    intro t
    exact ⟨hπU _ (hcurve t).1, (hcurve t).2⟩
  exact hbound ρ hρ W hW Q.physical Q.physical_smooth hcurve hmiss
    (fun z => Q.error (π (z : Sphere))) hRc
    (fun t => Q.physical_value _ (hcurve t).1 (hcurve t).2)
    (fun t _ => herror _)
 theorem exists_gated_mean_collar_lower_bound_all_masks
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (G U S : Set Sphere) (e : G ≃ₜ U)
    (hG : IsOpen G) (hU : IsOpen U) (hS : IsOpen S) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ x : G, (e x).val = π x.val)
    {H J : ℂ ≃ₜ ℂ} {C : RegularJordanInwardCollar H}
    (hboundary : ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ G)
    (hfront : frontier (((↑) : ℂ → Sphere) '' jordanInterior J) =
      π '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)))
    {b : Sphere} (hb : b ∈ ((↑) : ℂ → Sphere) '' jordanInterior J)
    (F : C(Sphere, ℂ))
    (hF : EqOn F (centeredJordanCoordinate J b)
      (closure (((↑) : ℂ → Sphere) '' jordanInterior J)))
    (D : OrderedCollarLift C (F.comp ⟨π, hπ⟩))
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ)) (η : ProbabilityMeasure A)
    (hAS : A ⊆ terminalArcSet (((↑) : ℂ → Sphere) '' jordanInterior J) b)
    (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (f : A → K) (hf : Measurable f) (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (havoid : ∀ x ∈ frontier (((↑) : ℂ → Sphere) '' jordanInterior J),
      pathHitProbability (η.map measurable_subtype_coe.aemeasurable) x = 0)
    (O : Set ℂ) (hO : IsOpen O) (hCO : frontier (jordanInterior H) ⊆ O)
    (Φ : ℂ → ℝ) (hΦm : Measurable Φ) (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ O)
    {d : ℝ} (hd : 0 < d)
    (hgate : ∀ᵐ γ : A ∂(η : Measure A), d ≤ Φ (finiteCoord (physicalValue e y₀ (γ.val 0)))) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ σ > 0, σ < D.width ∧ ∀ ρ ∈ Ioc (0 : ℝ) σ,
      ∀ (M : Set Sphere) (Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F G U S M b π),
      (∀ x, |Q.error x| ≤ ε) →
      (∀ t, (D.circuit ρ t : Sphere) ∈ G ∧ π (D.circuit ρ t : Sphere) ∈ S) →
      (∀ t, ∀ᵐ α : K ∂(η.map hf.aemeasurable : Measure K), F (π (D.circuit ρ t : Sphere)) ∉ range α.val) →
      d / 2 < |circleFormIntegral Φ Q.physical (C.curve ρ)| := by
  let := compact_startingLaw_atomless J hb A K η hAS F hF f hf hmap havoid
  have hgate' := compact_startingLaw_physical_gate e hU y₀ π hπ he hboundary hfront hb
    F hF D A K η hAS f hf hmap Φ hΦm d hgate
  exact exists_smooth_mean_collar_lower_bound_all_masks hsch hsep K hK hKS (η.map hf.aemeasurable)
    G U S hG hS b π hπ (fun x hx => (he ⟨x, hx⟩) ▸ (e ⟨x, hx⟩).property)
    F D O hO hCO Φ hΦ hd hgate'
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.CircleGradientSize ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem circle_gradient_energy_eq_norms
    {μ : Measure (ℝ × ℝ)} {f : (ℝ × ℝ) → UnitAddCircle}
    (hf : MemLp (circleGradient f) 2 μ) :
    (∫ x, fieldEnergy (circleGradient f) (fun z => sphericalMetricFactor z • 1) x ∂μ) =
      (eLpNorm (fun x => circleFDeriv f x (1, 0)) 2 μ).toReal ^ 2 +
        (eLpNorm (fun x => circleFDeriv f x (0, 1)) 2 μ).toReal ^ 2 := by
  calc
    _ = ∫ x, (circleGradient f x).1 ^ 2 + (circleGradient f x).2 ^ 2 ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fieldEnergy_spherical (circleGradient f))
    _ = (∫ x, (circleGradient f x).1 ^ 2 ∂μ) +
        (∫ x, (circleGradient f x).2 ^ 2 ∂μ) :=
      integral_add hf.fst.integrable_sq hf.snd.integrable_sq
    _ = _ := by
      rw [integral_sq_eq_eLpNorm_toReal_sq hf.fst, integral_sq_eq_eLpNorm_toReal_sq hf.snd]
      rfl
 theorem circle_gradient_norm_le_partial_norms
    {μ : Measure (ℝ × ℝ)} {f : (ℝ × ℝ) → UnitAddCircle}
    (hf : MemLp (circleGradient f) 2 μ) :
    Real.sqrt (∫ x, fieldEnergy (circleGradient f)
      (fun z => sphericalMetricFactor z • 1) x ∂μ) ≤
      (eLpNorm (fun x => circleFDeriv f x (1, 0)) 2 μ).toReal +
        (eLpNorm (fun x => circleFDeriv f x (0, 1)) 2 μ).toReal := by
  rw [circle_gradient_energy_eq_norms hf, Real.sqrt_le_iff]
  constructor
  · positivity
  · have hx := ENNReal.toReal_nonneg
      (a := eLpNorm (fun x => circleFDeriv f x (1, 0)) 2 μ)
    have hy := ENNReal.toReal_nonneg
      (a := eLpNorm (fun x => circleFDeriv f x (0, 1)) 2 μ)
    nlinarith [mul_nonneg hx hy]
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.SourceStokesBudgetEstimate ===
section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity.FiniteTransfer
 theorem MaskedCoordinateData.sourceStokesBudget_le
    {S : Type*} {G U : Set Sphere} {π : Sphere → Sphere} {σ : S → Sphere}
    (C : MaskedCoordinateData G U π σ) (hπ : Continuous π) {R : ℝ} (hR : 0 ≤ R)
    {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hpartial : ∀ i : Fin 2, eLpNorm (fun x => circleFDeriv C.physical x
      (if i = 0 then (1, 0) else (0, 1))) 2
      (volume.restrict (realChartDomain G ∩ physicalMask π C.mask)) ≤ A)
    {T : Type*} (w : T → ℝ≥0∞) (e : {s : S // s ≠ C.singular} → T)
    (he : Function.Injective e)
    (hwidth : ∀ s : {s : S // s ≠ C.singular}, ENNReal.ofReal (C.upper s - C.lower s) ≤ w (e s))
    (hw : (∑' t, w t ^ 2) < ∞) :
    C.sourceStokesBudget R ≤
      2 * Real.sqrt Real.pi * R * A.toReal + 2 * Real.pi * R * (countingSquareNorm w).toReal := by
  have hmask : MeasurableSet (physicalMask π C.mask) := by
    exact ((C.mask_closed.preimage hπ).preimage
      (OnePoint.continuous_coe.comp Complex.equivRealProdCLM.symm.continuous)).measurableSet
  have henergy := C.energy
  rw [Measure.restrict_restrict hmask, inter_comm] at henergy
  have hx := ENNReal.toReal_mono hA (hpartial 0)
  have hy := ENNReal.toReal_mono hA (hpartial 1)
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at hx hy
  have hnorm := circle_gradient_norm_le_partial_norms henergy
  have hnorm' : Real.sqrt (∫ x in realChartDomain G ∩ physicalMask π C.mask,
      fieldEnergy (circleGradient C.physical) (fun z => sphericalMetricFactor z • 1) x) ≤
      2 * A.toReal := by linarith
  have hband := real_square_norm_le_counting
    (fun s : {s : S // s ≠ C.singular} => C.upper s - C.lower s) w e he
    (fun s => C.width_nonneg s) hwidth hw
  unfold sourceStokesBudget
  calc
    _ ≤ Real.sqrt Real.pi * R * (2 * A.toReal) +
        2 * Real.pi * R * (countingSquareNorm w).toReal := by gcongr
    _ = _ := by ring
end CircleDomainRigidity.FiniteTransfer
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.SmallMeanBudget ===
section
open Set MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
 public def meanBudgetConstant (B : ℝ≥0) (R : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi * R * (1 + 2 * (B : ℝ)) + 2 * Real.pi * R
 public def meanBudgetTolerance (B : ℝ≥0) (R δ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (δ / (meanBudgetConstant B R + 1))
 theorem meanBudgetTolerance_pos (B : ℝ≥0) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    0 < meanBudgetTolerance B R δ := by
  apply ENNReal.ofReal_pos.mpr
  apply div_pos hδ
  have hc : 0 ≤ meanBudgetConstant B R := by unfold meanBudgetConstant; positivity
  linarith
 theorem meanBudgetTolerance_ne_top (B : ℝ≥0) (R δ : ℝ) :
    meanBudgetTolerance B R δ ≠ ∞ := ENNReal.ofReal_ne_top
 theorem mean_budget_lt_of_small_norms
    (B : ℝ≥0) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    {a b : ℝ≥0∞} (hsmall : a + b < meanBudgetTolerance B R δ) :
    2 * Real.sqrt Real.pi * R *
        (meanBudgetTolerance B R δ + (2 * (B : ℝ≥0∞)) * a).toReal +
      2 * Real.pi * R * b.toReal < δ := by
  let t : ℝ := δ / (meanBudgetConstant B R + 1)
  have hc : 0 ≤ meanBudgetConstant B R := by unfold meanBudgetConstant; positivity
  have ht : 0 < t := div_pos hδ (by linarith)
  have ha : a ≤ ENNReal.ofReal t := (le_add_right le_rfl).trans hsmall.le
  have hb : b ≤ ENNReal.ofReal t := (le_add_left le_rfl).trans hsmall.le
  have ha' : a.toReal ≤ t := by
    simpa only [ENNReal.toReal_ofReal ht.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
  have hb' : b.toReal ≤ t := by
    simpa only [ENNReal.toReal_ofReal ht.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have he : (meanBudgetTolerance B R δ + (2 * (B : ℝ≥0∞)) * a).toReal =
      t + (2 * (B : ℝ)) * a.toReal := by
    rw [ENNReal.toReal_add (meanBudgetTolerance_ne_top B R δ)
      (ENNReal.mul_ne_top (by finiteness) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha)),
      ENNReal.toReal_mul]
    simp only [meanBudgetTolerance, ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofNat,
      ENNReal.coe_toReal, ENNReal.toReal_mul, t]
  rw [he]
  calc
    _ ≤ 2 * Real.sqrt Real.pi * R * (t + (2 * (B : ℝ)) * t) +
        2 * Real.pi * R * t := by gcongr
    _ = meanBudgetConstant B R * t := by unfold meanBudgetConstant; ring
    _ < (meanBudgetConstant B R + 1) * t := by nlinarith
    _ = δ := mul_div_cancel₀ δ (by linarith : meanBudgetConstant B R + 1 ≠ 0)
end CircleDomainRigidity
end
end
-- === MOD: OAI.Analysis.CircleDomains.Probability.SliceDensityNorm ===
section
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace CircleDomainRigidity
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
 theorem eLpNorm_toReal_le_square_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : X → ℝ≥0∞)
    (hmem : MemLp (fun x => (g x).toReal) 2 μ) :
    eLpNorm (fun x => (g x).toReal) 2 μ ≤ (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  apply lintegral_mono
  intro x
  apply pow_le_pow_left'
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le
 theorem sliceChartDensity_complex_eLpNorm_le
    (B : ℝ≥0) (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞) :
    eLpNorm (fun z : ℂ => (sliceChartDensity B g z).toReal) 2 volume ≤
      (2 * (B : ℝ≥0∞)) * (∫⁻ p, g p ^ 2 ∂sphericalArea) ^ (1 / 2 : ℝ) := by
  apply (eLpNorm_toReal_le_square_integral volume (sliceChartDensity B g)
    (sliceChartDensity_complex_memLp B g hg henergy)).trans
  have h := ENNReal.rpow_le_rpow (sliceChartDensity_sq_integral_le B g hg)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h
  have hconst : (4 * (B : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) = 2 * B := by
    rw [show (4 : ℝ≥0∞) * B ^ 2 = (2 * (B : ℝ≥0∞)) ^ 2 by ring,
      ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  rwa [hconst] at h
 theorem sliceChartDensity_euclidean_eLpNorm_le
    (B : ℝ≥0) (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞)
    (Ω : Set EuclideanPlane) :
    eLpNorm (fun x : EuclideanPlane => (sliceChartDensity B g ⟨x 0, x 1⟩).toReal)
      2 (volume.restrict Ω) ≤
      (2 * (B : ℝ≥0∞)) * (∫⁻ p, g p ^ 2 ∂sphericalArea) ^ (1 / 2 : ℝ) := by
  have hmp : MeasurePreserving complexPlaneCoordinates volume volume :=
    (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).comp
      euclideanPlaneCoordinates_measurePreserving
  calc
    _ ≤ eLpNorm (fun x : EuclideanPlane => (sliceChartDensity B g ⟨x 0, x 1⟩).toReal)
        2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm (fun z : ℂ => (sliceChartDensity B g z).toReal) 2 volume :=
      eLpNorm_comp_measurePreserving
        (sliceChartDensity_complex_memLp B g hg henergy).aestronglyMeasurable hmp
    _ ≤ _ := sliceChartDensity_complex_eLpNorm_le B g hg henergy
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MeanCoordinateData ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem SmoothMeanPeriodData.exists_coordinate_data_with_norms
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ))
    (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    {G U S M : Set Sphere} (hG : IsOpen G) (hdense : Dense U)
    (hS : IsOpen S) (hM : IsClosed M) (hboundary : frontier M ⊆ U)
    {T : Type*} (σ : T → Sphere) (hσ : ∀ s, σ s ∉ U)
    (singular : T) (hbU : σ singular ∉ U)
    (hMS : M \ {σ singular} ⊆ S) (hbS : σ singular ∉ S)
    {π : Sphere → Sphere} (hπ : Continuous π)
    (hPU : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ U)
    (hfreeU : π '' Gᶜ ⊆ Uᶜ)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hstrict : ∀ x ∈ M \ U, ‖F x‖ < 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S))
    (Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F G U S M (σ singular) π)
    (henergy : ∀ i : Fin 2, MemLp (fun x => circleFDeriv Q.euclidean x (EuclideanSpace.single i 1))
      2 (volume.restrict (planeSphere ⁻¹' (G ∩ π ⁻¹' S))))
    (hend : ∀ γ : A, σ singular ∈ range γ.val)
    (hbudget : Summable (fun s => ((η : Measure A).real {γ | σ s ∈ range γ.val}) ^ 2))
    (hmiss : ∀ x ∈ ((π '' Gᶜ) \ range σ) ∩ S,
      ∀ᵐ γ : K ∂(η.map hf.aemeasurable : Measure K), F x ∉ range γ.val) :
    ∃ C : MaskedCoordinateData G U π σ,
      C.graph = periodBandGraph U M (σ singular) Q.patch Q.branch ∧
      C.mask = M ∧ C.singular = singular ∧
      (∀ s, C.upper s - C.lower s ≤ (η : Measure A).real {γ | σ s ∈ range γ.val}) ∧
      (∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ S →
        C.physical (Complex.equivRealProdCLM z) = Q.physical z) ∧
      ∀ i : Fin 2, eLpNorm (fun x => circleFDeriv C.physical x
          (if i = 0 then (1, 0) else (0, 1))) 2
          (volume.restrict (realChartDomain G ∩ physicalMask π C.mask)) ≤
        eLpNorm (fun x => circleFDeriv Q.euclidean x (EuclideanSpace.single i 1))
          2 (volume.restrict (planeSphere ⁻¹' (G ∩ π ⁻¹' S))) := by
  obtain ⟨p, hmp, hdp, hsp, hEp, hpval, hpgraph, hpbranch, hpproj, hnorm⟩ :=
    Q.exists_masked_physical_data hsch hsep K hK hKS (η.map hf.aemeasurable) F hG hS hM hbU hMS hπ hPU
      h0 h1 henergy
  obtain ⟨lo, hi, hn, hhit, hsum, hband, hbranches⟩ :=
    Q.exists_marked_branch_band_family hsch hsep A K hK hKS η F f hf hmap hdense hMS hbS
      h0 hstrict hF σ hσ hend hbudget
  refine ⟨{
    graph := periodBandGraph U M (σ singular) Q.patch Q.branch
    graph_closed := Q.closed
    mask := M
    mask_closed := hM
    mask_frontier := hboundary
    singular := singular
    Index := Q.Index
    patch := Q.patch
    patch_open := Q.patch_open
    cover := hMS.trans Q.cover
    branch := Q.branch
    bound := Q.bound
    branch_bounded := Q.bounded
    physical := p
    measurable := hmp
    gradient_measurable := hdp
    smooth := hsp
    energy := hEp
    physical_graph := hpgraph
    branch_smooth := hpbranch
    branch_projection := hpproj
    lower := lo
    upper := hi
    width_nonneg := hn
    width_summable := hsum
    marked_fiber := hband
    marked_branch := hbranches
    free_fiber := ?_ }, rfl, rfl, rfl, hhit, hpval, ?_⟩
  · intro x hx hxr
    exact Q.free_fiber_subsingleton hsch hsep K hK hKS (η.map hf.aemeasurable) F hdense
      ((π '' Gᶜ) \ range σ) (fun x hx => hfreeU hx.1)
      (fun h => h.2 (mem_range_self singular)) hMS hbS h0 h1 hmiss ⟨hx, hxr⟩
  · intro i
    rw [← hnorm i]
    apply eLpNorm_mono_measure
    apply Measure.restrict_mono_set
    intro x hx
    refine ⟨hx.1, hMS ⟨hx.2, ?_⟩⟩
    intro heq
    exact hbU (heq ▸ hPU _ hx.1)
theorem SmoothMeanPeriodData.exists_coordinate_data
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ))
    (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    {G U S M : Set Sphere} (hG : IsOpen G) (hdense : Dense U)
    (hS : IsOpen S) (hM : IsClosed M) (hboundary : frontier M ⊆ U)
    {T : Type*} (σ : T → Sphere) (hσ : ∀ s, σ s ∉ U)
    (singular : T) (hbU : σ singular ∉ U)
    (hMS : M \ {σ singular} ⊆ S) (hbS : σ singular ∉ S)
    {π : Sphere → Sphere} (hπ : Continuous π)
    (hPU : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ U)
    (hfreeU : π '' Gᶜ ⊆ Uᶜ)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hstrict : ∀ x ∈ M \ U, ‖F x‖ < 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S))
    (Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F G U S M (σ singular) π)
    (henergy : ∀ i : Fin 2, MemLp (fun x => circleFDeriv Q.euclidean x (EuclideanSpace.single i 1))
      2 (volume.restrict (planeSphere ⁻¹' (G ∩ π ⁻¹' S))))
    (hend : ∀ γ : A, σ singular ∈ range γ.val)
    (hbudget : Summable (fun s => ((η : Measure A).real {γ | σ s ∈ range γ.val}) ^ 2))
    (hmiss : ∀ x ∈ ((π '' Gᶜ) \ range σ) ∩ S,
      ∀ᵐ γ : K ∂(η.map hf.aemeasurable : Measure K), F x ∉ range γ.val) :
    ∃ C : MaskedCoordinateData G U π σ,
      C.graph = periodBandGraph U M (σ singular) Q.patch Q.branch ∧
      C.mask = M ∧ C.singular = singular ∧
      (∀ s, C.upper s - C.lower s ≤ (η : Measure A).real {γ | σ s ∈ range γ.val}) ∧
      ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ S →
        C.physical (Complex.equivRealProdCLM z) = Q.physical z := by
  obtain ⟨C, hg, hm, hs, hw, hv, _⟩ := Q.exists_coordinate_data_with_norms
    hsch hsep A K hK hKS η F f hf hmap hG hdense hS hM hboundary σ hσ singular hbU hMS hbS
    hπ hPU hfreeU h0 h1 hstrict hF henergy hend hbudget hmiss
  exact ⟨C, hg, hm, hs, hw, hv⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Modulus.MeanCoordinateBudget ===
section
open Set Function MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)]
theorem SmoothMeanPeriodData.exists_coordinate_data_with_budget
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ))
    (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    {G U S M : Set Sphere} (hG : IsOpen G) (hdense : Dense U)
    (hS : IsOpen S) (hM : IsClosed M) (hboundary : frontier M ⊆ U)
    {T : Type*} (σ : T → Sphere) (hσ : ∀ s, σ s ∉ U)
    (singular : T) (hbU : σ singular ∉ U)
    (hMS : M \ {σ singular} ⊆ S) (hbS : σ singular ∉ S)
    {π : Sphere → Sphere} (hπ : Continuous π)
    (hPU : ∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ U)
    (hfreeU : π '' Gᶜ ⊆ Uᶜ)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hstrict : ∀ x ∈ M \ U, ‖F x‖ < 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S))
    (Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F G U S M (σ singular) π)
    (henergy : ∀ i : Fin 2, MemLp (fun x => circleFDeriv Q.euclidean x (EuclideanSpace.single i 1))
      2 (volume.restrict (planeSphere ⁻¹' (G ∩ π ⁻¹' S))))
    (hend : ∀ γ : A, σ singular ∈ range γ.val)
    (hbudget : Summable (fun s => ((η : Measure A).real {γ | σ s ∈ range γ.val}) ^ 2))
    (hmiss : ∀ x ∈ ((π '' Gᶜ) \ range σ) ∩ S,
      ∀ᵐ γ : K ∂(η.map hf.aemeasurable : Measure K), F x ∉ range γ.val)
    {R : ℝ} (hR : 0 ≤ R) {N : ℝ≥0∞} (hN : N ≠ ∞)
    (hnorm : ∀ i : Fin 2,
      eLpNorm (fun x => circleFDeriv Q.euclidean x (EuclideanSpace.single i 1))
        2 (volume.restrict (planeSphere ⁻¹' (G ∩ π ⁻¹' S))) ≤ N)
    (w : T → ℝ≥0∞) (hw : (∑' t, w t ^ 2) < ∞)
    (hwp : ∀ s, s ≠ singular → (η : Measure A) {γ | σ s ∈ range γ.val} ≤ w s) :
    ∃ C : MaskedCoordinateData G U π σ,
      C.graph = periodBandGraph U M (σ singular) Q.patch Q.branch ∧
      C.mask = M ∧ C.singular = singular ∧
      (∀ s, C.upper s - C.lower s ≤ (η : Measure A).real {γ | σ s ∈ range γ.val}) ∧
      (∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ S →
        C.physical (Complex.equivRealProdCLM z) = Q.physical z) ∧
      C.sourceStokesBudget R ≤ 2 * Real.sqrt Real.pi * R * N.toReal +
        2 * Real.pi * R * (countingSquareNorm w).toReal := by
  obtain ⟨C, hg, hm, hs, hwidth, hv, hn⟩ := Q.exists_coordinate_data_with_norms
    hsch hsep A K hK hKS η F f hf hmap hG hdense hS hM hboundary σ hσ singular hbU hMS hbS
    hπ hPU hfreeU h0 h1 hstrict hF henergy hend hbudget hmiss
  refine ⟨C, hg, hm, hs, hwidth, hv, ?_⟩
  apply C.sourceStokesBudget_le hπ hR hN (fun i => (hn i).trans (hnorm i))
    w Subtype.val Subtype.val_injective _ hw
  intro s
  have hs' : (s : T) ≠ singular := by simpa only [hs] using s.property
  calc
    ENNReal.ofReal (C.upper s - C.lower s) ≤
        ENNReal.ofReal ((η : Measure A).real {γ | σ s ∈ range γ.val}) :=
      ENNReal.ofReal_le_ofReal (hwidth s)
    _ = (η : Measure A) {γ | σ s ∈ range γ.val} := ofReal_measureReal (measure_ne_top _ _)
    _ ≤ w s := hwp s hs'
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Sobolev.SmoothMeanCoordinateConstruction ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem exists_smooth_mean_coordinate_with_budget
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U S M : Set Sphere} (e : G ≃ₜ U) (hG : IsOpen G) (hU : IsOpen U)
    (hdense : Dense U) (hS : IsOpen S) (hM : IsClosed M) (hboundary : frontier M ⊆ U)
    {T : Type*} (σ : T → Sphere) (hσ : ∀ s, σ s ∉ U) (singular : T)
    (hbS : σ singular ∉ S) (hMS : M \ {σ singular} ⊆ S) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (hfreeU : π '' Gᶜ ⊆ Uᶜ) (hinf : π OnePoint.infty ∉ S)
    (A : Set C(PathTime, Sphere)) (hA : ∀ γ ∈ A, Injective γ)
    (η : ProbabilityMeasure A) (hfinite : ∀ γ ∈ A, physicalDomainLength e y₀ γ < ∞)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) = sphericalArea.withDensity g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (B : ℝ≥0) (hB : LipschitzOnWith B finiteCoord
      (((↑) : ℂ → Sphere) '' (((↑) : ℂ → Sphere) ⁻¹' G ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹' S)))
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hstrict : ∀ x ∈ M \ U, ‖F x‖ < 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S)) (hinj : InjOn F S)
    (hmiss : ∀ x ∈ U ∩ S, ∀ᵐ γ : A ∂(η : Measure A), x ∉ range γ.val)
    (hmissFree : ∀ x ∈ ((π '' Gᶜ) \ range σ) ∩ S,
      ∀ᵐ γ : K ∂(η.map hf.aemeasurable : Measure K), F x ∉ range γ.val)
    (hend : ∀ γ : A, σ singular ∈ range γ.val)
    (hbudget : Summable (fun s => ((η : Measure A).real {γ | σ s ∈ range γ.val}) ^ 2))
    (w : T → ℝ≥0∞) (hw : (∑' t, w t ^ 2) < ∞)
    (hwp : ∀ s, s ≠ singular → (η : Measure A) {γ | σ s ∈ range γ.val} ≤ w s)
    {R : ℝ} (hR : 0 ≤ R)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hεfin : ε ≠ ∞) :
    ∃ (Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F G U S M (σ singular) π)
      (C : MaskedCoordinateData G U π σ),
      (∀ x, |Q.error x| ≤ dustSmoothingTolerance id Uᶜ δ x) ∧
      C.graph = periodBandGraph U M (σ singular) Q.patch Q.branch ∧
      C.mask = M ∧ C.singular = singular ∧
      (∀ s, C.upper s - C.lower s ≤ (η : Measure A).real {γ | σ s ∈ range γ.val}) ∧
      (∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ S →
        C.physical (Complex.equivRealProdCLM z) = Q.physical z) ∧
      C.sourceStokesBudget R ≤
        2 * Real.sqrt Real.pi * R *
          (ε + (2 * (B : ℝ≥0∞)) * (∫⁻ p, g p ^ 2 ∂sphericalArea) ^ (1 / 2 : ℝ)).toReal +
        2 * Real.pi * R * (countingSquareNorm w).toReal := by
  have hPU (z : ℂ) (hz : (z : Sphere) ∈ G) : π (z : Sphere) ∈ U := by
    rw [← he ⟨z, hz⟩]
    exact (e ⟨z, hz⟩).property
  obtain ⟨Q, herr, hgrad⟩ := exists_smooth_mean_period_data hsch hsep hcoarea e hG hU hS hM
    (σ singular) hbS (hσ singular) hMS y₀ π hπ he hinf A hA η hfinite g hg hocc henergy
    K hK hKS F f hf hmap B hB h0 h1 hF hinj hmiss δ hδ hδ1 hε
  let N := ε + (2 * (B : ℝ≥0∞)) * (∫⁻ p, g p ^ 2 ∂sphericalArea) ^ (1 / 2 : ℝ)
  have hN : N ≠ ∞ := by
    apply ENNReal.add_ne_top.mpr
    refine ⟨hεfin, ENNReal.mul_ne_top (by finiteness) ?_⟩
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) henergy.ne
  have hn (i : Fin 2) : eLpNorm
      (fun x => circleFDeriv Q.euclidean x (EuclideanSpace.single i 1))
      2 (volume.restrict (planeSphere ⁻¹' (G ∩ π ⁻¹' S))) ≤ N :=
    (hgrad i).2.trans (add_le_add le_rfl
      (sliceChartDensity_euclidean_eLpNorm_le B g hg henergy _))
  obtain ⟨C, hc, hm, hs, hh, hv, hb⟩ := Q.exists_coordinate_data_with_budget
    hsch hsep A K hK hKS η F f hf hmap hG hdense hS hM hboundary σ hσ singular
    (hσ singular) hMS hbS hπ hPU hfreeU h0 h1 hstrict hF (fun i => (hgrad i).1)
    hend hbudget hmissFree hR hN hn w hw hwp
  exact ⟨Q, C, herr, hc, hm, hs, hh, hv, hb⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SmallMeanCoordinateConstruction ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem exists_smooth_mean_coordinate_with_small_budget
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U S M : Set Sphere} (e : G ≃ₜ U) (hG : IsOpen G) (hU : IsOpen U)
    (hdense : Dense U) (hS : IsOpen S) (hM : IsClosed M) (hboundary : frontier M ⊆ U)
    {T : Type*} (σ : T → Sphere) (hσ : ∀ s, σ s ∉ U) (singular : T)
    (hbS : σ singular ∉ S) (hMS : M \ {σ singular} ⊆ S) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π) (he : ∀ y : G, (e y).val = π y.val)
    (hfreeU : π '' Gᶜ ⊆ Uᶜ) (hinf : π OnePoint.infty ∉ S)
    (A : Set C(PathTime, Sphere)) (hA : ∀ γ ∈ A, Injective γ)
    (η : ProbabilityMeasure A) (hfinite : ∀ γ ∈ A, physicalDomainLength e y₀ γ < ∞)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) = sphericalArea.withDensity g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (B : ℝ≥0) (hB : LipschitzOnWith B finiteCoord
      (((↑) : ℂ → Sphere) '' (((↑) : ℂ → Sphere) ⁻¹' G ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹' S)))
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hstrict : ∀ x ∈ M \ U, ‖F x‖ < 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S)) (hinj : InjOn F S)
    (hmiss : ∀ x ∈ U ∩ S, ∀ᵐ γ : A ∂(η : Measure A), x ∉ range γ.val)
    (hmissFree : ∀ x ∈ ((π '' Gᶜ) \ range σ) ∩ S,
      ∀ᵐ γ : K ∂(η.map hf.aemeasurable : Measure K), F x ∉ range γ.val)
    (hend : ∀ γ : A, σ singular ∈ range γ.val)
    (hbudget : Summable (fun s => ((η : Measure A).real {γ | σ s ∈ range γ.val}) ^ 2))
    (w : T → ℝ≥0∞) (hw : (∑' t, w t ^ 2) < ∞)
    (hwp : ∀ s, s ≠ singular → (η : Measure A) {γ | σ s ∈ range γ.val} ≤ w s)
    {R : ℝ} (hR : 0 ≤ R)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ξ : ℝ} (hξ : 0 < ξ)
    (hsmall : (∫⁻ p, g p ^ 2 ∂sphericalArea) ^ (1 / 2 : ℝ) + countingSquareNorm w <
      meanBudgetTolerance B R ξ) :
    ∃ (Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F G U S M (σ singular) π)
      (C : MaskedCoordinateData G U π σ),
      (∀ x, |Q.error x| ≤ dustSmoothingTolerance id Uᶜ δ x) ∧
      C.graph = periodBandGraph U M (σ singular) Q.patch Q.branch ∧
      C.mask = M ∧ C.singular = singular ∧
      (∀ s, C.upper s - C.lower s ≤ (η : Measure A).real {γ | σ s ∈ range γ.val}) ∧
      (∀ z : ℂ, (z : Sphere) ∈ G → π (z : Sphere) ∈ S →
        C.physical (Complex.equivRealProdCLM z) = Q.physical z) ∧
      C.sourceStokesBudget R < ξ := by
  obtain ⟨Q, C, herr, hc, hm, hs, hh, hv, hb⟩ := exists_smooth_mean_coordinate_with_budget
    hsch hsep hcoarea e hG hU hdense hS hM hboundary σ hσ singular hbS hMS y₀ π hπ he
    hfreeU hinf A hA η hfinite g hg hocc henergy K hK hKS F f hf hmap B hB h0 h1
    hstrict hF hinj hmiss hmissFree hend hbudget w hw hwp hR δ hδ hδ1
    (meanBudgetTolerance_pos B hR hξ) (meanBudgetTolerance_ne_top B R ξ)
  exact ⟨Q, C, herr, hc, hm, hs, hh, hv,
    hb.trans_lt (mean_budget_lt_of_small_norms B hR hξ hsmall)⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.InnerCollarCoordinate ===
section
open Set Function
open scoped Topology
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
 theorem orientedParameter_surjective (a : ℝ) (reverse : Bool) :
    Surjective (orientedParameter a reverse) := by
  intro t
  cases reverse
  · exact ⟨t - a, by dsimp [orientedParameter]; ring⟩
  · exact ⟨1 + a - t, by dsimp [orientedParameter]; ring⟩
 theorem OrderedCollarLift.inner_frontier_punctured
    {H J : ℂ ≃ₜ ℂ} {L : RegularJordanInwardCollar H}
    {π : Sphere → Sphere} (hπ : Continuous π) {F : C(Sphere, ℂ)}
    (D : OrderedCollarLift L (F.comp ⟨π, hπ⟩)) {b : Sphere} (hb : F b = 0)
    (hregion : π '' (((↑) : ℂ → Sphere) '' jordanInterior H) =
      ((↑) : ℂ → Sphere) '' jordanInterior J)
    {ρ : ℝ} (hρ : 0 < ρ) (hρw : ρ < D.width) :
    ∀ z ∈ frontier (jordanInterior (L.disk ρ)),
      π (z : Sphere) ∈ (((↑) : ℂ → Sphere) '' jordanInterior J) \ {b} := by
  intro z hz
  have hρL : ρ ∈ Icc (0 : ℝ) L.width := ⟨hρ.le, hρw.le.trans D.width_le⟩
  refine ⟨?_, ?_⟩
  · rw [← hregion]
    exact ⟨(z : Sphere), ⟨z, L.inward ρ ⟨hρ, hρL.2⟩ (frontier_subset_closure hz), rfl⟩, rfl⟩
  · obtain ⟨s, _, hzs⟩ := (L.parametrization ρ hρL).boundary.symm ▸ hz
    obtain ⟨t, hts⟩ := orientedParameter_surjective D.start D.reverse s
    have hp := D.projects (ρ, t) ⟨⟨by linarith, hρw⟩, mem_univ _⟩
    change diskRayProjection (D.lift (ρ, t)).val =
      F (π (L.curve |ρ| (orientedParameter D.start D.reverse t) : Sphere)) at hp
    rw [abs_of_pos hρ, hts, hzs] at hp
    intro heq
    rw [mem_singleton_iff.mp heq, hb] at hp
    have hn := congrArg norm hp
    rw [diskRayProjection_norm, norm_zero] at hn
    exact (Real.exp_pos _).ne' hn
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.InnerMeanCoordinateExclusion ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem exists_gated_small_inner_mean_exclusion
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcoarea : PlanarLipschitzFiberCoarea)
    {G U S : Set Sphere} (e : G ≃ₜ U) (hG : IsOpen G) (hU : IsOpen U)
    (hdense : Dense U) (hS : IsOpen S)
    {T : Type*} (σ : T → Sphere) (hσ : ∀ s, σ s ∉ U) (singular : T)
    (hbS : σ singular ∉ S) (y₀ : Sphere)
    (π : Sphere → Sphere) (hπ : Continuous π)
    (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ Gᶜ ∧ y ∈ connectedComponentIn Gᶜ x))
    (he : ∀ y : G, (e y).val = π y.val)
    (hfreeU : π '' Gᶜ ⊆ Uᶜ) (hinf : π OnePoint.infty ∉ S)
    (A : Set C(PathTime, Sphere)) (hA : ∀ γ ∈ A, Injective γ)
    (η : ProbabilityMeasure A) (hfinite : ∀ γ ∈ A, physicalDomainLength e y₀ γ < ∞)
    (g : Sphere → ℝ≥0∞) (hg : Measurable g)
    (hocc : meanPhysicalOccupation e y₀ (η.map measurable_subtype_coe.aemeasurable) = sphericalArea.withDensity g)
    (henergy : (∫⁻ p, g p ^ 2 ∂sphericalArea) < ∞)
    (K : Set C(PathTime, ℂ)) (hK : IsCompact K) (hKS : K ⊆ diskTerminalArcSet)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (B : ℝ≥0) (hB : LipschitzOnWith B finiteCoord
      (((↑) : ℂ → Sphere) '' (((↑) : ℂ → Sphere) ⁻¹' G ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹' S)))
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S)) (hinj : InjOn F S)
    (hmiss : ∀ x ∈ U ∩ S, ∀ᵐ γ : A ∂(η : Measure A), x ∉ range γ.val)
    (hmissFree : ∀ x ∈ ((π '' Gᶜ) \ range σ) ∩ S,
      ∀ᵐ γ : K ∂(η.map hf.aemeasurable : Measure K), F x ∉ range γ.val)
    (hend : ∀ γ : A, σ singular ∈ range γ.val)
    (hbudget : Summable (fun s => ((η : Measure A).real {γ | σ s ∈ range γ.val}) ^ 2))
    (w : T → ℝ≥0∞) (hw : (∑' t, w t ^ 2) < ∞)
    (hwp : ∀ s, s ≠ singular → (η : Measure A) {γ | σ s ∈ range γ.val} ≤ w s)
    {R : ℝ} (hR : 0 ≤ R)
    {H J : ℂ ≃ₜ ℂ} (L : RegularJordanInwardCollar H)
    (hfront : frontier (((↑) : ℂ → Sphere) '' jordanInterior J) =
      π '' (((↑) : ℂ → Sphere) '' frontier (jordanInterior H)))
    (hbJ : σ singular ∈ ((↑) : ℂ → Sphere) '' jordanInterior J)
    (hFJ : EqOn F (centeredJordanCoordinate J (σ singular))
      (closure (((↑) : ℂ → Sphere) '' jordanInterior J)))
    (D : OrderedCollarLift L (F.comp ⟨π, hπ⟩))
    (hAS : A ⊆ terminalArcSet (((↑) : ℂ → Sphere) '' jordanInterior J) (σ singular))
    (havoid : ∀ x ∈ frontier (((↑) : ℂ → Sphere) '' jordanInterior J),
      pathHitProbability (η.map measurable_subtype_coe.aemeasurable) x = 0)
    (O : Set ℂ) (hO : IsOpen O) (hHO : frontier (jordanInterior H) ⊆ O)
    (hOG : ∀ z ∈ O, (z : Sphere) ∈ G)
    (hregion : π '' (((↑) : ℂ → Sphere) '' jordanInterior H) =
      ((↑) : ℂ → Sphere) '' jordanInterior J)
    (hJS : (((↑) : ℂ → Sphere) '' jordanInterior J) \ {σ singular} ⊆ S)
    (hstrict : ∀ x ∈ (((↑) : ℂ → Sphere) '' jordanInterior J) \ U, ‖F x‖ < 1)
    (F₀ : ℂ → ℂ) (hF₀ : ContinuousOn F₀ (((↑) : ℂ → Sphere) ⁻¹' G))
    (hF₀m : Measurable F₀)
    (hF₀smooth : ContDiffOn ℝ (⊤ : ℕ∞) F₀ O)
    (c : ℂ) (r : ℝ≥0) (houtside : ∀ z ∈ O, (r : ℝ) < dist (F₀ z) c)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hgate : ∀ᵐ γ : A ∂(η : Measure A),
      d₀ ≤ Metric.infDist (F₀ (finiteCoord (physicalValue e y₀ (γ.val 0))))
        (Metric.closedBall c (r : ℝ)))
    (hsmall : (∫⁻ p, g p ^ 2 ∂sphericalArea) ^ (1 / 2 : ℝ) + countingSquareNorm w <
      meanBudgetTolerance B R (d₀ / 4)) :
    ∃ (M : Set Sphere), IsClosed M ∧ frontier M ⊆ U ∧ σ singular ∈ M ∧
      π OnePoint.infty ∉ M ∧ M ⊆ ((↑) : ℂ → Sphere) '' jordanInterior J ∧
      ∃ (Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F G U S M (σ singular) π)
      (C : MaskedCoordinateData G U π σ),
      C.graph = periodBandGraph U M (σ singular) Q.patch Q.branch ∧
      C.mask = M ∧ C.singular = singular ∧
      (∀ s, C.upper s - C.lower s ≤ (η : Measure A).real {γ | σ s ∈ range γ.val}) ∧
      C.sourceStokesBudget R < d₀ / 4 ∧
      ∃ (ρ : ℝ) (v : ℝ → ℝ), ρ ∈ Ioc (0 : ℝ) D.width ∧
        realChartDomain (closedTerminalCap (L.disk ρ)) ⊆ interior (physicalMask π C.mask) ∧
        π ⁻¹' {σ singular} ⊆ ((↑) : ℂ → Sphere) '' jordanInterior (L.disk ρ) ∧
        ContDiff ℝ (⊤ : ℕ∞) v ∧
        (∀ t, (v t : UnitAddCircle) = C.physical (Complex.equivRealProdCLM (L.curve ρ t))) ∧
        ∃ V : Set (MapDiskData G), IsOpen V ∧
          (finiteSourceMap F₀ hF₀, c, r) ∈ V ∧
          ∃ (γ : C(PathTime, FiniteSource G)),
            (∀ t, (γ t).val = L.curve ρ t) ∧ V = mapDiskExclusion γ v (C.sourceStokesBudget R) := by
  let Φ : ℂ → ℝ := fun z => Metric.infDist (F₀ z) (Metric.closedBall c (r : ℝ))
  have hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ O :=
    contDiffOn_distance_from_disk_comp hF₀smooth c r.property houtside
  have hΦm : Measurable Φ :=
    (Metric.continuous_infDist_pt (Metric.closedBall c (r : ℝ))).measurable.comp hF₀m
  obtain ⟨δ, hδ, hδ1, a, ha, haD, hlower⟩ := exists_gated_mean_collar_lower_bound_all_masks
    hsch hsep G U S e hG hU hS y₀ π hπ he
    (fun z hz => hOG z (hHO hz)) hfront hbJ F hFJ D A K η hAS hK hKS
    f hf hmap havoid O hO hHO Φ hΦm hΦ hd₀ hgate
  obtain ⟨b, hb, hbL, hnear⟩ := L.eventually_in_boundary_neighborhood hO hHO
  have htarget : σ singular ∈ π '' (((↑) : ℂ → Sphere) '' jordanInterior H) := by
    rw [hregion]
    exact hbJ
  obtain ⟨_, ⟨z, hz, rfl⟩, hzb⟩ := htarget
  obtain ⟨a₀, ha₀, ha₀w, hkeep⟩ := L.retains_compact {z} isCompact_singleton
    (singleton_subset_iff.mpr hz)
  let ρ := min a (min b a₀) / 2
  have hmin : 0 < min a (min b a₀) := lt_min ha (lt_min hb ha₀)
  have hρ : 0 < ρ := half_pos hmin
  have hhalf : ρ ≤ min a (min b a₀) := half_le_self hmin.le
  have hρa : ρ ≤ a := hhalf.trans (min_le_left _ _)
  have hρb : ρ ≤ b := hhalf.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρa₀ : ρ ≤ a₀ := hhalf.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρD : ρ ∈ Ioc (0 : ℝ) D.width := ⟨hρ, hρa.trans haD.le⟩
  have hρL : ρ ∈ Icc (0 : ℝ) L.width := ⟨hρ.le, hρD.2.trans D.width_le⟩
  have hboundaryO : frontier (jordanInterior (L.disk ρ)) ⊆ O := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := (L.parametrization ρ hρL).boundary.symm ▸ hz
    exact hnear ρ ⟨hρ.le, hρb⟩ t ht
  have hinnerS : ∀ z ∈ frontier (jordanInterior (L.disk ρ)), π (z : Sphere) ∈ S := by
    intro z hz
    apply hJS
    exact D.inner_frontier_punctured hπ
      (by rw [hFJ (subset_closure hbJ), centeredJordanCoordinate_self])
      hregion hρ (hρa.trans_lt haD) z hz
  have hcurve (t : ℝ) : (D.circuit ρ t : Sphere) ∈ G ∧
      π (D.circuit ρ t : Sphere) ∈ S :=
    ⟨hOG _ (hboundaryO (D.circuit_mem_frontier hρL t)),
      hinnerS _ (D.circuit_mem_frontier hρL t)⟩
  have havoidK (t : ℝ) : ∀ᵐ α : K ∂(η.map hf.aemeasurable : Measure K),
      F (π (D.circuit ρ t : Sphere)) ∉ range α.val := by
    apply mapped_arc_point_avoidance A K η F f hf hmap
    · intro γ
      exact (hF γ).mono (union_subset_union Subset.rfl
        (singleton_subset_iff.mpr (hcurve t).2))
    · apply hmiss _ ⟨?_, (hcurve t).2⟩
      rw [← he ⟨_, (hcurve t).1⟩]
      exact (e ⟨_, (hcurve t).1⟩).property
  obtain ⟨M, hM, hboundary, hinfM, hMH, hcap⟩ := L.exists_inner_period_mask hG π hπ
    hclosed hsurj hr (fun z hz => (he ⟨_, hz⟩) ▸ (e ⟨_, hz⟩).property)
    (fun z hz => hOG z (hHO hz))
    (isCompact_closure_jordanInterior (L.disk ρ)) (L.inward ρ ⟨hρ, hρL.2⟩)
  have hMJ : M ⊆ ((↑) : ℂ → Sphere) '' jordanInterior J := by
    rw [← hregion]
    exact hMH
  have hbM : σ singular ∈ M := by
    have hzcap : z ∈ closure (jordanInterior (L.disk ρ)) :=
      subset_closure (hkeep ρ ⟨hρ, hρa₀⟩ (mem_singleton z))
    have hzmask := interior_subset (hcap (show Complex.equivRealProdCLM z ∈
        realChartDomain (((↑) : ℂ → Sphere) '' closure (jordanInterior (L.disk ρ))) from by
      exact ⟨z, hzcap, by
        exact congrArg ((↑) : ℂ → Sphere) (Complex.equivRealProdCLM.symm_apply_apply z).symm⟩))
    change π ((Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z) : ℂ) : Sphere) ∈ M at hzmask
    simpa only [ContinuousLinearEquiv.symm_apply_apply, hzb] using hzmask
  have hMS : M \ {σ singular} ⊆ S := fun x hx => hJS ⟨hMJ hx.1, hx.2⟩
  have hstrictM : ∀ x ∈ M \ U, ‖F x‖ < 1 := fun x hx => hstrict x ⟨hMJ hx.1, hx.2⟩
  obtain ⟨Q, C, herr, hgraph, hmask, hsing, hwidth, hvalue, hbudget⟩ :=
    exists_smooth_mean_coordinate_with_small_budget hsch hsep hcoarea e hG hU hdense
      hS hM hboundary σ hσ singular hbS hMS y₀ π hπ he hfreeU hinf A hA η hfinite
      g hg hocc henergy K hK hKS F f hf hmap B hB h0 h1 hstrictM hF hinj hmiss hmissFree
      hend hbudget w hw hwp hR δ hδ hδ1 (by positivity : 0 < d₀ / 4) hsmall
  have herror : ∀ x, |Q.error x| ≤ δ := fun x =>
    (herr x).trans ((dustSmoothingTolerance_le_half id Uᶜ δ x).trans (by linarith))
  have hlow := hlower ρ ⟨hρ, hρa⟩ M Q herror hcurve havoidK
  have hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior (L.disk ρ)) ⊆ G := by
    rintro _ ⟨z, hz, rfl⟩
    exact hOG z (hboundaryO hz)
  have hmask' : realChartDomain (closedTerminalCap (L.disk ρ)) ⊆
      interior (physicalMask π C.mask) := by rw [hmask]; exact hcap
  have hfiber : π ⁻¹' {σ singular} ⊆ ((↑) : ℂ → Sphere) '' jordanInterior (L.disk ρ) := by
    have hsat := preimage_image_jordanInterior_of_component_collapse G π hsurj hr
      (L.disk ρ) (fun z hz => hbd (mem_image_of_mem _ hz))
    intro p hp
    rw [← hsat]
    exact ⟨(z : Sphere), ⟨z, hkeep ρ ⟨hρ, hρa₀⟩ (mem_singleton z), rfl⟩,
      hzb.trans (mem_singleton_iff.mp hp).symm⟩
  obtain ⟨v, hv, hproj, hV, hmem⟩ := C.exists_mapDisk_exclusion_of_mean hG hS hπ
    Q.physical Q.physical_smooth hvalue (L.disk ρ) (L.curve ρ) (L.parametrization ρ hρL)
    hbd hmask' (fun t => hinnerS _ ((L.parametrization ρ hρL).mem_frontier t))
    F₀ hF₀ c r R (d₀ / 4) hbudget.le (by exact lt_trans (by linarith) hlow)
  let γ := sourceCircuit (L.curve ρ) (L.parametrization ρ hρL).smooth.continuous
    (fun t => hbd (mem_image_of_mem _ ((L.parametrization ρ hρL).mem_frontier t)))
  exact ⟨M, hM, hboundary, hbM, hinfM, hMJ, Q, C, hgraph, hmask, hsing, hwidth, hbudget, ρ, v, hρD, hmask', hfiber, hv, hproj,
    mapDiskExclusion γ v (C.sourceStokesBudget R), hV, hmem, γ, (fun _ => rfl), rfl⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RecursiveMeanExclusion ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
public structure RecursiveMeanOutput (hsch : PlanarSchoenflies)
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {Flags : Set Sphere} {ω : TupleType → ℝ≥0∞}
    {L : RecursiveCodeLaw base π Flags ω} {J : ℂ ≃ₜ ℂ} {ε : ℝ≥0∞}
    (Q : CompactRecursiveReduction L (((↑) : ℂ → Sphere) '' jordanInterior J) ε)
    (F₀ : ℂ → ℂ)
    (hF₀ : ContinuousOn F₀ (((↑) : ℂ → Sphere) ⁻¹' base.physicalDomain))
    (c : ℂ) (r : ℝ≥0) (R δ : ℝ) where
  centered : CenteredTerminalFamily J L.data.target Q.arcs
  mask : Set Sphere
  closed : IsClosed mask
  frontier : frontier mask ⊆ base.quotientDomain
  target_mem : L.data.target ∈ mask
  infty_not_mem : π OnePoint.infty ∉ mask
  inner : mask ⊆ ((↑) : ℂ → Sphere) '' jordanInterior J
  mean : SmoothMeanPeriodData hsch centered.diskArcs centered.terminal
    (Q.law.map centered.continuous_arcMap.measurable.aemeasurable) centered.map base.physicalDomain base.quotientDomain
    centered.punctured mask L.data.target π
  coordinate : MaskedCoordinateData base.physicalDomain base.quotientDomain π
    (fun x : base.dust => x.val)
  graph : coordinate.graph = periodBandGraph base.quotientDomain mask L.data.target
    mean.patch mean.branch
  mask_eq : coordinate.mask = mask
  singular_eq : (coordinate.singular : Sphere) = L.data.target
  budget : coordinate.sourceStokesBudget R < δ
  exclusion : MeanExclusionWitness coordinate F₀ hF₀ c r R
 theorem CompactRecursiveReduction.exists_mean_exclusion
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcoarea : PlanarLipschitzFiberCoarea)
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {Flags : Set Sphere} {ω : TupleType → ℝ≥0∞}
    {L : RecursiveCodeLaw base π Flags ω}
    (hG : IsOpen base.physicalDomain) (hU : IsOpen base.quotientDomain)
    (hdense : Dense base.quotientDomain) (hdust : base.dust = base.quotientDomainᶜ)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val)
    (hbad : ∀ p ∈ base.physicalDomainᶜ, π p ∈ base.quotientDomainᶜ)
    {H J : ℂ ≃ₜ ℂ} (C : RegularJordanInwardCollar H)
    (hregion : π '' (((↑) : ℂ → Sphere) '' jordanInterior H) =
      ((↑) : ℂ → Sphere) '' jordanInterior J)
    (hbJ : L.data.target ∈ ((↑) : ℂ → Sphere) '' jordanInterior J)
    (hinfty : π OnePoint.infty ∉ closure (((↑) : ℂ → Sphere) '' jordanInterior J))
    (B : ℝ≥0) (hB : LipschitzOnWith B finiteCoord
      (((↑) : ℂ → Sphere) '' (((↑) : ℂ → Sphere) ⁻¹' base.physicalDomain ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹'
          ((((↑) : ℂ → Sphere) '' jordanInterior J) \ {L.data.target}))))
    {R : ℝ} (hR : 0 ≤ R) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (Q : CompactRecursiveReduction L (((↑) : ℂ → Sphere) '' jordanInterior J)
      (meanBudgetTolerance B R (d₀ / 4)))
    (O : Set ℂ) (hO : IsOpen O) (hHO : frontier (jordanInterior H) ⊆ O)
    (hOG : ∀ z ∈ O, (z : Sphere) ∈ base.physicalDomain)
    (F₀ : ℂ → ℂ)
    (hF₀ : ContinuousOn F₀ (((↑) : ℂ → Sphere) ⁻¹' base.physicalDomain))
    (hF₀m : Measurable F₀) (hF₀smooth : ContDiffOn ℝ (⊤ : ℕ∞) F₀ O)
    (c : ℂ) (r : ℝ≥0) (houtside : ∀ z ∈ O, (r : ℝ) < dist (F₀ z) c)
    (hgate : ∀ᵐ γ : Q.arcs ∂(Q.law : Measure Q.arcs),
      d₀ ≤ Metric.infDist (F₀ (finiteCoord (physicalValue base.domainEquiv base.basePoint (γ.val 0))))
        (Metric.closedBall c (r : ℝ))) :
    Nonempty (RecursiveMeanOutput hsch Q F₀ hF₀ c r R (d₀ / 4)) := by
  obtain ⟨P⟩ := exists_centered_terminal_family J hbJ Q.arcs Q.compact Q.terminal
  have hboundary : ∀ z ∈ frontier (jordanInterior H), (z : Sphere) ∈ base.physicalDomain :=
    fun z hz => hOG z (hHO hz)
  have hfront := frontier_quotient_jordan_collar base.physicalDomain π hπ hclosed hsurj hr
    H J hboundary hregion
  obtain ⟨D⟩ := exists_quotient_ordered_collar_lift base.physicalDomain π hπ hclosed hsurj hr
    H J C hboundary hregion hbJ P.map P.map_eq
  let singular : base.dust := ⟨L.data.target, L.target_dust⟩
  have hσ : ∀ s : base.dust, s.val ∉ base.quotientDomain := by
    intro s
    exact (Set.ext_iff.mp hdust s.val).mp s.property
  have hmiss : ∀ x ∈ base.quotientDomain ∩ P.punctured,
      ∀ᵐ γ : Q.arcs ∂(Q.law : Measure Q.arcs), x ∉ range γ.val := by
    intro x hx
    apply Q.avoids_domain hU hG hdust hπ hclosed hsurj hr x hx.1
    intro hxi
    exact hinfty (hxi ▸ subset_closure hx.2.1)
  have havoid : ∀ x ∈ frontier (((↑) : ℂ → Sphere) '' jordanInterior J),
      pathHitProbability (Q.law.map measurable_subtype_coe.aemeasurable) x = 0 := by
    intro x hx
    have hxU : x ∈ base.quotientDomain := by
      rw [hfront] at hx
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hx
      rw [← he ⟨_, hboundary z hz⟩]
      exact (base.domainEquiv ⟨_, hboundary z hz⟩).property
    have hz := Q.avoids_domain hU hG hdust hπ hclosed hsurj hr x hxU
      (fun hxi => hinfty (hxi ▸ frontier_subset_closure hx))
    rw [Q.hit_probability]
    apply ae_iff.mp at hz
    simpa only [not_not] using hz
  have hmissFree : ∀ x ∈ ((π '' base.physicalDomainᶜ) \ range (fun s : base.dust => s.val)) ∩ P.punctured,
      ∀ᵐ γ : P.diskArcs ∂(Q.law.map P.continuous_arcMap.measurable.aemeasurable : Measure P.diskArcs),
        P.map x ∉ range γ.val := by
    rintro x ⟨⟨⟨p, hp, rfl⟩, hx⟩, _⟩
    exact (hx ⟨⟨π p, hdust.symm ▸ hbad p hp⟩, rfl⟩).elim
  have hwp : ∀ s : base.dust, s ≠ singular →
      (Q.law : Measure Q.arcs) {γ | s.val ∈ range γ.val} ≤ Q.baseHitWeight s := by
    intro s hs
    apply Q.baseHitWeight_le s
    exact fun heq => hs (Subtype.ext heq)
  obtain ⟨M, hM, hbdM, hbM, hinfM, hMJ, u, N, hN, hNM, hNb, _, hbudget,
    ρ, v, hρ, hcap, hfiber, hv, hproj, V, _, hmem, γ, hγ, hV⟩ :=
    exists_gated_small_inner_mean_exclusion hsch hsep hcoarea base.domainEquiv hG hU hdense
      P.punctured_open (fun s : base.dust => s.val) hσ singular
      (by exact fun h => h.2 rfl) base.basePoint π hπ hclosed hsurj hr he
      (by rintro _ ⟨p, hp, rfl⟩; exact hbad p hp)
      (fun h => hinfty (subset_closure h.1)) Q.arcs (fun γ hγ => (Q.terminal hγ).1)
      Q.law (Q.base_finite_length he) Q.density Q.density_measurable (Q.base_occupation he)
      Q.density_energy_finite P.diskArcs P.compact P.terminal P.map P.arcMap
      P.continuous_arcMap.measurable P.arcMap_eq B hB (P.nonzero hbJ) (P.norm_le hbJ)
      (P.injective_arcs hbJ Q.terminal) (P.injective_punctured hbJ) hmiss hmissFree
      (CenteredTerminalFamily.endpoint Q.terminal) Q.base_hit_square_summable Q.baseHitWeight
      Q.baseHitWeight_square_finite hwp hR C hfront hbJ P.map_eq D Q.terminal havoid
      O hO hHO hOG hregion Subset.rfl (fun x hx => P.norm_lt hbJ x hx.1)
      F₀ hF₀ hF₀m hF₀smooth c r houtside hd₀ hgate Q.base_small
  have hρC : ρ ∈ Icc (0 : ℝ) C.width := ⟨hρ.1.le, hρ.2.trans D.width_le⟩
  have hbd : ((↑) : ℂ → Sphere) '' frontier (jordanInterior (C.disk ρ)) ⊆ base.physicalDomain := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, ht, rfl⟩ := (C.parametrization ρ hρC).boundary.symm ▸ hz
    have h := (γ ⟨t, ht⟩).property
    rwa [hγ] at h
  let γ₀ := sourceCircuit (C.curve ρ) (C.parametrization ρ hρC).smooth.continuous
    (fun t => hbd (mem_image_of_mem _ ((C.parametrization ρ hρC).mem_frontier t)))
  have hγeq : γ = γ₀ := by
    ext t
    exact hγ t
  have hexclusion : MeanExclusionWitness N F₀ hF₀ c r R := {
    disk := C.disk ρ
    curve := C.curve ρ
    regular := C.parametrization ρ hρC
    boundary := hbd
    mask := hcap
    fiber := by simpa only [hNb] using hfiber
    lift := v
    smooth_lift := hv
    projects := hproj
    member := by simpa only [hV, hγeq] using hmem }
  exact ⟨{
    centered := P, mask := M, closed := hM, frontier := hbdM, target_mem := hbM,
    infty_not_mem := hinfM, inner := hMJ, mean := u, coordinate := N, graph := hN,
    mask_eq := hNM, singular_eq := congrArg Subtype.val hNb, budget := hbudget,
    exclusion := hexclusion }⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Topology.NestedCollarMeanExclusion ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem RecursiveCodeLaw.eventually_gated_collar_mean
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcoarea : PlanarLipschitzFiberCoarea) (hcollar : SmoothRegularJordanCollars)
    (hselect : BorelPathRelationSelection)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {Flags : Set Sphere} {ω : TupleType → ℝ≥0∞}
    (L : RecursiveCodeLaw base π Flags ω)
    (hG : IsOpen base.physicalDomain) (hU : IsOpen base.quotientDomain)
    (hdense : Dense base.quotientDomain) (hdust : base.dust = base.quotientDomainᶜ)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val)
    (hbad : ∀ p ∈ base.physicalDomainᶜ, π p ∈ base.quotientDomainᶜ)
    (hp : L.data.target ≠ π OnePoint.infty)
    {g : ℂ → ℝ≥0∞}
    (D : ℕ → WeightedCollar base.physicalDomain π base.dust L.data.target g)
    (hnest : ∀ n, closure (D (n+1)).region ⊆ (D n).region)
    (hshrink : ∀ V ∈ 𝓝 L.data.target, ∃ k : ℕ,
      ∀ n ≥ k, closure (D n).region ⊆ V)
    (hanchor : Disjoint base.anchor (closure (D 0).region))
    (hfinite : OnePoint.infty ∉ closure (D 0).region)
    (hcontours : ∀ n, L.data.gateContours n = frontier (D n).region)
    (f : base.quotientDomain → Sphere) (hf : Continuous f) (W : Set Sphere)
    (hgate : ∀ n, L.data.gateSets n = Subtype.val '' (f ⁻¹' closure W))
    (F₀ : ℂ → ℂ)
    (hF₀ : ContinuousOn F₀ (((↑) : ℂ → Sphere) ⁻¹' base.physicalDomain))
    (hF₀m : Measurable F₀)
    (hF₀smooth : ContDiffOn ℝ (⊤ : ℕ∞) F₀
      (((↑) : ℂ → Sphere) ⁻¹' base.physicalDomain))
    (hF : ∀ x : base.quotientDomain, f x ∈ closure W →
      f x = (F₀ (finiteCoord (physicalValue base.domainEquiv base.basePoint x.val)) : Sphere))
    (c : ℂ) (r : ℝ≥0)
    (houtside : ∀ z : ℂ, (z : Sphere) ∈ base.physicalDomain → (r : ℝ) < dist (F₀ z) c)
    {R d₀ : ℝ} (hR : 0 ≤ R) (hd₀ : 0 < d₀)
    (hgap : ∀ z : ℂ, (z : Sphere) ∈ closure W →
      d₀ ≤ Metric.infDist z (Metric.closedBall c (r : ℝ))) :
    ∃ B : ℝ≥0, ∀ᶠ n in atTop,
      ∃ J : ℂ ≃ₜ ℂ, (D n).region = ((↑) : ℂ → Sphere) '' jordanInterior J ∧
      ∃ Q : CompactRecursiveReduction L (((↑) : ℂ → Sphere) '' jordanInterior J)
        (meanBudgetTolerance B R (d₀ / 4)),
        Nonempty (RecursiveMeanOutput hsch Q F₀ hF₀ c r R (d₀ / 4)) := by
  have hanti : Antitone (fun n => (D n).region) :=
    antitone_nat_of_succ_le (fun n => subset_closure.trans (hnest n))
  have hintersection : (⋂ n, closure (D n).region) ⊆ {L.data.target} := by
    intro x hx
    by_contra hxp
    have hpx : L.data.target ≠ x := fun h => hxp h.symm
    obtain ⟨k, hk⟩ := hshrink {x}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds hpx)
    exact hk k le_rfl (mem_iInter.mp hx k) rfl
  have hdisj : Disjoint base.quotientDomain base.dust := by
    rw [hdust]
    exact disjoint_compl_right
  obtain ⟨B, hB⟩ := finiteCoord_lipschitz_quotient_neighborhood π hπ base.physicalDomain
    (D 0).region ((D 0).infty_notMem_closure_region hπ hsurj hr)
  refine ⟨B, ?_⟩
  have hε : 0 < meanBudgetTolerance B R (d₀ / 4) :=
    meanBudgetTolerance_pos B hR (by positivity)
  filter_upwards [L.eventually_compact_reduction hselect harcs hU hG hπ hdisj
    (fun n => (D n).region) (fun n => (D n).isOpen_region hπ hclosed hsurj hr)
    (fun n => hanchor.mono_right ((hanti (Nat.zero_le n)).trans subset_closure))
    (fun n => (D n).point_mem_region hsurj hp) hanti hintersection hε] with n hn
  have hboundary : ∀ z ∈ frontier (jordanInterior (D n).disk),
      (z : Sphere) ∈ base.physicalDomain :=
    fun z hz => ((D n).level_good z ((D n).frontier_level hz)).1
  obtain ⟨J, hJ⟩ := exists_jordan_quotient_collar hsch base.physicalDomain π hπ hclosed
    hsurj hr (D n).disk hboundary
    (fun hx => hfinite (closure_mono (hanti (Nat.zero_le n)) hx))
  obtain ⟨C⟩ := (D n).exists_regular_inward_collar hcollar
  have hbJ : L.data.target ∈ ((↑) : ℂ → Sphere) '' jordanInterior J :=
    hJ ▸ (D n).point_mem_region hsurj hp
  have hinfty : π OnePoint.infty ∉ closure (((↑) : ℂ → Sphere) '' jordanInterior J) := by
    rw [← hJ]
    exact (D n).infty_notMem_closure_region hπ hsurj hr
  obtain ⟨Q⟩ := hn
  let Q' : CompactRecursiveReduction L (((↑) : ℂ → Sphere) '' jordanInterior J)
      (meanBudgetTolerance B R (d₀ / 4)) := hJ ▸ Q
  have hBn : LipschitzOnWith B finiteCoord
      (((↑) : ℂ → Sphere) '' (((↑) : ℂ → Sphere) ⁻¹' base.physicalDomain ∩
        (fun z : ℂ => π (z : Sphere)) ⁻¹'
          ((((↑) : ℂ → Sphere) '' jordanInterior J) \ {L.data.target}))) := by
    apply hB.mono
    apply image_mono
    intro z hz
    have hzn : π (z : Sphere) ∈ (D n).region := by
      change π (z : Sphere) ∈ π '' (((↑) : ℂ → Sphere) '' jordanInterior (D n).disk)
      rw [hJ]
      exact hz.2.1
    exact ⟨hz.1, hanti (Nat.zero_le n) hzn⟩
  have hCclosed : ∀ k, IsClosed (L.data.gateContours k) := by
    intro k
    rw [hcontours]
    exact isClosed_frontier
  have hCK : ∀ k, IsClosed (L.data.gateContours k ∩ L.data.gateSets k) := by
    intro k
    rw [hcontours, hgate]
    apply isClosed_contour_gate isClosed_frontier ?_ hf isClosed_closure
    intro x hx
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ :=
      (D k).frontier_region_subset hπ ((D k).isOpen_region hπ hclosed hsurj hr) hx
    rw [← he ⟨(z : Sphere), ((D k).level_good z hz).1⟩]
    exact (base.domainEquiv _).property
  have hstart := Q'.physical_start_distance_of_inter_closed hCclosed hCK n
    (by rw [← hJ, hcontours]; exact Subset.rfl) f W (hgate n) F₀ hF c r d₀ hgap
  refine ⟨J, hJ, Q', ?_⟩
  exact Q'.exists_mean_exclusion hsch hsep hcoarea hG hU hdense hdust hπ hclosed hsurj hr he
    hbad C hJ hbJ hinfty B hBn hR hd₀
    (((↑) : ℂ → Sphere) ⁻¹' base.physicalDomain) (hG.preimage OnePoint.continuous_coe)
    hboundary (fun _ hz => hz) F₀ hF₀ hF₀m hF₀smooth c r houtside hstart
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.ProtrusionMeanExclusion ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem RecursiveCodeLaw.eventually_protrusion_mean
    (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (hcoarea : PlanarLipschitzFiberCoarea) (hcollar : SmoothRegularJordanCollars)
    (hselect : BorelPathRelationSelection)
    (harcs : ∀ C : Set Sphere, IsCompact C → LocallyConnectedSpace C →
      HasSimpleArcsInConnectedOpens C)
    {base : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
    {Flags : Set Sphere} {ω : TupleType → ℝ≥0∞}
    (L : RecursiveCodeLaw base π Flags ω)
    (hG : IsOpen base.physicalDomain) (hU : IsOpen base.quotientDomain)
    (hdense : Dense base.quotientDomain) (hdust : base.dust = base.quotientDomainᶜ)
    (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (he : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val)
    (hbad : ∀ p ∈ base.physicalDomainᶜ, π p ∈ base.quotientDomainᶜ)
    (hp : L.data.target ≠ π OnePoint.infty)
    {S : Type*} {σ : S → Sphere} {d : CountableRealCoordinates base.physicalDomain π σ}
    {O : ℕ → S → Set Sphere} {ε : ℕ → ℝ} {M : RealModelExhaustion d O ε}
    {A : AssignedRealModelLimit M} {q : Sphere} (E : RealTargetEnd A q)
    (T : LocalEndTestGeometry E) (hq : q ∈ base.physicalDomainᶜ)
    (s : S) (hqs : π q = σ s)
    (hseparated : Disjoint (Metric.closedBall T.center (2 * T.radius))
      (Metric.closedBall (A.center s) (A.radius s)))
    {R : ℝ} (hR : 0 ≤ R)
    {g : ℂ → ℝ≥0∞}
    (D : ℕ → WeightedCollar base.physicalDomain π base.dust L.data.target g)
    (hnest : ∀ n, closure (D (n+1)).region ⊆ (D n).region)
    (hshrink : ∀ V ∈ 𝓝 L.data.target, ∃ k : ℕ,
      ∀ n ≥ k, closure (D n).region ⊆ V)
    (hanchor : Disjoint base.anchor (closure (D 0).region))
    (hfinite : OnePoint.infty ∉ closure (D 0).region)
    (hcontours : ∀ n, L.data.gateContours n = frontier (D n).region)
    (hgates : ∀ n, L.data.gateSets n = Subtype.val ''
      ((quotientNormalizedMap base.domainEquiv A.function) ⁻¹' closure T.openGate)) :
    ∃ (δ : ℝ), 0 < δ ∧
      ∃ (F₀ : ℂ → ℂ) (hF₀ : ContinuousOn F₀ (((↑) : ℂ → Sphere) ⁻¹' base.physicalDomain)),
        EqOn F₀ A.function (((↑) : ℂ → Sphere) ⁻¹' base.physicalDomain) ∧
        ∃ B : ℝ≥0, ∀ᶠ n in atTop,
          ∃ J : ℂ ≃ₜ ℂ, (D n).region = ((↑) : ℂ → Sphere) '' jordanInterior J ∧
          ∃ Q : CompactRecursiveReduction L (((↑) : ℂ → Sphere) '' jordanInterior J)
            (meanBudgetTolerance B R (δ / 4)),
            Nonempty (RecursiveMeanOutput hsch Q F₀ hF₀ (A.center s)
              ⟨A.radius s, (A.bounds s).2.1⟩ R (δ / 4)) := by
  obtain ⟨δ, hδ, hgap⟩ := T.uniform_gate_gap hseparated
  obtain ⟨F₀, hF₀m, hF₀s, hEq⟩ := exists_normalized_source_representative hG A.function A.conformal.1
  have hf := quotientNormalizedMap_continuous base.domainEquiv A.function A.conformal.1
  have hmap := quotientNormalizedMap_eq_of_eqOn base.domainEquiv hEq
  have hgate : ∀ x : base.quotientDomain,
      quotientNormalizedMap base.domainEquiv A.function x ∈ closure T.openGate →
      quotientNormalizedMap base.domainEquiv A.function x =
        (F₀ (finiteCoord (physicalValue base.domainEquiv base.basePoint x.val)) : Sphere) := by
    rw [← hmap]
    exact quotientNormalizedMap_finite_gate base.domainEquiv F₀ base.basePoint
      T.infinity_notMem_closure_openGate
  have hout : ∀ z : ℂ, (z : Sphere) ∈ base.physicalDomain →
      A.radius s < dist (F₀ z) (A.center s) := by
    intro z hz
    rw [hEq hz]
    exact E.source_outside_marked_disk hr hq hqs z hz
  refine ⟨δ, hδ, F₀, hF₀s.continuousOn, hEq, ?_⟩
  exact L.eventually_gated_collar_mean hsch hsep hcoarea hcollar hselect harcs hG hU
    hdense hdust hπ hclosed hsurj hr he hbad hp D hnest hshrink hanchor hfinite hcontours
    (quotientNormalizedMap base.domainEquiv A.function) hf T.openGate hgates F₀
    hF₀s.continuousOn hF₀m hF₀s hgate (A.center s) ⟨A.radius s, (A.bounds s).2.1⟩
    hout hR hδ hgap
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.MappedGenericLevels ===
section
open Set Function Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace CircleDomainRigidity
variable {X : Type*} [MetricSpace X]
  [MeasurableSpace C(PathTime, X)] [BorelSpace C(PathTime, X)]
theorem map_generic_levels
    {Z : Type*} [MeasurableSpace Z] (P : ProbabilityMeasure Z)
    (γmap : Z → C(PathTime, X)) (hγmap : Measurable γmap)
    {H : Set (UnitAddCircle × X)} (hH : IsClosed H)
    (U Flags : Set X) (hU : IsSigmaCompact U) (hFlags : Flags.Countable)
    (hdisj : Disjoint U Flags)
    (hgeneric : ∀ᵐ t : UnitAddCircle ∂volume,
      (∫⁻ z, pathImageCount {x | (t, x) ∈ H} (γmap z) ∂(P : Measure Z)) < ∞ ∧
      ∀ᵐ z ∂(P : Measure Z),
        ¬ ∃ x ∈ range (γmap z) ∩ (Uᶜ \ Flags), (t, x) ∈ H) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      (∫⁻ γ, pathImageCount {x | (t, x) ∈ H} γ
        ∂(P.map hγmap.aemeasurable : Measure C(PathTime, X))) < ∞ ∧
      ∀ᵐ γ : C(PathTime, X) ∂(P.map hγmap.aemeasurable : Measure C(PathTime, X)),
        ¬ ∃ x ∈ range γ ∩ (Uᶜ \ Flags), (t, x) ∈ H := by
  have hfull : Measurable (fun p : C(PathTime, X) × UnitAddCircle =>
      pathImageCount {x | (p.2, x) ∈ H} p.1) := by
    simpa only [exists_const, Prod.swap_prod_mk, mem_preimage] using
      (measurable_countable_closed_relation_path_count
        (H := fun _ : ℕ => Prod.swap ⁻¹' H) (fun _ => hH.preimage continuous_swap))
  have hdom : Measurable (fun p : C(PathTime, X) × UnitAddCircle =>
      pathImageCount (U ∩ {x | (p.2, x) ∈ H}) p.1) :=
    measurable_sigmaCompact_restricted_relation_path_count hU (hH.preimage continuous_swap)
  have hflag := measurable_flag_intersection_count hH Flags hFlags
  filter_upwards [hgeneric] with t ht
  have hm : Measurable (fun γ : C(PathTime, X) => pathImageCount {x | (t, x) ∈ H} γ) :=
    hfull.comp (measurable_id.prodMk (measurable_const (a := t)))
  have hd := hdom.comp (measurable_id.prodMk (measurable_const (a := t)))
  have hb := hflag.comp (measurable_id.prodMk (measurable_const (a := t)))
  have hp : MeasurableSet {γ : C(PathTime, X) |
      pathImageCount {x | (t, x) ∈ H} γ < ∞ ∧
      pathImageCount {x | (t, x) ∈ H} γ ≤
        pathImageCount (U ∩ {x | (t, x) ∈ H}) γ +
        pathImageCount (Flags ∩ {x | (t, x) ∈ H}) γ} :=
    (measurableSet_lt hm measurable_const).inter (measurableSet_le hm (hd.add hb))
  have hsource : ∀ᵐ z ∂(P : Measure Z),
      pathImageCount {x | (t, x) ∈ H} (γmap z) < ∞ ∧
      pathImageCount {x | (t, x) ∈ H} (γmap z) ≤
        pathImageCount (U ∩ {x | (t, x) ∈ H}) (γmap z) +
        pathImageCount (Flags ∩ {x | (t, x) ∈ H}) (γmap z) := by
    filter_upwards [ht.2, ae_lt_top (hm.comp hγmap) ht.1.ne] with z hz hfin
    exact ⟨hfin, pathImageCount_level_le_of_no_free_hits U Flags _ (γmap z) hz⟩
  have hmap : ∀ᵐ γ : C(PathTime, X) ∂(P.map hγmap.aemeasurable : Measure C(PathTime, X)),
      pathImageCount {x | (t, x) ∈ H} γ < ∞ ∧
      pathImageCount {x | (t, x) ∈ H} γ ≤
        pathImageCount (U ∩ {x | (t, x) ∈ H}) γ +
        pathImageCount (Flags ∩ {x | (t, x) ∈ H}) γ := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff hγmap.aemeasurable hp).mpr hsource
  refine ⟨?_, hmap.mono fun γ hγ =>
    no_free_hits_of_finite_count_le U Flags _ hdisj γ hγ.1 hγ.2⟩
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map' hm.aemeasurable hγmap.aemeasurable]
  exact ht.1
omit [BorelSpace C(PathTime, X)] in
theorem supportedProbability_generic_levels
    (μ : ProbabilityMeasure C(PathTime, X)) (A : Set C(PathTime, X))
    (hA : MeasurableSet A) (hmem : ∀ᵐ γ ∂(μ : Measure C(PathTime, X)), γ ∈ A)
    (H : Set (UnitAddCircle × X)) (Free : Set X)
    (hgeneric : ∀ᵐ t : UnitAddCircle ∂volume,
      (∫⁻ γ, pathImageCount {x | (t, x) ∈ H} γ ∂(μ : Measure C(PathTime, X))) < ∞ ∧
      ∀ᵐ γ : C(PathTime, X) ∂(μ : Measure C(PathTime, X)),
        ¬ ∃ x ∈ range γ ∩ Free, (t, x) ∈ H) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      (∫⁻ γ, pathImageCount {x | (t, x) ∈ H} γ
        ∂((supportedProbability μ A hA hmem).map measurable_subtype_coe.aemeasurable : Measure C(PathTime, X))) < ∞ ∧
      ∀ᵐ γ : A ∂(supportedProbability μ A hA hmem : Measure A),
        ¬ ∃ x ∈ range γ.val ∩ Free, (t, x) ∈ H := by
  filter_upwards [hgeneric] with t ht
  refine ⟨by simpa only [supportedProbability_map] using ht.1, ?_⟩
  have hm := ht.2
  rw [← supportedProbability_map μ A hA hmem, ProbabilityMeasure.toMeasure_map] at hm
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable hm
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.PresentedPriorLevels ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem presented_prior_generic_levels
    {L : Type*} [LinearOrder L] (rank : ℕ → L) (hrank : Injective rank)
    (hcoarea : PlanarLipschitzFiberCoarea)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (d : PathCodeData Sphere Sphere)
    (hG : IsOpen d.physicalDomain) (hU : IsOpen d.quotientDomain)
    (hdense : Dense d.quotientDomain) (hdust : d.dust = d.quotientDomainᶜ)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ d.physicalDomainᶜ ∧ y ∈ connectedComponentIn d.physicalDomainᶜ x))
    (he : ∀ y : d.physicalDomain, (d.domainEquiv y).val = π y.val)
    (hTD : IsTotallyDisconnected d.quotientDomainᶜ)
    (hbad : ∀ p ∈ d.physicalDomainᶜ, π p ∈ d.quotientDomainᶜ)
    (Flags : Set Sphere) (hFlags : Flags.Countable) (hFlagsB : Flags ⊆ d.quotientDomainᶜ)
    (P : ProbabilityMeasure (BasePathCode d))
    (ρ : Sphere → ℝ≥0∞) (hρ : Measurable ρ)
    (hocc : meanCodeOccupation d P = sphericalArea.withDensity ρ)
    (hρ2 : (∫⁻ y, ρ y ^ 2 ∂sphericalArea) < ∞)
    (C : ℕ → MaskedCoordinateData d.physicalDomain d.quotientDomain π
      (fun x : d.dust => x.val))
    (presentation : ∀ i, SelectedLevelPresentation hsch d π (C i))
    (hlevel : ∀ i, d.levels i = Prod.swap ⁻¹' (C i).graph)
    (hweights : ∀ i, d.levelWeights i = (C i).dustWeight)
    (hmarked : ∀ i, support (d.levelWeights i) ⊆ Flags)
    (hsingular : ∀ i, ((C i).singular : Sphere) ∈ Flags)
    (hvisits : ∀ i, countingSquareNorm
      (fun x : support (d.levelWeights i) => meanVisitCount (codePathLaw d P) x.val) < ∞)
    (hcover : ∀ i x, x ∈ support (d.levelWeights i) → ∀ᶠ n in atTop, x ∈ d.flagDeletions n)
    (hdeletions : ∀ n, (d.flagDeletions n : Set Sphere) ⊆ Flags)
    (hP : RankedLevelNullCompatibility rank d.levels (d.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ d.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ d.levels j → (b, x) ∈ d.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (hτ : meanCodeTuple d P ≪ tupleReference ω) :
    ∀ i, ∀ᵐ θ : UnitAddCircle ∂volume,
      (∫⁻ γ, pathImageCount {x | (x, θ) ∈ (C i).graph} γ
        ∂(codePathLaw d P : Measure C(PathTime, Sphere))) < ∞ ∧
      ∀ᵐ γ : C(PathTime, Sphere) ∂(codePathLaw d P : Measure C(PathTime, Sphere)),
        ¬ ∃ x ∈ range γ ∩ (d.quotientDomainᶜ \ Flags), (x, θ) ∈ (C i).graph := by
  have hH (i : ℕ) : IsClosed (d.levels i) := by
    rw [hlevel i]
    exact (C i).graph_closed.preimage continuous_swap
  have hσU : IsSigmaCompact d.quotientDomain := by
    let : LocallyCompactSpace d.quotientDomain := hU.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  intro i
  have hm : (support (d.levelWeights i)).Countable := hFlags.mono (hmarked i)
  have hw : countingSquareNorm (fun x : support (d.levelWeights i) =>
      d.levelWeights i x.val) < ∞ := by
    apply (countingSquareNorm_comp_injective (d.levelWeights i)
      (fun x : support (d.levelWeights i) => x.val) Subtype.val_injective).trans_lt
    apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    rw [hweights i]
    exact (C i).dustWeight_square_sum.ne
  have hfree (x : Sphere) (hx : x ∈ d.quotientDomainᶜ \ Flags) : d.levelWeights i x = 0 := by
    by_contra hn
    exact hx.2 (hmarked i hn)
  have hg := (presentation i).generic_levels rank hrank hcoarea hsard hsch d
    hG hU hdense hdust π hπ hclosed hsurj hr he hTD hbad Flags hFlags hFlagsB P ρ hρ hocc hρ2
    i hm hw (hvisits i) hfree (hcover i) hdeletions hH hP hunique ω hτ hsep
    (C i) (hlevel i) (hweights i) (hsingular i)
  have hdj : Disjoint d.quotientDomain Flags :=
    disjoint_left.mpr (fun x hx hxf => hFlagsB hxf hx)
  have hh := map_generic_levels P (codePath d) (measurable_codePath d) (hH i)
    d.quotientDomain Flags hσU hFlags hdj hg
  simpa only [codePathLaw, hlevel i, mem_preimage, Prod.swap_prod_mk] using hh
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RebasedLevelPresentations ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
namespace FiniteTransfer.MaskedCoordinateData
variable {G U B G' U' B' : Set Sphere} {π : Sphere → Sphere}
public def rebaseDust (C : MaskedCoordinateData G U π (fun x : B => x.val))
    (hG : G' = G) (hU : U' = U) (hB : B' = B) :
    MaskedCoordinateData G' U' π (fun x : B' => x.val) := by
  subst G'; subst U'; subst B'
  exact C
 theorem graph_rebaseDust (C : MaskedCoordinateData G U π (fun x : B => x.val))
    (hG : G' = G) (hU : U' = U) (hB : B' = B) :
    (C.rebaseDust hG hU hB).graph = C.graph := by
  subst G'; subst U'; subst B'
  rfl
 theorem mask_rebaseDust (C : MaskedCoordinateData G U π (fun x : B => x.val))
    (hG : G' = G) (hU : U' = U) (hB : B' = B) :
    (C.rebaseDust hG hU hB).mask = C.mask := by
  subst G'; subst U'; subst B'
  rfl
 theorem physical_rebaseDust (C : MaskedCoordinateData G U π (fun x : B => x.val))
    (hG : G' = G) (hU : U' = U) (hB : B' = B) :
    (C.rebaseDust hG hU hB).physical = C.physical := by
  subst G'; subst U'; subst B'
  rfl
 theorem singular_rebaseDust (C : MaskedCoordinateData G U π (fun x : B => x.val))
    (hG : G' = G) (hU : U' = U) (hB : B' = B) :
    ((C.rebaseDust hG hU hB).singular : Sphere) = (C.singular : Sphere) := by
  subst G'; subst U'; subst B'
  rfl
 theorem dustWeight_rebaseDust (C : MaskedCoordinateData G U π (fun x : B => x.val))
    (hG : G' = G) (hU : U' = U) (hB : B' = B) :
    (C.rebaseDust hG hU hB).dustWeight = C.dustWeight := by
  subst G'; subst U'; subst B'
  rfl
 theorem width_rebaseDust (C : MaskedCoordinateData G U π (fun x : B => x.val))
    (hG : G' = G) (hU : U' = U) (hB : B' = B) (s : B') :
    (C.rebaseDust hG hU hB).upper s - (C.rebaseDust hG hU hB).lower s =
      C.upper ⟨s.val, hB ▸ s.property⟩ - C.lower ⟨s.val, hB ▸ s.property⟩ := by
  subst G'; subst U'; subst B'
  rfl
end FiniteTransfer.MaskedCoordinateData
namespace SmoothMeanPeriodData
variable (hsch : PlanarSchoenflies) (K : Set C(PathTime, ℂ))
  (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure K) (F : C(Sphere, ℂ))
  {G U G' U' S M : Set Sphere} {b : Sphere} {π : Sphere → Sphere}
public def rebaseDomain (Q : SmoothMeanPeriodData hsch K hKS η F G U S M b π)
    (hG : G' = G) (hU : U' = U) :
    SmoothMeanPeriodData hsch K hKS η F G' U' S M b π := by
  subst G'; subst U'
  exact Q
 theorem graph_rebaseDomain (Q : SmoothMeanPeriodData hsch K hKS η F G U S M b π)
    (hG : G' = G) (hU : U' = U) :
    periodBandGraph U' M b (Q.rebaseDomain hsch K hKS η F hG hU).patch
      (Q.rebaseDomain hsch K hKS η F hG hU).branch =
      periodBandGraph U M b Q.patch Q.branch := by
  subst G'; subst U'
  rfl
end SmoothMeanPeriodData
variable [MeasurableSpace C(PathTime, Sphere)]
variable {d e : PathCodeData Sphere Sphere} {π : Sphere → Sphere}
  {C : MaskedCoordinateData d.physicalDomain d.quotientDomain π (fun x : d.dust => x.val)}
 public def RealCoordinatePresentation.rebase (R : RealCoordinatePresentation d π C)
    (hG : e.physicalDomain = d.physicalDomain) (hU : e.quotientDomain = d.quotientDomain)
    (hB : e.dust = d.dust) :
    RealCoordinatePresentation e π (C.rebaseDust hG hU hB) where
  coordinate := R.coordinate.rebase hG hU
  graph_eq := by
    rw [C.graph_rebaseDust]
    simpa only [PhysicalRealCoordinate.rebase, hU] using R.graph_eq
  mask_eq_univ := (C.mask_rebaseDust hG hU hB).trans R.mask_eq_univ
  physical_eq := by
    intro x
    rw [C.physical_rebaseDust]
    exact R.physical_eq x
  band_width := by
    intro s
    rw [C.width_rebaseDust]
    simpa only [PhysicalRealCoordinate.rebase, hU] using
      R.band_width ⟨s.val, hB ▸ s.property⟩
  compactSupport := R.compactSupport
  isCompact_support := R.isCompact_support
  zero_off := fun z hz hk => R.zero_off z (hG ▸ hz) hk
  zero_infty := fun hi => R.zero_infty (hG ▸ hi)
 public def MeanCoordinatePresentation.rebase {hsch : PlanarSchoenflies}
    (R : MeanCoordinatePresentation hsch d π C)
    (hG : e.physicalDomain = d.physicalDomain) (hU : e.quotientDomain = d.quotientDomain)
    (hB : e.dust = d.dust) :
    MeanCoordinatePresentation hsch e π (C.rebaseDust hG hU hB) where
  arcs := R.arcs
  diskArcs := R.diskArcs
  compact_diskArcs := R.compact_diskArcs
  terminal_diskArcs := R.terminal_diskArcs
  law := R.law
  map := R.map
  arcMap := R.arcMap
  measurable_arcMap := R.measurable_arcMap
  arcMap_eq := R.arcMap_eq
  neighborhood := R.neighborhood
  mask := R.mask
  open_neighborhood := R.open_neighborhood
  closed_mask := R.closed_mask
  excludes_infty := R.excludes_infty
  boundary_domain := by simpa only [hU] using R.boundary_domain
  singular := R.singular
  singular_eq := (C.singular_rebaseDust hG hU hB).trans R.singular_eq
  singular_dust := hB.symm ▸ R.singular_dust
  singular_mask := R.singular_mask
  singular_outside := R.singular_outside
  punctured_mask := R.punctured_mask
  nonzero := R.nonzero
  unit_bound := R.unit_bound
  strict_bound := by simpa only [hU] using R.strict_bound
  injective_arcs := R.injective_arcs
  mean := R.mean.rebaseDomain hsch R.diskArcs R.terminal_diskArcs (R.law.map R.measurable_arcMap.aemeasurable)
    R.map hG hU
  graph_eq := by
    rw [C.graph_rebaseDust, SmoothMeanPeriodData.graph_rebaseDomain]
    exact R.graph_eq
 public def SelectedLevelPresentation.rebase {hsch : PlanarSchoenflies}
    (R : SelectedLevelPresentation hsch d π C)
    (hG : e.physicalDomain = d.physicalDomain) (hU : e.quotientDomain = d.quotientDomain)
    (hB : e.dust = d.dust) :
    SelectedLevelPresentation hsch e π (C.rebaseDust hG hU hB) :=
  R.map (fun Q => Q.rebase hG hU hB) (fun Q => Q.rebase hG hU hB)
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.RecursiveLawLevelEstimates ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem RecursiveCodeLaw.generic_prior_levels
    {O : Type*} [LinearOrder O] (rank : ℕ → O) (hrank : Injective rank)
    (hcoarea : PlanarLipschitzFiberCoarea)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (base : PathCodeData Sphere Sphere)
    (hG : IsOpen base.physicalDomain) (hU : IsOpen base.quotientDomain)
    (hdense : Dense base.quotientDomain) (hdust : base.dust = base.quotientDomainᶜ)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (hTD : IsTotallyDisconnected base.quotientDomainᶜ)
    (hbad : ∀ p ∈ base.physicalDomainᶜ, π p ∈ base.quotientDomainᶜ)
    (Flags : Set Sphere) (hFlags : Flags.Countable) (hFlagsB : Flags ⊆ base.quotientDomainᶜ)
    (C : ℕ → MaskedCoordinateData base.physicalDomain base.quotientDomain π
      (fun x : base.dust => x.val))
    (presentation : ∀ i, SelectedLevelPresentation hsch base π (C i))
    (hlevel : ∀ i, base.levels i = Prod.swap ⁻¹' (C i).graph)
    (hweights : ∀ i, base.levelWeights i = (C i).dustWeight)
    (hmarked : ∀ i, support (base.levelWeights i) ⊆ Flags)
    (hsingular : ∀ i, ((C i).singular : Sphere) ∈ Flags)
    (hP : RankedLevelNullCompatibility rank base.levels (base.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ base.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ base.levels j → (b, x) ∈ base.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (L : RecursiveCodeLaw base π Flags ω) :
    ∀ i, ∀ᵐ θ : UnitAddCircle ∂volume,
      (∫⁻ γ, pathImageCount {x | (x, θ) ∈ (C i).graph} γ
        ∂(codePathLaw L.data L.law : Measure C(PathTime, Sphere))) < ∞ ∧
      ∀ᵐ γ : C(PathTime, Sphere) ∂(codePathLaw L.data L.law : Measure C(PathTime, Sphere)),
        ¬ ∃ x ∈ range γ ∩ (base.quotientDomainᶜ \ Flags), (x, θ) ∈ (C i).graph := by
  let D (i : ℕ) := (C i).rebaseDust L.physical_eq L.quotient_eq L.dust_eq
  have hpres (i : ℕ) : SelectedLevelPresentation hsch L.data π (D i) :=
    (presentation i).rebase L.physical_eq L.quotient_eq L.dust_eq
  have hlev (i : ℕ) : L.data.levels i = Prod.swap ⁻¹' (D i).graph := by
    rw [L.levels_eq, hlevel i]
    exact congrArg (fun T => Prod.swap ⁻¹' T)
      ((C i).graph_rebaseDust L.physical_eq L.quotient_eq L.dust_eq).symm
  have hwgt (i : ℕ) : L.data.levelWeights i = (D i).dustWeight := by
    rw [L.weights_eq, hweights i]
    exact ((C i).dustWeight_rebaseDust L.physical_eq L.quotient_eq L.dust_eq).symm
  have hm (i : ℕ) : support (L.data.levelWeights i) ⊆ Flags := by
    rw [L.weights_eq]
    exact hmarked i
  have hs (i : ℕ) : ((D i).singular : Sphere) ∈ Flags := by
    rw [(C i).singular_rebaseDust]
    exact hsingular i
  have hv (i : ℕ) : countingSquareNorm (fun x : support (L.data.levelWeights i) =>
      meanVisitCount (codePathLaw L.data L.law) x.val) < ∞ := by
    rw [L.weights_eq]
    exact L.flag_visit_norm_finite i (hmarked i)
  have hc : ∀ i x, x ∈ support (L.data.levelWeights i) →
      ∀ᶠ n in atTop, x ∈ L.data.flagDeletions n := by
    intro i x hx
    rw [L.weights_eq] at hx
    simpa only [L.flag_deletions_eq] using L.presentation.flag_cover x (hmarked i hx)
  have hd : ∀ n, (L.data.flagDeletions n : Set Sphere) ⊆ Flags := by
    intro n
    simpa only [L.flag_deletions_eq] using L.presentation.flag_subset n
  have hg := presented_prior_generic_levels rank hrank hcoarea hsard hsch hsep L.data
    (by simpa only [L.physical_eq] using hG)
    (by simpa only [L.quotient_eq] using hU)
    (by simpa only [L.quotient_eq] using hdense)
    (by simpa only [L.dust_eq, L.quotient_eq] using hdust)
    π hπ hclosed hsurj (by simpa only [L.physical_eq] using hr) L.domain_agrees
    (by simpa only [L.quotient_eq] using hTD)
    (by simpa only [L.physical_eq, L.quotient_eq] using hbad)
    Flags hFlags (by simpa only [L.quotient_eq] using hFlagsB)
    L.law L.density L.density_measurable L.occupation_eq L.density_energy_finite D hpres hlev hwgt
    hm hs hv hc hd (by simpa only [L.levels_eq, L.quotient_eq] using hP)
    (by simpa only [L.levels_eq, L.quotient_eq] using hunique)
    ω L.tuple_absolutelyContinuous
  simpa only [D, MaskedCoordinateData.graph_rebaseDust, L.quotient_eq] using hg
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.RecursiveMeanCompatibility ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem RecursiveCodeLaw.mean_coordinate_compatible
    {O : Type*} [LinearOrder O] (rank : ℕ → O) (hrank : Injective rank)
    (hcoarea : PlanarLipschitzFiberCoarea)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (base : PathCodeData Sphere Sphere)
    (hG : IsOpen base.physicalDomain) (hU : IsOpen base.quotientDomain)
    (hdense : Dense base.quotientDomain) (hdust : base.dust = base.quotientDomainᶜ)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (hTD : IsTotallyDisconnected base.quotientDomainᶜ)
    (hbad : ∀ p ∈ base.physicalDomainᶜ, π p ∈ base.quotientDomainᶜ)
    (Flags : Set Sphere) (hFlags : Flags.Countable) (hFlagsB : Flags ⊆ base.quotientDomainᶜ)
    (C : ℕ → MaskedCoordinateData base.physicalDomain base.quotientDomain π
      (fun x : base.dust => x.val))
    (presentation : ∀ i, SelectedLevelPresentation hsch base π (C i))
    (hlevel : ∀ i, base.levels i = Prod.swap ⁻¹' (C i).graph)
    (hweights : ∀ i, base.levelWeights i = (C i).dustWeight)
    (hmarked : ∀ i, support (base.levelWeights i) ⊆ Flags)
    (hsingular : ∀ i, ((C i).singular : Sphere) ∈ Flags)
    (hP : RankedLevelNullCompatibility rank base.levels (base.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ base.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ base.levels j → (b, x) ∈ base.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (L : RecursiveCodeLaw base π Flags ω)
    (hLusin : FiniteTorusAnalyticMeasurability)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀ D : Set Sphere, IsCompact D → LocallyConnectedSpace D →
      HasSimpleArcsInConnectedOpens D)
    (previous : PriorLevelFamily base.physicalDomain π)
    (hprevious : ∀ i, previous.graph i = (C i).graph)
    (Flags' : Set Sphere) (hFlags' : Flags'.Countable)
    (hFlagsB' : Flags' ⊆ base.quotientDomainᶜ) (hFlagsMono : Flags ⊆ Flags')
    (S M : Set Sphere) (b : Sphere) (hb : b ∈ Flags') (hbS : b ∉ S)
    (hboundary : M \ interior M ⊆ base.quotientDomain) (hMS : M \ {b} ⊆ S)
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (ν : ProbabilityMeasure C(PathTime, Sphere))
    (hred : IsSubarcLawReduction (codePathLaw L.data L.law) ν)
    (hη : η.map measurable_subtype_coe.aemeasurable = ν)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S)) (hinj : InjOn F S)
    (hmiss : ∀ x ∈ (base.quotientDomainᶜ \ Flags') ∩ S,
      ∀ᵐ γ : A ∂(η : Measure A), x ∉ range γ.val)
    (Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F
      base.physicalDomain base.quotientDomain S M b π)
    (n : ℕ) (labels : Fin n → ℕ) :
    (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
      (freeComponentFailure (base.quotientDomainᶜ \ Flags')
        (periodBandGraph base.quotientDomain M b Q.patch Q.branch) previous.graph labels) = 0 := by
  have hg := L.generic_prior_levels rank hrank hcoarea hsard hsch hsep base
    hG hU hdense hdust π hπ hclosed hsurj hr hTD hbad Flags hFlags hFlagsB C presentation
    hlevel hweights hmarked hsingular hP hunique ω
  have hgeneric (i : ℕ) : ∀ᵐ θ : UnitAddCircle ∂volume,
      (∫⁻ γ, pathImageCount {x | (x, θ) ∈ previous.graph i} γ
        ∂(codePathLaw L.data L.law : Measure C(PathTime, Sphere))) < ∞ ∧
      ∀ᵐ γ : C(PathTime, Sphere) ∂(codePathLaw L.data L.law : Measure C(PathTime, Sphere)),
        ¬ ∃ x ∈ range γ ∩ (base.quotientDomainᶜ \ Flags'), (x, θ) ∈ previous.graph i := by
    rw [hprevious i]
    filter_upwards [hg i] with θ hθ
    refine ⟨hθ.1, ?_⟩
    filter_upwards [hθ.2] with γ hγ
    rintro ⟨x, ⟨hxγ, hxB, hxF⟩, hxi⟩
    exact hγ ⟨x, ⟨hxγ, hxB, fun hx => hxF (hFlagsMono hx)⟩, hxi⟩
  have hσU : IsSigmaCompact base.quotientDomain := by
    let : LocallyCompactSpace base.quotientDomain := hU.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  apply Q.compatibility hsch hsep hLusin π hπ hsurj hfiber hG
    (show IsCompact base.dust from by rw [hdust]; exact hU.isClosed_compl.isCompact)
    (by rwa [hdust])
    (by rintro _ ⟨x, hx, rfl⟩; exact hdust.symm ▸ hbad x hx)
    hσU hdense hFlags'
    (disjoint_left.mpr (fun x hx hxF => hFlagsB' hxF hx)) b hb hbS hboundary hMS harcs
    A K hK hKS η F f hf hmap (codePathLaw L.data L.law) ν hred hη h0 h1 hF hinj hmiss
    previous.graph previous.closed previous.length hgeneric n labels
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Probability.SelectableMeanLaw ===
section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem RecursiveCodeLaw.selectable_mean_coordinate
    {O : Type*} [LinearOrder O] (rank : ℕ → O) (hrank : Injective rank)
    (hcoarea : PlanarLipschitzFiberCoarea)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (base : PathCodeData Sphere Sphere)
    (hG : IsOpen base.physicalDomain) (hU : IsOpen base.quotientDomain)
    (hdense : Dense base.quotientDomain) (hdust : base.dust = base.quotientDomainᶜ)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (hTD : IsTotallyDisconnected base.quotientDomainᶜ)
    (hbad : ∀ p ∈ base.physicalDomainᶜ, π p ∈ base.quotientDomainᶜ)
    (Flags : Set Sphere) (hFlags : Flags.Countable) (hFlagsB : Flags ⊆ base.quotientDomainᶜ)
    (C : ℕ → MaskedCoordinateData base.physicalDomain base.quotientDomain π
      (fun x : base.dust => x.val))
    (presentation : ∀ i, SelectedLevelPresentation hsch base π (C i))
    (hlevel : ∀ i, base.levels i = Prod.swap ⁻¹' (C i).graph)
    (hweights : ∀ i, base.levelWeights i = (C i).dustWeight)
    (hmarked : ∀ i, support (base.levelWeights i) ⊆ Flags)
    (hsingular : ∀ i, ((C i).singular : Sphere) ∈ Flags)
    (hP : RankedLevelNullCompatibility rank base.levels (base.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ base.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ base.levels j → (b, x) ∈ base.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (L : RecursiveCodeLaw base π Flags ω)
    (hLusin : FiniteTorusAnalyticMeasurability)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀ D : Set Sphere, IsCompact D → LocallyConnectedSpace D →
      HasSimpleArcsInConnectedOpens D)
    (previous : PriorLevelFamily base.physicalDomain π)
    (hprevious : ∀ i, previous.graph i = (C i).graph)
    (Flags' : Set Sphere) (hFlags' : Flags'.Countable)
    (hFlagsB' : Flags' ⊆ base.quotientDomainᶜ) (hFlagsMono : Flags ⊆ Flags')
    (S M : Set Sphere) (b : Sphere) (hb : b ∈ Flags') (hbS : b ∉ S)
    (hboundary : M \ interior M ⊆ base.quotientDomain) (hMS : M \ {b} ⊆ S)
    (A : Set C(PathTime, Sphere)) (K : Set C(PathTime, ℂ)) (hK : IsCompact K)
    (hKS : K ⊆ diskTerminalArcSet) (η : ProbabilityMeasure A)
    (F : C(Sphere, ℂ)) (f : A → K) (hf : Measurable f)
    (hmap : ∀ γ : A, (f γ).val = F.comp γ.val)
    (ν : ProbabilityMeasure C(PathTime, Sphere))
    (hred : IsSubarcLawReduction (codePathLaw L.data L.law) ν)
    (hη : η.map measurable_subtype_coe.aemeasurable = ν)
    (h0 : ∀ x ∈ S, F x ≠ 0) (h1 : ∀ x ∈ S, ‖F x‖ ≤ 1)
    (hF : ∀ γ : A, InjOn F (range γ.val ∪ S)) (hinj : InjOn F S)
    (hFlagsHits : {x | x ∈ L.data.dust ∧ 0 < codeHitProbability L.data L.law x} ⊆ Flags')
    (Q : SmoothMeanPeriodData hsch K hKS (η.map hf.aemeasurable) F
      base.physicalDomain base.quotientDomain S M b π)
    (hweighted : WeightedPlanarScalarCoarea)
    (hebase : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val)
    (hstrict : ∀ x ∈ M \ base.quotientDomain, ‖F x‖ < 1)
    (hS : IsOpen S) (hM : IsClosed M) (hinftyM : π OnePoint.infty ∉ M) (hbM : b ∈ M)
    (N : MaskedCoordinateData base.physicalDomain base.quotientDomain π
      (fun x : base.dust => x.val))
    (hN : N.graph = periodBandGraph base.quotientDomain M b Q.patch Q.branch)
    (hNb : (N.singular : Sphere) = b)
    (Candidates : Set (SelectableMaskedCoordinate base π))
    (label : SelectableMaskedCoordinate base π → ℕ)
    (hflags : ∀ c ∈ Candidates, c.flags ⊆ Flags')
    (hgraphs : ∀ c ∈ Candidates, c.coordinate.graph = previous.graph (label c)) :
    ∃ c : SelectableMaskedCoordinate base π, c.coordinate = N ∧
      c.CompatibleWith Candidates ∧
      Nonempty (MeanCoordinatePresentation hsch base π c.coordinate) := by
  have hmiss : ∀ x ∈ (base.quotientDomainᶜ \ Flags') ∩ S,
      ∀ᵐ γ : A ∂(η : Measure A), x ∉ range γ.val := by
    intro x hx
    exact L.subarc_avoids_unmarked_point Flags' hFlagsHits hred η hη
      ⟨hdust.symm ▸ hx.1.1, hx.1.2⟩
  have hPU (z : ℂ) (hz : (z : Sphere) ∈ base.physicalDomain) :
      π (z : Sphere) ∈ base.quotientDomain := by
    rw [← hebase ⟨z, hz⟩]
    exact (base.domainEquiv ⟨z, hz⟩).property
  obtain ⟨c, hc, hmark⟩ := SelectableMaskedCoordinate.exists_of_mean hweighted hsch base hG
    π hπ hPU K hKS (η.map hf.aemeasurable) F S M hS b (hFlagsB' hb) hMS Q N hN
    Flags' hFlags' (fun x hx => hdust.symm ▸ hFlagsB' hx)
  have hcomp (n : ℕ) (ls : Fin n → ℕ) :
      (volume.prod (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
        (freeComponentFailure (base.quotientDomainᶜ \ Flags')
          (periodBandGraph base.quotientDomain M b Q.patch Q.branch) previous.graph ls) = 0 :=
    L.mean_coordinate_compatible rank hrank hcoarea hsard hsch hsep base
      hG hU hdense hdust π hπ hclosed hsurj hr hTD hbad Flags hFlags hFlagsB C presentation
      hlevel hweights hmarked hsingular hP hunique ω hLusin hfiber harcs previous hprevious
      Flags' hFlags' hFlagsB' hFlagsMono S M b hb hbS hboundary hMS A K hK hKS η F f hf
      hmap ν hred hη h0 h1 hF hinj hmiss Q n ls
  refine ⟨c, hc, ⟨?_, ?_⟩, ?_⟩
  · exact fun a ha => (hflags a ha).trans hmark
  · intro n q hq
    rw [hc, hN]
    have hz := hcomp n (label ∘ q)
    rw [UngatedRealTest.freeComponentFailure_congr_selected (base.quotientDomainᶜ \ Flags')
      (periodBandGraph base.quotientDomain M b Q.patch Q.branch) previous.graph
      (fun i : Fin n => (q i).coordinate.graph) (label ∘ q) id
      (fun i => (hgraphs (q i) (hq i)).symm)] at hz
    apply measure_mono_null (freeComponentFailure_mono_free ?_ _ _ id) hz
    intro x hx
    exact ⟨hdust ▸ hx.1, fun hm => hx.2 (hmark hm)⟩
  · refine ⟨{
      arcs := A
      diskArcs := K
      compact_diskArcs := hK
      terminal_diskArcs := hKS
      law := η
      map := F
      arcMap := f
      measurable_arcMap := hf
      arcMap_eq := hmap
      neighborhood := S
      mask := M
      open_neighborhood := hS
      closed_mask := hM
      excludes_infty := hinftyM
      boundary_domain := hboundary
      singular := b
      singular_eq := by rw [hc]; exact hNb
      singular_dust := hdust.symm ▸ hFlagsB' hb
      singular_mask := hbM
      singular_outside := hbS
      punctured_mask := hMS
      nonzero := h0
      unit_bound := h1
      strict_bound := hstrict
      injective_arcs := hF
      mean := Q
      graph_eq := by rw [hc]; exact hN }⟩
end CircleDomainRigidity
end
end


-- === MOD: OAI.Analysis.CircleDomains.Selection.SelectableRecursiveMean ===
section
open Set Function Filter MeasureTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CircleDomainRigidity
open FiniteTransfer
noncomputable local instance : MetricSpace Sphere := sphereMetric
noncomputable local instance : MeasurableSpace Sphere := sphereBorel
local instance : BorelSpace Sphere := ⟨rfl⟩
variable [MeasurableSpace C(PathTime, Sphere)] [BorelSpace C(PathTime, Sphere)]
 theorem RecursiveMeanOutput.selectable
    {O : Type*} [LinearOrder O] (rank : ℕ → O) (hrank : Injective rank)
    (hcoarea : PlanarLipschitzFiberCoarea)
    (hsard : SmoothPlanarSard) (hsch : PlanarSchoenflies) (hsep : UnitDiskCrosscutSeparation)
    (base : PathCodeData Sphere Sphere)
    (hG : IsOpen base.physicalDomain) (hU : IsOpen base.quotientDomain)
    (hdense : Dense base.quotientDomain) (hdust : base.dust = base.quotientDomainᶜ)
    (π : Sphere → Sphere) (hπ : Continuous π) (hclosed : IsClosedMap π) (hsurj : Surjective π)
    (hr : ∀ x y, π x = π y ↔ x = y ∨
      (x ∈ base.physicalDomainᶜ ∧ y ∈ connectedComponentIn base.physicalDomainᶜ x))
    (hTD : IsTotallyDisconnected base.quotientDomainᶜ)
    (hbad : ∀ p ∈ base.physicalDomainᶜ, π p ∈ base.quotientDomainᶜ)
    (Flags : Set Sphere) (hFlags : Flags.Countable) (hFlagsB : Flags ⊆ base.quotientDomainᶜ)
    (C : ℕ → MaskedCoordinateData base.physicalDomain base.quotientDomain π
      (fun x : base.dust => x.val))
    (presentation : ∀ i, SelectedLevelPresentation hsch base π (C i))
    (hlevel : ∀ i, base.levels i = Prod.swap ⁻¹' (C i).graph)
    (hweights : ∀ i, base.levelWeights i = (C i).dustWeight)
    (hmarked : ∀ i, support (base.levelWeights i) ⊆ Flags)
    (hsingular : ∀ i, ((C i).singular : Sphere) ∈ Flags)
    (hP : RankedLevelNullCompatibility rank base.levels (base.quotientDomainᶜ \ Flags))
    (hunique : ∀ x ∈ base.quotientDomainᶜ \ Flags, ∀ j a b,
      (a, x) ∈ base.levels j → (b, x) ∈ base.levels j → a = b)
    (ω : TupleType → ℝ≥0∞) [SFinite (tupleReference ω)]
    (L : RecursiveCodeLaw base π Flags ω)
    (hLusin : FiniteTorusAnalyticMeasurability)
    (hfiber : ∀ x, IsConnected (π ⁻¹' {x}))
    (harcs : ∀ D : Set Sphere, IsCompact D → LocallyConnectedSpace D →
      HasSimpleArcsInConnectedOpens D)
    (previous : PriorLevelFamily base.physicalDomain π)
    (hprevious : ∀ i, previous.graph i = (C i).graph)
    {J : ℂ ≃ₜ ℂ} {ε : ℝ≥0∞}
    (Q : CompactRecursiveReduction L (((↑) : ℂ → Sphere) '' jordanInterior J) ε)
    {F₀ : ℂ → ℂ}
    {hF₀ : ContinuousOn F₀ (((↑) : ℂ → Sphere) ⁻¹' base.physicalDomain)}
    {c₀ : ℂ} {r₀ : ℝ≥0} {R₀ δ : ℝ}
    (R : RecursiveMeanOutput hsch Q F₀ hF₀ c₀ r₀ R₀ δ)
    (hbJ : L.data.target ∈ ((↑) : ℂ → Sphere) '' jordanInterior J)
    (hweighted : WeightedPlanarScalarCoarea)
    (hebase : ∀ x : base.physicalDomain, (base.domainEquiv x).val = π x.val)
    (Candidates : Set (SelectableMaskedCoordinate base π))
    (label : SelectableMaskedCoordinate base π → ℕ)
    (hflags : ∀ c ∈ Candidates, c.flags ⊆ L.extendedHitFlags)
    (hgraphs : ∀ c ∈ Candidates, c.coordinate.graph = previous.graph (label c)) :
    ∃ c : SelectableMaskedCoordinate base π, c.coordinate = R.coordinate ∧
      c.CompatibleWith Candidates ∧
      Nonempty (MeanCoordinatePresentation hsch base π c.coordinate) ∧
      c.coordinate.sourceStokesBudget R₀ < δ ∧
      Nonempty (MeanExclusionWitness c.coordinate F₀ hF₀ c₀ r₀ R₀) := by
  have hExt : L.extendedHitFlags ⊆ base.quotientDomainᶜ := by
    rw [← hdust]
    exact L.extendedHitFlags_subset (fun x hx => hdust.symm ▸ hFlagsB hx)
  have hboundary : R.mask \ interior R.mask ⊆ base.quotientDomain := by
    intro x hx
    apply R.frontier
    rw [_root_.frontier, R.closed.closure_eq]
    exact hx
  have hMS : R.mask \ {L.data.target} ⊆ R.centered.punctured :=
    fun _ hx => ⟨R.inner hx.1, hx.2⟩
  obtain ⟨c, hc, hcomp, hpres⟩ := L.selectable_mean_coordinate rank hrank hcoarea hsard hsch hsep
    base hG hU hdense hdust π hπ hclosed hsurj hr hTD hbad
    Flags hFlags hFlagsB C presentation hlevel hweights hmarked hsingular hP hunique ω
    hLusin hfiber harcs previous hprevious
    L.extendedHitFlags (L.extendedHitFlags_countable hFlags) hExt (fun _ hx => Or.inl hx)
    R.centered.punctured R.mask L.data.target L.target_mem_extendedHitFlags
    (fun h => h.2 rfl) hboundary hMS Q.arcs R.centered.diskArcs R.centered.compact
    R.centered.terminal Q.law R.centered.map R.centered.arcMap
    R.centered.continuous_arcMap.measurable R.centered.arcMap_eq
    (Q.law.map measurable_subtype_coe.aemeasurable) Q.reduction rfl (R.centered.nonzero hbJ)
    (R.centered.norm_le hbJ) (R.centered.injective_arcs hbJ Q.terminal)
    (R.centered.injective_punctured hbJ) (fun _ hx => Or.inr hx)
    R.mean hweighted hebase (fun x hx => R.centered.norm_lt hbJ x (R.inner hx.1))
    R.centered.punctured_open R.closed R.infty_not_mem R.target_mem
    R.coordinate R.graph R.singular_eq Candidates label hflags hgraphs
  refine ⟨c, hc, hcomp, hpres, ?_, ?_⟩
  · rw [hc]
    exact R.budget
  · rw [hc]
    exact ⟨R.exclusion⟩
end CircleDomainRigidity
end
end


end OAI

namespace OAI.CD_SM
open scoped Classical Topology
public def m18 : Prop := ∀ (a : Circle) (y : ℝ), Continuous (OAI.CircleDomainRigidity.rotatedLine a y)
end OAI.CD_SM

section
namespace OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.CD_SM.m18
def H2 : Prop := OAI.CD_SM.m1 → OAI.CD_SM.m2 → OAI.CD_SM.m3 → OAI.CD_SM.m4 → OAI.CD_SM.m5 → OAI.CD_SM.m6 → OAI.CD_SM.m7 → OAI.CD_SM.m8 → OAI.CD_SM.m9 → OAI.CD_SM.m10 → OAI.CD_SM.m11 → OAI.CD_SM.m12 → OAI.CD_SM.m13 → OAI.CD_SM.m14 → OAI.CD_SM.m15 → OAI.CD_SM.m16 → OAI.CD_SM.m17 → OAI.CD_SM.m18 → ∀ (U V : Set OMA.S_arxiv_2409_19103.Sphere) (f : OMA.S_arxiv_2409_19103.Sphere → OMA.S_arxiv_2409_19103.Sphere), OMA.S_arxiv_2409_19103.IsCircleDomain U → OMA.S_arxiv_2409_19103.IsCircleDomain V → OMA.S_arxiv_2409_19103.IsConformallyRemovable (frontier U) → OMA.S_arxiv_2409_19103.IsConformalEquivalence f U V → ∃ M : OMA.S_arxiv_2409_19103.Mobius, ∀ p ∈ U, f p = M • p
theorem main : H1 → H2 → OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 hk
end OMA.R_arxiv_2409_19103_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
